import { initializeApp } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-app.js";
import { getFirestore, doc, getDoc, setDoc, deleteDoc, collection, onSnapshot }
  from "https://www.gstatic.com/firebasejs/10.12.2/firebase-firestore.js";
import { firebaseConfig } from "./firebase-config.js";

const fb = initializeApp(firebaseConfig);
const fs = getFirestore(fb);

/* ================= generic helpers ================= */
const $ = s => document.querySelector(s);
const $$ = s => [...document.querySelectorAll(s)];
const esc = s => String(s ?? "").replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const keyGet = k => { try { return localStorage.getItem(k); } catch(e) { return null; } };
const keySet = (k,v) => { try { localStorage.setItem(k,v); } catch(e) {} };
const newId = () => "p" + Date.now().toString(36) + Math.random().toString(36).slice(2,8);
const uniq = a => [...new Set(a)];
const byName = (a,b) => (a.name||"").localeCompare(b.name||"");
const dateKey = p => (p.born==null||p.born==="") ? Infinity : Number(p.born)*372 + (p.bornMonth||0)*31 + (p.bornDay||0);
const byBorn = (a,b) => dateKey(a)-dateKey(b) || byName(a,b);
const MONTHS = ["Jan","Feb","Mar","Apr","May","Jun","Jul","Aug","Sep","Oct","Nov","Dec"];
function formatDate(y,m,d){
  if(y==null || y==="") return null;
  if(m) return d ? `${d} ${MONTHS[m-1]} ${y}` : `${MONTHS[m-1]} ${y}`;
  return `${y}`;
}
// Once someone has died, a quick birth-death YEAR range reads better than
// a full birthday - shown even when full day/month is on record for
// either end, with "?" standing in for a birth year nobody's entered yet.
function deathCompact(p){
  if(p.died==null || p.died==="") return null;
  return `${(p.born!=null && p.born!=="") ? p.born : "?"} – ${p.died}`;
}
const birthKnown = p => (p.born!=null && p.born!=="") || (p.died!=null && p.died!=="");
function birthLabel(p){ return deathCompact(p) || formatDate(p.born,p.bornMonth,p.bornDay) || "Unknown date of Birth"; }
function toast(msg){ const t=$("#toast"); t.textContent=msg; t.hidden=false; clearTimeout(toast.t); toast.t=setTimeout(()=>t.hidden=true,3500); }

const fullName = (first, middle, last) => [first, middle, last].map(s=>(s||"").trim()).filter(Boolean).join(" ");
// what's shown on cards/bubbles - p.name itself (the full name, middle
// included) stays the canonical stored/searched/sorted value regardless;
// this only affects what the UI prints.
function displayName(p){
  if(!p) return "";
  if(showMiddleNames || !p.middleName) return p.name||"";
  if(p.firstName || p.lastName) return fullName(p.firstName, "", p.lastName);
  return p.name||"";
}
/* old entries only have a single `name` string - split it heuristically
   (first word = first name, last word = last name) so re-opening one for
   editing doesn't dump their whole name into a single blank field. */
function splitLegacyName(name){
  const w = (name||"").trim().split(/\s+/).filter(Boolean);
  if(!w.length) return {first:"", middle:"", last:""};
  if(w.length===1) return {first:w[0], middle:"", last:""};
  if(w.length===2) return {first:w[0], middle:"", last:w[1]};
  return {first:w[0], middle:w.slice(1,-1).join(" "), last:w[w.length-1]};
}

async function treeKey(name, pass){
  const norm = name.trim().toLowerCase().replace(/\s+/g," ");
  const bytes = new TextEncoder().encode(norm + "\u0000" + pass);
  const hash = await crypto.subtle.digest("SHA-256", bytes);
  return [...new Uint8Array(hash)].map(b=>b.toString(16).padStart(2,"0")).join("");
}

/* saved trees on this device: [{key, name}] */
const savedTrees = () => { try { return JSON.parse(keyGet("ft-trees")||"[]"); } catch(e) { return []; } };
function saveTree(key, name){ const list = savedTrees().filter(t=>t.key!==key); list.unshift({key,name}); keySet("ft-trees", JSON.stringify(list)); }
function forgetTree(key){ keySet("ft-trees", JSON.stringify(savedTrees().filter(t=>t.key!==key))); }

/* ================= app state =================
   Everything the running app needs to know, in one place, as plain
   module-level variables - render() below is the only thing that ever
   turns this state into DOM, and every event handler's job is just to
   update this state and call render() again. */
let tree = null;            // {key, name, defaultFocus}
let unsub = null;
// rootId: who the whole grid is positioned relative to - only changes
// when you tap an in-law (someone attached by marriage, not blood: see
// the "dim" nodes in personBox), since their own ancestry isn't drawn
// yet and needs a fresh grid to show it. focusId: who's actually
// selected right now (shown in the dock, highlighted, edited) - this
// changes on every tap, blood relative or not, since anyone blood-
// related to rootId is already on screen and just needs picking, not a
// whole new grid.
let people = new Map(), rootId = null, focusId = null, trail = [], view = "tree", loaded = false, query = "", offlineNote = "";
let sheetMode = null;
let editCoParents = [], editFormalSpouses = [];
const app = $("#app");
const P = id => people.get(id);
if(keyGet("ft-colorgender")!=="0") app.classList.add("color-gender");
let showMiddleNames = keyGet("ft-showmiddle")==="1";

/* ================= zoom =================
   Only affects the pedigree grid (the "zoom" CSS property rescales its
   whole layout box, scrollable area included, so #app's native
   scrollbars stay correct at any zoom level - no coordinate math to
   redo, unlike the browser's own page zoom which scales everything
   including the header and dock). */
// Wide, multiplicative range (same % change at every level, not a fixed
// step) - a large tree can span a lot of real screen space since every
// generation renders at the same size, so zooming out needs real range
// to bring all of it back into view.
const ZOOM_MIN = 0.02, ZOOM_MAX = 20, ZOOM_STEP = 1.4;
let zoom = Math.min(ZOOM_MAX, Math.max(ZOOM_MIN, Number(keyGet("ft-zoom")) || 1));
function applyZoom(){ document.documentElement.style.setProperty("--zoom", zoom); }
applyZoom();
// The "zoom" CSS property always scales from its own top-left corner, so
// changing it with no further adjustment visibly drags everything toward
// (or away from) that corner. Keep whatever's under the given screen
// point (the cursor for the wheel, the viewport's own center for the
// buttons) fixed in place instead, same idea as a map's own zoom control.
function zoomTo(newZoom, anchorClientX, anchorClientY){
  newZoom = Math.min(ZOOM_MAX, Math.max(ZOOM_MIN, newZoom));
  if(newZoom===zoom) return;
  const rect = app.getBoundingClientRect();
  const ax = anchorClientX!=null ? anchorClientX-rect.left : rect.width/2;
  const ay = anchorClientY!=null ? anchorClientY-rect.top : rect.height/2;
  const worldX = (app.scrollLeft+ax)/zoom, worldY = (app.scrollTop+ay)/zoom;
  zoom = newZoom;
  applyZoom(); keySet("ft-zoom", zoom); render();
  app.scrollLeft = worldX*zoom - ax;
  app.scrollTop = worldY*zoom - ay;
}
$("#zoomIn").addEventListener("click", () => zoomTo(+(zoom*ZOOM_STEP).toFixed(4)));
$("#zoomOut").addEventListener("click", () => zoomTo(+(zoom/ZOOM_STEP).toFixed(4)));
$("#zoomReset").addEventListener("click", () => zoomTo(1));

/* ================= home screen: create / join / open a tree ================= */
function showHome(){
  if(unsub){ unsub(); unsub = null; }
  tree = null; people = new Map(); rootId = null; focusId = null; trail = [];
  history.replaceState(null, "", location.pathname);
  $("#treeScreen").hidden = true; $("#home").hidden = false;
  const list = savedTrees();
  $("#savedWrap").hidden = !list.length;
  $("#savedList").innerHTML = list.map(t => `<button data-open="${esc(t.key)}">${esc(t.name)}<span>Open ›</span></button>`).join("");
  document.title = "Our Family Tree";
}

async function openTree(key, nameHint){
  let snap;
  try { snap = await getDoc(doc(fs, "trees", key)); }
  catch(e){ toast("Couldn't reach the family tree server. Check your connection."); return false; }
  if(!snap.exists()) return false;
  const data = snap.data();
  const name = data.name || nameHint || "Family Tree";
  tree = {key, name, defaultFocus: data.defaultFocus || null}; saveTree(key, name);
  history.replaceState(null, "", location.pathname + "#t=" + key);
  $("#home").hidden = true; $("#treeScreen").hidden = false;
  $("#treeTitle").textContent = name; document.title = name;
  loaded = false; offlineNote = ""; view = "tree"; trail = []; rootId = null; focusId = null;
  render();
  const timer = setTimeout(()=>{ if(!loaded){ offlineNote="Still loading. If this stays, check your connection."; render(); } }, 10000);
  unsub = onSnapshot(collection(fs, "trees", key, "people"), qs => {
    clearTimeout(timer); offlineNote = ""; loaded = true;
    people = new Map(qs.docs.map(d => { const v=d.data(); return [d.id, {id:d.id, ...v, parents:[...(v.parents||[])], spouses:[...(v.spouses||[])]}]; }));
    if(sheetMode && sheetMode.edit && !P(sheetMode.edit)) closeSheet();
    render();
  }, err => {
    clearTimeout(timer); loaded = true;
    offlineNote = "The tree couldn't load (" + err.code + "). Reload the page to try again.";
    render();
  });
  return true;
}

function setHomeTab(join){
  $("#tabJoin").setAttribute("aria-selected", join); $("#tabCreate").setAttribute("aria-selected", !join);
  $("#joinForm").hidden = !join; $("#createForm").hidden = join;
}
$("#tabJoin").onclick = () => setHomeTab(true);
$("#tabCreate").onclick = () => setHomeTab(false);
$("#savedList").addEventListener("click", async e => {
  const b = e.target.closest("[data-open]"); if(!b) return;
  const ok = await openTree(b.dataset.open);
  if(ok === false && !tree){ toast("That tree no longer exists."); forgetTree(b.dataset.open); showHome(); }
});

$("#joinForm").addEventListener("submit", async e => {
  e.preventDefault();
  const err = $("#joinErr"); err.hidden = true;
  const name = $("#j-name").value, pass = $("#j-pass").value;
  if(!name.trim() || !pass){ err.textContent="Enter the tree name and password."; err.hidden=false; return; }
  $("#joinBtn").disabled = true;
  const key = await treeKey(name, pass);
  const ok = await openTree(key, name.trim());
  $("#joinBtn").disabled = false;
  if(!ok && !tree){ err.textContent = "No tree matches that name and password. Check the spelling, or ask whoever made it."; err.hidden = false; }
  else $("#j-pass").value = "";
});

$("#createForm").addEventListener("submit", async e => {
  e.preventDefault();
  const err = $("#createErr"); err.hidden = true;
  const name = $("#c-name").value.trim(), pass = $("#c-pass").value;
  if(!name){ err.textContent="Give the tree a name."; err.hidden=false; return; }
  if(pass.length < 6){ err.textContent="Use a password of at least 6 characters."; err.hidden=false; return; }
  if(pass !== $("#c-pass2").value){ err.textContent="The two passwords don't match."; err.hidden=false; return; }
  $("#createBtn").disabled = true;
  try {
    const key = await treeKey(name, pass);
    const ref = doc(fs, "trees", key);
    const existing = await getDoc(ref);
    if(existing.exists()){ err.textContent="A tree with this name and password already exists. Use Join instead."; err.hidden=false; return; }
    await setDoc(ref, {name, created: Date.now()});
    $("#c-pass").value = $("#c-pass2").value = "";
    await openTree(key, name);
    toast("Tree created. Tap ⋯ to invite family.");
  } catch(e2){
    err.textContent = "Couldn't create the tree (" + (e2.code||"error") + "). Check your connection and try again."; err.hidden=false;
  } finally { $("#createBtn").disabled = false; }
});

/* ================= family relationships =================
   Pure derivations from the `people` map - nothing here stores anything
   of its own, so there's never a second copy of the truth to drift out
   of sync with what's actually saved. */
const parentsOf = p => (p.parents||[]).map(P).filter(Boolean);
const partnersOf = p => (p.spouses||[]).map(P).filter(Boolean);
const childrenOf = id => [...people.values()].filter(c => (c.parents||[]).includes(id));
function siblingsOf(p){
  const mine = p.parents||[]; if(!mine.length) return [];
  return [...people.values()].filter(s => s.id!==p.id && (s.parents||[]).some(x=>mine.includes(x)))
    .map(s => ({p:s, half: !(mine.length===(s.parents||[]).length && mine.every(x=>s.parents.includes(x)))}));
}
function years(p){
  const compact = deathCompact(p);
  if(compact) return compact;
  const b = formatDate(p.born,p.bornMonth,p.bornDay);
  return b ? `b. ${b}` : "";
}
function surname(p){
  if(p.lastName) return p.lastName;
  const w = (p.name||"").trim().split(/\s+/);
  return w.length>1 ? w[w.length-1] : (w[0]||"Unnamed");
}
// A couple's recorded parents are sometimes only known for the couple as a
// whole, not for which spouse is the actual blood child - that uncertainty
// is stored on whichever one ended up holding the `parents` array
// (p.parentsUncertain). While it's unresolved, don't offer a second,
// separate +Parent for their partner too - the same uncertain pair already
// covers them, and setting a different pair there would just contradict it.
function openParentSlot(p){
  if((p.parents||[]).length>=2) return false;
  return !partnersOf(p).some(sp=>sp.parentsUncertain && (sp.parents||[]).length);
}

/* ================= saving to Firestore ================= */
const toYear = v => { const n = parseInt(v,10); return Number.isFinite(n) ? n : null; };
const toSmall = (v,max) => { const n = parseInt(v,10); return (Number.isFinite(n) && n>=1 && n<=max) ? n : null; };
async function put(p){
  const data = {
    name: p.name||"",
    firstName: p.firstName||"", middleName: p.middleName||"", lastName: p.lastName||"",
    maidenName: p.maidenName||"", gender: p.gender||"",
    born: toYear(p.born), bornMonth: toSmall(p.bornMonth,12), bornDay: toSmall(p.bornDay,31),
    died: toYear(p.died), diedMonth: toSmall(p.diedMonth,12), diedDay: toSmall(p.diedDay,31),
    place: p.place||"", note: p.note||"",
    parents: (p.parents||[]).slice(0,2), spouses: (p.spouses||[]).slice(0,20),
    notPartnerWith: (p.notPartnerWith||[]).slice(0,20), divorced: (p.divorced||[]).slice(0,20), updated: Date.now()
  };
  if(p.placeholder && !data.name) data.placeholder = true;
  if(p.parentsUncertain) data.parentsUncertain = true;
  people.set(p.id, {id:p.id, ...data});
  try { await setDoc(doc(fs, "trees", tree.key, "people", p.id), data); return true; }
  catch(e){ toast("That change didn't save (" + (e.code||"error") + "). Try again."); return false; }
}
async function drop(id){
  people.delete(id);
  try { await deleteDoc(doc(fs, "trees", tree.key, "people", id)); }
  catch(e){ toast("Couldn't remove (" + (e.code||"error") + ")."); }
}
/* a shared placeholder parent lets two people be linked as siblings even when
   nobody knows who their actual parents were. Editing it in later replaces the
   "Unknown" bubble with a real person without having to relink anyone. */
async function ensureParentPlaceholder(id){
  const p = P(id);
  if(p.parents && p.parents.length) return p.parents[0];
  const ph = {id:newId(), name:"", born:null, died:null, place:"", note:"", parents:[], spouses:[], placeholder:true};
  await put(ph);
  await put({...p, parents:[ph.id]});
  return ph.id;
}
/* Two people becoming partners should run both ways, same as the existing
   "sharing a child assumes a couple" default: once they're linked, any
   existing child of either one with an open parent slot (fewer than 2
   recorded) is assumed to be theirs together too - otherwise a parent added
   via +Partner (rather than +Parent) only shows up sideways as a spouse,
   never upwards as that child's other parent. Never touches a slot that's
   already filled, so an unrelated half-sibling's real other parent is safe. */
async function linkAsPartners(aId, bId){
  for(const kid of childrenOf(aId)){
    if((kid.parents||[]).length<2 && !(kid.parents||[]).includes(bId))
      await put({...kid, parents: uniq([...(kid.parents||[]), bId]).slice(0,2)});
  }
  for(const kid of childrenOf(bId)){
    if((kid.parents||[]).length<2 && !(kid.parents||[]).includes(aId))
      await put({...kid, parents: uniq([...(kid.parents||[]), aId]).slice(0,2)});
  }
}
async function setDefaultFocus(id){
  try {
    await setDoc(doc(fs, "trees", tree.key), {defaultFocus: id}, {merge:true});
    tree.defaultFocus = id;
    return true;
  } catch(e){ toast("Couldn't set the starting point (" + (e.code||"error") + ")."); return false; }
}

/* ================= pedigree grid rendering =================
   The grid is nested HTML, laid out by flexbox - never computed
   coordinates, never SVG. Each generation is a flex row; each "line"
   (.tie, .stem, .fork-divider) is a tiny fixed-size CSS element scoped to
   two DOM-adjacent children, so it can never stretch across boxes it
   isn't actually between. Centering, spacing and "never overlap" are the
   browser's own layout engine's job - there's no width/x coordinate math
   anywhere in here to get wrong, which is exactly the class of bug every
   past version of this file kept running into.

   One person (rootId) is the whole grid's anchor. Everything upward is a
   binary ancestor fan: both parents, each with their own siblings and
   cousins (cousins always show - nothing here collapses). Everything
   downward is every descendant, generation by generation. So every blood
   relative of rootId is already drawn, and tapping one just selects them
   (select()) without moving the grid. A married-in in-law is the one
   person who ISN'T already drawn past their own tie line, so tapping one
   re-roots the grid on them instead (go()), bringing their own ancestry
   and descendants into view. */
function pickFocus(){
  if(rootId && P(rootId)) return;
  if(tree.defaultFocus && P(tree.defaultFocus)){ setRoot(tree.defaultFocus); return; }
  const all = [...people.values()].filter(p=>!p.placeholder).sort(byName);
  if(all.length) setRoot(all[0].id);
}
// Re-roots the grid on `id` and selects them - the only two things that
// ever move the frame (see go()).
function setRoot(id){
  if(!P(id)) return;
  rootId = id; focusId = id;
}
// Selects `id` for the dock/highlight/editing without touching the
// grid's root - safe for anyone already on screen as a blood relative.
function select(id){
  if(!P(id)) return;
  focusId = id; render();
}
function go(id, push=true){
  if(!P(id)) return;
  if(push && rootId && rootId!==id) trail.push(rootId);
  setRoot(id); view="tree"; render();
}

const isDivorced = (a, b) => !!(a && b && ((a.divorced||[]).includes(b.id) || (b.divorced||[]).includes(a.id)));
// A couple's left/right order is always by gender (male left, female
// right, unknown gender in between) rather than by who happens to be the
// blood relative being traced through at the moment.
const genderRank = p => !p ? 1 : p.gender==="m" ? 0 : p.gender==="f" ? 2 : 1;
const byGender = ids => [...ids].sort((a,b)=>genderRank(P(a))-genderRank(P(b)));
// Two or more partners sorted purely by gender can easily push the actual
// blood pivot to one end of the row instead of between them, reading as
// if a spouse were the center of the family rather than the person who's
// actually related by blood. With more than one partner, the pivot always
// sits in the middle - anyone divorced from them on one side, anyone
// current on the other - so a remarriage reads left-to-right as "ex -
// them - current" instead of an arbitrary gender-based shuffle. A single
// partner has no "middle" to protect, so that case is just gender order.
function orderUnit(pivotId, partnerIds){
  if(partnerIds.length < 2) return byGender([pivotId, ...partnerIds]);
  const pivot = P(pivotId);
  const exes = partnerIds.filter(id => isDivorced(pivot, P(id)));
  const current = partnerIds.filter(id => !isDivorced(pivot, P(id)));
  return [...byGender(exes), pivotId, ...byGender(current)];
}

// One person's box. `deadEnd` means this appearance of them doesn't itself
// expand any further here (a shown-but-not-pivot sibling, or a partner) -
// tapping still works (re-centers the grid on them), the "more" tick+
// ellipsis just signals there's recorded family beyond this dead end.
function personBox(p, opts={}){
  if(p.placeholder) return `<button class="node ph" data-go="${esc(p.id)}">Unknown</button>`;
  // A child shared with opts.pivotId is already drawn (via the pivot's own
  // subtreeBelow) even though it isn't nested under THIS box - so it's not
  // "more, not shown here" the way a child from some other relationship,
  // or any recorded parent (never drawn for a dead end), genuinely is.
  const hiddenKids = opts.pivotId ? childrenOf(p.id).filter(c=>!(c.parents||[]).includes(opts.pivotId)) : childrenOf(p.id);
  const more = opts.deadEnd && (parentsOf(p).length || hiddenKids.length);
  const genderCls = p.gender==="m" ? " g-m" : p.gender==="f" ? " g-f" : "";
  // Naming both of them specifically (rather than a generic "their
  // partner") is what actually answers the question on hover, without
  // needing to tap anything first.
  const uncertainPartner = p.parentsUncertain ? partnersOf(p)[0] : null;
  const uncertainBadge = (p.parentsUncertain && uncertainPartner)
    ? ` <span class="uncertainBadge" data-resolve="${esc(p.id)}" title="${esc(`Not sure if these are ${displayName(p)||"their"}'s parents or ${displayName(uncertainPartner)||"their partner"}'s - tap to say for sure`)}">?</span>`
    : "";
  return `<button class="node${opts.dim?" dim":""}${p.id===focusId?" me":""}${more?" more":""}${genderCls}" data-go="${esc(p.id)}">
    <span class="nm">${esc(displayName(p)||"Unnamed")}${opts.divorced?` <span class="divorcedBadge" title="Divorced">✕</span>`:""}${uncertainBadge}</span>
    ${p.maidenName?`<span class="maiden">(${esc(p.maidenName)})</span>`:""}
    <span class="yrs${birthKnown(p)?"":" unk"}">${esc(birthLabel(p))}</span>
    ${opts.half?`<span class="chip">half</span>`:""}
  </button>`;
}
// Coordinate-based pedigree layout: every box gets a plain {x,y} and every
// connector a plain {x1,y1,x2,y2}, computed in JS before any DOM exists -
// a line's position is a checkable number, not a chain of CSS custom-
// property inheritance several DOM levels from the two points it connects.
// NODE_W/NODE_H mirror .node{width:114px;height:112px} in style.css - a
// fixed height (content centered inside it, same as before) rather than
// the box's own natural content height, since a stem/drop's length is
// plain arithmetic computed once, up front, with no way to later adjust
// for how tall any one box's own text happens to render.
const NODE_W = 114, TIE_W = 22, GAP = 18, NODE_H = 112, STEM_H = 26, ROW_H = NODE_H + STEM_H + 16;
// Cycle guards only - a real tree never recurses anywhere near this deep in
// either direction, so hitting either cap means a bad parent/child link is
// looping, not a legitimately large family.
const MAX_ANCESTOR_DEPTH = 12, MAX_DESCENT_DEPTH = 20;

const hline = (x1,y,x2,cls) => ({x1,y1:y,x2,y2:y,cls});
const vline = (x,y1,y2,cls) => ({x1:x,y1,x2:x,y2,cls});
function shiftChunk(chunk, dx, dy){
  return {
    width: chunk.width,
    boxes: chunk.boxes.map(b=>({...b, x:b.x+dx, y:b.y+dy})),
    lines: chunk.lines.map(l=>({...l, x1:l.x1+dx, x2:l.x2+dx, y1:l.y1+dy, y2:l.y2+dy})),
  };
}
function mergeChunks(chunks){ return { boxes: chunks.flatMap(c=>c.boxes), lines: chunks.flatMap(c=>c.lines) }; }
// The row closest to whatever pivot a "solo climb" (below=null) started
// from sits at this chunk's own deepest y - that's where a further row one
// generation below it (the pivot's own row) needs to land exactly one
// ROW_H above. Used to re-align independently-built fans before splicing
// them next to siblings/a row that's already placed.
function maxBoxY(chunk){ return chunk.boxes.length ? Math.max(...chunk.boxes.map(b=>b.y)) : 0; }

// A pivot + partner(s) + tie(s), local coords (x:0..width, y:0..NODE_H).
// anchorX = pivot's own box-center (blood-specific incoming connector);
// downAnchorX = the tie to the nearest non-ex partner, or the pivot's own
// center if they have none (tie-specific outgoing connector to shared
// children - equally blood-related to both partners, so it belongs at the
// tie between them, not on one of them alone).
function buildUnit(pivotId, opts={}){
  const {excludeSpouseId=null, half=false, pivotDivorced=false, deadEnd=false} = opts;
  const pivot = P(pivotId);
  const partners = partnersOf(pivot).filter(sp => sp.id!==excludeSpouseId);
  const ordered = orderUnit(pivotId, partners.map(sp=>sp.id));
  const boxes = [], lines = [];
  const centers = [];
  let x = 0;
  ordered.forEach((id,i) => {
    if(i>0){
      lines.push(hline(x, NODE_H/2, x+TIE_W, isDivorced(P(ordered[i-1]), P(id)) ? "tie divorced" : "tie"));
      x += TIE_W;
    }
    const isPivot = id===pivotId;
    const html = isPivot
      ? personBox(pivot, {half, divorced:pivotDivorced, deadEnd})
      : personBox(P(id), {dim:true, deadEnd:true, pivotId, divorced:isDivorced(pivot, P(id))});
    boxes.push({x, y:0, w:NODE_W, h:NODE_H, personId:id, html});
    centers.push(x + NODE_W/2);
    x += NODE_W;
  });
  const width = x;
  const pivotIndex = ordered.indexOf(pivotId);
  const anchorX = centers[pivotIndex];
  let downAnchorX = anchorX;
  if(ordered.length>=2){
    const n = ordered.length;
    const afterOk = pivotIndex+1<n && !isDivorced(pivot, P(ordered[pivotIndex+1]));
    const beforeOk = pivotIndex>0 && !isDivorced(pivot, P(ordered[pivotIndex-1]));
    const tieIndex = afterOk ? pivotIndex : beforeOk ? pivotIndex-1 : null;
    downAnchorX = tieIndex==null ? anchorX : (centers[tieIndex] + centers[tieIndex+1])/2;
  }
  return {width, boxes, lines, anchorX, downAnchorX};
}

// The one shared shape every "unit with something below it" needs: a unit,
// a stem from its downAnchorX, a bus spanning whatever chunks are below
// (0+), and a drop onto each. Used for ordinary descent, a dead-end
// sibling's own cousins, a pivot's own continuation in an ancestor row,
// and a couple's own shared children.
function attachBelow(unitChunk, downAnchorX, belowChunks){
  if(!belowChunks.length) return { width:unitChunk.width, boxes:unitChunk.boxes, lines:unitChunk.lines, topAnchorX: downAnchorX, unitX0: 0 };
  const totalW = belowChunks.reduce((s,c,i)=>s+c.width+(i?GAP:0),0);
  const slotW = Math.max(unitChunk.width, totalW);
  const unitX0 = (slotW-unitChunk.width)/2;
  const belowX0 = (slotW-totalW)/2;
  const chunks = [shiftChunk(unitChunk, unitX0, 0)];
  let cx = belowX0;
  const dropXs = [];
  belowChunks.forEach(c => {
    chunks.push(shiftChunk(c, cx, ROW_H));
    dropXs.push(cx + c.topAnchorX);
    cx += c.width + GAP;
  });
  const merged = mergeChunks(chunks);
  const stemX = unitX0 + downAnchorX;
  merged.lines.push(vline(stemX, NODE_H, ROW_H-STEM_H, "stem"));
  dropXs.forEach(dx => merged.lines.push(vline(dx, ROW_H-STEM_H, ROW_H, "drop")));
  // Centering the unit and the row below it independently (two different
  // widths, each centered in the shared slotW) only coincidentally lines
  // the stem up with a single child's own drop - with one child whose own
  // subtree is wider/narrower than the unit above it, or several children
  // whose combined row is narrower than the unit, the stem can land
  // outside the drops' own span entirely. Always including stemX itself
  // in the bus's bounds (not just the drops' own lo/hi) closes that gap
  // instead of leaving the stem dangling in open space - and costs
  // nothing when they already coincide, since the span is then zero-width
  // and gets skipped below exactly as before.
  const busLo = Math.min(stemX, ...dropXs), busHi = Math.max(stemX, ...dropXs);
  if(busHi-busLo>0.01) merged.lines.push(hline(busLo, ROW_H-STEM_H, busHi, "bus"));
  return { width: slotW, boxes: merged.boxes, lines: merged.lines, topAnchorX: unitX0 + downAnchorX, unitX0 };
}

// A person's own downward line: them (+ partners), then their own
// children, recursively.
function layoutDescendants(id, depth=0){
  if(depth>MAX_DESCENT_DEPTH) return {width:0, boxes:[], lines:[], topAnchorX:0, unitX0:0};
  const unit = buildUnit(id);
  const kids = childrenOf(id).sort(byBorn).map(k=>layoutDescendants(k.id, depth+1));
  return attachBelow({width:unit.width, boxes:unit.boxes, lines:unit.lines}, unit.downAnchorX, kids);
}

// id's own children, stacked with a shared bus - no box of its own for id
// (the caller builds that separately), and so no stem of its own either:
// unlike attachBelow (always a real NODE_H-tall unit above whatever's
// below it), there's no box here to reserve that space for, so children
// start right at local y=0 - going through attachBelow itself for this
// would always leave a full unit-sized dead gap (the space its phantom,
// invisible "unit" would have occupied) between the caller's own drop and
// these children's actual boxes, however that stem got stripped back out
// after the fact. Used as the `below` splice for id's own pivot entry at
// the very bottom of the ascent chain (the root).
function subtreeBelow(id, depth=0){
  const kids = childrenOf(id).sort(byBorn);
  if(!kids.length || depth>MAX_DESCENT_DEPTH) return null;
  const belowChunks = kids.map(k=>layoutDescendants(k.id, depth+1));
  const totalW = belowChunks.reduce((s,c,i)=>s+c.width+(i?GAP:0),0);
  let cx = 0;
  const dropXs = [];
  const chunks = [];
  belowChunks.forEach(c => {
    chunks.push(shiftChunk(c, cx, 0));
    dropXs.push(cx + c.topAnchorX);
    cx += c.width + GAP;
  });
  const merged = mergeChunks(chunks);
  const topAnchorX = dropXs.length>1 ? (dropXs[0]+dropXs[dropXs.length-1])/2 : dropXs[0];
  if(dropXs.length>1) merged.lines.push(hline(dropXs[0], 0, dropXs[dropXs.length-1], "bus"));
  return { width: totalW, boxes: merged.boxes, lines: merged.lines, topAnchorX };
}

// A pivot's own sibling row: them + every sibling, each sibling also
// showing their own cousins (attachBelow with their own children), except
// the pivot, whose own continuation is `below` (already fully built by the
// caller, or null), spliced via the same attachBelow. rowAnchorX is where
// an incoming connector from further up should land on the PIVOT
// specifically (blood-anchored).
function buildSiblingRow(p, excludeSpouseId, below){
  const siblings = siblingsOf(p);
  const entries = [
    { id:p.id, half:false, isPivot:true },
    ...siblings.map(s=>({ id:s.p.id, half:s.half, isPivot:false })),
  ].sort((a,b)=>byBorn(P(a.id),P(b.id)));

  const entryChunks = entries.map(e => {
    if(e.isPivot){
      const unit = buildUnit(e.id, {excludeSpouseId});
      const result = attachBelow({width:unit.width, boxes:unit.boxes, lines:unit.lines}, unit.downAnchorX, below ? [below] : []);
      return { ...result, rowAnchorX: result.unitX0 + unit.anchorX };
    }
    const unit = buildUnit(e.id, {half:e.half, deadEnd:true});
    const kids = childrenOf(e.id).sort(byBorn).map(k=>layoutDescendants(k.id, 0));
    const result = attachBelow({width:unit.width, boxes:unit.boxes, lines:unit.lines}, unit.downAnchorX, kids);
    return { ...result, rowAnchorX: result.unitX0 + unit.downAnchorX };
  });

  let cx = 0;
  const dropXs = [];
  const positioned = [];
  let pivotRowAnchorX = 0;
  entries.forEach((e,i) => {
    if(i) cx += GAP;
    const c = entryChunks[i];
    positioned.push(shiftChunk(c, cx, 0));
    dropXs.push(cx + c.rowAnchorX);
    if(e.isPivot) pivotRowAnchorX = cx + c.rowAnchorX;
    cx += c.width;
  });
  const totalW = cx;
  const merged = mergeChunks(positioned);
  if(dropXs.length>1) merged.lines.push(hline(dropXs[0], 0, dropXs[dropXs.length-1], "bus"));
  dropXs.forEach(dx => merged.lines.push(vline(dx, -16, 0, "drop")));
  return { width: totalW, boxes: merged.boxes, lines: merged.lines, soloAnchor: entries.length>1 ? null : pivotRowAnchorX, rowAnchorX: pivotRowAnchorX };
}

// Climbs from id up through further generations, carrying `below` (this
// generation's own row, stem included, or null) up with it, splicing it
// inside whichever single ancestor entry continues this blood line.
// Returns a single chunk - the whole climb, to be used as the NEXT level's
// own `below`.
function layoutAncestors(id, excludeSpouseId, depth, below){
  const p = P(id);
  if(!p || depth>MAX_ANCESTOR_DEPTH) return below || {width:0,boxes:[],lines:[],topAnchorX:0};
  const row = buildSiblingRow(p, excludeSpouseId, below);
  const stemX = row.soloAnchor!=null ? row.soloAnchor : row.rowAnchorX;
  const stemChunk = { width: row.width, boxes: row.boxes, lines: [...row.lines, vline(stemX, -16-STEM_H, -16, "stem")], topAnchorX: stemX };
  return fanAbove(id, depth, stemChunk);
}

function fanAbove(id, depth, below){
  const parents = parentsOf(P(id));
  if(!parents.length || depth>MAX_ANCESTOR_DEPTH) return below;
  if(parents.length===1) return layoutAncestors(parents[0].id, null, depth+1, below);
  const ordered = [...parents].sort((a,b)=>genderRank(a)-genderRank(b));
  // Sharing a child assumes two co-parents are a couple for this diagram
  // by default, unless explicitly marked otherwise (notPartnerWith, set
  // from the Edit sheet).
  const isCouple = !(ordered[0].notPartnerWith||[]).includes(ordered[1].id);
  if(isCouple) return coupleAncestryAbove(ordered[0].id, ordered[1].id, depth+1, isDivorced(ordered[0],ordered[1]), below);
  // Genuine fork: two independent ancestor fans side by side, `below`
  // centered underneath both, split by a dashed divider.
  const fanA = soloFan(ordered[0].id, ordered[1].id, depth+1);
  const fanB = soloFan(ordered[1].id, ordered[0].id, depth+1);
  const combinedW = fanA.width + GAP + fanB.width;
  const belowW = below ? below.width : 0;
  const totalW = Math.max(combinedW, belowW);
  const fansX0 = (totalW-combinedW)/2;
  const chunks = [shiftChunk(fanA, fansX0, -maxBoxY(fanA)), shiftChunk(fanB, fansX0+fanA.width+GAP, -maxBoxY(fanB))];
  const merged = mergeChunks(chunks);
  const gapX = fansX0 + fanA.width + GAP/2;
  merged.lines.push({x1:gapX, y1:0, x2:gapX, y2:ROW_H, cls:"fork-divider"});
  if(!below) return { width: totalW, boxes: merged.boxes, lines: merged.lines, topAnchorX: gapX };
  const belowX0 = (totalW-below.width)/2;
  const final = mergeChunks([{boxes:merged.boxes,lines:merged.lines}, shiftChunk(below, belowX0, ROW_H)]);
  return { width: totalW, boxes: final.boxes, lines: final.lines, topAnchorX: belowX0 + below.topAnchorX };
}

// One person's full upward fan shown solo (their other parent isn't a
// couple with them, or isn't recorded) - nothing of its own to splice
// below (an aunt/uncle branch, no cousin continuation requested here).
function soloFan(id, excludeSpouseId, depth){
  return layoutAncestors(id, excludeSpouseId, depth, null);
}

// Two known parents who ARE a couple, shown tied together as one unit -
// the same `.tie`/divorced-"✕" markup used for every other couple in this
// app, instead of the two independently-expanding, divider-split columns
// used when they aren't a couple - alongside both of their own siblings.
function coupleAncestryAbove(aId, bId, depth, divorced, below){
  if(depth>MAX_ANCESTOR_DEPTH) return below || {width:0,boxes:[],lines:[],topAnchorX:0};
  const a = P(aId), b = P(bId);
  const siblingChunks = [...siblingsOf(a), ...siblingsOf(b)].map(({p:person,half}) => {
    const unit = buildUnit(person.id, {half, deadEnd:true});
    const kids = childrenOf(person.id).sort(byBorn).map(k=>layoutDescendants(k.id,0));
    const result = attachBelow({width:unit.width,boxes:unit.boxes,lines:unit.lines}, unit.downAnchorX, kids);
    return { sortKey: person, chunk: result, rowAnchorX: result.unitX0 + unit.downAnchorX };
  });
  const coupleUnit = buildCoupleUnit(aId, bId, divorced);
  const aHasParents = parentsOf(a).length>0, bHasParents = parentsOf(b).length>0;
  const coupleChunk = attachBelow({width:coupleUnit.width, boxes:coupleUnit.boxes, lines:coupleUnit.lines}, coupleUnit.width/2, below ? [below] : []);
  // This couple's own incoming connector (from whatever's further up) is
  // blood-specific too: only one side (if either) actually links to
  // further ancestry, so that's the side it should land on - the
  // ambiguous both-sides-fork case below just uses the couple's own
  // center instead.
  const coupleBloodX = aHasParents && !bHasParents ? coupleUnit.aCenterLocal
    : bHasParents && !aHasParents ? coupleUnit.bCenterLocal
    : coupleUnit.width/2;

  const entries = [
    { sortKey: dateKey(a)<=dateKey(b)?a:b, chunk: coupleChunk, rowAnchorX: coupleChunk.unitX0 + coupleBloodX },
    ...siblingChunks,
  ].sort((x,y)=>byBorn(x.sortKey,y.sortKey));

  let cx = 0; const dropXs = []; const positioned = []; let coupleRowAnchorX = 0;
  entries.forEach((e,i) => {
    if(i) cx += GAP;
    positioned.push(shiftChunk(e.chunk, cx, 0));
    dropXs.push(cx + e.rowAnchorX);
    if(e.chunk===coupleChunk) coupleRowAnchorX = cx + e.rowAnchorX;
    cx += e.chunk.width;
  });
  const totalW = cx;
  const merged = mergeChunks(positioned);
  if(dropXs.length>1) merged.lines.push(hline(dropXs[0],0,dropXs[dropXs.length-1],"bus"));
  dropXs.forEach(dx=>merged.lines.push(vline(dx,-16,0,"drop")));
  const soloAnchor = entries.length>1 ? null : coupleRowAnchorX;
  const stemX = soloAnchor!=null ? soloAnchor : coupleRowAnchorX;
  const stemChunk = { width: totalW, boxes: merged.boxes, lines: [...merged.lines, vline(stemX,-16-STEM_H,-16,"stem")], topAnchorX: stemX };

  if(aHasParents && bHasParents){
    // Each side's own generation (a's and b's siblings) was already
    // rendered above via siblingChunks - climb straight to each side's
    // OWN parents next, not back through a/b's own row again (soloFan
    // would re-derive it, duplicating siblingChunks' work).
    const aFan = fanAbove(aId, depth, null);
    const bFan = fanAbove(bId, depth, null);
    const combinedW = aFan.width + GAP + bFan.width;
    const finalW = Math.max(combinedW, stemChunk.width);
    const fansX0 = (finalW-combinedW)/2;
    const chunks = [shiftChunk(aFan,fansX0,-maxBoxY(aFan)), shiftChunk(bFan, fansX0+aFan.width+GAP, -maxBoxY(bFan))];
    const merged2 = mergeChunks(chunks);
    merged2.lines.push({x1:fansX0+aFan.width+GAP/2, y1:0, x2:fansX0+aFan.width+GAP/2, y2:ROW_H, cls:"fork-divider"});
    const belowX0 = (finalW - stemChunk.width)/2;
    const final = mergeChunks([{boxes:merged2.boxes,lines:merged2.lines}, shiftChunk(stemChunk, belowX0, ROW_H)]);
    return { width: finalW, boxes: final.boxes, lines: final.lines, topAnchorX: belowX0+stemChunk.topAnchorX };
  }
  if(aHasParents) return fanAbove(aId, depth, stemChunk);
  if(bHasParents) return fanAbove(bId, depth, stemChunk);
  return stemChunk;
}

// The two-person tied box pair for a pivot's two known parents, plus any
// OTHER partner either of them has (an earlier marriage, say), shown dim
// alongside, same as anywhere else.
function buildCoupleUnit(aId, bId, divorced){
  const [firstId, secondId] = orderUnit(aId, [bId]);
  const boxes = [], lines = [];
  let x = 0;
  const fCenter = x + NODE_W/2; boxes.push({x,y:0,w:NODE_W,h:NODE_H,personId:firstId, html:personBox(P(firstId),{})}); x += NODE_W;
  lines.push(hline(x, NODE_H/2, x+TIE_W, divorced?"tie divorced":"tie")); x += TIE_W;
  const sCenter = x + NODE_W/2; boxes.push({x,y:0,w:NODE_W,h:NODE_H,personId:secondId, html:personBox(P(secondId),{})}); x += NODE_W;
  const extra = (pivotId, otherId) => {
    const ids = byGender(partnersOf(P(pivotId)).map(s=>s.id).filter(id=>id!==otherId));
    ids.forEach(pid => {
      const d = isDivorced(P(pivotId), P(pid));
      lines.push(hline(x, NODE_H/2, x+TIE_W, d?"tie divorced":"tie")); x+=TIE_W;
      boxes.push({x,y:0,w:NODE_W,h:NODE_H,personId:pid, html:personBox(P(pid),{dim:true,deadEnd:true,pivotId,divorced:d})}); x+=NODE_W;
    });
  };
  extra(firstId, secondId); extra(secondId, firstId);
  const width = x;
  const aCenterLocal = firstId===aId ? fCenter : sCenter;
  const bCenterLocal = firstId===bId ? fCenter : sCenter;
  return { width, boxes, lines, aCenterLocal, bCenterLocal };
}

function layoutPedigree(rootId){
  const below = subtreeBelow(rootId, 0);
  const result = layoutAncestors(rootId, null, 0, below);
  // The topmost generation reached always gets a short decorative stem
  // stub above it (a visual cue there could be more, even when nothing
  // further is recorded), which can leave the whole layout with a small
  // negative-y range. Normalize so the renderer never deals with that.
  const ys = [0, ...result.lines.flatMap(l=>[l.y1,l.y2]), ...result.boxes.map(b=>b.y)];
  const minY = Math.min(...ys);
  if(minY >= 0) return result;
  return {
    width: result.width,
    boxes: result.boxes.map(b=>({...b, y:b.y-minY})),
    lines: result.lines.map(l=>({...l, y1:l.y1-minY, y2:l.y2-minY})),
  };
}

function positionedBoxHtml(box){
  return box.html.replace("<button", `<button style="left:${box.x}px;top:${box.y}px"`);
}
function lineHtml(l){
  if(l.cls==="fork-divider"){
    const top = Math.min(l.y1,l.y2), height = Math.abs(l.y2-l.y1);
    return `<div class="line fork-divider" style="left:${l.x1}px;top:${top}px;height:${height}px"></div>`;
  }
  const isH = l.y1===l.y2;
  const left = isH ? Math.min(l.x1,l.x2) : l.x1-2;
  const top = isH ? l.y1-2 : Math.min(l.y1,l.y2);
  const width = isH ? Math.abs(l.x2-l.x1) : 4;
  const height = isH ? 4 : Math.abs(l.y2-l.y1);
  return `<div class="line ${esc(l.cls)}" style="left:${left}px;top:${top}px;width:${width}px;height:${height}px"></div>`;
}
function dockHtml(f){
  if(!f || f.placeholder) return "";
  return `<div class="dock">
    <div class="dockInfo"><strong>${esc(displayName(f)||"Unnamed")}</strong>${years(f)?` <span class="yrs">${esc(years(f))}</span>`:""}${f.maidenName?`<div class="maiden">(${esc(f.maidenName)})</div>`:""}${f.place?`<div class="place">${esc(f.place)}</div>`:""}</div>
    <div class="dockBtns">
      ${openParentSlot(f)?`<button class="dbtn" data-add="parent">+ Parent</button>`:""}
      <button class="dbtn" data-add="partner">+ Partner</button>
      <button class="dbtn" data-add="child">+ Child</button>
      <button class="dbtn" data-add="sibling">+ Sibling</button>
      <button class="dbtn edit" data-edit="${esc(f.id)}">Edit</button>
    </div>
  </div>`;
}
function renderPedigree(){
  if(!people.size){
    return `<div class="empty"><h2>Start your tree</h2><p>Add yourself or the oldest relative you know. Then add their parents, partners and children from their card.</p><button class="primary" data-add="root">Add the first person</button></div>`;
  }
  pickFocus();
  // The grid roots on rootId - their entire recorded lineage both up and
  // down - which only moves when you tap an in-law (see go()). A blood
  // relative tap just moves the selection (focusId), already on screen.
  const root = P(rootId);
  if(!root) return `<p class="hint">Nobody to show.</p>`;

  const layout = layoutPedigree(root.id);
  const height = Math.max(0, ...layout.boxes.map(b=>b.y+b.h), ...layout.lines.map(l=>Math.max(l.y1,l.y2)));
  const linesHtml = layout.lines.map(lineHtml).join("");
  const boxesHtml = layout.boxes.map(positionedBoxHtml).join("");
  const selected = P(focusId);
  return `<div class="pedigree" style="width:${layout.width}px;height:${height}px">${linesHtml}${boxesHtml}</div>${dockHtml(selected)}`;
}

/* ================= "Everyone" flat/search view ================= */
function renderAll(){
  const q = query.trim().toLowerCase();
  const list = [...people.values()].filter(p => !p.placeholder && (!q || (p.name||"").toLowerCase().includes(q) || (p.place||"").toLowerCase().includes(q)));
  const groups = {};
  list.forEach(p => (groups[surname(p)] ||= []).push(p));
  const names = Object.keys(groups).sort();
  let h = `<input class="search" id="q" type="search" placeholder="Search names or places" value="${esc(query)}">`;
  if(!people.size) h += `<p class="hint">Nobody added yet.</p>`;
  else if(!names.length) h += `<p class="hint">No one matches “${esc(query)}”.</p>`;
  names.forEach(n => {
    h += `<section class="line"><h3>${esc(n)} <small>${groups[n].length}</small></h3><div class="row">${groups[n].sort(byName).map(p=>card(p)).join("")}</div></section>`;
  });
  return h;
}
function card(p){
  const kids = childrenOf(p.id).length, y = years(p);
  const genderCls = p.gender==="m" ? " g-m" : p.gender==="f" ? " g-f" : "";
  return `<button class="card${genderCls}" data-go="${esc(p.id)}"><span class="nm">${esc(displayName(p)||"Unnamed")}</span>${p.maidenName?`<span class="maiden">(${esc(p.maidenName)})</span>`:""}${y?`<span class="yrs">${esc(y)}</span>`:""}${kids?`<span class="meta"><span class="chip">${kids} ${kids===1?"child":"children"}</span></span>`:""}</button>`;
}

/* ================= the one render() that turns state into DOM ================= */
// Which focusId we last auto-scrolled to - re-scroll only when it actually
// changes (real navigation), never on a plain re-render triggered by
// someone else's edit syncing in elsewhere in the tree, which would
// otherwise yank the view out from under you.
let lastScrollKey = null;
function render(){
  if(!tree) return;
  $("#tabTree").setAttribute("aria-pressed", view==="tree");
  $("#tabAll").setAttribute("aria-pressed", view==="all");
  $("#backBtn").hidden = !(view==="tree" && trail.length);
  $("#zoomCtl").hidden = !(view==="tree" && loaded && people.size);
  if(!loaded){ app.innerHTML = `<p class="hint">${esc(offlineNote || "Opening the tree…")}</p>`; return; }
  const hadFocus = document.activeElement && document.activeElement.id==="q";
  app.innerHTML = (offlineNote?`<p class="note">${esc(offlineNote)}</p>`:"") + (view==="tree" ? renderPedigree() : renderAll());
  if(hadFocus){ const q=$("#q"); q.focus(); q.setSelectionRange(q.value.length,q.value.length); }
  if(view==="tree"){
    if(focusId !== lastScrollKey){
      lastScrollKey = focusId;
      const me = $(".node.me");
      if(me) me.scrollIntoView({block:"center", inline:"center"});
    }
  }
}

/* ================= add / edit sheet ================= */
const relWords = {root:"Add the first person", parent:"Add a parent", partner:"Add a partner", child:"Add a child", sibling:"Add a brother or sister"};
function setGender(g){
  $("#f-gender").value = g;
  $$("#genderToggle button").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.gender===g)));
  $("#maidenWrap").hidden = g!=="f";
}
function openSheet(mode){
  sheetMode = mode;
  const f = P(focusId), form = $("#sheetForm");
  form.reset(); form.classList.remove("picking");
  setGender("");
  $("#delZone").hidden = true; $("#delConfirm").hidden = true; $("#delBtn").hidden = false;
  $("#otherWrap").hidden = true; $("#linkWrap").hidden = true; $("#pickWrap").hidden = true;
  $("#uncertainWrap").hidden = true;
  $("#coParentWrap").hidden = true; editCoParents = []; editFormalSpouses = [];
  if(mode.edit){
    const p = P(mode.edit);
    $("#sheetTitle").textContent = p.placeholder ? "Who was this?" : "Edit details";
    if(p.firstName || p.middleName || p.lastName){
      $("#f-first").value=p.firstName||""; $("#f-middle").value=p.middleName||""; $("#f-last").value=p.lastName||"";
    } else {
      const sp = splitLegacyName(p.name);
      $("#f-first").value=sp.first; $("#f-middle").value=sp.middle; $("#f-last").value=sp.last;
    }
    $("#f-maiden").value=p.maidenName||"";
    setGender(p.gender||"");
    $("#f-born-y").value=p.born??""; $("#f-born-m").value=p.bornMonth??""; $("#f-born-d").value=p.bornDay??"";
    $("#f-died-y").value=p.died??""; $("#f-died-m").value=p.diedMonth??""; $("#f-died-d").value=p.diedDay??"";
    $("#f-place").value=p.place||""; $("#f-note").value=p.note||"";
    $("#delZone").hidden = false;
    // Whether these really are p's own parents (vs their partner's) can
    // come into question after the fact too - not just while adding them -
    // so the toggle stays editable here as long as a partner with their own
    // open parent slot still exists to be ambiguous with.
    const uncertainPartner = (p.parents||[]).length ? partnersOf(p).find(sp=>!sp.placeholder && (sp.parents||[]).length<2) : null;
    if(uncertainPartner){
      $("#uncertainWrap").hidden = false;
      $("#uncertainText").textContent = `Not sure if these are ${displayName(p)||"their"}'s parents or ${displayName(uncertainPartner)||"their partner"}'s`;
      $("#f-uncertain").checked = !!p.parentsUncertain;
    }
    // Registered partners (added via +Partner, or "link as partner" when
    // adding a parent) are a couple regardless of any shared child, so
    // divorce applies to them directly - no "assumed by default" toggle,
    // since nothing here is being assumed. Someone who's only a co-parent
    // because they share a child (no formal partner link) still gets the
    // original assumed-married/notPartnerWith toggle alongside it.
    const formalSpouses = partnersOf(p).filter(s=>!s.placeholder);
    const sharedKid = uniq(childrenOf(p.id).flatMap(k => (k.parents||[]).filter(id=>id!==p.id))).map(P).filter(Boolean);
    const assumedOnly = sharedKid.filter(cp => !formalSpouses.some(fs=>fs.id===cp.id));
    if((formalSpouses.length || assumedOnly.length) && !p.placeholder){
      editCoParents = assumedOnly.map(cp=>cp.id);
      editFormalSpouses = formalSpouses.map(sp=>sp.id);
      $("#coParentWrap").hidden = false;
      const spouseRows = formalSpouses.map(sp => `<div class="coParentRow">
          <span class="nm">${esc(displayName(sp)||"Unnamed")}</span>
          <label class="check sub"><input type="checkbox" data-divorced="${esc(sp.id)}" ${isDivorced(p,sp)?"checked":""}> Divorced</label>
        </div>`).join("");
      const coParentRows = assumedOnly.map(cp => {
        const partnered = !(p.notPartnerWith||[]).includes(cp.id);
        return `<div class="coParentRow">
          <label class="check"><input type="checkbox" data-coparent="${esc(cp.id)}" ${partnered?"checked":""}> ${esc(displayName(cp)||"Unnamed")}</label>
          <label class="check sub" data-divorcedwrap="${esc(cp.id)}" ${partnered?"":"hidden"}><input type="checkbox" data-divorced="${esc(cp.id)}" ${isDivorced(p,cp)?"checked":""}> Divorced</label>
        </div>`;
      }).join("");
      $("#coParentList").innerHTML = spouseRows + coParentRows;
    }
  } else {
    const fname = f ? (f.name||"this person").split(/\s+/)[0] : "";
    $("#sheetTitle").textContent = relWords[mode.rel] + (f && mode.rel!=="root" ? ` for ${fname}` : "");
    if(mode.rel!=="root"){
      const blocked = new Set([f.id, ...(f.parents||[]), ...(f.spouses||[]), ...childrenOf(f.id).map(c=>c.id)]);
      const others = [...people.values()].filter(p=>!p.placeholder && !blocked.has(p.id)).sort(byName);
      if(others.length){
        $("#pickWrap").hidden = false;
        $("#f-existing").innerHTML = `<option value="">Someone new</option>` + others.map(p=>`<option value="${esc(p.id)}">${esc(displayName(p))}${years(p)?" ("+esc(years(p))+")":""}</option>`).join("");
      }
    }
    if(mode.rel==="child"){
      $("#otherWrap").hidden = false;
      const otherIds = uniq([...(f.spouses||[]), ...childrenOf(f.id).flatMap(k=>(k.parents||[]).filter(id=>id!==f.id))]);
      const otherCandidates = otherIds.map(P).filter(Boolean);
      $("#f-other").innerHTML = otherCandidates.map(p=>`<option value="${esc(p.id)}">${esc(displayName(p))}</option>`).join("") + `<option value="">Not listed / unknown</option>`;
    }
    if(mode.rel==="parent"){
      const existing = parentsOf(f)[0];
      if(existing && !(existing.spouses||[]).length){
        $("#linkWrap").hidden = false;
        $("#linkText").textContent = `Partner of ${displayName(existing)}`;
      }
      // Not every physical record makes it clear which spouse is the blood
      // child and which married in - offer the "not sure which" option
      // whenever f has a partner who could equally be the one these belong
      // to, instead of silently assuming it's f.
      const uncertainPartner = partnersOf(f).find(sp=>!sp.placeholder && (sp.parents||[]).length<2);
      if(uncertainPartner){
        $("#uncertainWrap").hidden = false;
        $("#uncertainText").textContent = `Not sure if these are ${displayName(f)||"their"}'s parents or ${displayName(uncertainPartner)||"their partner"}'s`;
        $("#f-uncertain").checked = !!f.parentsUncertain;
      }
    }
  }
  $("#sheet").hidden = false;
  setTimeout(()=>$("#f-first").focus(), 50);
}
function closeSheet(){ $("#sheet").hidden = true; sheetMode = null; }

let resolvePersonId = null;
function openResolveSheet(id){
  const p = P(id); if(!p || !p.parentsUncertain) return;
  const partner = partnersOf(p)[0]; if(!partner) return;
  resolvePersonId = id;
  $("#resolveA").textContent = `${displayName(p)||"This person"}'s parents`;
  $("#resolveB").textContent = `${displayName(partner)||"Their partner"}'s parents`;
  $("#resolveParents").hidden = false;
}
$("#resolveA").addEventListener("click", async () => {
  const p = P(resolvePersonId); if(!p) return;
  const ok = await put({...p, parentsUncertain:false});
  if(ok){
    $("#resolveParents").hidden = true;
    toast(`Confirmed - ${displayName(p)||"their"}'s parents.`);
    render();
  }
});
$("#resolveB").addEventListener("click", async () => {
  const p = P(resolvePersonId); if(!p) return;
  const partner = partnersOf(p)[0]; if(!partner) return;
  const parents = (p.parents||[]).slice(0,2);
  // The pair moves to the partner entirely - leaving it on both would
  // make them look like blood siblings married to each other instead of
  // spouses, which is exactly the mix-up marking it uncertain was meant
  // to avoid.
  const ok1 = await put({...partner, parents, parentsUncertain:false});
  const ok2 = await put({...p, parents:[], parentsUncertain:false});
  if(ok1 && ok2){
    $("#resolveParents").hidden = true;
    toast(`Confirmed - ${displayName(partner)||"their partner"}'s parents.`);
    render();
  }
});

$("#f-existing").addEventListener("change", e => $("#sheetForm").classList.toggle("picking", !!e.target.value));
$("#coParentList").addEventListener("change", e => {
  const cb = e.target.closest("input[data-coparent]"); if(!cb) return;
  const wrap = $(`[data-divorcedwrap="${cb.dataset.coparent}"]`);
  if(wrap){ wrap.hidden = !cb.checked; if(!cb.checked) wrap.querySelector("input").checked = false; }
});
$$("#genderToggle button").forEach(b => b.addEventListener("click", () => setGender(b.dataset.gender)));

$("#sheetForm").addEventListener("submit", async e => {
  e.preventDefault();
  if(!sheetMode) return;
  const pickedId = !$("#pickWrap").hidden ? $("#f-existing").value : "";
  const firstName = $("#f-first").value.trim(), middleName = $("#f-middle").value.trim(), lastName = $("#f-last").value.trim();
  const gender = $("#f-gender").value;
  const fields = {
    name: fullName(firstName, middleName, lastName),
    firstName, middleName, lastName, gender,
    maidenName: gender==="f" ? $("#f-maiden").value.trim() : "",
    born: $("#f-born-y").value.trim(), bornMonth: $("#f-born-m").value, bornDay: $("#f-born-d").value.trim(),
    died: $("#f-died-y").value.trim(), diedMonth: $("#f-died-m").value, diedDay: $("#f-died-d").value.trim(),
    place: $("#f-place").value.trim(), note: $("#f-note").value.trim()
  };
  if(!pickedId && !fields.name){ toast("Add a name first."); $("#f-first").focus(); return; }
  $("#saveBtn").disabled = true;
  try {
    if(sheetMode.edit){
      const p = P(sheetMode.edit);
      const partnered = new Set([...document.querySelectorAll('#coParentList input[data-coparent]:checked')].map(el=>el.dataset.coparent));
      const notPartnerWith = editCoParents.filter(id=>!partnered.has(id));
      const divorcedSet = new Set([...document.querySelectorAll('#coParentList input[data-divorced]:checked')].map(el=>el.dataset.divorced));
      const divorced = uniq([...editCoParents, ...editFormalSpouses]).filter(id=>divorcedSet.has(id));
      const parentsUncertain = $("#uncertainWrap").hidden ? !!p.parentsUncertain : $("#f-uncertain").checked;
      await put({...p, ...fields, notPartnerWith, divorced, parentsUncertain});
      for(const cpId of editCoParents){
        const cp = P(cpId); if(!cp) continue;
        const cur = new Set(cp.notPartnerWith||[]);
        if(partnered.has(cpId)) cur.delete(p.id); else cur.add(p.id);
        const curDivorced = new Set(cp.divorced||[]);
        if(divorcedSet.has(cpId)) curDivorced.add(p.id); else curDivorced.delete(p.id);
        await put({...cp, notPartnerWith:[...cur], divorced:[...curDivorced]});
      }
      for(const spId of editFormalSpouses){
        const sp = P(spId); if(!sp) continue;
        const curDivorced = new Set(sp.divorced||[]);
        if(divorcedSet.has(spId)) curDivorced.add(p.id); else curDivorced.delete(p.id);
        await put({...sp, divorced:[...curDivorced]});
      }
    } else {
      const rel = sheetMode.rel, f = P(focusId);
      const person = pickedId ? {...P(pickedId)} : {id:newId(), ...fields, parents:[], spouses:[]};
      person.parents=[...(person.parents||[])]; person.spouses=[...(person.spouses||[])];
      if(rel==="root"){
        await put(person);
        await setDefaultFocus(person.id);
        setRoot(person.id);
      }
      else if(rel==="parent"){
        const other = parentsOf(f)[0];
        if(other && !$("#linkWrap").hidden && $("#f-link").checked){
          person.spouses = uniq([...person.spouses, other.id]);
          await put(person);
          await put({...other, spouses: uniq([...(other.spouses||[]), person.id])});
          await linkAsPartners(other.id, person.id);
        } else await put(person);
        const parentsUncertain = $("#uncertainWrap").hidden ? !!f.parentsUncertain : $("#f-uncertain").checked;
        await put({...f, parents: uniq([...(f.parents||[]), person.id]).slice(0,2), parentsUncertain});
      }
      else if(rel==="partner"){
        person.spouses = uniq([...person.spouses, f.id]);
        await put(person);
        await put({...f, spouses: uniq([...(f.spouses||[]), person.id])});
        await linkAsPartners(f.id, person.id);
      }
      else if(rel==="child"){
        const other = $("#f-other").value;
        person.parents = (pickedId ? uniq([...person.parents, f.id]) : [f.id, other].filter(Boolean)).slice(0,2);
        await put(person);
      }
      else if(rel==="sibling"){
        if(!person.parents.length){
          let shared = f.parents||[];
          if(!shared.length) shared = [await ensureParentPlaceholder(f.id)];
          person.parents = [...shared];
        } else if(pickedId) toast(`${displayName(person)} already has parents listed, so they weren't changed.`);
        await put(person);
      }
    }
    closeSheet(); render();
  } finally { $("#saveBtn").disabled = false; }
});

$("#delBtn").addEventListener("click", () => {
  const p = P(sheetMode.edit);
  $("#delText").textContent = `Remove ${displayName(p)||"this person"} from the tree for everyone? Their relatives stay.`;
  $("#delConfirm").hidden = false; $("#delBtn").hidden = true;
});
$("#delNo").addEventListener("click", () => { $("#delConfirm").hidden = true; $("#delBtn").hidden = false; });
$("#delYes").addEventListener("click", async () => {
  const id = sheetMode.edit;
  closeSheet();
  const p = P(id);
  const next = p ? (parentsOf(p)[0] || partnersOf(p)[0] || childrenOf(id)[0]) : null;
  for(const o of [...people.values()]){
    if(o.id!==id && ((o.parents||[]).includes(id) || (o.spouses||[]).includes(id))){
      await put({...o, parents:(o.parents||[]).filter(x=>x!==id), spouses:(o.spouses||[]).filter(x=>x!==id)});
    }
  }
  await drop(id);
  trail = trail.filter(x=>x!==id);
  if(next) setRoot(next.id); else { rootId = null; focusId = null; }
  render(); toast("Removed.");
});

/* ================= tree options menu ================= */
$("#menuBtn").addEventListener("click", () => {
  $("#inviteLink").value = location.origin + location.pathname + "#t=" + tree.key;
  $("#inviteName").textContent = `Or they can tap "Join a tree" and type the name "${tree.name}" with the password.`;
  $("#forgetBtn").textContent = "Remove this tree from this device";
  $("#forgetBtn").dataset.armed = "";
  const f = P(rootId);
  $("#setDefaultBtn").hidden = !f || f.placeholder || tree.defaultFocus===f.id;
  $("#setDefaultBtn").textContent = f ? `Set ${displayName(f)||"this person"} as everyone's starting point` : "Set as everyone's starting point";
  $("#colorGenderToggle").checked = app.classList.contains("color-gender");
  $("#showMiddleToggle").checked = showMiddleNames;
  $("#menu").hidden = false;
});
$("#showMiddleToggle").addEventListener("change", e => {
  showMiddleNames = e.target.checked;
  keySet("ft-showmiddle", e.target.checked ? "1" : "0");
  render();
});
$("#colorGenderToggle").addEventListener("change", e => {
  app.classList.toggle("color-gender", e.target.checked);
  keySet("ft-colorgender", e.target.checked ? "1" : "0");
});
$("#setDefaultBtn").addEventListener("click", async () => {
  const f = P(rootId); if(!f) return;
  const ok = await setDefaultFocus(f.id);
  if(ok){ render(); toast(`${displayName(f)||"This person"} is now everyone's starting point.`); }
  $("#menu").hidden = true;
});
$("#copyBtn").addEventListener("click", async () => {
  const inp = $("#inviteLink");
  try { await navigator.clipboard.writeText(inp.value); toast("Invite link copied."); }
  catch(e){ inp.select(); toast("Select the link and copy it."); }
});
$("#switchBtn").addEventListener("click", () => { $("#menu").hidden = true; showHome(); });
$("#forgetBtn").addEventListener("click", e => {
  const b = e.currentTarget;
  if(!b.dataset.armed){ b.dataset.armed = "1"; b.textContent = "Tap again to remove. The tree stays online for everyone else."; return; }
  forgetTree(tree.key); $("#menu").hidden = true; showHome();
});

/* ================= pan the grid by dragging the background =================
   Plain mouse events rather than Pointer Events - touch users already get
   native scrolling from #app's overflow, this is specifically for desktop
   mice where the scrollbar can be easy to miss. */
let panState = null, dragged = false;
function onPanMove(e){
  if(!panState) return;
  const dx = e.clientX-panState.x, dy = e.clientY-panState.y;
  if(!dragged && (Math.abs(dx)>4 || Math.abs(dy)>4)){ dragged = true; app.classList.add("panning"); }
  if(dragged){ app.scrollLeft = panState.left - dx; app.scrollTop = panState.top - dy; }
}
function onPanEnd(){
  panState = null; app.classList.remove("panning");
  document.removeEventListener("mousemove", onPanMove);
  document.removeEventListener("mouseup", onPanEnd);
}

app.addEventListener("mousedown", e => {
  if(view!=="tree" || e.button!==0) return;
  if(e.target.closest(".node") || e.target.closest(".dock")) return;
  panState = {x:e.clientX, y:e.clientY, left:app.scrollLeft, top:app.scrollTop};
  dragged = false;
  document.addEventListener("mousemove", onPanMove);
  document.addEventListener("mouseup", onPanEnd);
});
// Scrolling the wheel (or a trackpad's vertical swipe) zooms instead of
// panning the page - panning already has the click-drag gesture above
// plus native touch-scroll, so the wheel is free to repurpose, same as
// most map-style canvases.
app.addEventListener("wheel", e => {
  if(view!=="tree" || e.target.closest(".dock")) return;
  e.preventDefault();
  const factor = e.deltaY<0 ? 1.08 : 1/1.08;
  zoomTo(+(zoom*factor).toFixed(4), e.clientX, e.clientY);
}, {passive:false});

/* ================= global events ================= */
document.addEventListener("click", e => {
  if(dragged){ dragged = false; e.stopPropagation(); e.preventDefault(); return; }
  // The uncertain-parents "?" sits inside a [data-go] node button, so it
  // has to be checked first - otherwise tapping it would also fire the
  // node's own navigate behavior underneath it.
  const rv = e.target.closest("[data-resolve]");
  if(rv) return openResolveSheet(rv.dataset.resolve);
  const g = e.target.closest("[data-go]");
  if(g){
    const id = g.dataset.go, p = P(id);
    if(p && p.placeholder) return openSheet({edit:id});
    if(id === focusId) return openSheet({edit:id});
    // A blood relative of rootId is already drawn in the current grid
    // (any tree-view .node that isn't a dim in-law) - just select them
    // in place. Anything else - an in-law node, or a card tapped from
    // the flat Everyone list, which isn't part of the current grid at
    // all - needs the grid itself to move (go()).
    if(g.classList.contains("node") && !g.classList.contains("dim")) return select(id);
    return go(id);
  }
  const a = e.target.closest("[data-add]"); if(a) return openSheet({rel:a.dataset.add});
  const ed = e.target.closest("[data-edit]"); if(ed) return openSheet({edit:ed.dataset.edit});
  if(e.target.closest("[data-close]")) return closeSheet();
  if(e.target.closest("[data-closemenu]")) $("#menu").hidden = true;
  if(e.target.closest("[data-closeresolve]")) $("#resolveParents").hidden = true;
});
document.addEventListener("keydown", e => { if(e.key==="Escape"){ closeSheet(); $("#menu").hidden = true; } });
app.addEventListener("input", e => { if(e.target.id==="q"){ query=e.target.value; render(); } });
$("#tabTree").addEventListener("click", () => { view="tree"; render(); });
$("#tabAll").addEventListener("click", () => { view="all"; render(); });
$("#backBtn").addEventListener("click", () => { const id = trail.pop(); if(id && P(id)) go(id,false); else render(); });

/* ================= start ================= */
(async () => {
  if(firebaseConfig.apiKey === "PASTE_ME"){
    document.body.innerHTML = `<p style="padding:24px;font-family:sans-serif">This site isn't connected to its database yet. Add the Firebase settings to firebase-config.js.</p>`;
    return;
  }
  const m = location.hash.match(/t=([0-9a-f]{64})/);
  if(m){
    const ok = await openTree(m[1]);
    if(!ok){ showHome(); toast("That invite link doesn't match a tree."); }
    return;
  }
  const saved = savedTrees();
  if(saved.length === 1){ if(await openTree(saved[0].key)) return; }
  showHome();
})();
