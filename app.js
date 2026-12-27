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
// A pivot plus their partner(s), as adjacent flex children with a short
// tie between each pair (ex(es) - them - current, via orderUnit). A
// registered couple is always physically next to each other this way, so
// the divorced "✕" always has an actual short tie to sit on - no "what if
// they're far apart" case to handle, unlike the two-independent-ancestor
// -forks case below, which never gets a connecting line at all.
// NODE_W/TIE_W mirror .node{width:114px} and .tie{width:22px} in style.css
// (with .couple itself having no gap of its own) - used only to work out,
// in plain arithmetic from fixed sizes known up front, how far the blood
// relative's own box sits from the row's center; never to position a box
// itself; the browser's own flexbox layout still does all of that.
const NODE_W = 114, TIE_W = 22, UNIT_W = NODE_W + TIE_W;
// Cycle guards only - a real tree never recurses anywhere near this deep in
// either direction, so hitting either cap means a bad parent/child link is
// looping, not a legitimately large family.
const MAX_ANCESTOR_DEPTH = 12, MAX_DESCENT_DEPTH = 20;
function familyUnit(pivotId, {excludeSpouseId=null, half=false, pivotDivorced=false, deadEnd=false}={}){
  const pivot = P(pivotId);
  const partners = partnersOf(pivot).filter(sp => sp.id!==excludeSpouseId);
  const ordered = orderUnit(pivotId, partners.map(sp=>sp.id));
  // The tie belongs strictly between each adjacent pair, not in front of
  // whichever one orderUnit's gender sort happened to place second - that
  // used to put the tie before BOTH boxes (instead of between them)
  // whenever the pivot was the one sorted second, which silently broke
  // about half of all couples in the tree depending on the pivot's gender.
  const html = ordered.map((id, i) => {
    const box = id===pivotId
      ? personBox(pivot, {half, divorced:pivotDivorced, deadEnd})
      : personBox(P(id), {dim:true, deadEnd:true, pivotId, divorced:isDivorced(pivot, P(id))});
    if(i===0) return box;
    const neighbor = ordered[i-1];
    const divorced = neighbor===pivotId ? isDivorced(pivot, P(id)) : id===pivotId ? isDivorced(pivot, P(neighbor)) : false;
    return `<span class="tie${divorced?" divorced":""}"></span>${box}`;
  }).join("");
  // How far the PIVOT's own box-center sits from this row's own center -
  // not from the whole entry's eventual width, which "below" (this
  // pivot's own further descendants/ancestors, nested in the same column)
  // can widen well past the row itself. .desc-col centers that row at its
  // own 50% regardless of how wide "below" makes the column, so this
  // offset only ever needs to describe the row's own fixed internal
  // layout - never the column's, which is never computed here.
  const n = ordered.length;
  const pivotIndex = ordered.indexOf(pivotId);
  const rowCenter = (n*NODE_W + (n-1)*TIE_W)/2;
  const bloodCenter = pivotIndex*UNIT_W + NODE_W/2;
  const anchorOffset = Math.round(bloodCenter - rowCenter);
  // anchorOffset (above) is for the INCOMING connector from whoever's
  // further up - it belongs on the pivot specifically, since an attached
  // partner isn't blood-related to them. The OUTGOING connector, down to
  // this unit's own shared children, is different: both the pivot and
  // whichever partner co-parented those kids are equally their blood
  // parents, so it belongs at the tie between them, not on the pivot
  // alone. For the ordinary one-partner case that tie IS the row's own
  // center already (0 offset, by construction, the pivot's partner being
  // its only other occupant) - a real offset only arises with 2+ recorded
  // partners, where it's the tie nearest the pivot that isn't an ex.
  let downOffset = 0;
  if(n>=3){
    const afterOk = pivotIndex+1<n && !isDivorced(pivot, P(ordered[pivotIndex+1]));
    const beforeOk = pivotIndex>0 && !isDivorced(pivot, P(ordered[pivotIndex-1]));
    const tieIndex = afterOk ? pivotIndex : beforeOk ? pivotIndex-1 : null;
    downOffset = tieIndex==null ? anchorOffset : Math.round(tieIndex*UNIT_W + NODE_W + TIE_W/2 - rowCenter);
  }
  return { html: `<div class="couple">${html}</div>`, anchorOffset, downOffset };
}
// If `id` has kids, a stem down into a row of their children's own
// descendants, side by side - otherwise nothing. Shared by a person's main
// descent line and by every ancestor-row sibling's own cousins (see
// ancestryAbove), which is why this is its own function rather than being
// folded into descendants(): a sibling's own box is already drawn by the
// ancestor row, and must not be rendered a second time here.
function subtreeBelow(id, depth=0){
  const kids = childrenOf(id).sort(byBorn);
  if(!kids.length || depth>MAX_DESCENT_DEPTH) return "";
  return `<div class="stem"></div><div class="desc-down">${kids.map(k=>descendants(k.id, depth+1)).join("")}</div>`;
}
// --anchor-offset shifts the bus/drop/stem connectors off this entry's own
// 50% mark by a fixed amount (see familyUnit's anchorOffset) - so they
// land on the blood relative's own box, not the couple's shared center,
// regardless of how wide "below" ends up making the column. Always set
// explicitly (even at 0) - --anchor-offset otherwise inherits from
// whichever ancestor desc-col last set it (below is nested *inside* the
// couple's own desc-col, so that ancestor relationship is real, not
// hypothetical), which would silently misplace an entry with no spouse
// of its own nested under one that has one.
function anchorAttr(offset, downOffset=0){ return ` style="--anchor-offset:${offset}px;--anchor-offset-down:${downOffset}px"`; }
// A stem that feeds into a row with no siblings to bus-bridge it into
// place (see soloAnchor on siblingRowHtml, and the no-aunts-or-uncles
// case in coupleAncestryAbove) needs to match that row's own sole entry
// exactly, not the default 50% mark its container happens to carry -
// --stem-anchor (see .stem in style.css) overrides that for this one
// stem specifically, without disturbing every other stem's own
// inherited --anchor-down.
function stemAnchorAttr(soloAnchor){ return soloAnchor==null ? "" : ` style="--stem-anchor:calc(50% + ${soloAnchor}px)"`; }
// The fixed pixel offset of bloodId's own box-center from a plain 2-person
// coupleRow's own center (see coupleRow), when shown ordered the same way
// (orderUnit's simple byGender case) - lets a stem land on bloodId
// specifically even though coupleRow itself never computes an anchor (it
// doesn't need one when both members are equally blood, which is the
// only time it's used elsewhere). Punts to 0 (this row's own natural
// center, same as if nothing called this at all) whenever either side
// has an extra partner of their own shown alongside them - coupleRow's
// own layout no longer matches the fixed 2-person math below, and this
// is rare enough (remarriage on top of being a traced ancestor) that
// matching the row's center is an acceptable fallback, not a new bug.
function coupleBloodOffset(bloodId, otherId){
  if(partnersOf(P(bloodId)).some(s=>s.id!==otherId) || partnersOf(P(otherId)).some(s=>s.id!==bloodId)) return 0;
  const [firstId] = orderUnit(bloodId, [otherId]);
  const idx = firstId===bloodId ? 0 : 1;
  return Math.round(idx*UNIT_W + NODE_W/2 - (2*NODE_W+TIE_W)/2);
}
// Same override as stemAnchorAttr, for the one-known-parent-of-a-couple case
// in coupleAncestryAbove specifically: with aunts/uncles to bus-bridge it
// (hasBus), any fixed point works, same as stemAnchorAttr's own soloAnchor
// logic - otherwise this needs to match the blood side's own anchor exactly
// (coupleBloodOffset), not the row's plain center.
function coupleSoloStemAttr(bloodId, otherId, hasBus){
  return stemAnchorAttr(hasBus ? null : coupleBloodOffset(bloodId, otherId));
}
// Every entry in a descent row or an ancestor row shares this same shape: a
// drop tying it into the bus above, the person/couple's own box(es), then
// whatever continues below them (their own cousins' subtree, or - for
// whichever single entry is the actual pivot - the rest of the climb/descent
// still being built). Factored out so the one piece every such entry must
// get right (the drop's anchor) is only ever written once - descendants(),
// siblingRowHtml() and coupleAncestryAbove() all just call this.
function entryCol(inOffset, downOffset, unitHtml, belowContent){
  return `<div class="desc-col"${anchorAttr(inOffset, downOffset)}><div class="drop"></div><div class="desc-row">${unitHtml}</div>${belowContent}</div>`;
}
// A person's own downward line: them (+ partners), then their own
// subtreeBelow. Used for the root's own descent and for recursing into
// each child found along the way.
function descendants(id, depth=0){
  const p = P(id); if(!p || depth>MAX_DESCENT_DEPTH) return "";
  // Unlike a sibling-row entry's own drop (which comes from a grandparent
  // fan that's only ever related to the blood sibling, never their attached
  // spouse - see siblingRowHtml/coupleAncestryAbove), this one comes from
  // this child's own parent(s)' tie, continuing the very same tie-anchored
  // line their own stem just dropped from (see --anchor-down) - so it uses
  // downOffset for both, landing on the tie both times, rather than jogging
  // sideways onto the blood child's own box only to jog right back for this
  // child's own kids one row down.
  const {html:unit, downOffset} = familyUnit(id);
  return entryCol(downOffset, downOffset, unit, subtreeBelow(id, depth));
}
// A pivot's own sibling row: them + every sibling, each sibling also
// showing their own subtreeBelow (cousins always show), except the pivot,
// whose own further continuation (`below`, already fully built by the
// caller - stem and all) is nested inside their own entry specifically,
// never shared across the whole row - so no sibling's own cousin branch,
// however deep, can ever push the pivot's own continuation down.
function siblingRowHtml(p, excludeSpouseId, below=""){
  const siblings = siblingsOf(p);
  let pivotAnchor = 0;
  const html = [{p, half:false, isPivot:true}, ...siblings.map(s=>({p:s.p, half:s.half, isPivot:false}))]
    .sort((a,b)=>byBorn(a.p,b.p))
    .map(({p:person, half, isPivot}) => {
      const {html:unit, anchorOffset, downOffset} = familyUnit(person.id, { excludeSpouseId: isPivot ? excludeSpouseId : null, half, deadEnd: !isPivot });
      if(isPivot) pivotAnchor = anchorOffset;
      // .drop ties this sibling into the shared bus above (see
      // .anc-row>.desc-col in style.css) the same way a child ties into
      // the bus below their parents - every sibling here shares the same
      // parents, so every one of them gets a line up to the stem above,
      // not just whichever sibling it happens to land above. The pivot's
      // own drop stays blood-anchored (anchorOffset): their own `below`
      // keeps climbing the ancestor fan, which only the pivot is blood-
      // related to, same reasoning as the dead-end siblings a couple of
      // lines down. A non-pivot sibling's own drop uses downOffset
      // instead, matching their own subtreeBelow stem one line down, so
      // the two don't jog apart the way a child's own used to (see
      // descendants() above) - both the bus above a sibling and their own
      // stem below it reach every child of the shared parent couple
      // equally, in-law spouse included either way.
      const inOffset = isPivot ? anchorOffset : downOffset;
      return entryCol(inOffset, downOffset, unit, isPivot ? below : subtreeBelow(person.id));
    }).join("");
  // soloAnchor tells the caller where to land the stem feeding into this
  // row from above. With siblings present, the bus already bridges from
  // one fixed point out to each entry's own anchor (see style.css), so any
  // fixed point works - but with no siblings to bridge to, the bus itself
  // is suppressed (nothing to fan out to), and the stem has to match the
  // pivot's own anchor exactly or it reads as two disconnected segments.
  return { html, soloAnchor: siblings.length ? null : pivotAnchor };
}
// The couple row for a pivot's two known parents, when they ARE a couple
// (see isCouple below): both tied together as one box - the same `.tie`/
// divorced-"✕" markup used for every other couple in this app - instead of
// the two independently-expanding, divider-split columns used when they
// aren't a couple. That divider is meant to mark where two real, separate
// lineages fork apart; using it between two people who are actually married
// to each other made every ordinary set of parents in the whole tree look
// like strangers standing next to each other, which was the actual
// complaint - no amount of re-laying-out the surrounding boxes could have
// fixed that, since the two were never connected in the first place. Any
// OTHER partner either of them has (an earlier marriage, say) still shows,
// dim, same as anywhere else.
function coupleRow(aId, bId, divorced){
  const a = P(aId), b = P(bId);
  const [firstId, secondId] = orderUnit(aId, [bId]);
  const core = personBox(P(firstId), {}) + `<span class="tie${divorced?" divorced":""}"></span>` + personBox(P(secondId), {});
  const extras = (pivotId, otherId) => byGender(partnersOf(P(pivotId)).map(s=>s.id).filter(id=>id!==otherId)).map(id => {
    const partner = P(id), d = isDivorced(P(pivotId), partner);
    return `<span class="tie${d?" divorced":""}"></span>` + personBox(partner, {dim:true, deadEnd:true, pivotId, divorced:d});
  }).join("");
  return `<div class="couple">${core}${extras(firstId, secondId)}${extras(secondId, firstId)}</div>`;
}
// Climbs from id up through however many further generations are known,
// carrying `below` (this generation's own row - stem included, already
// fully built by the caller) up with it, to be spliced inside whichever
// single ancestor entry actually continues this blood line - never shared
// across a whole row of siblings. That's what keeps an aunt or uncle's own
// cousin branch, however many further generations it happens to run,
// from ever pushing this blood line's own continuation down by so much as
// a pixel: the same guarantee subtreeBelow/descendants already give going
// downward, just threaded the other way, upward, here. Only the one real
// edge case left - two known parents who explicitly are NOT a couple, a
// genuine fork - still places `below` as its own row after both columns,
// since it doesn't belong to either side alone.
function fanAbove(id, depth, below){
  const parents = parentsOf(P(id));
  if(!parents.length || depth>MAX_ANCESTOR_DEPTH) return below;
  if(parents.length===1) return soloAncestryAbove(parents[0].id, null, depth+1, below);
  const ordered = [...parents].sort((a,b)=>genderRank(a)-genderRank(b));
  // Sharing a child assumes two co-parents are a couple for this diagram
  // by default, unless explicitly marked otherwise (notPartnerWith, set
  // from the Edit sheet).
  const isCouple = !(ordered[0].notPartnerWith||[]).includes(ordered[1].id);
  if(isCouple) return coupleAncestryAbove(ordered[0].id, ordered[1].id, depth+1, isDivorced(ordered[0], ordered[1]), below);
  const fanHtml = ordered.map((parent,i) => soloAncestryAbove(parent.id, ordered[1-i].id, depth+1)).join(`<span class="fork-divider"></span>`);
  // `below` already opens with its own stem (every caller builds it that
  // way - see soloAncestryAbove and coupleAncestryAbove's single-side
  // branch just below) - adding a second one here would double the gap.
  return `<div class="anc-col"><div class="anc-up">${fanHtml}</div>${below}</div>`;
}
// One person's full upward fan, shown solo (their other parent isn't a
// couple with them, or isn't known): their own sibling row (with `below`
// nested inside their own entry), climbing through their own parents'
// fan above.
function soloAncestryAbove(id, excludeSpouseId=null, depth=0, below=""){
  const p = P(id); if(!p || depth>MAX_ANCESTOR_DEPTH) return below;
  const {html:rowHtml, soloAnchor} = siblingRowHtml(p, excludeSpouseId, below);
  return fanAbove(id, depth, `<div class="stem"${stemAnchorAttr(soloAnchor)}></div><div class="anc-row">${rowHtml}</div>`);
}
// Two known parents who ARE a couple: tied together (coupleRow) as one row
// entry, alongside both of their own siblings (the pivot's aunts/uncles,
// from either side). `below` nests inside whichever single side of them
// actually has further known ancestry (the common case - most couples only
// have one side traced further back); if BOTH independently do, that's a
// genuine fork above the couple itself, kept as two side-by-side columns
// with `below` as their own shared row underneath, same as the explicit
// not-a-couple fork case above.
function coupleAncestryAbove(aId, bId, depth, divorced, below=""){
  if(depth>MAX_ANCESTOR_DEPTH) return below;
  const a = P(aId), b = P(bId);
  // Always a dead-end sibling with their own subtreeBelow underneath (never
  // the pivot climbing further up) - so, like a non-pivot siblingRowHtml
  // entry, this one's own drop uses downOffset too, matching its own stem
  // one line down instead of jogging apart from it (see descendants()).
  const siblingEntries = [...siblingsOf(a), ...siblingsOf(b)].map(({p:person, half}) => {
    const {html:unit, downOffset} = familyUnit(person.id, {half, deadEnd:true});
    return { sortKey: person, html: entryCol(downOffset, downOffset, unit, subtreeBelow(person.id)) };
  });
  const aHasParents = parentsOf(a).length>0, bHasParents = parentsOf(b).length>0;
  // This couple's own incoming connector (from whatever's further up) is
  // blood-specific too, same reasoning as everywhere else here: only one
  // side (if either) actually links to further ancestry, so that's the
  // side it should land on - the ambiguous both-sides-fork case stays at
  // the row's own center, same as the stem feeding it (see --anchor on
  // .anc-col in style.css). Outgoing stays the tie (0,0): both of them are
  // equally the blood parents of whoever's nested in belowContent.
  const coupleInOffset = aHasParents && !bHasParents ? coupleBloodOffset(aId, bId)
    : bHasParents && !aHasParents ? coupleBloodOffset(bId, aId)
    : 0;
  const buildRow = belowContent => `<div class="anc-row">${[
    { sortKey: dateKey(a)<=dateKey(b) ? a : b, html: entryCol(coupleInOffset, 0, coupleRow(aId, bId, divorced), belowContent) },
    ...siblingEntries
  ].sort((x,y)=>byBorn(x.sortKey,y.sortKey)).map(e=>e.html).join("")}</div>`;
  if(aHasParents && bHasParents){
    const aFan = fanAbove(aId, depth, ""), bFan = fanAbove(bId, depth, "");
    return `<div class="anc-col"><div class="anc-up">${aFan}<span class="fork-divider"></span>${bFan}</div><div class="stem"></div>${buildRow(below)}</div>`;
  }
  // Climbing further up through only one side of this couple (the common
  // case): that side is the only blood link to whatever's further up, so
  // - same as soloAncestryAbove's own stem - this one needs to match that
  // side's own anchor exactly whenever there are no aunts/uncles for the
  // bus to bridge it into place instead (see coupleSoloStemAttr).
  const hasBus = !!siblingEntries.length;
  if(aHasParents) return fanAbove(aId, depth, `<div class="stem"${coupleSoloStemAttr(aId, bId, hasBus)}></div>${buildRow(below)}`);
  if(bHasParents) return fanAbove(bId, depth, `<div class="stem"${coupleSoloStemAttr(bId, aId, hasBus)}></div>${buildRow(below)}`);
  return buildRow(below);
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

  // Root's own descent is threaded in as soloAncestryAbove's own `below`,
  // nesting it inside root's own entry specifically - exactly like every
  // other pivot's own continuation (see siblingRowHtml) - rather than
  // tacked on as a second, separately-centered top-level sibling of the
  // whole fan. That used to let a sibling's own cousin branch, however
  // tall, push root's own kids down (and sideways - .pedigree centers
  // each of its direct children independently) to wherever the fan
  // happened to end, with nothing tying their position to root's own box.
  const fanHtml = soloAncestryAbove(root.id, null, 0, subtreeBelow(root.id, 0));
  const selected = P(focusId);
  return `<div class="pedigree">${fanHtml}</div>${dockHtml(selected)}`;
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
