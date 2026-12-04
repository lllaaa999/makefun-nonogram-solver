// Deterministic Nonogram Solver: Line-DP + Turbo BP + Core Probe + CSR Order-CDCL + CNFA Fallback
import { mkdirSync, readdirSync, readFileSync, writeFileSync, statSync } from 'node:fs';
import { join } from 'node:path';
const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const GLOBAL_BUDGET = 4.5e8;
const LEARNT_SOFT = 6000000;
function lineDP(lineVals, clue, outCan0, outCan1, outValidStarts) {
const n = lineVals.length;
const k = clue.length;
if (k === 0) {
for (let i = 0; i < n; i++) {
if (lineVals[i] === 1) return false;
outCan0[i] = 1; outCan1[i] = 0;
}
return true;
}
const pref0 = new Int32Array(n + 1);
const pref1 = new Int32Array(n + 1);
for (let i = 0; i < n; i++) {
pref0[i + 1] = pref0[i] + (lineVals[i] === 2 ? 1 : 0);
pref1[i + 1] = pref1[i] + (lineVals[i] === 1 ? 1 : 0);
}
const N = n;
const fwd = new Uint8Array(k * N);
const bwd = new Uint8Array(k * N);
const canPlace = new Uint8Array(k * N);
for (let j = 0; j < k; j++) {
const b = clue[j];
const maxP = n - b;
for (let p = 0; p <= maxP; p++) {
if (pref0[p + b] - pref0[p] === 0 && (p === 0 || lineVals[p - 1] !== 1) && (p + b === n || lineVals[p + b] !== 1)) {
canPlace[j * N + p] = 1;
}
}
}
for (let p = 0; p <= n - clue[0]; p++) {
if (canPlace[p] && pref1[p] === 0) fwd[p] = 1;
}
for (let j = 1; j < k; j++) {
const bPrev = clue[j - 1];
const b = clue[j];
let lastValidEnd = -1;
for (let p = 0; p <= n - b; p++) {
const q = p - bPrev - 1;
if (q >= 0 && fwd[(j - 1) * N + q]) lastValidEnd = q + bPrev;
if (canPlace[j * N + p] && lastValidEnd >= 0 && pref1[p] === pref1[lastValidEnd]) {
fwd[j * N + p] = 1;
}
}
}
{
const b = clue[k - 1];
for (let p = n - b; p >= 0; p--) {
if (canPlace[(k - 1) * N + p] && pref1[n] === pref1[p + b]) bwd[(k - 1) * N + p] = 1;
}
}
for (let j = k - 2; j >= 0; j--) {
const b = clue[j];
let firstValidNextStart = -1;
for (let p = n - b; p >= 0; p--) {
const r = p + b + 1;
if (r < n && bwd[(j + 1) * N + r]) firstValidNextStart = r;
if (canPlace[j * N + p] && firstValidNextStart >= 0 && pref1[firstValidNextStart] === pref1[p + b]) {
bwd[j * N + p] = 1;
}
}
}
let anySolution = false;
for (let p = 0; p < n; p++) if (fwd[p] && bwd[p]) { anySolution = true; break; }
if (!anySolution) return false;
outCan0.fill(0);
outCan1.fill(0);
const diff1 = new Int32Array(n + 1);
for (let j = 0; j < k; j++) {
const b = clue[j];
const list = outValidStarts ? [] : null;
for (let p = 0; p <= n - b; p++) {
if (fwd[j * N + p] && bwd[j * N + p]) {
diff1[p]++;
diff1[p + b]--;
if (list) list.push(p);
}
}
if (list) outValidStarts.push(list);
}
let acc = 0;
for (let i = 0; i < n; i++) {
acc += diff1[i];
if (acc > 0) outCan1[i] = 1;
}
{
let hasRight = false;
for (let i = n - 1; i >= 0; i--) {
if (i + 1 < n && bwd[i + 1]) hasRight = true;
if (lineVals[i] === 1) hasRight = false;
else if (hasRight && pref1[i] === 0) outCan0[i] = 1;
}
}
{
const b = clue[k - 1];
let hasLeft = false;
for (let i = 0; i < n; i++) {
if (i >= b && fwd[(k - 1) * N + (i - b)]) hasLeft = true;
if (lineVals[i] === 1) hasLeft = false;
else if (hasLeft && pref1[n] === pref1[i + 1]) outCan0[i] = 1;
}
}
const leftOk = new Uint8Array(n);
for (let j = 0; j < k - 1; j++) {
const b = clue[j];
let hasLeft = false;
for (let i = 0; i < n; i++) {
if (i >= b && fwd[j * N + (i - b)]) hasLeft = true;
if (lineVals[i] === 1) { hasLeft = false; leftOk[i] = 0; }
else leftOk[i] = hasLeft ? 1 : 0;
}
let hasRight = false;
for (let i = n - 1; i >= 0; i--) {
if (i + 1 < n && bwd[(j + 1) * N + (i + 1)]) hasRight = true;
if (lineVals[i] === 1) hasRight = false;
else if (hasRight && leftOk[i]) outCan0[i] = 1;
}
}
for (let i = 0; i < n; i++) if (!outCan0[i] && !outCan1[i]) return false;
return true;
}
function propagateGrid(p, initGrid) {
const { W, H, rows, cols } = p;
const grid = initGrid ? new Uint8Array(initGrid) : new Uint8Array(W * H);
const rowQ = new Uint8Array(H).fill(1);
const colQ = new Uint8Array(W).fill(1);
const lineW = new Uint8Array(W), can0W = new Uint8Array(W), can1W = new Uint8Array(W);
const lineH = new Uint8Array(H), can0H = new Uint8Array(H), can1H = new Uint8Array(H);
let changed = true;
while (changed) {
changed = false;
for (let r = 0; r < H; r++) {
if (!rowQ[r]) continue;
rowQ[r] = 0;
const off = r * W;
for (let c = 0; c < W; c++) lineW[c] = grid[off + c];
if (!lineDP(lineW, rows[r], can0W, can1W, null)) return null;
for (let c = 0; c < W; c++) {
if (grid[off + c] === 0) {
if (!can0W[c]) { grid[off + c] = 1; colQ[c] = 1; changed = true; }
else if (!can1W[c]) { grid[off + c] = 2; colQ[c] = 1; changed = true; }
}
}
}
for (let c = 0; c < W; c++) {
if (!colQ[c]) continue;
colQ[c] = 0;
for (let r = 0; r < H; r++) lineH[r] = grid[r * W + c];
if (!lineDP(lineH, cols[c], can0H, can1H, null)) return null;
for (let r = 0; r < H; r++) {
const idx = r * W + c;
if (grid[idx] === 0) {
if (!can0H[r]) { grid[idx] = 1; rowQ[r] = 1; changed = true; }
else if (!can1H[r]) { grid[idx] = 2; rowQ[r] = 1; changed = true; }
}
}
}
}
return grid;
}
class BPWorkspace {
constructor(maxN, maxK) {
this.prefR = new Float64Array(maxN + 1);
this.pref1 = new Int32Array(maxN + 1);
this.fwd = new Float64Array(maxK * maxN);
this.bwd = new Float64Array(maxK * maxN);
this.expW = new Float64Array(maxK * maxN);
this.diff = new Float64Array(maxN + 1);
}
runLine(lineVals, clue, validStarts, llrIn, outCellP, outBlockCdf) {
const n = lineVals.length;
const k = clue.length;
if (k === 0) {
if (outCellP) for (let i = 0; i < n; i++) outCellP[i] = 0;
return;
}
const prefR = this.prefR, pref1 = this.pref1;
const fwd = this.fwd, bwd = this.bwd, expW = this.expW, diff = this.diff;
prefR[0] = 0; pref1[0] = 0;
for (let i = 0; i < n; i++) {
pref1[i + 1] = pref1[i] + (lineVals[i] === 1 ? 1 : 0);
prefR[i + 1] = prefR[i] + (llrIn ? llrIn[i] : 0);
}
for (let j = 0; j < k; j++) {
const P = validStarts[j], b = clue[j], base = j * n, plen = P.length;
let maxL = -1e300;
for (let idx = 0; idx < plen; idx++) {
const p = P[idx];
const lw = prefR[p + b] - prefR[p];
if (lw > maxL) maxL = lw;
}
for (let idx = 0; idx < plen; idx++) {
const p = P[idx];
const d = (prefR[p + b] - prefR[p]) - maxL;
expW[base + p] = d < -700 ? 0 : Math.exp(d);
}
}
{
const P = validStarts[0], plen = P.length;
let sum = 0;
for (let idx = 0; idx < plen; idx++) { const p = P[idx]; const v = expW[p]; fwd[p] = v; sum += v; }
const inv = sum > 0 ? 1 / sum : 1 / plen;
if (sum > 0) for (let idx = 0; idx < plen; idx++) fwd[P[idx]] *= inv;
else for (let idx = 0; idx < plen; idx++) fwd[P[idx]] = inv;
}
for (let j = 1; j < k; j++) {
const Pprev = validStarts[j - 1], bPrev = clue[j - 1], prevBase = (j - 1) * n, prevLen = Pprev.length;
const P = validStarts[j], base = j * n, plen = P.length;
let ptr = 0, runSum = 0, lastPref1 = -1, sum = 0;
for (let idx = 0; idx < plen; idx++) {
const p = P[idx];
const curP1 = pref1[p];
if (curP1 !== lastPref1) { runSum = 0; lastPref1 = curP1; }
while (ptr < prevLen && Pprev[ptr] + bPrev + 1 <= p) {
const q = Pprev[ptr++];
if (pref1[q + bPrev] === curP1) runSum += fwd[prevBase + q];
}
const v = runSum * expW[base + p];
fwd[base + p] = v;
sum += v;
}
if (sum > 0) {
const inv = 1 / sum;
for (let idx = 0; idx < plen; idx++) fwd[base + P[idx]] *= inv;
} else {
const inv = 1 / plen;
for (let idx = 0; idx < plen; idx++) fwd[base + P[idx]] = inv;
}
}
{
const P = validStarts[k - 1], base = (k - 1) * n, plen = P.length;
const inv = 1 / plen;
for (let idx = 0; idx < plen; idx++) bwd[base + P[idx]] = inv;
}
for (let j = k - 2; j >= 0; j--) {
const P = validStarts[j], b = clue[j], base = j * n, plen = P.length;
const Pnext = validStarts[j + 1], nextBase = (j + 1) * n, nextLen = Pnext.length;
let ptr = nextLen - 1, runSum = 0, lastPref1 = -1, sum = 0;
for (let idx = plen - 1; idx >= 0; idx--) {
const p = P[idx];
const curP1 = pref1[p + b];
if (curP1 !== lastPref1) { runSum = 0; lastPref1 = curP1; }
while (ptr >= 0 && Pnext[ptr] >= p + b + 1) {
const r = Pnext[ptr];
if (pref1[r] === curP1) runSum += bwd[nextBase + r] * expW[nextBase + r];
ptr--;
}
bwd[base + p] = runSum;
sum += runSum;
}
if (sum > 0) {
const inv = 1 / sum;
for (let idx = 0; idx < plen; idx++) bwd[base + P[idx]] *= inv;
} else {
const inv = 1 / plen;
for (let idx = 0; idx < plen; idx++) bwd[base + P[idx]] = inv;
}
}
if (outCellP) for (let i = 0; i <= n; i++) diff[i] = 0;
for (let j = 0; j < k; j++) {
const P = validStarts[j], b = clue[j], base = j * n, plen = P.length;
let tot = 0;
for (let idx = 0; idx < plen; idx++) { const p = P[idx]; tot += fwd[base + p] * bwd[base + p]; }
const inv = tot > 0 ? 1 / tot : 1 / plen;
const cdf = outBlockCdf ? new Float64Array(plen) : null;
let run = 0;
for (let idx = 0; idx < plen; idx++) {
const p = P[idx];
const prob = tot > 0 ? fwd[base + p] * bwd[base + p] * inv : inv;
run += prob;
if (cdf) cdf[idx] = run;
if (outCellP) { diff[p] += prob; diff[p + b] -= prob; }
}
if (outBlockCdf) outBlockCdf[j] = cdf;
}
if (outCellP) {
let acc = 0;
for (let i = 0; i < n; i++) {
acc += diff[i];
outCellP[i] = acc < 0 ? 0 : (acc > 1 ? 1 : acc);
}
}
}
}
class Solver {
constructor() {
this.nVars = 0;
this.binPairs = [];
this.ternTriples = [];
this.buf = [];
this.origRefs = [];
this.units = [];
this.nTernClauses = 0;
this.unsatAtInit = false;
}
newVar() { return this.nVars++; }
addClause(lits) {
const len = lits.length;
if (len === 0) { this.unsatAtInit = true; return; }
if (len === 1) { this.units.push(lits[0]); return; }
if (len === 2) {
const a = lits[0], b = lits[1];
if (a === b) { this.units.push(a); return; }
if (a === (b ^ 1)) return;
this.binPairs.push(a, b);
return;
}
if (len === 3) {
const a = lits[0], b = lits[1], c = lits[2];
if (a === (b ^ 1) || a === (c ^ 1) || b === (c ^ 1)) return;
if (a === b) { this.addClause([a, c]); return; }
if (a === c || b === c) { this.addClause([a, b]); return; }
this.ternTriples.push(a, b, c);
this.nTernClauses++;
return;
}
this.origRefs.push(this.buf.length);
this.buf.push(len, 0, ...lits);
}
init(initPol, initAct) {
const n = this.nVars, L = 2 * n;
this.lv = new Int8Array(L);
this.level = new Int32Array(n);
this.reason = new Int32Array(n).fill(-1);
this.reason2 = new Int32Array(n).fill(-1);
this.trail = new Int32Array(n);
this.trailLen = 0; this.qhead = 0; this.trailLim = []; this.dl = 0;
this.seen = new Uint8Array(n);
this.pol = initPol ? new Uint8Array(initPol) : new Uint8Array(n).fill(1);
this.act = initAct ? new Float64Array(initAct) : new Float64Array(n);
this.varInc = 1;
this.heap = new Int32Array(n); this.heapSize = 0; this.hpos = new Int32Array(n).fill(-1);
for (let v = 0; v < n; v++) this.heapInsert(v);
{
const bp = this.binPairs;
const counts = new Int32Array(L);
for (let i = 0; i < bp.length; i += 2) { counts[bp[i] ^ 1]++; counts[bp[i + 1] ^ 1]++; }
const off = new Int32Array(L + 1);
for (let i = 0; i < L; i++) off[i + 1] = off[i] + counts[i];
const raw = new Int32Array(off[L]);
const pos = new Int32Array(off.subarray(0, L));
for (let i = 0; i < bp.length; i += 2) {
const a = bp[i], b = bp[i + 1];
raw[pos[a ^ 1]++] = b;
raw[pos[b ^ 1]++] = a;
}
const dedupOff = new Int32Array(L + 1);
const dedupData = new Int32Array(raw.length);
let w = 0;
for (let l = 0; l < L; l++) {
dedupOff[l] = w;
const s = off[l], e = off[l + 1];
if (e - s <= 1) {
if (e > s) dedupData[w++] = raw[s];
} else {
const slice = raw.subarray(s, e);
slice.sort();
let prev = -1;
for (let i = 0; i < slice.length; i++) {
const x = slice[i];
if (x !== prev) { dedupData[w++] = x; prev = x; }
}
}
}
dedupOff[L] = w;
this.binOff = dedupOff;
this.binData = dedupData.subarray(0, w);
this.binPairs = null;
this.nBinUnique = w >> 1;
}
{
const tt = this.ternTriples;
const counts = new Int32Array(L);
for (let i = 0; i < tt.length; i += 3) {
counts[tt[i] ^ 1] += 2; counts[tt[i + 1] ^ 1] += 2; counts[tt[i + 2] ^ 1] += 2;
}
const off = new Int32Array(L + 1);
for (let i = 0; i < L; i++) off[i + 1] = off[i] + counts[i];
const data = new Int32Array(off[L]);
const pos = new Int32Array(off.subarray(0, L));
for (let i = 0; i < tt.length; i += 3) {
const a = tt[i], b = tt[i + 1], c = tt[i + 2];
let p0 = pos[a ^ 1]; data[p0] = b; data[p0 + 1] = c; pos[a ^ 1] = p0 + 2;
let p1 = pos[b ^ 1]; data[p1] = a; data[p1 + 1] = c; pos[b ^ 1] = p1 + 2;
let p2 = pos[c ^ 1]; data[p2] = a; data[p2 + 1] = b; pos[c ^ 1] = p2 + 2;
}
this.ternOff = off;
this.ternData = data;
this.ternTriples = null;
}
this.lbinW = new Array(L);
this.watches = new Array(L);
for (let i = 0; i < L; i++) { this.lbinW[i] = null; this.watches[i] = []; }
this.cap = Math.max(1 << 16, this.buf.length * 2 + 1024);
this.C = new Int32Array(this.cap);
this.C.set(this.buf);
this.top = this.buf.length;
this.origTop = this.top;
this.buf = null;
this.learnts = [];
for (const cr of this.origRefs) this.attach(cr);
this.lbdStamp = new Int32Array(n + 2);
this.stampCounter = 0;
this.minStack = new Int32Array(n);
this.extraClear = new Int32Array(n);
this.work = 0;
this.conflicts = 0;
this.nReduce = 0;
this.ok = !this.unsatAtInit;
this.conflA = -1; this.conflB = -1; this.conflC = -1;
for (const u of this.units) {
if (this.lv[u] === -1) { this.ok = false; break; }
if (this.lv[u] === 0) this.assign(u, -1);
}
}
heapLess(a, b) { const x = this.act[a], y = this.act[b]; return x > y || (x === y && a < b); }
heapUp(i) {
const h = this.heap, p = this.hpos, v = h[i];
while (i > 0) { const par = (i - 1) >> 1; if (!this.heapLess(v, h[par])) break; h[i] = h[par]; p[h[i]] = i; i = par; }
h[i] = v; p[v] = i;
}
heapDown(i) {
const h = this.heap, p = this.hpos, n = this.heapSize, v = h[i];
for (;;) {
let c = 2 * i + 1; if (c >= n) break;
if (c + 1 < n && this.heapLess(h[c + 1], h[c])) c++;
if (!this.heapLess(h[c], v)) break;
h[i] = h[c]; p[h[i]] = i; i = c;
}
h[i] = v; p[v] = i;
}
heapInsert(v) { if (this.hpos[v] >= 0) return; const i = this.heapSize++; this.heap[i] = v; this.hpos[v] = i; this.heapUp(i); }
heapPop() {
const h = this.heap, v = h[0]; this.hpos[v] = -1;
const last = h[--this.heapSize];
if (this.heapSize > 0) { h[0] = last; this.hpos[last] = 0; this.heapDown(0); }
return v;
}
bump(v) {
if ((this.act[v] += this.varInc) > 1e100) {
const act = this.act;
for (let i = 0; i < this.nVars; i++) act[i] *= 1e-100;
this.varInc *= 1e-100;
}
if (this.hpos[v] >= 0) this.heapUp(this.hpos[v]);
}
assign(l, r) {
const v = l >> 1;
this.lv[l] = 1; this.lv[l ^ 1] = -1;
this.level[v] = this.dl;
this.reason[v] = r; this.reason2[v] = -1;
this.trail[this.trailLen++] = l;
}
assign2(l, r, r2) {
const v = l >> 1;
this.lv[l] = 1; this.lv[l ^ 1] = -1;
this.level[v] = this.dl;
this.reason[v] = r; this.reason2[v] = r2;
this.trail[this.trailLen++] = l;
}
attach(cr) {
const C = this.C;
this.watches[C[cr + 2]].push(cr, C[cr + 3]);
this.watches[C[cr + 3]].push(cr, C[cr + 2]);
}
propagate() {
const C = this.C, lv = this.lv, watches = this.watches, trail = this.trail;
const binOff = this.binOff, binData = this.binData, lbinW = this.lbinW;
const ternOff = this.ternOff, ternData = this.ternData;
let confl = -1;
while (this.qhead < this.trailLen) {
const p = trail[this.qhead++];
const binReason = -(p + 3);
const bStart = binOff[p], bEnd = binOff[p + 1];
if (bStart < bEnd) {
this.work += ((bEnd - bStart) >> 1) + 1;
for (let bi = bStart; bi < bEnd; bi++) {
const imp = binData[bi];
const val = lv[imp];
if (val === 0) this.assign(imp, binReason);
else if (val === -1) {
this.conflA = p ^ 1; this.conflB = imp; this.conflC = -1;
this.qhead = this.trailLen;
return -2;
}
}
}
const lb = lbinW[p];
if (lb !== null) {
const lbn = lb.length;
this.work += (lbn >> 1) + 1;
for (let bi = 0; bi < lbn; bi++) {
const imp = lb[bi];
const val = lv[imp];
if (val === 0) this.assign(imp, binReason);
else if (val === -1) {
this.conflA = p ^ 1; this.conflB = imp; this.conflC = -1;
this.qhead = this.trailLen;
return -2;
}
}
}
const tStart = ternOff[p], tEnd = ternOff[p + 1];
if (tStart < tEnd) {
this.work += ((tEnd - tStart) >> 2) + 1;
for (let ti = tStart; ti < tEnd; ti += 2) {
const b = ternData[ti];
const vb = lv[b];
if (vb === 1) continue;
const c = ternData[ti + 1];
const vc = lv[c];
if (vc === 1) continue;
if (vb === -1) {
if (vc === 0) this.assign2(c, binReason, b);
else {
this.conflA = p ^ 1; this.conflB = b; this.conflC = c;
this.qhead = this.trailLen;
return -2;
}
} else if (vc === -1) {
this.assign2(b, binReason, c);
}
}
}
const fl = p ^ 1;
const ws = watches[fl];
const n = ws.length;
if (n === 0) continue;
this.work += (n >> 1) + 1;
let i = 0, j = 0;
while (i < n) {
const cr = ws[i], blk = ws[i + 1]; i += 2;
if (lv[blk] === 1) { ws[j++] = cr; ws[j++] = blk; continue; }
let a = C[cr + 2];
if (a === fl) { a = C[cr + 3]; C[cr + 2] = a; C[cr + 3] = fl; }
if (a !== blk && lv[a] === 1) { ws[j++] = cr; ws[j++] = a; continue; }
const end = cr + 2 + C[cr];
let k = cr + 4;
for (; k < end; k++) if (lv[C[k]] !== -1) break;
if (k < end) {
const l = C[k]; C[cr + 3] = l; C[k] = fl;
watches[l].push(cr, a);
continue;
}
ws[j++] = cr; ws[j++] = a;
if (lv[a] === -1) {
confl = cr;
while (i < n) ws[j++] = ws[i++];
this.qhead = this.trailLen;
break;
}
this.assign(a, cr);
}
ws.length = j;
if (confl !== -1) break;
}
return confl;
}
litRedundant(v, absLevels, extraClear, ecLen) {
const C = this.C, seen = this.seen, level = this.level, reason = this.reason, reason2 = this.reason2, stack = this.minStack;
let top = 0, ec = ecLen;
stack[top++] = v;
while (top > 0) {
const cur = stack[--top];
const r = reason[cur];
if (r <= -3) {
const u1 = (-r - 3) >> 1;
if (seen[u1] === 0 && level[u1] > 0) {
if (reason[u1] !== -1 && (absLevels & (1 << (level[u1] & 31)))) {
seen[u1] = 1; extraClear[ec++] = u1; stack[top++] = u1;
} else {
for (let i = ecLen; i < ec; i++) seen[extraClear[i]] = 0;
return -1;
}
}
const r2 = reason2[cur];
if (r2 >= 0) {
const u2 = r2 >> 1;
if (seen[u2] === 0 && level[u2] > 0) {
if (reason[u2] !== -1 && (absLevels & (1 << (level[u2] & 31)))) {
seen[u2] = 1; extraClear[ec++] = u2; stack[top++] = u2;
} else {
for (let i = ecLen; i < ec; i++) seen[extraClear[i]] = 0;
return -1;
}
}
}
} else {
const end = r + 2 + C[r];
for (let k = r + 2; k < end; k++) {
const u = C[k] >> 1;
if (u === cur) continue;
if (seen[u] === 0 && level[u] > 0) {
if (reason[u] !== -1 && (absLevels & (1 << (level[u] & 31)))) {
seen[u] = 1; extraClear[ec++] = u; stack[top++] = u;
} else {
for (let i = ecLen; i < ec; i++) seen[extraClear[i]] = 0;
return -1;
}
}
}
}
}
return ec;
}
analyze(confl) {
const C = this.C, seen = this.seen, level = this.level, trail = this.trail, dl = this.dl;
const out = [0];
let pathC = 0, p = -1, idx = this.trailLen - 1;
let absLevels = 0, confl2 = -1;
for (;;) {
if (confl === -2) {
const qA = this.conflA, vA = qA >> 1;
if (seen[vA] === 0 && level[vA] > 0) {
seen[vA] = 1; this.bump(vA);
if (level[vA] >= dl) pathC++; else { out.push(qA); absLevels |= (1 << (level[vA] & 31)); }
}
const qB = this.conflB, vB = qB >> 1;
if (seen[vB] === 0 && level[vB] > 0) {
seen[vB] = 1; this.bump(vB);
if (level[vB] >= dl) pathC++; else { out.push(qB); absLevels |= (1 << (level[vB] & 31)); }
}
if (this.conflC >= 0) {
const qC = this.conflC, vC = qC >> 1;
if (seen[vC] === 0 && level[vC] > 0) {
seen[vC] = 1; this.bump(vC);
if (level[vC] >= dl) pathC++; else { out.push(qC); absLevels |= (1 << (level[vC] & 31)); }
}
}
} else if (confl <= -3) {
const q1 = (-confl - 3) ^ 1, v1 = q1 >> 1;
if (seen[v1] === 0 && level[v1] > 0) {
seen[v1] = 1; this.bump(v1);
if (level[v1] >= dl) pathC++; else { out.push(q1); absLevels |= (1 << (level[v1] & 31)); }
}
if (confl2 >= 0) {
const q2 = confl2, v2 = q2 >> 1;
if (seen[v2] === 0 && level[v2] > 0) {
seen[v2] = 1; this.bump(v2);
if (level[v2] >= dl) pathC++; else { out.push(q2); absLevels |= (1 << (level[v2] & 31)); }
}
}
} else {
if ((C[confl + 1] & 1) && (C[confl + 1] >>> 2) > 2) {
const st = ++this.stampCounter;
let nlbd = 0;
const end = confl + 2 + C[confl];
for (let k = confl + 2; k < end; k++) {
const L = level[C[k] >> 1];
if (this.lbdStamp[L] !== st) { this.lbdStamp[L] = st; nlbd++; }
}
if (nlbd < (C[confl + 1] >>> 2)) C[confl + 1] = (nlbd << 2) | (C[confl + 1] & 3);
}
const end = confl + 2 + C[confl];
for (let k = confl + 2; k < end; k++) {
const q = C[k]; if (q === p) continue;
const v = q >> 1;
if (seen[v] === 0 && level[v] > 0) {
seen[v] = 1; this.bump(v);
if (level[v] >= dl) pathC++; else { out.push(q); absLevels |= (1 << (level[v] & 31)); }
}
}
}
while (seen[trail[idx] >> 1] === 0) idx--;
p = trail[idx]; idx--;
const pv = p >> 1; seen[pv] = 0; pathC--;
if (pathC <= 0) break;
confl = this.reason[pv];
confl2 = this.reason2[pv];
}
out[0] = p ^ 1;
const extraClear = this.extraClear;
let ec = 0;
for (let i = 1; i < out.length; i++) extraClear[ec++] = out[i] >> 1;
let j = 1;
for (let i = 1; i < out.length; i++) {
const v = out[i] >> 1;
if (this.reason[v] === -1) out[j++] = out[i];
else {
const res = this.litRedundant(v, absLevels, extraClear, ec);
if (res < 0) out[j++] = out[i]; else ec = res;
}
}
out.length = j;
for (let i = 0; i < ec; i++) seen[extraClear[i]] = 0;
let bt = 0;
if (out.length > 1) {
let mi = 1;
for (let i = 2; i < out.length; i++) if (level[out[i] >> 1] > level[out[mi] >> 1]) mi = i;
const t = out[1]; out[1] = out[mi]; out[mi] = t; bt = level[out[1] >> 1];
}
const st = ++this.stampCounter; let lbd = 0;
for (let i = 0; i < out.length; i++) {
const L = level[out[i] >> 1];
if (this.lbdStamp[L] !== st) { this.lbdStamp[L] = st; lbd++; }
}
this.learntBuf = out;
this.lastLbd = lbd;
return bt;
}
cancelUntil(lvl) {
if (this.dl <= lvl) return;
const lim = this.trailLim[lvl];
const trail = this.trail, lv = this.lv, reason = this.reason, pol = this.pol;
for (let i = this.trailLen - 1; i >= lim; i--) {
const l = trail[i], v = l >> 1;
lv[l] = 0; lv[l ^ 1] = 0; reason[v] = -1; pol[v] = l & 1;
this.heapInsert(v);
}
this.trailLen = lim; this.qhead = lim; this.trailLim.length = lvl; this.dl = lvl;
}
allocClause(lits, lbd) {
const need = lits.length + 2;
if (this.top + need > this.cap) {
let nc = this.cap * 2; while (nc < this.top + need) nc *= 2;
const NC = new Int32Array(nc); NC.set(this.C.subarray(0, this.top)); this.C = NC; this.cap = nc;
}
const cr = this.top, C = this.C;
C[cr] = lits.length; C[cr + 1] = (lbd << 2) | 1;
for (let i = 0; i < lits.length; i++) C[cr + 2 + i] = lits[i];
this.top += need;
return cr;
}
addLearntBin(a, b) {
const addOne = (k, imp) => {
let arr = this.lbinW[k];
if (arr === null) { this.lbinW[k] = [imp]; return; }
for (let i = 0; i < arr.length; i++) if (arr[i] === imp) return;
arr.push(imp);
};
addOne(a ^ 1, b);
addOne(b ^ 1, a);
}
reduceDB() {
const C = this.C;
for (let i = 0; i < this.trailLen; i++) this.reason[this.trail[i] >> 1] = -1;
const protectGlue = (this.top - this.origTop) < LEARNT_SOFT / 2;
const cand = this.learnts.slice();
cand.sort((a, b) => ((C[b + 1] >>> 2) - (C[a + 1] >>> 2)) || (C[b] - C[a]) || (a - b));
const half = cand.length >> 1;
for (let i = 0; i < half; i++) {
const cr = cand[i];
if (protectGlue && (C[cr + 1] >>> 2) <= 2) continue;
C[cr + 1] |= 2;
}
this.gc();
}
gc() {
const C = this.C; let top = this.origTop; const nl = [];
for (const cr of this.learnts) {
if (C[cr + 1] & 2) continue;
const len = C[cr] + 2;
if (cr !== top) C.copyWithin(top, cr, cr + len);
nl.push(top); top += len;
}
this.top = top; this.learnts = nl;
const W = this.watches; for (let i = 0; i < W.length; i++) W[i].length = 0;
for (const cr of this.origRefs) this.attach(cr);
for (const cr of nl) this.attach(cr);
}
solve(budget, rephaseStart = 1500) {
if (!this.ok) return 0;
if (this.propagate() !== -1) return 0;
let fastEma = 0, slowEma = 0;
const fastAlpha = 1 / 32, slowAlpha = 1 / 10000;
let confSinceRestart = 0;
let nextReduce = 2000;
let rephaseCount = 0, nextRephase = rephaseStart;
const startWork = this.work;
for (;;) {
const confl = this.propagate();
if (confl !== -1) {
this.conflicts++; confSinceRestart++;
if (this.dl === 0) return 0;
const bt = this.analyze(confl);
this.cancelUntil(bt);
const lits = this.learntBuf;
const lbd = this.lastLbd;
fastEma = fastEma === 0 ? lbd : fastEma + fastAlpha * (lbd - fastEma);
slowEma = slowEma === 0 ? lbd : slowEma + slowAlpha * (lbd - slowEma);
if (lits.length === 1) {
this.assign(lits[0], -1);
} else if (lits.length === 2) {
const a = lits[0], b = lits[1];
this.addLearntBin(a, b);
this.assign(a, -((b ^ 1) + 3));
} else {
const cr = this.allocClause(lits, lbd);
this.learnts.push(cr);
this.attach(cr);
this.assign(lits[0], cr);
}
this.varInc /= 0.95;
this.work += lits.length;
} else {
if (this.work - startWork > budget) return -1;
const big = this.top - this.origTop > LEARNT_SOFT;
if (big || (confSinceRestart >= 50 && fastEma * 0.8 > slowEma)) {
this.cancelUntil(0);
confSinceRestart = 0;
fastEma = slowEma;
if (this.conflicts >= nextReduce || big) {
this.reduceDB(); this.nReduce++;
nextReduce = this.conflicts + Math.min(5000, 2000 + 250 * this.nReduce);
}
if (this.conflicts >= nextRephase) {
rephaseCount++;
nextRephase = this.conflicts + 1000 + 400 * rephaseCount;
const m = rephaseCount % 4;
if (m === 1) this.pol.fill(0);
else if (m === 2) this.pol.fill(1);
else if (m === 3) { for (let i = 0; i < this.nVars; i++) this.pol[i] ^= 1; }
}
continue;
}
let v = -1;
while (this.heapSize > 0) {
const u = this.heapPop();
if (this.lv[2 * u] === 0) { v = u; break; }
}
if (v < 0) return 1;
this.trailLim.push(this.trailLen); this.dl++;
this.assign(2 * v + this.pol[v], -1);
}
}
}
}
function addSimplifiedClause(S, lits) {
let len = 0, a = 0, b = 0, c = 0;
for (let i = 0; i < lits.length; i++) {
const l = lits[i];
if (l === -2) return;
if (l === -1) continue;
if (len === 0) a = l; else if (len === 1) b = l; else if (len === 2) c = l;
len++;
}
if (len === 0) S.addClause([]);
else if (len === 1) S.addClause([a]);
else if (len === 2) S.addClause([a, b]);
else S.addClause([a, b, c]);
}
function negLit(l) { return l === -1 ? -2 : (l === -2 ? -1 : (l ^ 1)); }
function encodeLineOrder(S, cellVars, lineVals, clue, validStarts, blockCdfs, initPolArr, initActArr) {
const n = lineVals.length, k = clue.length;
if (k === 0) return;
const Apos = new Array(k);
for (let j = 0; j < k; j++) {
const P = validStarts[j], m = P.length;
const vars = new Int32Array(m > 1 ? m - 1 : 0);
const cdf = blockCdfs ? blockCdfs[j] : null;
for (let r = 0; r < m - 1; r++) {
vars[r] = S.newVar();
if (cdf) {
initPolArr.push(cdf[r] >= 0.5 ? 0 : 1);
initActArr.push(Math.abs(cdf[r] - 0.5) * 2);
} else {
initPolArr.push(1);
initActArr.push(0);
}
}
for (let r = 1; r < m - 1; r++) S.addClause([2 * vars[r - 1] + 1, 2 * vars[r]]);
const arr = new Int32Array(n + 1);
let r = -1;
for (let p = -1; p < n; p++) {
while (r + 1 < m && P[r + 1] <= p) r++;
if (r < 0) arr[p + 1] = -1;
else if (r >= m - 1) arr[p + 1] = -2;
else arr[p + 1] = 2 * vars[r];
}
Apos[j] = arr;
}
const getA = (j, p) => (j < 0 ? -2 : (j >= k ? -1 : (p < -1 ? -1 : (p >= n ? -2 : Apos[j][p + 1]))));
for (let j = 0; j < k - 1; j++) {
const b = clue[j], Pnext = validStarts[j + 1];
for (let r = 0; r < Pnext.length - 1; r++) {
const q = Pnext[r];
addSimplifiedClause(S, [negLit(getA(j + 1, q)), getA(j, q - b - 1)]);
}
}
const getX = (i) => (lineVals[i] === 1 ? -2 : (lineVals[i] === 2 ? -1 : 2 * cellVars[i]));
for (let j = 0; j < k; j++) {
const b = clue[j], P = validStarts[j];
const minI = P[0], maxI = P[P.length - 1] + b - 1;
for (let i = minI; i <= maxI; i++) {
const xl = getX(i);
if (xl === -2) continue;
const ai = getA(j, i), aib = getA(j, i - b);
if (ai === aib) continue;
addSimplifiedClause(S, [xl, negLit(ai), aib]);
}
}
for (let j = -1; j < k; j++) {
const b = j >= 0 ? clue[j] : 0;
const minI = j >= 0 ? validStarts[j][0] + b : 0;
const maxI = j + 1 < k ? validStarts[j + 1][validStarts[j + 1].length - 1] - 1 : n - 1;
for (let i = minI; i <= maxI; i++) {
const xl = getX(i);
if (xl === -1) continue;
const aj = j >= 0 ? getA(j, i - b) : -2;
const aj1 = j + 1 < k ? getA(j + 1, i) : -1;
addSimplifiedClause(S, [negLit(xl), negLit(aj), aj1]);
}
}
}
function encodeLineCNFA(S, cellVars, lineVals, clue) {
const n = lineVals.length, k = clue.length;
if (k === 0) return;
const pref0 = new Int32Array(n + 1), pref1 = new Int32Array(n + 1);
for (let i = 0; i < n; i++) {
pref0[i + 1] = pref0[i] + (lineVals[i] === 2 ? 1 : 0);
pref1[i + 1] = pref1[i] + (lineVals[i] === 1 ? 1 : 0);
}
const N = n;
const fwd = new Uint8Array(k * N), bwd = new Uint8Array(k * N), canPlace = new Uint8Array(k * N);
for (let j = 0; j < k; j++) {
const b = clue[j];
for (let p = 0; p <= n - b; p++) {
if (pref0[p + b] - pref0[p] === 0 && (p === 0 || lineVals[p - 1] !== 1) && (p + b === n || lineVals[p + b] !== 1)) {
canPlace[j * N + p] = 1;
}
}
}
for (let p = 0; p <= n - clue[0]; p++) if (canPlace[p] && pref1[p] === 0) fwd[p] = 1;
for (let j = 1; j < k; j++) {
const bPrev = clue[j - 1], b = clue[j]; let lastValidEnd = -1;
for (let p = 0; p <= n - b; p++) {
const q = p - bPrev - 1;
if (q >= 0 && fwd[(j - 1) * N + q]) lastValidEnd = q + bPrev;
if (canPlace[j * N + p] && lastValidEnd >= 0 && pref1[p] === pref1[lastValidEnd]) fwd[j * N + p] = 1;
}
}
{ const b = clue[k - 1]; for (let p = n - b; p >= 0; p--) if (canPlace[(k - 1) * N + p] && pref1[n] === pref1[p + b]) bwd[(k - 1) * N + p] = 1; }
for (let j = k - 2; j >= 0; j--) {
const b = clue[j]; let firstNext = -1;
for (let p = n - b; p >= 0; p--) {
const r = p + b + 1;
if (r < n && bwd[(j + 1) * N + r]) firstNext = r;
if (canPlace[j * N + p] && firstNext >= 0 && pref1[firstNext] === pref1[p + b]) bwd[j * N + p] = 1;
}
}
const B = new Int32Array(k * N).fill(-1);
for (let j = 0; j < k; j++) for (let p = 0; p <= n - clue[j]; p++) if (fwd[j * N + p] && bwd[j * N + p]) B[j * N + p] = S.newVar();
const G = new Int32Array((k + 1) * N).fill(-1);
{
let hasRight = false;
for (let i = n - 1; i >= 0; i--) {
if (i + 1 < n && bwd[i + 1]) hasRight = true;
if (lineVals[i] === 1) hasRight = false;
else if (hasRight && pref1[i] === 0) G[i] = S.newVar();
}
}
{
const b = clue[k - 1]; let hasLeft = false;
for (let i = 0; i < n; i++) {
if (i >= b && fwd[(k - 1) * N + (i - b)]) hasLeft = true;
if (lineVals[i] === 1) hasLeft = false;
else if (hasLeft && pref1[n] === pref1[i + 1]) G[k * N + i] = S.newVar();
}
}
const leftOk = new Uint8Array(n);
for (let j = 0; j < k - 1; j++) {
const b = clue[j]; let hasLeft = false;
for (let i = 0; i < n; i++) {
if (i >= b && fwd[j * N + (i - b)]) hasLeft = true;
if (lineVals[i] === 1) { hasLeft = false; leftOk[i] = 0; }
else leftOk[i] = hasLeft ? 1 : 0;
}
let hasRight = false;
for (let i = n - 1; i >= 0; i--) {
if (i + 1 < n && bwd[(j + 1) * N + (i + 1)]) hasRight = true;
if (lineVals[i] === 1) hasRight = false;
else if (hasRight && leftOk[i]) G[(j + 1) * N + i] = S.newVar();
}
}
const getX = (i) => (lineVals[i] === 1 ? -2 : (lineVals[i] === 2 ? -1 : 2 * cellVars[i]));
{ const cl = []; if (G[0] >= 0) cl.push(2 * G[0]); if (B[0] >= 0) cl.push(2 * B[0]); S.addClause(cl); }
const onesLists = Array.from({ length: n }, () => []);
const zerosLists = Array.from({ length: n }, () => []);
for (let j = 0; j < k; j++) {
const b = clue[j];
for (let p = 0; p <= n - b; p++) {
const bv = B[j * N + p]; if (bv < 0) continue;
for (let t = 0; t < b; t++) {
const i = p + t; onesLists[i].push(2 * bv);
const xl = getX(i); if (xl >= 0) S.addClause([2 * bv + 1, xl]);
}
if (p + b < n) { const gn = G[(j + 1) * N + (p + b)]; S.addClause(gn >= 0 ? [2 * bv + 1, 2 * gn] : [2 * bv + 1]); }
if (p > 0) { const gp = G[j * N + (p - 1)]; S.addClause(gp >= 0 ? [2 * bv + 1, 2 * gp] : [2 * bv + 1]); }
}
}
for (let j = -1; j < k; j++) {
const gIdx = j + 1, bCur = j >= 0 ? clue[j] : 0;
for (let i = 0; i < n; i++) {
const gv = G[gIdx * N + i]; if (gv < 0) continue;
zerosLists[i].push(2 * gv);
const xl = getX(i); if (xl >= 0) S.addClause([2 * gv + 1, xl ^ 1]);
if (i + 1 < n) {
const cl = [2 * gv + 1];
const gn = G[gIdx * N + (i + 1)]; if (gn >= 0) cl.push(2 * gn);
if (j + 1 < k) { const bn = B[(j + 1) * N + (i + 1)]; if (bn >= 0) cl.push(2 * bn); }
S.addClause(cl);
}
if (i > 0) {
const cl = [2 * gv + 1];
const gp = G[gIdx * N + (i - 1)]; if (gp >= 0) cl.push(2 * gp);
if (j >= 0 && i >= bCur) { const bp = B[j * N + (i - bCur)]; if (bp >= 0) cl.push(2 * bp); }
S.addClause(cl);
}
}
}
for (let i = 0; i < n; i++) {
const xl = getX(i);
if (xl === -2) S.addClause(onesLists[i]);
else if (xl === -1) S.addClause(zerosLists[i]);
else { onesLists[i].push(xl ^ 1); S.addClause(onesLists[i]); zerosLists[i].push(xl); S.addClause(zerosLists[i]); }
}
}
function solveOrderCDCL(p, gridState, bpLlr, rowStartsIn, colStartsIn, rowCdfs, colCdfs, budget, rephaseStart) {
const { W, H } = p;
const S = new Solver();
const cell = new Int32Array(W * H).fill(-1);
const initPolArr = [];
const initActArr = [];
let unk = 0;
for (let i = 0; i < cell.length; i++) {
if (gridState[i] === 0) {
cell[i] = S.newVar();
unk++;
if (bpLlr) {
initPolArr.push(bpLlr[i] >= 0 ? 0 : 1);
initActArr.push(rowCdfs ? Math.min(1, Math.abs(bpLlr[i]) / 8) : 0);
} else {
initPolArr.push(1);
initActArr.push(0);
}
}
}
if (unk === 0) {
const grid = new Uint8Array(W * H);
for (let i = 0; i < grid.length; i++) grid[i] = gridState[i] === 1 ? 1 : 0;
return { ok: verify(p, grid), st: 1, grid, work: 0, conflicts: 0, vars: 0 };
}
const lineW = new Uint8Array(W), can0W = new Uint8Array(W), can1W = new Uint8Array(W), rowVars = new Int32Array(W);
for (let r = 0; r < H; r++) {
for (let c = 0; c < W; c++) { rowVars[c] = cell[r * W + c]; lineW[c] = gridState[r * W + c]; }
let vs = rowStartsIn ? rowStartsIn[r] : null;
if (!vs) { vs = []; if (!lineDP(lineW, p.rows[r], can0W, can1W, vs)) return { ok: false, st: 0, grid: null, work: 0, conflicts: 0, vars: 0 }; }
encodeLineOrder(S, rowVars, lineW, p.rows[r], vs, rowCdfs ? rowCdfs[r] : null, initPolArr, initActArr);
}
const lineH = new Uint8Array(H), can0H = new Uint8Array(H), can1H = new Uint8Array(H), colVars = new Int32Array(H);
for (let c = 0; c < W; c++) {
for (let r = 0; r < H; r++) { colVars[r] = cell[r * W + c]; lineH[r] = gridState[r * W + c]; }
let vs = colStartsIn ? colStartsIn[c] : null;
if (!vs) { vs = []; if (!lineDP(lineH, p.cols[c], can0H, can1H, vs)) return { ok: false, st: 0, grid: null, work: 0, conflicts: 0, vars: 0 }; }
encodeLineOrder(S, colVars, lineH, p.cols[c], vs, colCdfs ? colCdfs[c] : null, initPolArr, initActArr);
}
S.init(initPolArr, initActArr);
const st = S.solve(budget, rephaseStart);
if (st === 1) {
const grid = new Uint8Array(W * H);
for (let i = 0; i < grid.length; i++) {
grid[i] = gridState[i] === 1 ? 1 : (gridState[i] === 2 ? 0 : (S.lv[2 * cell[i]] === 1 ? 1 : 0));
}
if (verify(p, grid)) {
return { ok: true, st: 1, grid, work: S.work, conflicts: S.conflicts, vars: S.nVars };
}
}
return { ok: false, st, grid: null, work: S.work, conflicts: S.conflicts, vars: S.nVars };
}
function parsePuzzle(text) {
const lines = text.split(/\r?\n/);
const [W, H] = lines[0].trim().split(/\s+/).map(Number);
if (!Number.isInteger(W) || !Number.isInteger(H) || W <= 0 || H <= 0) throw 1;
const parse = (s) => (s ?? '0').trim().split(/\s+/).filter((t) => t.length).map(Number).filter((v) => v > 0);
const rows = [], cols = [];
for (let r = 0; r < H; r++) rows.push(parse(lines[1 + r]));
for (let c = 0; c < W; c++) cols.push(parse(lines[1 + H + c]));
return { W, H, rows, cols };
}
function runs(get, n) {
const out = []; let run = 0;
for (let i = 0; i < n; i++) { if (get(i)) run++; else if (run) { out.push(run); run = 0; } }
if (run) out.push(run);
return out;
}
function same(a, b) { if (a.length !== b.length) return false; for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false; return true; }
function verify(p, g) {
const { W, H } = p;
for (let r = 0; r < H; r++) if (!same(runs((i) => g[r * W + i], W), p.rows[r])) return false;
for (let c = 0; c < W; c++) if (!same(runs((i) => g[i * W + c], H), p.cols[c])) return false;
return true;
}
function writeGrid(id, p, g) {
try {
mkdirSync(join(OUT, id), { recursive: true });
let text = '.\n';
if (p) {
const lines = [];
for (let r = 0; r < p.H; r++) { let s = ''; for (let c = 0; c < p.W; c++) s += g && g[r * p.W + c] ? '#' : '.'; lines.push(s); }
text = lines.join('\n') + '\n';
}
writeFileSync(join(OUT, id, 'solution.txt'), text);
} catch (e) { process.stderr.write(`write ${id} failed: ${e}\n`); }
}
function fastPass(p) {
const { W, H } = p;
const pre = propagateGrid(p, null);
if (!pre) return { ok: false, work: 0, state: null, stage: 'unsat' };
let unk = 0;
for (let i = 0; i < pre.length; i++) if (pre[i] === 0) unk++;
if (unk === 0) {
const grid = new Uint8Array(W * H);
for (let i = 0; i < pre.length; i++) grid[i] = pre[i] === 1 ? 1 : 0;
return { ok: verify(p, grid), grid, work: 0, conflicts: 0, vars: 0, bpIt: 0, stage: 'pre' };
}
const can0W = new Uint8Array(W), can1W = new Uint8Array(W), lineW = new Uint8Array(W);
const can0H = new Uint8Array(H), can1H = new Uint8Array(H), lineH = new Uint8Array(H);
const rowStarts = new Array(H), colStarts = new Array(W);
let maxK = 1;
for (let r = 0; r < H; r++) {
for (let c = 0; c < W; c++) lineW[c] = pre[r * W + c];
const vs = [];
lineDP(lineW, p.rows[r], can0W, can1W, vs);
rowStarts[r] = vs;
if (p.rows[r].length > maxK) maxK = p.rows[r].length;
}
for (let c = 0; c < W; c++) {
for (let r = 0; r < H; r++) lineH[r] = pre[r * W + c];
const vs = [];
lineDP(lineH, p.cols[c], can0H, can1H, vs);
colStarts[c] = vs;
if (p.cols[c].length > maxK) maxK = p.cols[c].length;
}
if (unk < 64) {
const res = solveOrderCDCL(p, pre, null, rowStarts, colStarts, null, null, 2000000, 1000);
return { ok: res.ok, grid: res.grid, work: res.work, conflicts: res.conflicts, vars: res.vars, bpIt: 0, stage: 'order-tiny', state: { pre, rowStarts, colStarts, bpLlr: null, rowCdfs: null, colCdfs: null } };
}
let totalWork = 0;
let bpIt = 0;
const ws = new BPWorkspace(Math.max(W, H), maxK);
const mR2C = new Float64Array(W * H), mC2R = new Float64Array(W * H);
const llrW = new Float64Array(W), cpW = new Float64Array(W);
const llrH = new Float64Array(H), cpH = new Float64Array(H);
const gTry = new Uint8Array(W * H);
const MAX_BP = 100;
for (let it = 0; it < MAX_BP; it++) {
bpIt = it + 1;
const damp = it < 60 ? 0.3 : 0.55;
let maxDelta = 0;
for (let r = 0; r < H; r++) {
const off = r * W;
for (let c = 0; c < W; c++) { lineW[c] = pre[off + c]; llrW[c] = mC2R[off + c]; }
ws.runLine(lineW, p.rows[r], rowStarts[r], llrW, cpW, null);
for (let c = 0; c < W; c++) {
if (pre[off + c] !== 0) continue;
const pp = cpW[c] < 1e-6 ? 1e-6 : (cpW[c] > 1 - 1e-6 ? 1 - 1e-6 : cpW[c]);
let ext = Math.log(pp / (1 - pp)) - mC2R[off + c];
if (ext > 8) ext = 8; else if (ext < -8) ext = -8;
const nv = damp * mR2C[off + c] + (1 - damp) * ext;
const d = Math.abs(nv - mR2C[off + c]);
if (d > maxDelta) maxDelta = d;
mR2C[off + c] = nv;
}
}
for (let c = 0; c < W; c++) {
for (let r = 0; r < H; r++) { const idx = r * W + c; lineH[r] = pre[idx]; llrH[r] = mR2C[idx]; }
ws.runLine(lineH, p.cols[c], colStarts[c], llrH, cpH, null);
for (let r = 0; r < H; r++) {
const idx = r * W + c;
if (pre[idx] !== 0) continue;
const pp = cpH[r] < 1e-6 ? 1e-6 : (cpH[r] > 1 - 1e-6 ? 1 - 1e-6 : cpH[r]);
let ext = Math.log(pp / (1 - pp)) - mR2C[idx];
if (ext > 8) ext = 8; else if (ext < -8) ext = -8;
const nv = damp * mC2R[idx] + (1 - damp) * ext;
const d = Math.abs(nv - mC2R[idx]);
if (d > maxDelta) maxDelta = d;
mC2R[idx] = nv;
}
}
totalWork += (W + H) * maxK * 4;
const converged = it >= 15 && maxDelta < 0.015;
if ((it & 3) === 3 || converged || it === MAX_BP - 1) {
for (let i = 0; i < W * H; i++) {
gTry[i] = pre[i] === 1 ? 1 : (pre[i] === 2 ? 0 : ((mR2C[i] + mC2R[i]) >= 0 ? 1 : 0));
}
if (verify(p, gTry)) {
return { ok: true, grid: gTry, work: totalWork, conflicts: 0, vars: 0, bpIt, stage: 'bp' };
}
if (converged) break;
}
}
const bpLlr = new Float64Array(W * H);
for (let i = 0; i < W * H; i++) bpLlr[i] = mR2C[i] + mC2R[i];
const thresholds = [10.0, 12.0, 13.5, 7.5];
let prevFixed = -1;
for (let ti = 0; ti < thresholds.length; ti++) {
const T = thresholds[ti];
const gSeed = new Uint8Array(pre);
let fixed = 0;
for (let i = 0; i < W * H; i++) {
if (gSeed[i] === 0) {
const v = bpLlr[i];
if (v >= T) { gSeed[i] = 1; fixed++; }
else if (v <= -T) { gSeed[i] = 2; fixed++; }
}
}
if (fixed < unk * 0.25 || fixed === prevFixed) continue;
prevFixed = fixed;
const gProp = propagateGrid(p, gSeed);
totalWork += (W + H) * maxK * 4;
if (!gProp) continue;
let unk2 = 0;
for (let i = 0; i < gProp.length; i++) if (gProp[i] === 0) unk2++;
if (unk2 === 0) {
const grid = new Uint8Array(W * H);
for (let i = 0; i < grid.length; i++) grid[i] = gProp[i] === 1 ? 1 : 0;
if (verify(p, grid)) return { ok: true, grid, work: totalWork, conflicts: 0, vars: 0, bpIt, stage: `bp-core-dp(T=${T})` };
continue;
}
if (unk2 <= unk * 0.55) {
const res = solveOrderCDCL(p, gProp, bpLlr, null, null, null, null, 4000000, 1000);
totalWork += res.work;
if (res.ok) {
return { ok: true, grid: res.grid, work: totalWork, conflicts: res.conflicts, vars: res.vars, bpIt, stage: `bp-core(T=${T})` };
}
}
}
const rowCdfs = new Array(H), colCdfs = new Array(W);
for (let r = 0; r < H; r++) {
const off = r * W;
for (let c = 0; c < W; c++) { lineW[c] = pre[off + c]; llrW[c] = mC2R[off + c]; }
rowCdfs[r] = new Array(p.rows[r].length);
ws.runLine(lineW, p.rows[r], rowStarts[r], llrW, null, rowCdfs[r]);
}
for (let c = 0; c < W; c++) {
for (let r = 0; r < H; r++) { const idx = r * W + c; lineH[r] = pre[idx]; llrH[r] = mR2C[idx]; }
colCdfs[c] = new Array(p.cols[c].length);
ws.runLine(lineH, p.cols[c], colStarts[c], llrH, null, colCdfs[c]);
}
const quickRes = solveOrderCDCL(p, pre, bpLlr, rowStarts, colStarts, rowCdfs, colCdfs, 15000000, 1500);
totalWork += quickRes.work;
if (quickRes.ok) {
return { ok: true, grid: quickRes.grid, work: totalWork, conflicts: quickRes.conflicts, vars: quickRes.vars, bpIt, stage: 'order-quick' };
}
return {
ok: false, grid: null, work: totalWork, conflicts: quickRes.conflicts, vars: quickRes.vars, bpIt, stage: 'defer',
state: { pre, rowStarts, colStarts, bpLlr, rowCdfs, colCdfs },
};
}
function deepPass(p, state, budget) {
const { W, H } = p;
const { pre, rowStarts, colStarts } = state;
let totalWork = 0;
const orderBudget = Math.floor(budget * 0.7);
const res = solveOrderCDCL(p, pre, null, rowStarts, colStarts, null, null, orderBudget, 1000);
totalWork += res.work;
if (res.ok) return { ok: true, grid: res.grid, work: totalWork, conflicts: res.conflicts, vars: res.vars, stage: 'order-deep' };
if (res.st === 0) return { ok: false, grid: null, work: totalWork, conflicts: res.conflicts, vars: res.vars, stage: 'order-unsat' };
const cnfaBudget = Math.max(0, budget - totalWork);
if (cnfaBudget > 100000) {
const S = new Solver();
const cell = new Int32Array(W * H).fill(-1);
for (let i = 0; i < cell.length; i++) if (pre[i] === 0) cell[i] = S.newVar();
const rowVars = new Int32Array(W), lineW = new Uint8Array(W);
for (let r = 0; r < H; r++) {
for (let c = 0; c < W; c++) { rowVars[c] = cell[r * W + c]; lineW[c] = pre[r * W + c]; }
encodeLineCNFA(S, rowVars, lineW, p.rows[r]);
}
const colVars = new Int32Array(H), lineH = new Uint8Array(H);
for (let c = 0; c < W; c++) {
for (let r = 0; r < H; r++) { colVars[r] = cell[r * W + c]; lineH[r] = pre[r * W + c]; }
encodeLineCNFA(S, colVars, lineH, p.cols[c]);
}
S.init();
const st = S.solve(cnfaBudget, 1000);
totalWork += S.work;
if (st === 1) {
const grid = new Uint8Array(W * H);
for (let i = 0; i < grid.length; i++) grid[i] = pre[i] === 1 ? 1 : (pre[i] === 2 ? 0 : (S.lv[2 * cell[i]] === 1 ? 1 : 0));
if (verify(p, grid)) return { ok: true, grid, work: totalWork, conflicts: S.conflicts, vars: S.nVars, stage: 'cnfa-deep' };
}
return { ok: false, grid: null, work: totalWork, conflicts: S.conflicts, vars: S.nVars, stage: 'cnfa-timeout' };
}
return { ok: false, grid: null, work: totalWork, conflicts: res.conflicts, vars: res.vars, stage: 'timeout' };
}
function main() {
let ids = [];
try { ids = readdirSync(IN).filter((id) => { try { return statSync(join(IN, id, 'puzzle.txt')).isFile(); } catch { return false; } }).sort(); } catch { ids = []; }
const items = [];
for (const id of ids) {
let p = null;
try { p = parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8')); } catch { p = null; }
items.push({ id, p });
writeGrid(id, p, null);
}
const order = items.filter((t) => t.p).sort((a, b) => (a.p.W * a.p.H - b.p.W * b.p.H) || (a.id < b.id ? -1 : 1));
let remaining = GLOBAL_BUDGET;
const deferred = [];
for (let i = 0; i < order.length; i++) {
const { id, p } = order[i];
try {
const r = fastPass(p);
remaining = Math.max(0, remaining - r.work);
if (r.ok) {
writeGrid(id, p, r.grid);
} else {
if (r.state) deferred.push({ id, p, state: r.state });
}
} catch (e) { process.stderr.write(`${id} error ${e && e.stack}\n`); }
}
for (let i = 0; i < deferred.length; i++) {
const { id, p, state } = deferred[i];
const allowance = remaining / (deferred.length - i);
let used = allowance;
try {
const r = deepPass(p, state, allowance);
used = r.work;
if (r.ok) writeGrid(id, p, r.grid);
} catch (e) { process.stderr.write(`${id} deep error ${e && e.stack}\n`); }
remaining = Math.max(0, remaining - used);
}
}
try { main(); } catch (e) { process.stderr.write(`fatal ${e && e.stack}\n`); }
process.exitCode = 0;
