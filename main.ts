// CDCL nonogram solver: regular-automaton SAT encoding + minisat-style CDCL. Node 22, std lib only, deterministic.
import { mkdirSync, readdirSync, readFileSync, writeFileSync, statSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const GLOBAL_BUDGET = 2.8e8;      // work units for the whole set (~28s locally)
const LEARNT_SOFT = 8000000;      // max ints of learnt-clause storage before forced reduce
const CELLS_ONLY = false;         // experiment flag: branch only on cell variables

function luby(i) {
  let size = 1, seq = 0;
  while (size < i + 1) { seq++; size = 2 * size + 1; }
  let x = i;
  while (size - 1 !== x) { size = (size - 1) >> 1; seq--; x = x % size; }
  return 2 ** seq;
}

class Solver {
  constructor() { this.nVars = 0; this.buf = []; this.origRefs = []; this.units = []; this.nDecide = -1; }
  newVar() { return this.nVars++; }
  addClause(lits) {
    if (lits.length === 1) { this.units.push(lits[0]); return; }
    this.origRefs.push(this.buf.length);
    this.buf.push(lits.length, 0, ...lits);
  }
  init() {
    const n = this.nVars, L = 2 * n;
    if (this.nDecide < 0) this.nDecide = n;
    this.lv = new Int8Array(L);
    this.level = new Int32Array(n);
    this.reason = new Int32Array(n).fill(-1);
    this.trail = new Int32Array(n);
    this.trailLen = 0; this.qhead = 0; this.trailLim = []; this.dl = 0;
    this.seen = new Uint8Array(n);
    this.pol = new Uint8Array(n).fill(1);
    this.act = new Float64Array(n); this.varInc = 1;
    this.heap = new Int32Array(n); this.heapSize = 0; this.hpos = new Int32Array(n).fill(-1);
    for (let v = 0; v < this.nDecide; v++) this.heapInsert(v);
    this.watches = new Array(L); for (let i = 0; i < L; i++) this.watches[i] = [];
    this.cap = Math.max(1 << 20, this.buf.length * 2);
    this.C = new Int32Array(this.cap);
    this.C.set(this.buf); this.top = this.buf.length; this.origTop = this.top;
    this.buf = null; this.learnts = [];
    for (const cr of this.origRefs) this.attach(cr);
    this.lbdStamp = new Int32Array(n + 2); this.stampCounter = 0;
    this.work = 0; this.conflicts = 0; this.nReduce = 0; this.ok = true;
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
    if ((this.act[v] += this.varInc) > 1e100) { for (let i = 0; i < this.nVars; i++) this.act[i] *= 1e-100; this.varInc *= 1e-100; }
    if (this.hpos[v] >= 0) this.heapUp(this.hpos[v]);
  }
  assign(l, r) { const v = l >> 1; this.lv[l] = 1; this.lv[l ^ 1] = -1; this.level[v] = this.dl; this.reason[v] = r; this.trail[this.trailLen++] = l; }
  attach(cr) { const C = this.C; this.watches[C[cr + 2]].push(cr, C[cr + 3]); this.watches[C[cr + 3]].push(cr, C[cr + 2]); }
  propagate() {
    const C = this.C, lv = this.lv, watches = this.watches, trail = this.trail;
    let confl = -1;
    while (this.qhead < this.trailLen) {
      const p = trail[this.qhead++], fl = p ^ 1, ws = watches[fl], n = ws.length;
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
        if (k < end) { const l = C[k]; C[cr + 3] = l; C[k] = fl; watches[l].push(cr, a); continue; }
        ws[j++] = cr; ws[j++] = a;
        if (lv[a] === -1) { confl = cr; while (i < n) ws[j++] = ws[i++]; this.qhead = this.trailLen; break; }
        this.assign(a, cr);
      }
      ws.length = j;
      if (confl !== -1) break;
    }
    return confl;
  }
  analyze(confl) {
    const C = this.C, seen = this.seen, level = this.level, trail = this.trail, dl = this.dl;
    const out = [0]; let pathC = 0, p = -1, idx = this.trailLen - 1;
    for (;;) {
      const end = confl + 2 + C[confl];
      for (let k = confl + 2; k < end; k++) {
        const q = C[k]; if (q === p) continue;
        const v = q >> 1;
        if (seen[v] === 0 && level[v] > 0) { seen[v] = 1; this.bump(v); if (level[v] >= dl) pathC++; else out.push(q); }
      }
      while (seen[trail[idx] >> 1] === 0) idx--;
      p = trail[idx]; idx--;
      const pv = p >> 1; seen[pv] = 0; pathC--;
      if (pathC <= 0) break;
      confl = this.reason[pv];
    }
    out[0] = p ^ 1;
    const toClear = out.slice(1);
    let j = 1;
    for (let i = 1; i < out.length; i++) {
      const v = out[i] >> 1, r = this.reason[v];
      if (r === -1) { out[j++] = out[i]; continue; }
      const e = r + 2 + C[r]; let keep = false;
      for (let k = r + 2; k < e; k++) { const u = C[k] >> 1; if (u !== v && seen[u] === 0 && level[u] > 0) { keep = true; break; } }
      if (keep) out[j++] = out[i];
    }
    out.length = j;
    for (const q of toClear) seen[q >> 1] = 0;
    let bt = 0;
    if (out.length > 1) {
      let mi = 1;
      for (let i = 2; i < out.length; i++) if (level[out[i] >> 1] > level[out[mi] >> 1]) mi = i;
      const t = out[1]; out[1] = out[mi]; out[mi] = t; bt = level[out[1] >> 1];
    }
    const st = ++this.stampCounter; let lbd = 0;
    for (const q of out) { const L = level[q >> 1]; if (this.lbdStamp[L] !== st) { this.lbdStamp[L] = st; lbd++; } }
    this.learntBuf = out; this.lastLbd = lbd;
    return bt;
  }
  cancelUntil(lvl) {
    if (this.dl <= lvl) return;
    const lim = this.trailLim[lvl];
    for (let i = this.trailLen - 1; i >= lim; i--) {
      const l = this.trail[i], v = l >> 1;
      this.lv[l] = 0; this.lv[l ^ 1] = 0; this.reason[v] = -1; this.pol[v] = l & 1;
      if (v < this.nDecide) this.heapInsert(v);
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
  reduceDB() { // only called at decision level 0
    const C = this.C;
    for (let i = 0; i < this.trailLen; i++) this.reason[this.trail[i] >> 1] = -1; // level-0 reasons never analyzed
    const protectGlue = (this.top - this.origTop) < LEARNT_SOFT / 2;
    const cand = this.learnts.slice(); // copy! gc needs learnts in ascending order
    cand.sort((a, b) => ((C[b + 1] >> 2) - (C[a + 1] >> 2)) || (C[b] - C[a]) || (a - b));
    const half = cand.length >> 1;
    for (let i = 0; i < half; i++) { const cr = cand[i]; if (protectGlue && (C[cr + 1] >> 2) <= 2) continue; C[cr + 1] |= 2; }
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
  solve(budget) { // 1 SAT, 0 UNSAT, -1 budget exhausted
    if (!this.ok) return 0;
    if (this.propagate() !== -1) return 0;
    let nextReduce = 2000, restartIdx = 0, confSince = 0, limit = luby(0) * 100;
    const startWork = this.work;
    for (;;) {
      const confl = this.propagate();
      if (confl !== -1) {
        this.conflicts++; confSince++;
        if (this.dl === 0) return 0;
        const bt = this.analyze(confl);
        this.cancelUntil(bt);
        const lits = this.learntBuf;
        if (lits.length === 1) this.assign(lits[0], -1);
        else { const cr = this.allocClause(lits, this.lastLbd); this.learnts.push(cr); this.attach(cr); this.assign(lits[0], cr); }
        this.varInc /= 0.95;
        this.work += lits.length;
      } else {
        if (this.work - startWork > budget) return -1;
        const big = this.top - this.origTop > LEARNT_SOFT;
        if (confSince >= limit || big) {
          this.cancelUntil(0); confSince = 0; restartIdx++; limit = luby(restartIdx) * 100;
          if (this.conflicts >= nextReduce || big) { this.reduceDB(); this.nReduce++; nextReduce = this.conflicts + 2000 + 300 * this.nReduce; }
          continue;
        }
        let v = -1;
        while (this.heapSize > 0) { const u = this.heapPop(); if (this.lv[2 * u] === 0) { v = u; break; } }
        if (v < 0) return 1;
        this.trailLim.push(this.trailLen); this.dl++;
        this.assign(2 * v + this.pol[v], -1);
      }
    }
  }
}

function encodeLine(S, x, clue) {
  const n = x.length, k = clue.length;
  if (k === 0) { for (let i = 0; i < n; i++) S.addClause([2 * x[i] + 1]); return; }
  let Q = 1; for (const b of clue) Q += b + 1;
  const succ0 = new Int32Array(Q).fill(-1), succ1 = new Int32Array(Q).fill(-1), label = new Uint8Array(Q);
  succ0[0] = 0; succ1[0] = 1;
  let base = 1;
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let t = 0; t < b; t++) { const q = base + t; label[q] = 1; if (t < b - 1) succ1[q] = q + 1; else succ0[q] = q + 1; }
    const g = base + b; succ0[g] = g; if (j < k - 1) succ1[g] = g + 1;
    base = g + 1;
  }
  const N1 = n + 1, fwd = new Uint8Array(N1 * Q), bwd = new Uint8Array(N1 * Q);
  fwd[0] = 1;
  for (let i = 0; i < n; i++) for (let q = 0; q < Q; q++) if (fwd[i * Q + q]) {
    if (succ0[q] >= 0) fwd[(i + 1) * Q + succ0[q]] = 1;
    if (succ1[q] >= 0) fwd[(i + 1) * Q + succ1[q]] = 1;
  }
  bwd[n * Q + Q - 1] = 1; bwd[n * Q + Q - 2] = 1;
  for (let i = n - 1; i >= 0; i--) for (let q = 0; q < Q; q++) {
    const a = succ0[q], b = succ1[q];
    if ((a >= 0 && bwd[(i + 1) * Q + a]) || (b >= 0 && bwd[(i + 1) * Q + b])) bwd[i * Q + q] = 1;
  }
  const sv = new Int32Array(N1 * Q).fill(-1);
  for (let t = 0; t < N1 * Q; t++) if (fwd[t] && bwd[t]) sv[t] = S.newVar();
  if (sv[0] < 0) throw new Error('infeasible clue');
  S.addClause([2 * sv[0]]);
  for (let i = 0; i < n; i++) {
    const ones = [2 * x[i] + 1], zeros = [2 * x[i]];
    for (let q = 0; q < Q; q++) {
      const s = sv[i * Q + q];
      if (s >= 0) {
        const cl = [2 * s + 1], a = succ0[q], b = succ1[q];
        if (a >= 0 && sv[(i + 1) * Q + a] >= 0) cl.push(2 * sv[(i + 1) * Q + a]);
        if (b >= 0 && sv[(i + 1) * Q + b] >= 0) cl.push(2 * sv[(i + 1) * Q + b]);
        S.addClause(cl);
      }
      const t = sv[(i + 1) * Q + q];
      if (t >= 0) {
        S.addClause([2 * t + 1, label[q] ? 2 * x[i] : 2 * x[i] + 1]);
        const cl = [2 * t + 1];
        if (q > 0) { const sp = sv[i * Q + q - 1]; if (sp >= 0 && (succ0[q - 1] === q || succ1[q - 1] === q)) cl.push(2 * sp); }
        { const sp = sv[i * Q + q]; if (sp >= 0 && succ0[q] === q) cl.push(2 * sp); }
        S.addClause(cl);
        if (label[q]) ones.push(2 * t); else zeros.push(2 * t);
      }
    }
    S.addClause(ones); S.addClause(zeros);
  }
}

function parsePuzzle(text) {
  const lines = text.split(/\r?\n/);
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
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
function solvePuzzle(p, budget) {
  const S = new Solver();
  const cell = new Int32Array(p.W * p.H);
  for (let i = 0; i < cell.length; i++) cell[i] = S.newVar();
  for (let r = 0; r < p.H; r++) { const v = []; for (let c = 0; c < p.W; c++) v.push(cell[r * p.W + c]); encodeLine(S, v, p.rows[r]); }
  for (let c = 0; c < p.W; c++) { const v = []; for (let r = 0; r < p.H; r++) v.push(cell[r * p.W + c]); encodeLine(S, v, p.cols[c]); }
  if (CELLS_ONLY) S.nDecide = cell.length;
  S.init();
  const st = S.solve(budget);
  const grid = new Uint8Array(cell.length);
  for (let i = 0; i < cell.length; i++) grid[i] = S.lv[2 * cell[i]] === 1 ? 1 : 0;
  return { grid, st, ok: verify(p, grid), work: S.work, conflicts: S.conflicts, vars: S.nVars };
}
function main() {
  let ids = [];
  try { ids = readdirSync(IN).filter((id) => { try { return statSync(join(IN, id, 'puzzle.txt')).isFile(); } catch { return false; } }).sort(); } catch { ids = []; }
  const items = [];
  for (const id of ids) {
    let p = null;
    try { p = parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8')); } catch { p = null; }
    items.push({ id, p });
    writeGrid(id, p, null); // placeholder first: a file always exists
  }
  const order = items.filter((t) => t.p).sort((a, b) => (a.p.W * a.p.H - b.p.W * b.p.H) || (a.id < b.id ? -1 : 1));
  let remaining = GLOBAL_BUDGET;
  for (let i = 0; i < order.length; i++) {
    const { id, p } = order[i];
    const allowance = remaining / (order.length - i);
    let used = allowance;
    try {
      const r = solvePuzzle(p, allowance);
      used = r.work;
      writeGrid(id, p, r.grid);
      process.stderr.write(`${id} ${p.W}x${p.H} vars=${r.vars} st=${r.st} ok=${r.ok} conflicts=${r.conflicts} work=${r.work} allow=${Math.round(allowance)}\n`);
    } catch (e) { process.stderr.write(`${id} error ${e && e.stack}\n`); }
    remaining = Math.max(0, remaining - used);
  }
}
try { main(); } catch (e) { process.stderr.write(`fatal ${e && e.stack}\n`); }
process.exitCode = 0;
