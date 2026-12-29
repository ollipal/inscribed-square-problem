// rhombi_figs.rs -- census of the inscribed rhombi of a polygon, and the figures of "Inscribed rhombi of a Jordan curve".
// Build: rustc -O rhombi_figs.rs ; run: ./rhombi_figs check | ./rhombi_figs search SEED N TRIES | ./rhombi_figs draw OUTDIR | ./rhombi_figs limit OUTDIR
//
// The census.  Let the corners x1, x2, x3, x4 lie on four given edges, x_a = A_a + s_a E_a, and let the diagonal x1x3 have
// the direction e = (u, w).  "x1 - x3 parallel to e, x2 - x4 orthogonal to e, x1 + x3 = x2 + x4" are four linear equations
// for s_1..s_4, so s_a = N_a(e)/D(e) with homogeneous quadratic integer polynomials N_a, D (Cramer).  So for given edges the
// rhombi are the directions e in RP^1 with 0 < s_a < 1 (and the right order on a common edge): finitely many intervals,
// whose ends are roots of N_a or D - N_a, that is, passages of a corner over a polygon vertex.  Roots are proposed in f64;
// between any two neighbouring roots an integer direction e is chosen and ALL signs are evaluated there in i128 (checked).
// A quadratic form has at most two roots in RP^1 and the discriminant is computed exactly, so if every form changes sign
// where its proposed roots are, no root is missing and the intervals are exact.  Whatever cannot be decided is reported.
// Intervals are joined at the passages; there the two quadratic forms must be proportional (checked exactly).
// Squares are the roots of linear forms, so their directions are integer vectors and their validity is exact.
use std::collections::HashMap;
use std::fmt::Write as _;
type I = i128;
type V2 = (I, I);
type F2 = (f64, f64);
const PI: f64 = std::f64::consts::PI;
fn m(a: I, b: I) -> I { a.checked_mul(b).expect("overflow") }
fn ad(a: I, b: I) -> I { a.checked_add(b).expect("overflow") }
fn det3(a: [[I; 3]; 3]) -> I {
    let mut s = 0;
    for (i, j, k, g) in [(0, 1, 2, 1), (1, 2, 0, 1), (2, 0, 1, 1), (0, 2, 1, -1), (2, 1, 0, -1), (1, 0, 2, -1)] {
        s = ad(s, m(g, m(a[0][i], m(a[1][j], a[2][k]))));
    }
    s
}
fn det4(a: &[[I; 4]; 4]) -> I {
    let mut s = 0;
    for c in 0..4 {
        let mut b = [[0; 3]; 3];
        for i in 1..4 { let mut q = 0; for j in 0..4 { if j != c { b[i - 1][q] = a[i][j]; q += 1; } } }
        s = ad(s, m(if c % 2 == 0 { 1 } else { -1 }, m(a[0][c], det3(b))));
    }
    s
}
/// homogeneous quadratic a u^2 + b u w + c w^2
#[derive(Clone, Copy, Debug, PartialEq)]
struct Qf(I, I, I);
impl Qf {
    fn at(self, e: V2) -> I { ad(m(self.0, m(e.0, e.0)), ad(m(self.1, m(e.0, e.1)), m(self.2, m(e.1, e.1)))) }
    fn f(self, t: f64) -> f64 { let (u, w) = (t.cos(), t.sin()); self.0 as f64 * u * u + self.1 as f64 * u * w + self.2 as f64 * w * w }
    fn sub(self, o: Qf) -> Qf { Qf(self.0 - o.0, self.1 - o.1, self.2 - o.2) }
    fn zero(self) -> bool { self == Qf(0, 0, 0) }
    fn disc(self) -> I { ad(m(self.1, self.1), -m(4, m(self.0, self.2))) }
    fn proportional(self, o: Qf) -> bool { m(self.0, o.1) == m(self.1, o.0) && m(self.0, o.2) == m(self.2, o.0) && m(self.1, o.2) == m(self.2, o.1) }
    /// proposed roots, as angles in [0, pi); None: a double root
    fn roots(self) -> Option<Vec<f64>> {
        let d = self.disc();
        if d < 0 { return Some(vec![]); }
        if d == 0 { return None; }
        let (a, b, c) = (self.0 as f64, self.1 as f64, self.2 as f64);
        let q = -0.5 * (b + if b >= 0.0 { 1.0 } else { -1.0 } * (d as f64).sqrt());
        // t = w/u solves c t^2 + b t + a = 0 : t = q/c and t = a/q
        let nrm = |x: f64| { let mut y = x % PI; if y < 0.0 { y += PI; } if y >= PI { y -= PI; } y };
        Some(vec![nrm(q.atan2(c)), nrm(a.atan2(q))])
    }
}
struct Poly { v: Vec<V2> }
type Cell = [usize; 4];
#[derive(Clone, Copy, Debug)]
struct End { t: f64, lab: usize, hi: bool, q: Qf }
#[derive(Clone, Debug)]
struct Arc { cell: Cell, lo: End, hi: End, len: f64, sq: Vec<f64> }
struct Census { arcs: Vec<Arc>, undecided: Vec<String> }
struct Comp { deg: i64, squares: usize, path: Vec<(usize, bool)>, sgn: i64 }
impl Poly {
    fn n(&self) -> usize { self.v.len() }
    fn a(&self, i: usize) -> V2 { self.v[i % self.n()] }
    fn e(&self, i: usize) -> V2 { let (p, q) = (self.a(i), self.a(i + 1)); (q.0 - p.0, q.1 - p.1) }
    fn area2(&self) -> I { (0..self.n()).map(|i| { let (p, q) = (self.a(i), self.a(i + 1)); p.0 * q.1 - p.1 * q.0 }).sum() }
    fn simple(&self) -> bool {
        let n = self.n();
        let or = |p: V2, q: V2, r: V2| ((q.0 - p.0) * (r.1 - p.1) - (q.1 - p.1) * (r.0 - p.0)).signum();
        let on = |p: V2, q: V2, r: V2| or(p, q, r) == 0 && r.0 >= p.0.min(q.0) && r.0 <= p.0.max(q.0) && r.1 >= p.1.min(q.1) && r.1 <= p.1.max(q.1);
        for i in 0..n { for j in i + 1..n {
            let (a, b, c, d) = (self.a(i), self.a(i + 1), self.a(j), self.a(j + 1));
            if j == i + 1 || (i == 0 && j == n - 1) {
                let (far, x, y) = if j == i + 1 { (d, a, b) } else { (c, a, b) };
                if on(x, y, far) || (or(a, b, c) == 0 && or(a, b, d) == 0 && n == 3) { return false; }
                let other = if j == i + 1 { (c, d, a) } else { (c, d, b) };
                if on(other.0, other.1, other.2) { return false; }
                continue;
            }
            if on(a, b, c) || on(a, b, d) || on(c, d, a) || on(c, d, b) { return false; }
            if or(a, b, c) != or(a, b, d) && or(c, d, a) != or(c, d, b) { return false; }
        } }
        true
    }
    /// the quadratic forms N_1..N_4, D of a cell
    fn forms(&self, c: &Cell) -> ([Qf; 4], Qf) {
        let ev = |u: I, w: I| {
            let sg = [1, 1, -1, -1]; // sign in the first two rows (x1 - x3, x2 - x4)
            let mut a = [[0; 4]; 4]; let mut b = [0; 4];
            for k in 0..4 {
                let (p, e) = (self.a(c[k]), self.e(c[k]));
                let row = if k % 2 == 0 { 0 } else { 1 };
                let f = |x: V2| if row == 0 { u * x.1 - w * x.0 } else { u * x.0 + w * x.1 };
                a[row][k] = sg[k] * f(e); b[row] -= sg[k] * f(p);
                let h = if k % 2 == 0 { 1 } else { -1 };
                a[2][k] = h * e.0; b[2] -= h * p.0; a[3][k] = h * e.1; b[3] -= h * p.1;
            }
            let mut r = [0; 5];
            r[4] = det4(&a);
            for k in 0..4 { let mut z = a; for i in 0..4 { z[i][k] = b[i]; } r[k] = det4(&z); }
            r
        };
        let (p, q, s) = (ev(1, 0), ev(0, 1), ev(1, 1));
        let g = |k: usize| Qf(p[k], s[k] - p[k] - q[k], q[k]);
        ([g(0), g(1), g(2), g(3)], g(4))
    }
    /// is the direction e valid in the cell?  (exact)
    fn valid(ns: &[Qf; 4], d: Qf, ord: &[(usize, usize)], e: V2) -> bool {
        let de = d.at(e); if de == 0 { return false; }
        let s = de.signum(); let nv: Vec<I> = ns.iter().map(|q| s * q.at(e)).collect(); let dv = s * de;
        nv.iter().all(|&x| x > 0 && x < dv) && ord.iter().all(|&(i, j)| nv[i] < nv[j])
    }
    fn census(&self) -> Census {
        let n = self.n(); let mut arcs = vec![]; let mut und = vec![];
        for e1 in 0..n { for e2 in e1..=e1 + n { for e3 in e2..=e1 + n { for e4 in e3..=e1 + n {
            let l = [e1, e2, e3, e4]; let c: Cell = [l[0] % n, l[1] % n, l[2] % n, l[3] % n];
            // three corners on an edge, or two opposite ones, are impossible (three corners would be collinear)
            if c[0] == c[2] || c[1] == c[3] { continue; }
            if (0..4).any(|k| (0..4).filter(|&j| c[j] == c[k]).count() > 2) { continue; }
            // two pairs on two edges: opposite sides on non-parallel lines, impossible
            let pairs = (c[0] == c[1] && c[2] == c[3], c[1] == c[2] && c[3] == c[0]);
            if pairs.0 || pairs.1 { let (f, g) = if pairs.0 { (self.e(c[0]), self.e(c[2])) } else { (self.e(c[1]), self.e(c[3])) };
                if f.0 * g.1 != f.1 * g.0 { continue; } und.push(format!("parallel edges in cell {:?}", c)); continue; }
            let ord: Vec<(usize, usize)> = (0..4).filter(|&k| c[k] == c[(k + 1) % 4]).map(|k| (k, (k + 1) % 4)).collect();
            let (ns, d) = self.forms(&c);
            if d.zero() { und.push(format!("D = 0 identically in cell {:?}", c)); continue; }
            // all forms: 0..4 N_k, 4..8 D - N_k, 8 D, 9.. order
            let mut fs: Vec<Qf> = ns.to_vec(); for k in 0..4 { fs.push(d.sub(ns[k])); } fs.push(d);
            for &(i, j) in &ord { fs.push(ns[j].sub(ns[i])); }
            // a form that is identically zero puts a corner at a vertex for all directions, or two corners together
            if fs.iter().any(|f| f.zero()) { und.push(format!("degenerate form in cell {:?}", c)); continue; }
            let mut rt: Vec<(f64, usize)> = vec![]; let mut dbl = vec![];
            for (k, f) in fs.iter().enumerate() { match f.roots() { Some(r) => for t in r { rt.push((t, k)); }, None => dbl.push(k) } }
            for &k in &dbl { let f = fs[k]; let t = if f.0 != 0 || f.1 != 0 { (2.0 * f.0 as f64).atan2(-(f.1 as f64)) } else { 0.0 }; rt.push((if t < 0.0 { t + PI } else { t % PI }, k)); }
            rt.sort_by(|a, b| a.partial_cmp(b).unwrap());
            // clusters of roots closer than 1e-8 (the integer directions have a rounding error below 2e-9)
            let mut cl: Vec<(f64, f64, Vec<usize>)> = vec![];
            for &(t, k) in &rt { if let Some(z) = cl.last_mut() { if t - z.1 < 1e-8 { z.1 = t; z.2.push(k); continue; } } cl.push((t, t, vec![k])); }
            if cl.len() > 1 && cl[0].0 + PI - cl[cl.len() - 1].1 < 1e-8 { let z = cl.pop().unwrap(); cl[0].0 = z.0 - PI; cl[0].2.extend(z.2); }
            if cl.is_empty() { if Self::valid(&ns, d, &ord, (1, 0)) { und.push(format!("whole circle in cell {:?}", c)); } continue; }
            let q = cl.len(); let mut smp = vec![];
            for i in 0..q { let r = if i + 1 < q { cl[i + 1].0 } else { cl[0].0 + PI }; let t = 0.5 * (cl[i].1 + r);
                smp.push(((t.cos() * 536870912.0).round() as I, (t.sin() * 536870912.0).round() as I)); }
            let sg: Vec<Vec<I>> = smp.iter().map(|&e| fs.iter().map(|f| f.at(e).signum()).collect()).collect();
            let ok: Vec<bool> = smp.iter().map(|&e| Self::valid(&ns, d, &ord, e)).collect();
            // the sign changes at the clusters must account for all roots
            let mut bad = false;
            for i in 0..q { let (p, s) = (&sg[(i + q - 1) % q], &sg[i]);
                for k in 0..fs.len() { let c1 = cl[i].2.iter().filter(|&&j| j == k).count(); if !dbl.contains(&k) && ((c1 % 2 == 1) != (p[k] != s[k])) { bad = true; } } }
            if bad { und.push(format!("root isolation failed in cell {:?}", c)); continue; }
            for i in 0..q { if cl[i].2.len() > 1 {
                // inside a cluster: some violated condition must have no root there
                let s = &sg[i];
                let ink = |k: usize| cl[i].2.contains(&k);
                let excl = (0..4).any(|k| !ink(k) && !ink(k + 4) && s[k] != s[k + 4]) || (!ink(8) && (0..fs.len()).any(|k| k != 8 && !ink(k) && s[k] * s[8] <= 0));
                if !excl {
                    // a cluster of forms among which no exclusion is possible
                    und.push(format!("close roots {:?} at {:.9} in cell {:?}", cl[i].2, cl[i].0, c)); } } }
            for i in 0..q { if ok[i] {
                let (z0, z1) = (&cl[i], &cl[(i + 1) % q]); let t1 = if i + 1 < q { z1.0 } else { z1.0 + PI };
                let en = |k: usize, t: f64| if k < 8 && k != 8 { Some(End { t: (t + PI) % PI, lab: k % 4, hi: k >= 4, q: fs[k] }) } else { None };
                match (z0.2.len() == 1, z1.2.len() == 1, en(z0.2[0], z0.1), en(z1.2[0], z1.0)) {
                    (true, true, Some(lo), Some(hi)) => {
                        // squares: |x1-x3|^2 = |x2-x4|^2 ; x1-x3 = lam(e) e / D, x2-x4 = mu(e) e' / D, lam, mu linear
                        let dv = |a: usize, b: usize, e: V2| { let (p, r) = (self.a(c[a]), self.a(c[b])); let (f, g) = (self.e(c[a]), self.e(c[b])); let de = d.at(e);
                            ((p.0 - r.0) * de + f.0 * ns[a].at(e) - g.0 * ns[b].at(e), (p.1 - r.1) * de + f.1 * ns[a].at(e) - g.1 * ns[b].at(e)) };
                        let lam = (dv(0, 2, (1, 0)).0, dv(0, 2, (0, 1)).1); let mu = (dv(1, 3, (1, 0)).1, -dv(1, 3, (0, 1)).0);
                        let mut sq = vec![];
                        for s in [1, -1] { let (a, b) = (lam.0 + s * mu.0, lam.1 + s * mu.1); if a == 0 && b == 0 { und.push(format!("squares not isolated in {:?}", c)); continue; }
                            // the root of a u + b w lies between two integer directions 1e-6 apart: both must be valid, or both not
                            let t = (-(a as f64)).atan2(b as f64); let dir = |t: f64| ((t.cos() * 536870912.0).round() as I, (t.sin() * 536870912.0).round() as I);
                            let (f, g) = (dir(t - 1e-6), dir(t + 1e-6)); let lf = |e: V2| ad(m(a, e.0), m(b, e.1)).signum(); if lf(f) * lf(g) >= 0 { und.push(format!("square not isolated in {:?}", c)); continue; }
                            match (Self::valid(&ns, d, &ord, f), Self::valid(&ns, d, &ord, g)) { (true, true) => { let mut t = t; while t < z0.1 { t += PI; } while t > z0.1 + PI { t -= PI; } if t < t1 { sq.push(t); } } (false, false) => {} _ => und.push(format!("square close to a passage in {:?}", c)) } }
                        sq.sort_by(|a, b| a.partial_cmp(b).unwrap());
                        arcs.push(Arc { cell: c, lo, hi, len: t1 - z0.1, sq });
                    }
                    _ => und.push(format!("interval with an unclear end in cell {:?}", c)),
                } } }
        } } } }
        Census { arcs, undecided: und }
    }
    /// corners in f64 at the angle t of the diagonal x1x3
    fn at(&self, c: &Cell, t: f64) -> [F2; 4] {
        let (ns, d) = self.forms(c); let dv = d.f(t); let mut r = [(0.0, 0.0); 4];
        for k in 0..4 { let s = ns[k].f(t) / dv; let (p, e) = (self.a(c[k]), self.e(c[k])); r[k] = (p.0 as f64 + s * e.0 as f64, p.1 as f64 + s * e.1 as f64); }
        r
    }
    /// sign of T_a * ds_a/dt at the angle t (T the vector field of the paper), over the corners a; None if they disagree
    fn orient(&self, c: &Cell, t: f64) -> Option<i64> {
        let x = self.at(c, t); let h = 1e-6; let (p, q) = (self.at(c, t - h), self.at(c, t + h));
        let u: Vec<F2> = (0..4).map(|k| { let e = self.e(c[k]); let l = ((e.0 * e.0 + e.1 * e.1) as f64).sqrt(); (e.0 as f64 / l, e.1 as f64 / l) }).collect();
        let dot = |a: F2, b: F2| a.0 * b.0 + a.1 * b.1; let sb = |a: F2, b: F2| (a.0 - b.0, a.1 - b.1);
        // dy[k][j]: derivative of |x_{k+1}-x_k|^2 in s_j
        let mut dy = [[0.0; 4]; 4];
        for k in 0..4 { let l = (k + 1) % 4; dy[k][l] += 2.0 * dot(sb(x[l], x[k]), u[l]); dy[k][k] -= 2.0 * dot(sb(x[l], x[k]), u[k]); }
        let g: Vec<Vec<f64>> = (0..3).map(|k| (0..4).map(|j| dy[k][j] - dy[k + 1][j]).collect()).collect();
        let mut s = 0i64; let mut tot = 0.0; let mut vals = vec![];
        for a in 0..4 { let cs: Vec<usize> = (0..4).filter(|&j| j != a).collect(); let z = |r: usize, k: usize| g[r][cs[k]];
            let dt = z(0, 0) * (z(1, 1) * z(2, 2) - z(1, 2) * z(2, 1)) - z(0, 1) * (z(1, 0) * z(2, 2) - z(1, 2) * z(2, 0)) + z(0, 2) * (z(1, 0) * z(2, 1) - z(1, 1) * z(2, 0));
            let ta = if a % 2 == 0 { dt } else { -dt }; let ds = dot(sb(q[a], p[a]), u[a]) / (2.0 * h); vals.push(ta * ds); tot += (ta * ds).abs(); }
        for v in vals { if v.abs() > 1e-3 * tot { let w = if v > 0.0 { 1 } else { -1 }; if s == 0 { s = w } else if s != w { return None; } } }
        Some(s)
    }
    /// the circles of rhombi: join the arcs, take the quotient by the rotation of the labels
    fn comps(&self, cs: &Census) -> Result<Vec<Comp>, String> {
        let n = self.n(); let ar = &cs.arcs;
        let mut at: HashMap<(Cell, usize, bool), Vec<(usize, bool)>> = HashMap::new(); // (cell, label, hi) -> (arc, upper end?)
        for (i, a) in ar.iter().enumerate() { at.entry((a.cell, a.lo.lab, a.lo.hi)).or_default().push((i, false)); at.entry((a.cell, a.hi.lab, a.hi.hi)).or_default().push((i, true)); }
        let cd = |a: f64, b: f64| { let d = (a - b).abs() % PI; d.min(PI - d) };
        let next = |i: usize, up: bool| -> Result<(usize, bool), String> {
            let en = if up { ar[i].hi } else { ar[i].lo }; let mut c = ar[i].cell; c[en.lab] = if en.hi { (c[en.lab] + 1) % n } else { (c[en.lab] + n - 1) % n };
            let cand: Vec<_> = at.get(&(c, en.lab, !en.hi)).map(|v| v.iter().filter(|&&(j, u)| cd(if u { ar[j].hi.t } else { ar[j].lo.t }, en.t) < 1e-7).cloned().collect()).unwrap_or_default();
            if cand.len() != 1 { return Err(format!("{} continuations at {:?} {:?}", cand.len(), ar[i].cell, en)); }
            let (j, u) = cand[0]; let e2 = if u { ar[j].hi } else { ar[j].lo };
            if !en.q.proportional(e2.q) { return Err(format!("forms not proportional at {:?}", c)); }
            Ok((j, u))
        };
        let rot = |i: usize, k: usize| -> Result<usize, String> { // the arc r^k(i)
            let c = ar[i].cell; let c2 = [c[k % 4], c[(1 + k) % 4], c[(2 + k) % 4], c[(3 + k) % 4]]; let md = ar[i].lo.t + 0.5 * ar[i].len + k as f64 * PI / 2.0;
            let f: Vec<usize> = (0..ar.len()).filter(|&j| ar[j].cell == c2 && cd(ar[j].lo.t + 0.5 * ar[j].len, md) < 1e-7).collect();
            if f.len() == 1 { Ok(f[0]) } else { Err(format!("rotated arc not found for {:?}", c)) } };
        let mut seen = vec![false; ar.len()]; let mut out = vec![];
        for s in 0..ar.len() { if seen[s] { continue; }
            let img: Vec<usize> = (0..4).map(|k| rot(s, k)).collect::<Result<_, _>>()?;
            let (mut i, mut up) = (s, true); let (mut path, mut deg, mut sq) = (vec![], 0i64, 0usize);
            loop {
                path.push((i, up)); sq += ar[i].sq.len(); for k in 0..4 { seen[rot(i, k)?] = true; }
                let en = if up { ar[i].hi } else { ar[i].lo }; let c = ar[i].cell[en.lab];
                if en.hi && c == n - 1 { deg += 1; } if !en.hi && c == 0 { deg -= 1; }
                let (j, u) = next(i, up)?; i = j; up = !u;
                if img.contains(&i) { if !up { return Err("came back the other way".into()); } break; }
            }
            let k0 = img.iter().position(|&x| x == i).unwrap() as i64; if (deg - k0).rem_euclid(4) != 0 { return Err(format!("degree {} but rotation {}", deg, k0)); }
            let mut g = 0i64;
            for &(i, up) in &path { for f in [0.31, 0.5, 0.77] { match self.orient(&ar[i].cell, ar[i].lo.t + f * ar[i].len) { None => return Err("orientation not consistent at a rhombus".into()),
                Some(w) => { let w = if up { w } else { -w }; if g == 0 { g = w } else if g != w { return Err("orientation not consistent along a circle".into()); } } } } }
            out.push(Comp { deg: deg * g, squares: sq, path, sgn: g });
        }
        Ok(out)
    }
}
fn report(p: &Poly, name: &str) -> Option<Vec<Comp>> {
    let cs = p.census();
    println!("{}: n = {}, simple = {}, area = {}/2, arcs = {}, undecided cells = {}", name, p.n(), p.simple(), p.area2(), cs.arcs.len(), cs.undecided.len());
    for s in cs.undecided.iter().take(3) { println!("   {}", s); }
    if !cs.undecided.is_empty() { return None; }
    match p.comps(&cs) { Ok(c) => { for k in &c { println!("   circle: degree {}, squares {}, pieces {}", k.deg, k.squares, k.path.len()); } println!("   sum of degrees {}", c.iter().map(|k| k.deg).sum::<i64>()); Some(c) }
        Err(e) => { println!("   {}", e); None } }
}
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn r(&mut self, a: I, b: I) -> I { a + (self.next() >> 11) as I % (b - a + 1) } }
fn smooth(seed: u64, n: usize, r0: f64, af: f64) -> Poly {
    let mut g = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1); for _ in 0..8 { g.next(); }
    let mut f = |a: f64, b: f64| a + (b - a) * (g.next() >> 11) as f64 / (1u64 << 53) as f64;
    let am = [0.0, 0.10, 0.22, 0.16, 0.08, 0.04]; let c: Vec<F2> = (0..6).map(|k| (af * am[k] * f(0.3, 1.0), f(0.0, 2.0 * PI))).collect(); let bend = f(0.0, 0.5); let ph = f(0.0, 2.0 * PI);
    Poly { v: (0..n).map(|k| { let t = 2.0 * PI * k as f64 / n as f64; let r = 1.0 + (1..6).map(|j| c[j].0 * (j as f64 * t + c[j].1).cos()).sum::<f64>();
        let (x, y) = (1.25 * r * t.cos(), 0.85 * r * t.sin()); let y = y + bend * x * x; let (x, y) = (x * ph.cos() - y * ph.sin(), x * ph.sin() + y * ph.cos()); ((r0 * x).round() as I, (r0 * y).round() as I) }).collect() }
}
/// m members of a circle, equally spaced in the total variation of the angle
fn members(p: &Poly, cs: &Census, k: &Comp, m: usize) -> Vec<[F2; 4]> {
    let tot: f64 = k.path.iter().map(|&(i, _)| cs.arcs[i].len).sum(); let mut out = vec![]; let mut acc = 0.0; let mut next = 0.5 * tot / m as f64;
    for &(i, up) in &k.path { let a = &cs.arcs[i]; while next < acc + a.len { let u = next - acc; out.push(p.at(&a.cell, if up { a.lo.t + u } else { a.lo.t + a.len - u })); next += tot / m as f64; } acc += a.len; }
    out
}
fn pts(v: &[F2], s: f64) -> String { v.iter().map(|q| format!("({:.3},{:.3})", q.0 * s, q.1 * s)).collect::<Vec<_>>().join("--") + "--cycle" }
fn outline(p: &Poly) -> Vec<F2> { p.v.iter().map(|q| (q.0 as f64, q.1 as f64)).collect() }
const HEAD: &str = "\\documentclass[tikz,border=4pt]{standalone}\\definecolor{squareC}{HTML}{D1342F}\\definecolor{discC}{HTML}{2A7DE1}\\definecolor{famC}{HTML}{7A3DB8}\\begin{document}\n";
fn sheet(from: u64, cnt: u64, n: usize, af: f64, minc: usize, want: usize) {
    let mut s = String::from(HEAD); s += "\\begin{tikzpicture}\n"; let mut q = 0;
    for seed in from..from + cnt { let p = smooth(seed, n, 1000.0, af); if !p.simple() || p.area2() < 0 { continue; } let cs = p.census(); if !cs.undecided.is_empty() { eprintln!("{} {}", seed, cs.undecided[0]); continue; }
        let c = match p.comps(&cs) { Ok(c) => c, Err(e) => { eprintln!("{} {}", seed, e); continue; } }; if c.len() < minc { continue; } if q >= want { break; }
        writeln!(s, "\\begin{{scope}}[shift={{({},{})}}]", (q % 5) as f64 * 4.2, -((q / 5) as f64) * 4.2).unwrap(); q += 1;
        for k in &c { let col = if k.deg == 1 { "famC" } else { "discC" }; for r in members(&p, &cs, k, 26) { writeln!(s, "\\draw[{}!45,line width=.3pt]{};", col, pts(&r, 0.0013)).unwrap(); }
            for &(i, _) in &k.path { for &t in &cs.arcs[i].sq { writeln!(s, "\\draw[squareC,line width=.6pt]{};", pts(&p.at(&cs.arcs[i].cell, t), 0.0013)).unwrap(); } } }
        writeln!(s, "\\draw[line width=1pt]{};\\node at (0,-2){{\\tiny {}: {}}};\\end{{scope}}", pts(&outline(&p), 0.0013), seed, c.iter().map(|k| format!("{}/{}", k.deg, k.squares)).collect::<Vec<_>>().join(" ")).unwrap(); }
    s += "\\end{tikzpicture}\\end{document}\n"; print!("{}", s);
}
/// parameter (edge + s) of the corners of the arc's rhombus at the angle t
fn params(p: &Poly, c: &Cell, t: f64) -> [f64; 4] { let (ns, d) = p.forms(c); let mut r = [0.0; 4]; for k in 0..4 { r[k] = c[k] as f64 + ns[k].f(t) / d.f(t); } r }
fn dist2(a: F2, b: F2) -> f64 { (a.0 - b.0).powi(2) + (a.1 - b.1).powi(2) }
fn g3(x: &[F2; 4]) -> f64 { dist2(x[0], x[2]) - dist2(x[1], x[3]) }
fn side(x: &[F2; 4]) -> f64 { dist2(x[0], x[1]).sqrt() }
/// a rhombus with a corner at z: (circle, corners starting at z, sign, end of the longer diagonal?)
struct AtZ { comp: usize, x: [F2; 4], sign: i64, long: bool }
/// all rhombi with a corner at the point z of edge e with rational parameter a/b, and for every circle the sum of eps_z(Q).
/// The equation b N_k = a D is a quadratic form; its discriminant is exact, its roots must keep a distance from the interval ends.
fn at_point(p: &Poly, cs: &Census, cm: &[Comp], e: usize, a: I, b: I) -> Option<(Vec<AtZ>, Vec<i64>)> {
    let n = p.n() as f64; let pz = e as f64 + a as f64 / b as f64; let mut out = vec![]; let mut eps = vec![];
    for (ci, k) in cm.iter().enumerate() { let mut es = 0;
        for &(i, up) in &k.path { let ar = &cs.arcs[i]; let dir = if up { k.sgn } else { -k.sgn }; let (ns, d) = p.forms(&ar.cell);
            for &t in &ar.sq { let q = params(p, &ar.cell, t); let first = (0..4).min_by(|&x, &y| (q[x] - pz).rem_euclid(n).partial_cmp(&(q[y] - pz).rem_euclid(n)).unwrap()).unwrap();
                let dg = g3(&p.at(&ar.cell, t + 1e-6)) - g3(&p.at(&ar.cell, t - 1e-6)); es += (if dg > 0.0 { 1 } else { -1 }) * dir * (if first % 2 == 0 { 1 } else { -1 }); }
            for l in 0..4 { if ar.cell[l] != e { continue; }
                let f = Qf(b * ns[l].0 - a * d.0, b * ns[l].1 - a * d.1, b * ns[l].2 - a * d.2);
                for t in f.roots()? { let mut t = t; while t < ar.lo.t { t += PI; } while t > ar.lo.t + PI { t -= PI; }
                    let (u, v) = (t - ar.lo.t, ar.lo.t + ar.len - t); if u.abs() < 1e-7 || v.abs() < 1e-7 || PI - u < 1e-7 { return None; }
                    if v > 0.0 { let x = p.at(&ar.cell, t); let ds = params(p, &ar.cell, t + 1e-7)[l] - params(p, &ar.cell, t - 1e-7)[l]; let g = g3(&x) * if l % 2 == 0 { 1.0 } else { -1.0 };
                        out.push(AtZ { comp: ci, x: [x[l], x[(l + 1) % 4], x[(l + 2) % 4], x[(l + 3) % 4]], sign: dir * if ds > 0.0 { 1 } else { -1 }, long: g > 0.0 }); } } } }
        eps.push(es); }
    Some((out, eps))
}
/// check Theorem C (the count by the type of the corner) on random polygons; returns the number of checked pairs (circle, point)
fn check_theorem_c(seed: u64, n: usize, tries: usize) -> usize {
    let mut g = Rng(seed); let mut cnt = 0;
    for _ in 0..tries { let v: Vec<V2> = (0..n).map(|k| { let t = 2.0 * PI * (k as f64 + 0.0008 * g.r(-400, 400) as f64) / n as f64; let r = g.r(18, 100) as f64; ((r * t.cos()).round() as I, (r * t.sin()).round() as I) }).collect();
        let p = Poly { v }; if !p.simple() || p.area2() <= 0 { continue; } let cs = p.census(); if !cs.undecided.is_empty() { continue; } let cm = match p.comps(&cs) { Ok(c) => c, _ => continue };
        for e in 0..n { if let Some((r, eps)) = at_point(&p, &cs, &cm, e, 37, 101) { for (ci, k) in cm.iter().enumerate() {
            let s = |l: bool| r.iter().filter(|q| q.comp == ci && q.long == l).map(|q| q.sign).sum::<i64>();
            assert_eq!(2 * s(true), k.deg - eps[ci]); assert_eq!(2 * s(false), k.deg + eps[ci]); cnt += 1; } } } }
    cnt
}
fn dots(x: &[F2], s: f64, col: &str, r: f64) -> String { x.iter().map(|q| format!("\\fill[{}]({:.3},{:.3}) circle ({}pt);", col, q.0 * s, q.1 * s, r)).collect() }
fn decide(p: &Poly) -> (Census, Vec<Comp>) { assert!(p.simple() && p.area2() > 0); let cs = p.census(); assert!(cs.undecided.is_empty(), "{}", cs.undecided[0]); let c = p.comps(&cs).unwrap(); assert!(c.iter().map(|k| k.deg).sum::<i64>() == 1); (cs, c) }
fn turned(p: &Poly, a: f64) -> Poly { Poly { v: p.v.iter().map(|q| { let (x, y) = (q.0 as f64, q.1 as f64); ((x * a.cos() - y * a.sin()).round() as I, (x * a.sin() + y * a.cos()).round() as I) }).collect() } }
/// Figure 1 as TikZ and as SVG
fn fig1(dir: &str) {
    let p = (0..20).map(|j| turned(&smooth(22, 44, 1000.0, 1.0), -0.55 + 0.01 * j as f64)).find(|p| p.census().undecided.is_empty()).unwrap(); let (cs, c) = decide(&p); assert!(c.len() == 1 && c[0].deg == 1 && c[0].squares == 1);
    println!("fig1: 44-gon, one circle of rhombi, degree 1, one square"); let mem = members(&p, &cs, &c[0], 40); let hi = mem[31];
    let sq: Vec<[F2; 4]> = c[0].path.iter().flat_map(|&(i, _)| cs.arcs[i].sq.iter().map(move |&t| (i, t))).map(|(i, t)| p.at(&cs.arcs[i].cell, t)).collect();
    let s = 0.0031; let mut o = String::new();
    for r in &mem { writeln!(o, "\\draw[famC!45,line width=.3pt]{};", pts(r, s)).unwrap(); }
    writeln!(o, "\\draw[line width=1.3pt,line join=round]{};", pts(&outline(&p), s)).unwrap();
    for (r, col) in [(&hi, "famC"), (&sq[0], "squareC")] { writeln!(o, "\\draw[{},line width=1.1pt,line join=round]{};{}", col, pts(r, s), dots(&r[..], s, col, 1.7)).unwrap(); }
    std::fs::write(format!("{}/fig1.tex", dir), o).unwrap();
    // SVG, viewBox 472 x 412
    let v = outline(&p); let all: Vec<F2> = v.iter().cloned().chain(mem.iter().flat_map(|r| r.to_vec())).collect();
    let (x0, x1) = all.iter().fold((1e9, -1e9), |a: F2, q| (a.0.min(q.0), a.1.max(q.0))); let (y0, y1) = all.iter().fold((1e9, -1e9), |a: F2, q| (a.0.min(q.1), a.1.max(q.1)));
    let k = (440.0 / (x1 - x0)).min(380.0 / (y1 - y0)); let tr = |q: &F2| format!("{:.2},{:.2}", 236.0 + k * (q.0 - 0.5 * (x0 + x1)), 206.0 - k * (q.1 - 0.5 * (y0 + y1))); let pl = |r: &[F2]| r.iter().map(|q| tr(q)).collect::<Vec<_>>().join(" ");
    let mut w = String::from("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 472 412\" width=\"472\" height=\"412\" role=\"img\" aria-label=\"A closed curve and members of a family of inscribed rhombi that covers its interior; one rhombus is highlighted, and the inscribed square of the family is red\">\n<rect width=\"472\" height=\"412\" fill=\"#ffffff\"/>\n<g fill=\"none\" stroke=\"#7A3DB8\" stroke-opacity=\"0.4\" stroke-width=\"0.7\">\n");
    for r in &mem { writeln!(w, "<polygon points=\"{}\"/>", pl(r)).unwrap(); }
    writeln!(w, "</g>\n<polygon points=\"{}\" fill=\"none\" stroke=\"#111111\" stroke-width=\"2.4\" stroke-linejoin=\"round\"/>", pl(&v)).unwrap();
    for (r, col) in [(&hi, "#7A3DB8"), (&sq[0], "#D1342F")] { writeln!(w, "<polygon points=\"{}\" fill=\"none\" stroke=\"{}\" stroke-width=\"2\" stroke-linejoin=\"round\"/>", pl(r), col).unwrap();
        for q in r.iter() { let z = tr(q); let (a, b) = z.split_once(',').unwrap(); writeln!(w, "<circle cx=\"{}\" cy=\"{}\" r=\"3.4\" fill=\"{}\"/>", a, b, col).unwrap(); } }
    w += "</svg>\n"; std::fs::write(format!("{}/readme-figure.svg", dir), w).unwrap();
}
/// Figure 2: a polygon with three circles of rhombi, and the circles over the direction of the diagonals (mod 90 degrees)
fn fig2(dir: &str) {
    let p = smooth(58, 13, 1000.0, 2.6); let (cs, c) = decide(&p); println!("fig2: 13-gon {:?}", p.v);
    for k in &c { println!("   degree {}, squares {}", k.deg, k.squares); }
    let mut o = String::new(); let mut r = String::new(); let s = 0.0022;
    let col = |k: &Comp| if k.deg == 1 { "famC" } else if k.squares > 0 { "discC" } else { "thirdC" };
    let mut lo = 1e9f64; let mut hi = 0f64;
    for k in &c { for m in members(&p, &cs, k, 300) { lo = lo.min(side(&m)); hi = hi.max(side(&m)); } }
    println!("   sides from {:.1} to {:.1}", lo, hi); let ys = |a: f64| 5.2 * (a - 850.0) / 900.0; let xs = |t: f64| 7.2 * t / (PI / 2.0); let cut = 5.0 * PI / 180.0;
    for k in &c { let m = members(&p, &cs, k, 60); let j = if k.deg == 1 { 6 } else { 12 }; writeln!(o, "\\draw[{},line width=1pt,line join=round]{};{}", col(k), pts(&m[j], s), dots(&m[j], s, col(k), 1.4)).unwrap();
        let mut last: Option<F2> = None; let mut line = String::new();
        for &(i, up) in &k.path { let a = &cs.arcs[i]; let m = ((a.len / 0.02).ceil() as usize).max(2); for q in 0..=m { let f = q as f64 / m as f64; let f = if up { f } else { 1.0 - f }; let f = 1e-9 + f * (1.0 - 2e-9); let t = a.lo.t + f * a.len;
            let h = PI / 2.0; let th = (t - cut).rem_euclid(h); let y = side(&p.at(&a.cell, t)); 
            if let Some(l) = last { if (th - l.0).abs() > h / 2.0 { let e = if th < l.0 { h } else { 0.0 }; write!(line, "--({:.3},{:.3});\n\\draw[{},line width=1pt]({:.3},{:.3})", xs(e), ys(0.5 * (y + l.1)), col(k), xs(h - e), ys(0.5 * (y + l.1))).unwrap(); } }
            write!(line, "{}({:.3},{:.3})", if last.is_none() { "" } else { "--" }, xs(th), ys(y)).unwrap(); last = Some((th, y)); } }
        writeln!(r, "\\draw[{},line width=1pt]{};", col(k), line).unwrap();
        for &(i, _) in &k.path { for &t in &cs.arcs[i].sq { writeln!(r, "\\fill[squareC]({:.3},{:.3}) circle (1.8pt);", xs((t - cut).rem_euclid(PI / 2.0)), ys(side(&p.at(&cs.arcs[i].cell, t)))).unwrap(); } } }
    writeln!(o, "\\draw[line width=1.3pt,line join=round]{};", pts(&outline(&p), s)).unwrap();
    std::fs::write(format!("{}/fig2a.tex", dir), o).unwrap(); std::fs::write(format!("{}/fig2b.tex", dir), r).unwrap();
}
/// the rhombi of the circle of degree one with a corner at one point z of the polygon of Figure 2
fn fig_point(dir: &str) {
    let p = smooth(58, 13, 1000.0, 2.6); let (cs, c) = decide(&p); let (r, eps) = at_point(&p, &cs, &c, 7, 23, 101).unwrap(); let k = c.iter().position(|k| k.deg == 1).unwrap();
    let s = 0.0022; let mut o = String::new();
    println!("point z on edge 7 at 23/101, circle of degree 1: {} eps {}", r.iter().filter(|q| q.comp == k).map(|q| format!("[{:+} {}]", q.sign, if q.long { "long" } else { "short" })).collect::<Vec<_>>().join(" "), eps[k]);
    println!("   other circles: {}", r.iter().filter(|q| q.comp != k).map(|q| format!("[circle {} {:+} {}]", q.comp, q.sign, if q.long { "long" } else { "short" })).collect::<Vec<_>>().join(" "));
    writeln!(o, "\\draw[line width=1.3pt,line join=round]{};", pts(&outline(&p), s)).unwrap();
    for q in r.iter().filter(|q| q.comp == k) { let col = if q.sign > 0 { "famC" } else { "thirdC" }; let m = ((q.x[0].0 + q.x[2].0) / 2.0 * s, (q.x[0].1 + q.x[2].1) / 2.0 * s);
        writeln!(o, "\\draw[{},line width=1pt,line join=round,{}]{};{}\n\\draw[{},line width=.8pt,densely dotted]({:.3},{:.3})--({:.3},{:.3});% {} centre ({:.3},{:.3})", col, if q.sign > 0 { "solid" } else { "densely dashed" }, pts(&q.x, s), dots(&q.x[1..], s, col, 1.4), col, q.x[0].0 * s, q.x[0].1 * s, q.x[2].0 * s, q.x[2].1 * s, if q.long { "long" } else { "short" }, m.0, m.1).unwrap(); }
    let z = r[0].x[0]; writeln!(o, "\\fill({:.3},{:.3}) circle (2.4pt) node[right=2pt]{{$z$}};", z.0 * s, z.1 * s).unwrap();
    std::fs::write(format!("{}/fig_point.tex", dir), o).unwrap();
}
fn wind(c: F2, poly: &[F2]) -> i64 { let mut a = 0.0; for i in 0..poly.len() { let (p, q) = (poly[i], poly[(i + 1) % poly.len()]); let (u, v) = ((p.0 - c.0, p.1 - c.1), (q.0 - c.0, q.1 - c.1)); a += (u.0 * v.1 - u.1 * v.0).atan2(u.0 * v.0 + u.1 * v.1); } (a / (2.0 * PI)).round() as i64 }
/// the arc from x_a to x_{a+1} followed by the side back
fn lobe(p: &Poly, q: &[f64; 4], x: &[F2; 4], a: usize) -> Vec<F2> { let n = p.n(); let (u, mut v) = (q[a], q[(a + 1) % 4]); if v < u { v += n as f64; } let mut r = vec![x[a]]; let mut k = u.floor() as usize + 1; while (k as f64) < v { let w = p.a(k); r.push((w.0 as f64, w.1 as f64)); k += 1; } r.push(x[(a + 1) % 4]); r }
/// an interior point and the four arcs of one rhombus of the circle of degree one of Figure 2
fn fig_wind(dir: &str) {
    let p = smooth(58, 13, 1000.0, 2.6); let (cs, c) = decide(&p); let k = c.iter().find(|k| k.deg == 1).unwrap(); let s = 0.0022; let c0 = (-820.0, 760.0);
    let (i, _) = k.path[k.path.len() / 5]; let a = &cs.arcs[i]; let t = a.lo.t + 0.5 * a.len; let (x, q) = (p.at(&a.cell, t), params(&p, &a.cell, t)); let mut o = String::new();
    let l: Vec<Vec<F2>> = (0..4).map(|j| lobe(&p, &q, &x, j)).collect(); let w: Vec<i64> = l.iter().map(|z| wind(c0, z)).collect(); println!("winding numbers about c: arcs {:?}, rhombus {}, curve {}", w, wind(c0, &x), wind(c0, &outline(&p)));
    for j in 0..4 { writeln!(o, "\\fill[{}]{};", if w[j] != 0 { "discC!22" } else { "black!7" }, pts(&l[j], s)).unwrap(); }
    writeln!(o, "\\draw[line width=1.3pt,line join=round]{};\\draw[famC,line width=1.1pt,line join=round]{};{}", pts(&outline(&p), s), pts(&x, s), dots(&x, s, "famC", 1.7)).unwrap();
    for j in 0..4 { writeln!(o, "% x_{} at ({:.3},{:.3})", j + 1, x[j].0 * s, x[j].1 * s).unwrap(); }
    writeln!(o, "\\fill({:.3},{:.3}) circle (1.8pt) node[right]{{$c$}};", c0.0 * s, c0.1 * s).unwrap(); std::fs::write(format!("{}/fig_wind.tex", dir), o).unwrap();
}
/// the acute triangle: circle of rhombi with its three squares
fn fig_tri(dir: &str) {
    let p = Poly { v: vec![(0, 0), (14, 0), (5, 12)] }; let (cs, c) = decide(&p); let s = 0.4; let mut o = String::new(); let mut lo = 1e9f64; let mut hi = 0f64;
    for r in members(&p, &cs, &c[0], 24) { writeln!(o, "\\draw[famC!50,line width=.3pt]{};", pts(&r, s)).unwrap(); } for r in members(&p, &cs, &c[0], 3000) { lo = lo.min(side(&r)); hi = hi.max(side(&r)); }
    println!("triangle: sides from {:.5} to {:.5} (expected {:.5}, {:.5})", lo, hi, 840.0 / 131.0, 210.0 / 29.0);
    for &(i, _) in &c[0].path { for &t in &cs.arcs[i].sq { let x = p.at(&cs.arcs[i].cell, t); println!("   square of side {:.5}", side(&x)); writeln!(o, "\\draw[squareC,line width=1pt,line join=round]{};{}", pts(&x, s), dots(&x, s, "squareC", 1.4)).unwrap(); } }
    writeln!(o, "\\draw[line width=1.3pt,line join=round]{};", pts(&outline(&p), s)).unwrap(); std::fs::write(format!("{}/fig_tri.tex", dir), o).unwrap();
}
/// Koch-type refinement: every edge is replaced by four edges with a bump whose place and height vary
fn refine(p: &Poly, g: &mut Rng) -> Poly {
    let mut v = vec![]; for i in 0..p.n() { let (a, e) = (p.a(i), p.e(i)); let (ax, ay, ex, ey) = (a.0 as f64, a.1 as f64, e.0 as f64, e.1 as f64); let mut f = |lo: f64, hi: f64| lo + (hi - lo) * g.r(0, 10000) as f64 / 10000.0;
        let (s, m, t, h) = (f(0.26, 0.32), f(0.44, 0.56), f(0.68, 0.74), f(0.15, 0.24) * if i % 2 == 0 { 1.0 } else { -1.0 }); let (d1, d2) = (f(-0.03, 0.03), f(-0.03, 0.03));
        for (q, k) in [(0.0, 0.0), (s, d1), (m, h), (t, d2)] { v.push(((ax + q * ex + k * ey).round() as I, (ay + q * ey - k * ex).round() as I)); } }
    Poly { v }
}
/// three successive polygons; on each a rhombus of a circle of odd degree with the same point c on a diagonal
fn fig_limit(dir: &str) {
    let mut g = Rng(20261); for _ in 0..5 { g.next(); }
    let mut p = Poly { v: vec![(-1500, -870), (310, -1190), (1610, -430), (1190, 920), (-190, 640), (-1370, 1130)] }; let c0 = (-790.0, 310.0); let s = 0.00145; let mut old: Option<[F2; 4]> = None;
    for stage in 0..3 { if stage > 0 { p = loop { let q = refine(&p, &mut g); if !q.simple() { continue; } let u = q.census().undecided; if u.is_empty() { break q; } println!("   stage {} refinement not decided in {} cells, next one: {}", stage, u.len(), u[0]); }; }
        let (cs, cm) = decide(&p); let mut best: Option<(f64, [F2; 4])> = None; let mut num = 0;
        for k in cm.iter().filter(|k| k.deg % 2 != 0) { for &(i, _) in &k.path { let a = &cs.arcs[i]; for (l0, l2) in [(0, 2), (1, 3)] {
            let f = |t: f64| { let x = p.at(&a.cell, t); (x[l2].0 - x[l0].0) * (c0.1 - x[l0].1) - (x[l2].1 - x[l0].1) * (c0.0 - x[l0].0) }; let m = 40; let at = |j: usize| a.lo.t + a.len * (1e-9 + (1.0 - 2e-9) * j as f64 / m as f64);
            for j in 0..m { let (mut u, mut v) = (at(j), at(j + 1)); if f(u) * f(v) > 0.0 { continue; } for _ in 0..60 { let w = 0.5 * (u + v); if f(u) * f(w) <= 0.0 { v = w } else { u = w } }
                let x = p.at(&a.cell, u); if (x[l0].0 - c0.0) * (x[l2].0 - c0.0) + (x[l0].1 - c0.1) * (x[l2].1 - c0.1) > 0.0 { continue; } num += 1; let x = [x[l0], x[(l0 + 1) % 4], x[l2], x[(l0 + 3) % 4]];
                let d = match old { None => -side(&x), Some(o) => (0..4).map(|r| (0..4).map(|q| dist2(x[(q + r) % 4], o[q])).sum::<f64>()).fold(1e30, f64::min) }; if best.map_or(true, |b| d < b.0) { best = Some((d, x)); } } } } }
        let x = best.unwrap().1; old = Some(x); println!("limit figure, stage {}: {} vertices, circles {}, rhombi with c on a diagonal on circles of odd degree {}, side {:.1}", stage, p.n(), cm.iter().map(|k| format!("{}:{}", k.deg, k.squares)).collect::<Vec<_>>().join(" "), num, side(&x));
        let mut o = String::new(); writeln!(o, "\\draw[line width={}pt,line join=round]{};\\draw[famC,line width=1.1pt,line join=round]{};{}", [1.3, 1.1, 0.9][stage], pts(&outline(&p), s), pts(&x, s), dots(&x, s, "famC", 1.5)).unwrap();
        writeln!(o, "\\draw[famC,line width=.8pt,densely dotted]({:.3},{:.3})--({:.3},{:.3});\\fill({:.3},{:.3}) circle (1.7pt) node[above]{{$c$}};", x[0].0 * s, x[0].1 * s, x[2].0 * s, x[2].1 * s, c0.0 * s, c0.1 * s).unwrap(); std::fs::write(format!("{}/fig_limit{}.tex", dir, stage), o).unwrap(); }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(|s| s.as_str()) {
        Some("check") => {
            // known answers: the triangle of the paper has one circle of degree 1 with three squares
            let c = report(&Poly { v: vec![(0, 0), (14, 0), (5, 12)] }, "triangle").expect("triangle undecided");
            assert!(c.len() == 1 && c[0].deg == 1 && c[0].squares == 3);
            // an obtuse triangle: one square
            let c = report(&Poly { v: vec![(0, 0), (20, 0), (3, 5)] }, "obtuse triangle").expect("undecided");
            assert!(c.iter().map(|k| k.deg).sum::<i64>() == 1 && c.iter().map(|k| k.squares).sum::<usize>() == 1);
            // negative: a rectangle has a two-parameter family and must not be decided
            assert!(report(&Poly { v: vec![(0, 0), (6, 0), (6, 2), (0, 2)] }, "rectangle").is_none());
            println!("Theorem C checked at {} pairs (circle, point)", check_theorem_c(7, 8, 120));
            println!("checks passed");
        }
        Some("search") => {
            let mut g = Rng(a[2].parse().unwrap()); let n: usize = a[3].parse().unwrap(); let tries: usize = a[4].parse().unwrap(); let mut hist: HashMap<String, usize> = HashMap::new();
            for _ in 0..tries {
                // star-shaped polygon with random radii
                let v: Vec<V2> = (0..n).map(|k| { let t = 2.0 * PI * (k as f64 + 0.0008 * g.r(-400, 400) as f64) / n as f64; let r = g.r(18, 100) as f64; ((r * t.cos()).round() as I, (r * t.sin()).round() as I) }).collect();
                let p = Poly { v: v.clone() }; if !p.simple() || p.area2() <= 0 { continue; }
                let cs = p.census(); if !cs.undecided.is_empty() { *hist.entry("undecided".into()).or_default() += 1; continue; }
                match p.comps(&cs) { Err(e) => { *hist.entry(format!("error {}", &e[..20])).or_default() += 1; }
                    Ok(c) => { let s: i64 = c.iter().map(|k| k.deg).sum(); assert!(s == 1, "sum {} {:?}", s, v); for k in &c { assert!((k.deg - k.squares as i64) % 2 == 0); }
                        let mut d: Vec<String> = c.iter().map(|k| format!("{}:{}", k.deg, k.squares)).collect(); d.sort(); let key = d.join(" ");
                        let e = hist.entry(key.clone()).or_default(); *e += 1; if c.len() >= 3 || c.iter().any(|k| k.deg != 0 && k.deg != 1) { if *e <= 2 { println!("{}   {:?}", key, v); } } } }
            }
            let mut h: Vec<_> = hist.into_iter().collect(); h.sort_by_key(|x| std::cmp::Reverse(x.1)); for (k, c) in h { println!("{:6} {}", c, k); }
        }
        Some("sheet") => sheet(a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap(), a[6].parse().unwrap(), a[7].parse().unwrap()),
        Some("limit") => fig_limit(&a[2]),
        Some("draw") => { let d = &a[2]; fig1(d); fig2(d); fig_point(d); fig_wind(d); fig_tri(d); }
        _ => println!("usage: rhombi_figs check | search SEED N TRIES | draw OUTDIR | limit OUTDIR"),
    }
}
