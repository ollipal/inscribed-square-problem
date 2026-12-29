// figures.rs -- figures of "Inscribed squares can be small".  Build: rustc -O figures.rs ; run: ./figures CURVEFILE OUTDIR
// Everything drawn on a polygon is computed in exact rational arithmetic (i128 fractions, overflow checked by the
// debug assertions switched on below); decimals appear only when a coordinate is printed.  The only irrational points are the
// corners of the square on the unit circle in the annulus figure; they are printed from f64.
use std::fmt::Write as _;
use std::ops::{Add, Div, Mul, Neg, Sub};
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Q(i128, i128);
fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
impl Q {
    fn new(a: i128, b: i128) -> Q { assert!(b != 0); let g = gcd(a, b).max(1); let s = if b < 0 { -1 } else { 1 }; Q(s * a / g, s * b / g) }
    fn i(a: i128) -> Q { Q(a, 1) }
    fn f(self) -> f64 { self.0 as f64 / self.1 as f64 }
    fn zero(self) -> bool { self.0 == 0 }
}
fn mul(a: i128, b: i128) -> i128 { a.checked_mul(b).expect("overflow") }
impl Add for Q { type Output = Q; fn add(self, o: Q) -> Q { Q::new(mul(self.0, o.1).checked_add(mul(o.0, self.1)).unwrap(), mul(self.1, o.1)) } }
impl Neg for Q { type Output = Q; fn neg(self) -> Q { Q(-self.0, self.1) } }
impl Sub for Q { type Output = Q; fn sub(self, o: Q) -> Q { self + (-o) } }
impl Mul for Q { type Output = Q; fn mul(self, o: Q) -> Q { Q::new(mul(self.0, o.0), mul(self.1, o.1)) } }
impl Div for Q { type Output = Q; fn div(self, o: Q) -> Q { Q::new(mul(self.0, o.1), mul(self.1, o.0)) } }
impl PartialOrd for Q { fn partial_cmp(&self, o: &Q) -> Option<std::cmp::Ordering> { mul(self.0, o.1).partial_cmp(&mul(o.0, self.1)) } }

type P = (i128, i128);
fn verts(m: i128) -> Vec<P> {
    vec![(m, 1), (14, 1), (14, 14), (1, 14), (1, m - 9), (-m - 3, m - 9), (-m - 3, 1), (-14, 1), (-14, -2), (-m + 7, -2),
         (-m + 7, -m + 10), (3, -m + 10), (3, -13), (10, -13), (10, -m + 1), (m, -m + 1)]
}
/// side i: (horizontal?, constant, lo, hi)
fn side(m: i128, i: usize) -> (bool, i128, i128, i128) {
    let v = verts(m); let (a, b) = (v[i], v[(i + 1) % 16]);
    if a.1 == b.1 { (true, a.1, a.0.min(b.0), a.0.max(b.0)) } else { assert!(a.0 == b.0); (false, a.0, a.1.min(b.1), a.1.max(b.1)) }
}
fn on(m: i128, p: P) -> bool { (0..16).any(|i| { let (h, c, lo, hi) = side(m, i); if h { p.1 == c && lo <= p.0 && p.0 <= hi } else { p.0 == c && lo <= p.1 && p.1 <= hi } }) }
fn inscribed(m: i128, a: P, b: P) -> Option<[P; 4]> {
    let v = (b.0 - a.0, b.1 - a.1); let c = (b.0 - v.1, b.1 + v.0); let d = (a.0 - v.1, a.1 + v.0);
    if v != (0, 0) && on(m, a) && on(m, b) && on(m, c) && on(m, d) { Some([a, b, c, d]) } else { None }
}
// unknowns (a1,a2,v1,v2); corners A, B = A+v, C = B+Uv, D = A+Uv ; coefficient rows of the coordinates
fn coef(k: usize, x: bool) -> [i128; 4] {
    match (k, x) { (0, true) => [1, 0, 0, 0], (0, false) => [0, 1, 0, 0], (1, true) => [1, 0, 1, 0], (1, false) => [0, 1, 0, 1],
        (2, true) => [1, 0, 1, -1], (2, false) => [0, 1, 1, 1], (3, true) => [1, 0, 0, -1], _ => [0, 1, 1, 0] }
}
/// all positions of corner D when A, B, C lie on the closed sides ia, ib, ic of Q(m): a segment (exact), if any
fn fourth(m: i128, s: [usize; 3]) -> Option<[(Q, Q); 2]> {
    let mut a: Vec<[Q; 5]> = vec![];
    for k in 0..3 { let (h, c, _, _) = side(m, s[k]); let r = coef(k, !h); a.push([Q::i(r[0]), Q::i(r[1]), Q::i(r[2]), Q::i(r[3]), Q::i(c)]); }
    let mut piv = vec![]; let mut r = 0;
    for c in 0..4 { if r == 3 { break; } if let Some(p) = (r..3).find(|&p| !a[p][c].zero()) { a.swap(r, p); let d = a[r][c]; for j in 0..5 { a[r][j] = a[r][j] / d; }
        for q in 0..3 { if q != r { let f = a[q][c]; for j in 0..5 { a[q][j] = a[q][j] - f * a[r][j]; } } } piv.push(c); r += 1; } }
    if r < 3 { if (r..3).any(|q| !a[q][4].zero()) { return None; } panic!("two-parameter family {:?}", s); }
    let free = (0..4).find(|c| !piv.contains(c)).unwrap();
    let mut p0 = [Q::i(0); 4]; let mut dir = [Q::i(0); 4]; dir[free] = Q::i(1);
    for (i, &c) in piv.iter().enumerate() { p0[c] = a[i][4]; dir[c] = -a[i][free]; }
    let ev = |k: usize, x: bool| { let r = coef(k, x); let mut u = Q::i(0); let mut w = Q::i(0); for j in 0..4 { u = u + Q::i(r[j]) * p0[j]; w = w + Q::i(r[j]) * dir[j]; } (u, w) };
    let (mut lo, mut hi) = (Q::i(-1_000_000_000), Q::i(1_000_000_000));
    for k in 0..3 { let (h, _, l, u) = side(m, s[k]); let (c0, c1) = ev(k, h);
        if c1.zero() { if c0 < Q::i(l) || c0 > Q::i(u) { return None; } } else { let (mut p, mut q) = ((Q::i(l) - c0) / c1, (Q::i(u) - c0) / c1); if p > q { std::mem::swap(&mut p, &mut q); } if p > lo { lo = p; } if q < hi { hi = q; } } }
    if lo > hi { return None; }
    let (x, y) = (ev(3, true), ev(3, false)); let at = |t: Q| (x.0 + x.1 * t, y.0 + y.1 * t);
    Some([at(lo), at(hi)])
}
/// does the segment pq meet the closed side i?
fn meets(m: i128, i: usize, g: &[(Q, Q); 2]) -> bool {
    let (h, c, l, u) = side(m, i); let sw = |p: (Q, Q)| if h { (p.1, p.0) } else { p }; let (p, q) = (sw(g[0]), sw(g[1])); let c = Q::i(c);
    if p.0 == q.0 { if p.0 != c { return false; } let (a, b) = if p.1 < q.1 { (p.1, q.1) } else { (q.1, p.1) }; return b >= Q::i(l) && a <= Q::i(u); }
    let t = (c - p.0) / (q.0 - p.0); if t < Q::i(0) || t > Q::i(1) { return false; } let z = p.1 + (q.1 - p.1) * t; z >= Q::i(l) && z <= Q::i(u)
}
fn clip(g: &[(Q, Q); 2], w: i128) -> Option<[(Q, Q); 2]> {
    let (mut lo, mut hi) = (Q::i(0), Q::i(1)); let d = (g[1].0 - g[0].0, g[1].1 - g[0].1);
    for (a, b) in [(g[0].0, d.0), (g[0].1, d.1)] { if b.zero() { if a < Q::i(-w) || a > Q::i(w) { return None; } } else { let (mut p, mut q) = ((Q::i(-w) - a) / b, (Q::i(w) - a) / b); if p > q { std::mem::swap(&mut p, &mut q); } if p > lo { lo = p; } if q < hi { hi = q; } } }
    if lo > hi { return None; } let at = |t: Q| (g[0].0 + d.0 * t, g[0].1 + d.1 * t); Some([at(lo), at(hi)])
}
/// corners near the three vertices of K_3, K_1, K_2 other than the origin, counterclockwise, with the sides of Table "carry"
const LIMS: [(&str, [&[usize]; 3]); 3] = [
    ("R_3", [&[3, 4], &[4, 5], &[5, 6, 8, 9]]), ("R_1", [&[5, 6, 8, 9], &[9, 10], &[10, 11, 13, 14]]), ("R_2", [&[10, 11, 13, 14], &[14, 15], &[0, 15]])];
/// the side vector v at the two ends of the path of sides s (v is affine along the path); same elimination as in `fourth`
fn ends_v(m: i128, s: [usize; 3], g: &[(Q, Q); 2]) -> [(Q, Q); 2] {
    // v = (v1, v2): D = A + Uv gives A = D - Uv; solve the three side equations for v at given D (rank of the system is 2 or the path is a point)
    let solve = |d: (Q, Q)| -> (Q, Q) {
        // coordinates in terms of D and v: A = D + (v2, -v1), B = A + v = D + (v1 + v2, v2 - v1), C = D + v
        let c = [[(0, 1), (-1, 0)], [(1, 1), (-1, 1)], [(1, 0), (0, 1)]]; let mut rows = vec![];
        for k in 0..3 { let (h, z, _, _) = side(m, s[k]); let (co, dd) = if h { (c[k][1], d.1) } else { (c[k][0], d.0) }; rows.push((Q::i(co.0), Q::i(co.1), Q::i(z) - dd)); }
        for i in 0..3 { for j in i + 1..3 { let (p, q) = (rows[i], rows[j]); let det = p.0 * q.1 - p.1 * q.0; if !det.zero() { let v = ((p.2 * q.1 - p.1 * q.2) / det, (p.0 * q.2 - p.2 * q.0) / det); assert!(rows.iter().all(|r| (r.0 * v.0 + r.1 * v.1 - r.2).zero())); return v; } } }
        panic!("rank") };
    [solve(g[0]), solve(g[1])]
}
/// every meeting of a path with a side: it is harmless only if it is one point and the side vector v is 0 there
fn report(m: i128, r: usize) -> usize {
    let mut bad = 0;
    for &a in LIMS[r].1[0] { for &b in LIMS[r].1[1] { for &c in LIMS[r].1[2] { if let Some(g) = fourth(m, [a, b, c]) { for i in 0..16 { if meets(m, i, &g) {
        let (h, k, _, _) = side(m, i); let co = |p: (Q, Q)| if h { p.1 } else { p.0 }; let (p, q) = (co(g[0]), co(g[1])); let v = ends_v(m, [a, b, c], &g);
        let zero = if p == q { g[0] == g[1] && v[0].0.zero() && v[0].1.zero() } else { let t = (Q::i(k) - p) / (q - p); (v[0].0 + (v[1].0 - v[0].0) * t).zero() && (v[0].1 + (v[1].1 - v[0].1) * t).zero() };
        println!("    m = {}: three corners on E_{}, E_{}, E_{}: path ({},{})--({},{}) meets E_{}: {}", m, a, b, c, g[0].0.f(), g[0].1.f(), g[1].0.f(), g[1].1.f(), i, if zero { "only where the side is 0" } else { "GENUINE" });
        if !zero { bad += 1; } } } } } } }
    bad
}
fn paths(m: i128, r: usize) -> Vec<[(Q, Q); 2]> {
    let mut out: Vec<[(Q, Q); 2]> = vec![];
    for &a in LIMS[r].1[0] { for &b in LIMS[r].1[1] { for &c in LIMS[r].1[2] {
        if let Some(g) = fourth(m, [a, b, c]) { if !out.contains(&g) && !out.contains(&[g[1], g[0]]) { out.push(g); } } } } }
    out
}
fn poly(m: i128) -> String { let mut s = String::new(); for v in verts(m) { let _ = write!(s, "({},{})--", v.0, v.1); } s + "cycle" }
fn sq(c: &[P; 4], dot: f64) -> String {
    let mut s = String::from("\\draw[sqC,line width=0.9pt,fill=sqC,fill opacity=0.12] "); for v in c { let _ = write!(s, "({},{})--", v.0, v.1); } s += "cycle;\n";
    if dot > 0.0 { for v in c { let _ = write!(s, "\\fill[sqC] ({},{}) circle[radius={}pt];\n", v.0, v.1, dot); } } s
}
fn main() {
    let args: Vec<String> = std::env::args().collect(); let out = &args[2];
    let save = |n: &str, s: String| std::fs::write(format!("{}/{}", out, n), s).unwrap();
    // ---- validation
    assert!(on(100, (14, 5)) && !on(100, (-13, 1)) && !on(100, (11, -13)) && on(100, (10, -13)));
    assert!(inscribed(100, (0, 0), (1, 0)).is_none());
    let g = fourth(100, [3, 4, 6]).unwrap(); println!("K3, sides 3,4,6 (row 2 of the table: (1-t,1-t)): {:?}", g);
    // negative control: a closing segment across the opening of R_3, from (-14,1) to (1,14), is hit
    let hit = paths(1566, 0).iter().any(|g| { let f = |p: (Q, Q)| Q::i(-13) * p.0 + Q::i(15) * p.1 - Q::i(197); let (a, b) = (f(g[0]), f(g[1])); a.zero() || b.zero() || (a > Q::i(0)) != (b > Q::i(0)) });
    println!("negative control: the closing line of R_3 is met by a path: {}", hit); assert!(hit);
    // ---- the paths of the fourth corner miss Q(m)
    for m in [100i128, 1566, 5000] { for r in 0..3 { let ps = paths(m, r); let bad = report(m, r); assert!(bad == 0);
        println!("m = {}: {}: {} paths of the fourth corner, meetings with sides of Q(m) at a square of positive side: {}", m, LIMS[r].0, ps.len(), bad); } }
    // ---- figure 1
    let m = 150; let q0 = inscribed(m, (3, -16), (18, 1)).unwrap(); let q1 = inscribed(m, (-22, -2), (-19, -2)).unwrap(); let q2 = inscribed(m, (3, -22), (10, -22)).unwrap();
    let q1z = inscribed(m, (-22, -2), (-19, -2)).unwrap(); let q2z = inscribed(m, (3, -22), (10, -22)); println!("squares {:?} {:?} {:?} {:?} {:?}", q0, q1, q2, q1z, q2z); let q2z = q2z.unwrap();
    let mut s = String::from("\\begin{tikzpicture}[x=0.0283cm,y=0.0283cm,line join=round]\n");
    let _ = write!(s, "\\draw[discC,line width=0.9pt,fill=discC,fill opacity=0.10] (-76,71) circle[radius=70];\n");
    s += &sq(&q0, 0.0); s += &sq(&q1, 0.0); s += &sq(&q2, 0.0); let _ = write!(s, "\\draw[line width=1.2pt] {};\n", poly(m));
    s += "\\draw[black!55,densely dashed,line width=0.5pt] (-24,-24) rectangle (24,24);\n";
    s += "\\node at (-76,71) {$R_3$};\\node at (-70,-71) {$R_1$};\\node at (80,-74) {$R_2$};\n\\begin{scope}[shift={(262,-4)},x=0.108cm,y=0.108cm]\n\\begin{scope}\\clip (-24,-24) rectangle (24,24);\n";
    s += &sq(&q0, 1.7); s += &sq(&q1z, 1.4); s += &sq(&q2z, 1.4); let _ = write!(s, "\\draw[line width=1.4pt] {};\n\\end{{scope}}\n\\draw[black!55,densely dashed,line width=0.5pt] (-24,-24) rectangle (24,24);\n\\end{{scope}}\n\\end{{tikzpicture}}\n", poly(m));
    save("polygon.tikz", s);
    // ---- figure: paths, window 24, the same for all m >= 35 near the origin once the outer sides are far away
    let w = 21; let mut s = String::from("\\begin{tikzpicture}[x=0.113cm,y=0.113cm,line join=round,line cap=round]\n");
    for (n, r) in [0usize, 1, 2].iter().enumerate() { let _ = write!(s, "\\begin{{scope}}[shift={{({},0)}}]\n\\begin{{scope}}\\clip (-{w},-{w}) rectangle ({w},{w});\n", n * 46);
        let mut a: Vec<_> = paths(1566, *r).iter().filter_map(|g| clip(g, w + 1)).collect(); let b: Vec<_> = paths(5000, *r).iter().filter_map(|g| clip(g, w + 1)).collect();
        assert!(a.len() == b.len() && a.iter().all(|g| b.contains(g) || b.contains(&[g[1], g[0]])));
        a.sort_by(|x, y| x[0].0.f().partial_cmp(&y[0].0.f()).unwrap()); let mut u: Vec<[(Q, Q); 2]> = vec![]; for g in a { if !u.contains(&g) { u.push(g); } }
        let _ = write!(s, "\\fill[black!7] {};\n\\draw[line width=1.4pt] {};\n", poly(1566), poly(1566));
        for g in &u { println!("  {} path ({:.0},{:.0})--({:.0},{:.0})", LIMS[*r].0, g[0].0.f(), g[0].1.f(), g[1].0.f(), g[1].1.f());
            if g[0] == g[1] { let _ = write!(s, "\\fill[famC] ({},{}) circle[radius=0.9pt];\n", g[0].0.f(), g[0].1.f()); } else { let _ = write!(s, "\\draw[famC,line width=0.9pt] ({},{})--({},{});\n", g[0].0.f(), g[0].1.f(), g[1].0.f(), g[1].1.f()); } }
        if *r == 0 { s += "\\draw[sqC,densely dashed,line width=0.9pt] (-4,30)--(-4,-4)--(-30,-4);\n\\draw[sqC,fill=white,line width=0.9pt] (-4,-4) circle[radius=1.8pt];\n"; }
        let _ = write!(s, "\\end{{scope}}\n\\draw[black!55,densely dashed,line width=0.5pt] (-{w},-{w}) rectangle ({w},{w});\n\\node[below] at (0,-{w}) {{${}$}};\n\\end{{scope}}\n", LIMS[*r].0); }
    s += "\\end{tikzpicture}\n"; save("paths.tikz", s);
    // ---- figure: the limit set and the five kinds
    let mut s = String::from("\\begin{tikzpicture}[x=1.3cm,y=1.3cm,line join=round]\n");
    let kinds: [[(f64, f64); 4]; 5] = [[(1., 0.), (0., 1.), (-1., 0.), (0., -1.)], [(0.5, 0.), (0., 0.5), (-0.5, 0.), (0., -0.5)], [(0., 0.7), (-0.7, 1.), (-1., 0.3), (-0.3, 0.)],
        [(-0.4, 0.), (-0.4, -1.), (0.6, -1.), (0.6, 0.)], [(0., 0.), (0., 1.), (-1., 1.), (-1., 0.)]];
    for (n, k) in kinds.iter().enumerate() {
        for p in k { let z = |v: f64| v == 0. || v == 1. || v == -1.; assert!((z(p.0) || z(p.1)) && !(p.0 > 0. && p.1 > 0.)); }
        let _ = write!(s, "\\begin{{scope}}[shift={{({},0)}}]\n\\draw[line width=1.2pt] (1,0)--(-1,0) (0,1)--(0,-1) (0,1)--(-1,1)--(-1,-1)--(1,-1)--(1,0);\n\\draw[sqC,line width=1pt,fill=sqC,fill opacity=0.12] ", n as f64 * 2.45);
        for p in k { let _ = write!(s, "({},{})--", p.0, p.1); } s += "cycle;\n"; for p in k { let _ = write!(s, "\\fill[sqC] ({},{}) circle[radius=1.6pt];\n", p.0, p.1); }
        let _ = write!(s, "\\node[below] at (0,-1.05) {{({})}};\n\\end{{scope}}\n", n + 1); }
    s += "\\end{tikzpicture}\n"; save("limit.tikz", s);
    // ---- figure: J_sigma (corners rational; the dashed square from f64)
    let c = |a: f64, r: f64| (r * a.to_radians().cos(), r * a.to_radians().sin()); let r0 = 1. + 2f64.sqrt(); let sg = 2.415; let al = 19.3;
    let k = [c(al, 1.), c(al - 135., 1.), c(al - 90., r0), c(al - 45., r0)];
    for i in 0..4 { let d = |a: (f64, f64), b: (f64, f64)| ((a.0 - b.0).powi(2) + (a.1 - b.1).powi(2)).sqrt(); assert!((d(k[i], k[(i + 1) % 4]) - (2. + 2f64.sqrt()).sqrt()).abs() < 1e-12); }
    let ang = |x: f64, y: f64| y.atan2(x).to_degrees(); let (a1, a2, a3, a4, a5) = (ang(-3., 4.), ang(-4., -3.), ang(8., -15.), ang(7., -24.), ang(12., -5.));
    let mut s = String::from("\\begin{tikzpicture}[x=1.58cm,y=1.58cm,line join=round,line cap=round]\n");
    let _ = write!(s, "\\fill[discC,fill opacity=0.10,even odd rule] (0,0) circle[radius={sg}] (0,0) circle[radius=1];\n\\draw[discC,line width=0.5pt] (0,0) circle[radius={sg}] (0,0) circle[radius=1];\n");
    let _ = write!(s, "\\draw[black!60,dashed,line width=0.8pt] ({:.6},{:.6})--({:.6},{:.6})--({:.6},{:.6})--({:.6},{:.6})--cycle;\n", k[0].0, k[0].1, k[1].0, k[1].1, k[2].0, k[2].1, k[3].0, k[3].1);
    let e = (sg * 7. / 25., -sg * 24. / 25.);
    let _ = write!(s, "\\draw[line width=1.5pt] (1,0) arc[start angle=0,end angle={a1:.5},radius=1] -- (-2.2,-0.4) -- (-0.8,-0.6) arc[start angle={a2:.5},end angle={a3:.5},radius=1] -- (-0.6,-2.2) -- ({:.6},{:.6}) arc[start angle={a4:.5},end angle={a5:.5},radius={sg}] -- (1.1,-0.5) -- cycle;\n", e.0, e.1);
    for p in &k[0..2] { let _ = write!(s, "\\fill[black!70] ({:.6},{:.6}) circle[radius=1.9pt];\n", p.0, p.1); } for p in &k[2..4] { let _ = write!(s, "\\draw[black!70,fill=white,line width=0.7pt] ({:.6},{:.6}) circle[radius=1.9pt];\n", p.0, p.1); }
    s += "\\fill (0,0) circle[radius=1pt];\n\\node[above right] at (0,0) {$0$};\n\\node at (-1.35,0.85) {$J_\\sigma$};\n";
    let z = 600.; let h = 1.55 / z; let ctr = k[2]; let _ = write!(s, "\\begin{{scope}}[shift={{(4.9,0)}}]\n\\begin{{scope}}\\clip (-1.55,-1.55) rectangle (1.55,1.55);\n");
    let pt = |a: f64, r: f64| { let p = c(a, r); ((p.0 - ctr.0) * z, (p.1 - ctr.1) * z) }; let da = (2. * h / r0).to_degrees();
    let (p, q) = (pt(al - 90. - da, sg), pt(al - 90. + da, sg)); let (u, v) = (pt(al - 90. - da, r0), pt(al - 90. + da, r0));
    let _ = write!(s, "\\fill[discC,fill opacity=0.10] ({:.4},{:.4})--({:.4},{:.4})--(3,3)--(-3,3)--cycle;\n\\draw[discC,dashed,line width=0.8pt] ({:.4},{:.4})--({:.4},{:.4});\n\\draw[line width=1.5pt] ({:.4},{:.4})--({:.4},{:.4});\n", p.0, p.1, q.0, q.1, u.0, u.1, v.0, v.1, p.0, p.1, q.0, q.1);
    for o in [k[1], k[3]] { let d = ((o.0 - ctr.0), (o.1 - ctr.1)); let l = (d.0 * d.0 + d.1 * d.1).sqrt(); let _ = write!(s, "\\draw[black!60,dashed,line width=0.8pt] (0,0)--({:.4},{:.4});\n", 3. * d.0 / l, 3. * d.1 / l); }
    s += "\\draw[black!70,fill=white,line width=0.7pt] (0,0) circle[radius=1.9pt];\n\\end{scope}\n\\draw[black!55,densely dashed,line width=0.5pt] (-1.55,-1.55) rectangle (1.55,1.55);\n";
    let _ = write!(s, "\\node[anchor=west,font=\\small] at (1.6,{:.3}) {{$1+\\sqrt2$}};\n\\node[anchor=west,font=\\small] at (1.6,{:.3}) {{$\\sigma$}};\n\\end{{scope}}\n", { let t = (1.55 - u.0) / (v.0 - u.0); u.1 + t * (v.1 - u.1) }, { let t = (1.55 - p.0) / (q.0 - p.0); p.1 + t * (q.1 - p.1) });
    let _ = write!(s, "\\draw[black!55,line width=0.4pt] ({:.5},{:.5}) circle[radius=3.6pt];\n\\end{{tikzpicture}}\n", ctr.0, ctr.1); save("arcs.tikz", s);
    // ---- figure: the grid curve, all counts exact
    let pts: Vec<P> = std::fs::read_to_string(&args[1]).unwrap().lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()).map(|l| { let v: Vec<i128> = l.split_whitespace().map(|t| t.parse().unwrap()).collect(); (v[0], v[1]) }).collect();
    let x0 = pts.iter().map(|p| p.0).min().unwrap(); let y0 = pts.iter().map(|p| p.1).min().unwrap(); let pts: Vec<P> = pts.iter().map(|p| (p.0 - x0, p.1 - y0)).collect(); let n = pts.len();
    let (wx, wy) = (pts.iter().map(|p| p.0).max().unwrap(), pts.iter().map(|p| p.1).max().unwrap());
    for i in 0..n { let (a, b) = (pts[i], pts[(i + 1) % n]); assert!((a.0 - b.0).abs() + (a.1 - b.1).abs() == 1); assert!(!pts[..i].contains(&a)); }
    let inside = |x: i128, y: i128| (0..n).filter(|&i| { let (a, b) = (pts[i], pts[(i + 1) % n]); a.0 == b.0 && a.0 > x && a.1.min(b.1) == y }).count() % 2 == 1;
    let cells = (0..wx).flat_map(|x| (0..wy).map(move |y| (x, y))).filter(|c| inside(c.0, c.1)).count();
    let blocks = |k: i128| -> Vec<P> { (0..=wx - k).flat_map(|x| (0..=wy - k).map(move |y| (x, y))).filter(|b| (0..k).all(|i| (0..k).all(|j| inside(b.0 + i, b.1 + j)))).collect() };
    let mut sqs: Vec<(i128, [P; 4])> = vec![]; for &a in &pts { for &b in &pts { let v = (b.0 - a.0, b.1 - a.1); if v == (0, 0) { continue; } let c = (b.0 - v.1, b.1 + v.0); let d = (a.0 - v.1, a.1 + v.0);
        if pts.contains(&c) && pts.contains(&d) && a < b && a < c && a < d { sqs.push((v.0 * v.0 + v.1 * v.1, [a, b, c, d])); } } }
    let big = sqs.iter().map(|s| s.0).max().unwrap(); let b8 = blocks(8);
    println!("grid curve: {} points, box {} x {}, {} cells, 8x8 blocks {:?}, 9x9 blocks {}, {} lattice squares, largest squared side {}", n, wx, wy, cells, b8, blocks(9).len(), sqs.len(), big);
    assert!(cells == 214 && b8.len() == 1 && blocks(9).is_empty() && big == 29);
    let mut s = String::from("\\begin{tikzpicture}[x=0.34cm,y=0.34cm,line join=round]\n"); let _ = write!(s, "\\draw[black!14,line width=0.3pt] (0,0) grid[step=1] ({wx},{wy});\n\\draw[discC,line width=0.9pt,fill=discC,fill opacity=0.12] ({},{}) rectangle ({},{});\n", b8[0].0, b8[0].1, b8[0].0 + 8, b8[0].1 + 8);
    s += "\\draw[line width=1.4pt] "; for i in 0..n { let (p, a, b) = (pts[(i + n - 1) % n], pts[i], pts[(i + 1) % n]); if (a.0 - p.0, a.1 - p.1) != (b.0 - a.0, b.1 - a.1) { let _ = write!(s, "({},{})--", a.0, a.1); } } s += "cycle;\n";
    for q in sqs.iter().filter(|q| q.0 == 29) { s += &sq(&q.1, 1.9); } s += "\\end{tikzpicture}\n"; save("grid.tikz", s);
    // ---- readme figure (svg)
    let (k, ox, oy) = (0.80, 134.0, 121.0); let tx = |p: P| (ox + k * p.0 as f64, oy - k * p.1 as f64); let (kz, zx, zy) = (3.9, 366.0, 124.0); let tz = |p: P| (zx + kz * p.0 as f64, zy - kz * p.1 as f64);
    let pl = |v: &[(f64, f64)]| v.iter().map(|p| format!("{:.2},{:.2}", p.0, p.1)).collect::<Vec<_>>().join(" ");
    let mut s = String::from("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 472 392\" width=\"944\" height=\"784\" font-family=\"Times New Roman, serif\">\n<rect width=\"100%\" height=\"100%\" fill=\"white\"/>\n<defs><clipPath id=\"c\"><rect x=\"272.4\" y=\"30.4\" width=\"187.2\" height=\"187.2\"/></clipPath></defs>\n");
    let o = tx((-76, 71)); let _ = write!(s, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"{:.2}\" fill=\"#2A7DE1\" fill-opacity=\"0.10\" stroke=\"#2A7DE1\" stroke-width=\"1.2\"/>\n", o.0, o.1, 70. * k);
    let red = |v: &[(f64, f64)], w: f64| format!("<polygon points=\"{}\" fill=\"#D1342F\" fill-opacity=\"0.12\" stroke=\"#D1342F\" stroke-width=\"{}\" stroke-linejoin=\"round\"/>\n", pl(v), w);
    for q in [&q0, &q1, &q2] { s += &red(&q.iter().map(|p| tx(*p)).collect::<Vec<_>>(), 1.0); }
    let _ = write!(s, "<polygon points=\"{}\" fill=\"none\" stroke=\"black\" stroke-width=\"1.55\" stroke-linejoin=\"round\"/>\n", pl(&verts(m).iter().map(|p| tx(*p)).collect::<Vec<_>>()));
    let a = tx((-24, 24)); let _ = write!(s, "<rect x=\"{:.2}\" y=\"{:.2}\" width=\"{:.2}\" height=\"{:.2}\" fill=\"none\" stroke=\"#808080\" stroke-width=\"0.85\" stroke-dasharray=\"4 3\"/>\n<g clip-path=\"url(#c)\">\n", a.0, a.1, 48. * k, 48. * k);
    for q in [&q0, &q1z, &q2z] { let v = q.iter().map(|p| tz(*p)).collect::<Vec<_>>(); s += &red(&v, 1.4); for p in v { let _ = write!(s, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"2.4\" fill=\"#D1342F\"/>\n", p.0, p.1); } }
    let _ = write!(s, "<polygon points=\"{}\" fill=\"none\" stroke=\"black\" stroke-width=\"1.8\" stroke-linejoin=\"round\"/>\n</g>\n<rect x=\"272.4\" y=\"30.4\" width=\"187.2\" height=\"187.2\" fill=\"none\" stroke=\"#808080\" stroke-width=\"0.85\" stroke-dasharray=\"5 4\"/>\n", pl(&verts(m).iter().map(|p| tz(*p)).collect::<Vec<_>>()));
    let rows: [(&str, &[&str]); 3] = [("#000000", &["The curve, a polygon with 16 sides. Right: its centre, enlarged."]), ("#2A7DE1", &["A disc inside the curve. It can be made as large as one likes,", "while the centre of the curve stays the same."]),
        ("#D1342F", &["Inscribed squares: their corners lie on the curve. However", "large the disc is, no inscribed square is larger than a fixed", "size. So a big disc inside does not force a big square."])];
    let mut y = 270.0; for (c, ls) in rows { let _ = write!(s, "<line x1=\"14\" y1=\"{y}\" x2=\"32\" y2=\"{y}\" stroke=\"{c}\" stroke-width=\"1.55\"/>\n"); for l in ls { let _ = write!(s, "<text x=\"42\" y=\"{y}\" font-size=\"13\" fill=\"black\" dominant-baseline=\"central\">{l}</text>\n"); y += 19.0; } y += 4.0; }
    s += "</svg>\n"; save("readme-figure.svg", s);
}
