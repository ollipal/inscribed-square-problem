// Pictures of "Inscribed squares on Jordan curves with singular points".
// Build and run:  rustc -O figures.rs -o figures && ./figures OUTDIR
// Writes the TikZ pictures fig*.tikz and readme-figure.svg to OUTDIR.
// Every drawn curve is a polygon whose vertices are integers (unit 10^-4).  The program checks in integer arithmetic
// (i128) that the closed polygons are simple and that the four corners of each drawn square lie on edges of the polygon:
// for four edges the conditions "same midpoint, second diagonal = first diagonal turned by 90 degrees" are four linear
// equations for the four parameters; they are solved exactly and 0 <= t_i <= 1 is checked exactly.
use std::f64::consts::PI;
use std::fmt::Write as _;
use std::fs;

const U: f64 = 10000.0;
type P = (i64, i64);
type V = (f64, f64);

fn rd(v: V) -> P { ((v.0 * U).round() as i64, (v.1 * U).round() as i64) }
fn fl(p: P) -> V { (p.0 as f64 / U, p.1 as f64 / U) }

struct Rng(u64);
impl Rng {
    fn f(&mut self) -> f64 {
        self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17;
        (self.0 >> 11) as f64 / (1u64 << 53) as f64
    }
}

fn orient(a: P, b: P, c: P) -> i32 {
    let d = (b.0 - a.0) as i128 * (c.1 - a.1) as i128 - (b.1 - a.1) as i128 * (c.0 - a.0) as i128;
    d.signum() as i32
}
fn on_box(a: P, b: P, c: P) -> bool {
    c.0 >= a.0.min(b.0) && c.0 <= a.0.max(b.0) && c.1 >= a.1.min(b.1) && c.1 <= a.1.max(b.1)
}
fn meet(a: P, b: P, c: P, d: P) -> bool {
    let (o1, o2, o3, o4) = (orient(a, b, c), orient(a, b, d), orient(c, d, a), orient(c, d, b));
    if o1 * o2 < 0 && o3 * o4 < 0 { return true; }
    (o1 == 0 && on_box(a, b, c)) || (o2 == 0 && on_box(a, b, d)) || (o3 == 0 && on_box(c, d, a)) || (o4 == 0 && on_box(c, d, b))
}
/// exact test: is the polygon simple?  closed = true: closed polygon.
fn simple(p: &[P], closed: bool) -> bool {
    let n = p.len();
    let m = if closed { n } else { n - 1 };
    for i in 0..m {
        let (a, b) = (p[i], p[(i + 1) % n]);
        if a == b { return false; }
        for j in i + 1..m {
            let (c, d) = (p[j], p[(j + 1) % n]);
            if j == i + 1 || (closed && i == 0 && j == n - 1) {
                // neighbours: they may share the common vertex only
                let (common, x, y) = if j == i + 1 { (b, a, d) } else { (a, b, c) };
                if orient(x, common, y) == 0 {
                    let dot = (x.0 - common.0) as i128 * (y.0 - common.0) as i128 + (x.1 - common.1) as i128 * (y.1 - common.1) as i128;
                    if dot > 0 { return false; }
                }
                continue;
            }
            if meet(a, b, c, d) { return false; }
        }
    }
    true
}
fn dedup(mut p: Vec<P>) -> Vec<P> { p.dedup(); while p.len() > 1 && p[0] == p[p.len() - 1] { p.pop(); } p }

fn det3(m: [[i128; 3]; 3]) -> i128 {
    m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
}
fn det4(m: &[[i128; 4]; 4]) -> i128 {
    let mut s = 0;
    for c in 0..4 {
        let mut k = [[0i128; 3]; 3];
        for i in 1..4 { let mut q = 0; for j in 0..4 { if j != c { k[i - 1][q] = m[i][j]; q += 1; } } }
        let t = m[0][c] * det3(k);
        if c % 2 == 0 { s += t } else { s -= t }
    }
    s
}
/// corners P0,P1,P2,P3 (counter-clockwise order P0,P1,P2,P3) on edges e[0..4]: returns numerators and denominator of t_i
fn solve(p: &[P], e: [usize; 4]) -> Option<([i128; 4], i128)> {
    let n = p.len();
    let a: Vec<(i128, i128)> = e.iter().map(|&i| (p[i].0 as i128, p[i].1 as i128)).collect();
    let d: Vec<(i128, i128)> = e.iter().map(|&i| { let q = p[(i + 1) % n]; ((q.0 - p[i].0) as i128, (q.1 - p[i].1) as i128) }).collect();
    // P0+P2-P1-P3=0 ; P1-P3 - i(P0-P2)=0, i(x,y)=(-y,x)
    let mut m = [[0i128; 4]; 4];
    let sg = [1i128, -1, 1, -1];
    for k in 0..4 { m[0][k] = sg[k] * d[k].0; m[1][k] = sg[k] * d[k].1; }
    m[2] = [d[0].1, d[1].0, -d[2].1, -d[3].0];
    m[3] = [-d[0].0, d[1].1, d[2].0, -d[3].1];
    let r = [
        -(a[0].0 - a[1].0 + a[2].0 - a[3].0), -(a[0].1 - a[1].1 + a[2].1 - a[3].1),
        -(a[1].0 - a[3].0 + a[0].1 - a[2].1), -(a[1].1 - a[3].1 - a[0].0 + a[2].0),
    ];
    let dd = det4(&m);
    if dd == 0 { return None; }
    let mut t = [0i128; 4];
    for k in 0..4 { let mut q = m; for i in 0..4 { q[i][k] = r[i]; } t[k] = det4(&q); }
    if dd < 0 { for k in 0..4 { t[k] = -t[k]; } return Some((t, -dd)); }
    Some((t, dd))
}
/// inscribed squares of a closed polygon found by a random search; each one is verified exactly
fn squares(p: &[P], tries: usize, seed: u64) -> Vec<([usize; 4], [f64; 4])> {
    let n = p.len();
    let mut g = Rng(seed);
    let mut out: Vec<([usize; 4], [f64; 4])> = vec![];
    for _ in 0..tries {
        let mut x = [0f64; 4];
        for k in 0..4 { x[k] = g.f() * n as f64; }
        for _it in 0..40 {
            let e = [x[0] as usize % n, x[1] as usize % n, x[2] as usize % n, x[3] as usize % n];
            let Some((t, d)) = solve(p, e) else { break };
            if t.iter().all(|&q| q >= 0 && q <= d) {
                let y = [0, 1, 2, 3].map(|k| t[k] as f64 / d as f64);
                let (a, b) = (point(p, e[0], y[0]), point(p, e[2], y[2]));
                if (a.0 - b.0).hypot(a.1 - b.1) > 1e-3 {
                    let c0 = ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0);
                    let r0 = (a.0 - b.0).hypot(a.1 - b.1);
                    if !out.iter().any(|(f, h)| {
                        let (u, v) = (point(p, f[0], h[0]), point(p, f[2], h[2]));
                        let ang = |s: V, t: V| ((s.0 - t.0).atan2(s.1 - t.1) * 4.0).cos();
                        ((u.0 + v.0) / 2.0 - c0.0).hypot((u.1 + v.1) / 2.0 - c0.1) < 1e-7 && ((u.0 - v.0).hypot(u.1 - v.1) - r0).abs() < 1e-7 && (ang(u, v) - ang(a, b)).abs() < 1e-6
                    }) { out.push((e, y)); }
                }
                break;
            }
            for k in 0..4 {
                let step = (e[k] as f64 + t[k] as f64 / d as f64 - x[k]).clamp(-(n as f64) / 12.0, n as f64 / 12.0);
                x[k] = (x[k] + step).rem_euclid(n as f64);
                if x[k] >= n as f64 { x[k] = 0.0; }
            }
        }
    }
    out
}
fn point(p: &[P], i: usize, t: f64) -> V {
    let (a, b) = (fl(p[i % p.len()]), fl(p[(i + 1) % p.len()]));
    (a.0 + t * (b.0 - a.0), a.1 + t * (b.1 - a.1))
}
fn area(p: &[P]) -> f64 {
    let n = p.len();
    let mut s: i128 = 0;
    for i in 0..n { let (a, b) = (p[i], p[(i + 1) % n]); s += a.0 as i128 * b.1 as i128 - a.1 as i128 * b.0 as i128; }
    s as f64 / 2.0 / U / U
}
fn diameter(p: &[P]) -> (f64, usize, usize) {
    let (mut b, mut bi, mut bj) = (0i128, 0, 0);
    for i in 0..p.len() { for j in 0..i {
        let d = ((p[i].0 - p[j].0) as i128).pow(2) + ((p[i].1 - p[j].1) as i128).pow(2);
        if d > b { b = d; bi = i; bj = j; }
    } }
    ((b as f64).sqrt() / U, bi, bj)
}
fn path(p: &[P], close: bool) -> String {
    let mut s = String::new();
    for (i, q) in p.iter().enumerate() {
        let v = fl(*q);
        let _ = write!(s, "{}({:.4},{:.4})", if i == 0 { "" } else if i % 6 == 0 { "--\n" } else { "--" }, v.0, v.1);
    }
    if close { s.push_str("--cycle"); }
    s
}

/// a smooth closed curve in polar form about 0
fn blob(a: f64) -> V {
    let r = 1.0 + 0.10 * (2.0 * a + 0.4).cos() + 0.085 * (3.0 * a + 1.0).cos() + 0.055 * (5.0 * a - 0.6).sin();
    (r * a.cos(), r * a.sin())
}
struct Base { pts: Vec<V>, s: Vec<f64>, len: f64 }
impl Base {
    fn new() -> Base {
        let n = 20000;
        let pts: Vec<V> = (0..=n).map(|i| blob(2.0 * PI * i as f64 / n as f64)).collect();
        let mut s = vec![0.0];
        for i in 0..n { s.push(s[i] + (pts[i + 1].0 - pts[i].0).hypot(pts[i + 1].1 - pts[i].1)); }
        let len = s[n];
        Base { pts, s, len }
    }
    fn at(&self, s: f64) -> (V, V) {
        let s = s.rem_euclid(self.len);
        let i = self.s.partition_point(|&x| x <= s).clamp(1, self.s.len() - 1) - 1;
        let h = (s - self.s[i]) / (self.s[i + 1] - self.s[i]);
        let (a, b) = (self.pts[i], self.pts[i + 1]);
        let l = (b.0 - a.0).hypot(b.1 - a.1);
        ((a.0 + h * (b.0 - a.0), a.1 + h * (b.1 - a.1)), ((b.0 - a.0) / l, (b.1 - a.1) / l))
    }
    /// point at arc length s and height y over the curve (to the inside)
    fn tube(&self, s: f64, y: f64) -> V { let (q, t) = self.at(s); (q.0 - y * t.1, q.1 + y * t.0) }
}
/// double spiral with centre 0, radius rho, total angle phi; from -rho to rho; seg = largest angle step
fn double_spiral(rho: f64, phi: f64, tol: f64) -> Vec<V> {
    let mut a = vec![];
    let mut f = 0.0;
    while f < phi {
        let r = rho * (1.0 - f / phi);
        a.push((-r * f.cos(), -r * f.sin()));
        f += (8.0 * tol / r.max(tol)).sqrt().min(0.6);
    }
    let mut b: Vec<V> = a.iter().rev().map(|v| (-v.0, -v.1)).collect();
    a.push((0.0, 0.0));
    a.append(&mut b);
    a
}

/// base curve with a string of double spirals that ends at the point of arc length s0
fn singular_curve(b: &Base, s0: f64, c: f64, count: usize) -> (Vec<P>, Vec<(f64, f64, f64)>) {
    let q = 0.72;
    let mut data = vec![]; // (centre, radius, total angle), distances from s0
    let mut x = 0.0;
    let mut rho = 0.19 * f64::powi(q, 40);
    for _ in 0..41 { x += 1.15 * rho; data.push((x, rho, 6.0 * c / rho / rho)); x += 1.15 * rho; rho /= q; }
    data.reverse(); // largest first
    data.truncate(count);
    let mut p: Vec<P> = vec![];
    // positive direction, from s0 once round: first the string, smallest spiral first
    let last = data[count - 1].0 - data[count - 1].1;
    p.push(rd(b.tube(s0, 0.0)));
    let _ = last;
    for &(xc, r, phi) in data.iter().rev() {
        for v in double_spiral(r, phi, 0.00035) { p.push(rd(b.tube(s0 + xc + v.0, v.1))); }
    }
    let start = data[0].0 + data[0].1;
    let n = 420;
    for i in 1..n { let s = start + (b.len - start) * i as f64 / n as f64; p.push(rd(b.tube(s0 + s, 0.0))); }
    (dedup(p), data)
}

fn fig1(dir: &str) {
    let b = Base::new();
    let s0 = 0.245 * b.len;
    let c = 0.03;
    let (p, data) = singular_curve(&b, s0, c, 5);
    assert!(simple(&p, true), "figure 1: polygon not simple");
    let a = area(&p);
    let (d, i, j) = diameter(&p);
    let r = d / 2.0;
    println!("figure 1: {} vertices, simple (exact); area {:.4}, half diameter {:.4}, A/(pi R^2) = {:.4}", p.len(), a, r, a / PI / r / r);
    println!("  c = {}, 2/3 (A - pi R^2/2) = {:.4}", c, 2.0 / 3.0 * (a - PI * r * r / 2.0));
    for t in &data { println!("  spiral: distance {:.4}, radius {:.4}, turns {:.2}", t.0, t.1, t.2 / 2.0 / PI); }
    let mut sq = squares(&p, 60000, 88172645463325252);
    let side = |s: &([usize; 4], [f64; 4])| { let (u, v) = (point(&p, s.0[0], s.1[0]), point(&p, s.0[1], s.1[1])); (u.0 - v.0).hypot(u.1 - v.1) };
    sq.sort_by(|x, y| side(y).partial_cmp(&side(x)).unwrap());
    println!("  squares found: {}", sq.len());
    for s in sq.iter().take(25) {
        let v: Vec<String> = (0..4).map(|k| { let q = point(&p, s.0[k], s.1[k]); format!("({:.3},{:.3})e{}", q.0, q.1, s.0[k]) }).collect();
        println!("    side {:.4} {}", side(s), v.join(" "));
    }
    let pick = std::env::args().nth(2).and_then(|x| x.parse::<usize>().ok()).unwrap_or(0).min(sq.len() - 1);
    let s = &sq[pick];
    let v: Vec<V> = (0..4).map(|k| point(&p, s.0[k], s.1[k])).collect();
    let pp = fl(p[0]);
    let m = ((fl(p[i]).0 + fl(p[j]).0) / 2.0, (fl(p[i]).1 + fl(p[j]).1) / 2.0);
    // TikZ
    let mut t = String::new();
    let _ = writeln!(t, "\\begin{{tikzpicture}}[scale=3.35]");
    let _ = writeln!(t, "\\draw[discC,dashed,line width=0.5pt] ({:.4},{:.4}) circle ({:.4});", m.0, m.1, r);
    let _ = writeln!(t, "\\fill[squareC!12] {};", v.iter().map(|q| format!("({:.4},{:.4})", q.0, q.1)).collect::<Vec<_>>().join("--") + "--cycle");
    let _ = writeln!(t, "\\draw[line width=0.4pt,line join=round] {};", path(&p, true));
    let _ = writeln!(t, "\\draw[squareC,line width=1pt,line join=round] {};", v.iter().map(|q| format!("({:.4},{:.4})", q.0, q.1)).collect::<Vec<_>>().join("--") + "--cycle");
    for q in &v { let _ = writeln!(t, "\\fill[squareC] ({:.4},{:.4}) circle (0.022);", q.0, q.1); }
    let _ = writeln!(t, "\\fill ({:.4},{:.4}) circle (0.022) node[below] {{$p$}};", pp.0, pp.1);
    let _ = writeln!(t, "\\end{{tikzpicture}}");
    fs::write(format!("{dir}/fig1.tikz"), t).unwrap();
    // SVG for the README, 472 x 412
    let k = 168.0;
    let (cx, cy) = (236.0 - k * m.0, 206.0 + k * m.1);
    let f = |q: V| format!("{:.2},{:.2}", cx + k * q.0, cy - k * q.1);
    let mut g = String::from("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 472 412\" width=\"472\" height=\"412\">\n<title>A Jordan curve with one singular point and an inscribed square</title>\n<rect width=\"472\" height=\"412\" fill=\"#ffffff\"/>\n");
    let _ = writeln!(g, "<circle cx=\"236\" cy=\"206\" r=\"{:.2}\" fill=\"none\" stroke=\"#2A7DE1\" stroke-width=\"1\" stroke-dasharray=\"5 4\"/>", k * r);
    let sv = v.iter().map(|q| f(*q)).collect::<Vec<_>>().join(" ");
    let _ = writeln!(g, "<polygon points=\"{sv}\" fill=\"#D1342F\" fill-opacity=\"0.12\"/>");
    let _ = writeln!(g, "<polygon points=\"{}\" fill=\"none\" stroke=\"#000000\" stroke-width=\"0.8\" stroke-linejoin=\"round\"/>", p.iter().map(|q| f(fl(*q))).collect::<Vec<_>>().join(" "));
    let _ = writeln!(g, "<polygon points=\"{sv}\" fill=\"none\" stroke=\"#D1342F\" stroke-width=\"2\" stroke-linejoin=\"round\"/>");
    for q in &v { let _ = writeln!(g, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"4\" fill=\"#D1342F\"/>", cx + k * q.0, cy - k * q.1); }
    let _ = writeln!(g, "<circle cx=\"{:.2}\" cy=\"{:.2}\" r=\"3.6\" fill=\"#000000\"/>", cx + k * pp.0, cy - k * pp.1);
    let _ = writeln!(g, "<text x=\"{:.2}\" y=\"{:.2}\" font-family=\"serif\" font-style=\"italic\" font-size=\"19\" text-anchor=\"middle\">p</text>", cx + k * pp.0, cy - k * pp.1 + 20.0);
    g.push_str("</svg>\n");
    fs::write(format!("{dir}/readme-figure.svg"), g).unwrap();
}
fn poly(v: &[V], close: bool) -> String {
    let mut s = v.iter().enumerate().map(|(i, q)| format!("{}({:.3},{:.3})", if i % 8 == 7 { "\n" } else { "" }, q.0, q.1)).collect::<Vec<_>>().join("--");
    if close { s.push_str("--cycle"); }
    s
}
/// left: the swept area of a rough arc; right: the action of a square on a smooth curve
fn fig_action(dir: &str) {
    let mut t = String::from("\\begin{tikzpicture}[scale=1]\n");
    // rough arc from u (right) to u' (left): generator with four edges, four steps, between points of a line
    let (u, w) = ((2.1, 1.55), (-2.1, 1.75));
    let mut a: Vec<V> = vec![u, (1.2, 2.35), (0.1, 1.95), (-1.0, 2.6), w];
    for k in 0..4 {
        let h = [0.20, 0.22, 0.22, 0.20][k];
        let mut b = vec![a[0]];
        for i in 0..a.len() - 1 {
            let (p, q) = (a[i], a[i + 1]);
            let d = (q.0 - p.0, q.1 - p.1);
            let n = (-d.1, d.0);
            for (x, y) in [(0.3, 0.0), (0.42, -h), (0.62, h * 0.8), (0.72, 0.0)] { b.push((p.0 + x * d.0 + y * n.0, p.1 + x * d.1 + y * n.1)); }
            b.push(q);
        }
        a = b;
    }
    let ai: Vec<P> = a.iter().map(|v| rd(*v)).collect();
    assert!(simple(&ai, false), "figure 2: arc not simple");
    let sg: Vec<V> = (0..=40).map(|i| { let s = i as f64 / 40.0; (u.0 + s * (w.0 - u.0), u.1 + s * (w.1 - u.1) - 0.75 * (PI * s).sin() - 0.12 * (3.0 * PI * s).sin()) }).collect();
    let o = (0.35, -1.6);
    let mut closed = ai.clone();
    closed.extend(sg.iter().rev().skip(1).take(39).map(|v| rd(*v)));
    assert!(simple(&closed, true), "figure 2: crosscut meets the arc");
    let d_area = area(&closed);
    let mut fan: Vec<V> = vec![o]; fan.extend(sg.iter());
    println!("figure 2 left: |D| = {:.4}, S_o(sigma) = {:.4}, S_o(beta) by the polygon = {:.4}", d_area, area(&fan.iter().map(|v| rd(*v)).collect::<Vec<_>>()), {
        let mut f: Vec<P> = vec![rd(o)]; f.extend(ai.iter()); area(&f) });
    let mut dd: Vec<V> = a.clone(); dd.extend(sg.iter().rev());
    let _ = writeln!(t, "\\fill[discC!22] {};", poly(&fan, true));
    let _ = writeln!(t, "\\fill[famC!22] {};", poly(&dd, true));
    let _ = writeln!(t, "\\draw[black!45,line width=0.4pt] ({},{})--({},{})--({},{});", u.0, u.1, o.0, o.1, w.0, w.1);
    let _ = writeln!(t, "\\draw[discC,line width=0.9pt] {};", poly(&sg, false));
    let _ = writeln!(t, "\\draw[line width=0.5pt,line join=round] {};", poly(&a, false));
    let _ = writeln!(t, "\\fill ({},{}) circle (0.045) node[right] {{$u$}} ({},{}) circle (0.045) node[left] {{$u'$}} ({},{}) circle (0.045) node[below] {{$o$}};", u.0, u.1, w.0, w.1, o.0, o.1);
    let _ = writeln!(t, "\\node[famC!80!black] at (0.1,1.45) {{$D$}}; \\node[discC!80!black] at (0.25,0.1) {{$\\sw_o(\\sigma)$}}; \\node[discC!80!black] at (-0.75,0.82) {{$\\sigma$}}; \\node at (0.25,2.62) {{$\\beta$}};");
    // right: smooth curve with a square
    let n = 720;
    let q: Vec<P> = (0..n).map(|i| { let v = blob(2.0 * PI * i as f64 / n as f64); rd((v.0, v.1)) }).collect();
    assert!(simple(&q, true));
    let sq = squares(&q, 4000, 777);
    println!("figure 2 right: {} inscribed squares found on the 720-gon", sq.len());
    let s = sq.iter().max_by(|x, y| { let f = |s: &([usize; 4], [f64; 4])| { let (a, b) = (point(&q, s.0[0], s.1[0]), point(&q, s.0[2], s.1[2])); (a.0 - b.0).hypot(a.1 - b.1) }; f(x).partial_cmp(&f(y)).unwrap() }).unwrap();
    let v: Vec<V> = (0..4).map(|k| point(&q, s.0[k], s.1[k])).collect();
    let m = ((v[0].0 + v[2].0) / 2.0, (v[0].1 + v[2].1) / 2.0);
    let k = 1.95; let sh = (6.9, 0.55);
    let tr = |x: V| (sh.0 + k * x.0, sh.1 + k * x.1);
    let arc = |i: usize, j: usize| -> Vec<V> {
        let mut r = vec![tr(m), tr(point(&q, s.0[i], s.1[i]))];
        let mut e = (s.0[i] + 1) % n;
        loop { r.push(tr(fl(q[e]))); if e == s.0[j] { break; } e = (e + 1) % n; }
        r.push(tr(point(&q, s.0[j], s.1[j]))); r };
    let f1 = arc(0, 1); let f2 = arc(2, 3);
    let ar = |f: &Vec<V>| area(&f.iter().map(|v| rd(*v)).collect::<Vec<_>>()) / k / k;
    let tot = area(&q);
    println!("  action of the drawn square {:.4} + {:.4} = {:.4}; area of the curve {:.4}", ar(&f1), ar(&f2), ar(&f1) + ar(&f2), tot);
    let _ = writeln!(t, "\\fill[discC!22] {};\n\\fill[discC!22] {};", poly(&f1, true), poly(&f2, true));
    let _ = writeln!(t, "\\draw[line width=0.7pt] {};", poly(&q.iter().step_by(4).map(|p| tr(fl(*p))).collect::<Vec<_>>(), true));
    let _ = writeln!(t, "\\draw[line width=1.6pt,discC] {};\n\\draw[line width=1.6pt,discC] {};", poly(&f1[1..].to_vec(), false), poly(&f2[1..].to_vec(), false));
    let c: Vec<V> = v.iter().map(|x| tr(*x)).collect();
    let _ = writeln!(t, "\\draw[squareC!60,line width=0.5pt] {};", poly(&c, true));
    let _ = writeln!(t, "\\draw[squareC,line width=1pt] {};\n\\draw[squareC,line width=1pt,dashed] {};", poly(&[c[0], c[2]], false), poly(&[c[1], c[3]], false));
    for (i, l) in ["z", "z'", "w", "w'"].iter().enumerate() {
        let d = ((c[i].0 - tr(m).0), (c[i].1 - tr(m).1)); let l0 = d.0.hypot(d.1);
        let _ = writeln!(t, "\\fill[squareC] ({:.3},{:.3}) circle (0.06); \\node at ({:.3},{:.3}) {{${}$}};", c[i].0, c[i].1, c[i].0 + 0.27 * d.0 / l0, c[i].1 + 0.27 * d.1 / l0, l);
    }
    let _ = writeln!(t, "\\fill ({:.3},{:.3}) circle (0.045);\n\\end{{tikzpicture}}", tr(m).0, tr(m).1);
    fs::write(format!("{dir}/action.tikz"), t).unwrap();
}
/// the curve made of steps for a model function H
fn fig_steps(dir: &str) {
    let (m, mm) = (2usize, 7usize);
    let om = 2.3; let ph = 0.55; let z2 = 0.2; // H = cos(om ln d + ph), d^2 = 4 sin^2(alpha/2) + s^2, central: |H| <= z2
    let dist = |a: f64, s: f64| (4.0 * (a / 2.0).sin().powi(2) + s * s).sqrt();
    let h = |a: f64, s: f64| (om * dist(a, s).ln() + ph).cos();
    let mut g = Rng(424242);
    let mut gens: Vec<Vec<(f64, f64, bool)>> = vec![];
    for k in m..mm {
        let s = 0.5f64.powi(k as i32);
        let n = (2.0 * PI / s).ceil() as usize;
        let b: Vec<f64> = (0..n).map(|j| -PI + 2.0 * PI * (j as f64 + 0.25 + 0.5 * g.f()) / n as f64).collect();
        let mut v = vec![];
        for j in 0..n {
            let (x, y) = (b[j], if j + 1 < n { b[j + 1] } else { b[0] + 2.0 * PI });
            let c = (0..=60).any(|i| h(x + (y - x) * i as f64 / 60.0, s).abs() <= z2);
            v.push((x, y, c));
        }
        gens.push(v);
    }
    let level = |a: f64| -> usize {
        for k in m..mm { for &(x, y, c) in &gens[k - m] { if c && ((a >= x && a <= y) || (a + 2.0 * PI >= x && a + 2.0 * PI <= y)) { return k; } } }
        mm };
    let mut cuts: Vec<f64> = gens.iter().flatten().map(|t| t.0).collect();
    cuts.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let mut steps: Vec<(f64, f64, usize)> = vec![];
    let nn = cuts.len();
    for i in 0..nn {
        let (x, y) = (cuts[i], if i + 1 < nn { cuts[i + 1] } else { cuts[0] + 2.0 * PI });
        if y - x < 1e-9 { continue; }
        let l = level((x + y) / 2.0);
        if let Some(q) = steps.last_mut() { if q.2 == l { q.1 = y; continue; } }
        steps.push((x, y, l));
    }
    println!("figure 3: {} steps", steps.len());
    // the values d at which H = +-z2, for the coloured regions
    let mut lv: Vec<(f64, i32)> = vec![]; // region d < value has sign ... (outside in)
    for j in -4..12 {
        for (v, _s) in [((z2 as f64).acos(), 0), ((-z2 as f64).acos(), 1)] {
            for sg in [1.0, -1.0] { let x = (sg * v - ph - 2.0 * PI * j as f64 + 0.0) / om; let d = x.exp(); if d > 0.004 && d < 2.3 { lv.push((d, 0)); } }
        }
    }
    lv.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let col = |d: f64| { let v = (om * d.ln() + ph).cos(); if v > z2 { "discC!24" } else if v < -z2 { "famC!24" } else { "white" } };
    let mut t = String::from("\\begin{tikzpicture}[scale=1]\n");
    // left: the disc, true to scale
    let r0 = 2.15;
    let dome = |d: f64| -> Vec<V> { // points with dist(a,s) = d, from the circle through the disc to the circle
        let am = 2.0 * (d / 2.0).min(1.0).asin();
        (0..=80).map(|i| { let a = am * (-(PI * i as f64 / 80.0).cos()); let s = (d * d - 4.0 * (a / 2.0).sin().powi(2)).max(0.0).sqrt(); (a, s) }).collect() };
    let xy = |a: f64, r: f64| (r0 * r * (PI / 2.0 - a).cos(), r0 * r * (PI / 2.0 - a).sin());
    let _ = writeln!(t, "\\begin{{scope}}\\clip (0,0) circle ({r0});\\fill[{}] (0,0) circle ({r0});", col(2.0));
    for i in 0..lv.len() {
        let d = lv[i].0; if d >= 1.99 { continue; }
        let inner = if i + 1 < lv.len() { lv[i + 1].0 } else { d * 0.9 };
        let p: Vec<V> = dome(d).iter().map(|q| xy(q.0, (1.0 - q.1).max(0.0))).collect();
        let _ = writeln!(t, "\\fill[{}] {} -- ({:.3},{:.3}) -- ({:.3},{:.3}) -- cycle;", col((d * inner).sqrt()), poly(&p, false), 1.3 * p[80].0, 1.3 * p[80].1 + 0.2, 1.3 * p[0].0, 1.3 * p[0].1 + 0.2);
    }
    t.push_str("\\end{scope}\n");
    let _ = writeln!(t, "\\fill[white] (0,0) circle ({:.4});", r0 * 0.75);
    let _ = writeln!(t, "\\draw[line width=0.5pt] (0,0) circle ({r0});");
    let _ = writeln!(t, "\\draw[black!55,densely dashed,line width=0.4pt] (0,0) circle ({:.4}) (0,0) circle ({:.4});", r0 * 0.75, r0 * (1.0 - 0.5f64.powi(7)));
    let mut q: Vec<V> = vec![];
    for &(x, y, l) in &steps { let r = 1.0 - 0.5f64.powi(l as i32); let n = ((y - x) / 0.03).ceil() as usize; for i in 0..=n { q.push(xy(x + (y - x) * i as f64 / n as f64, r)); } }
    let _ = writeln!(t, "\\draw[line width=0.9pt,line join=round] {};", poly(&q, true));
    let _ = writeln!(t, "\\fill (0,{r0}) circle (0.05) node[above] {{$\\gamma$}};");
    // right: the part |alpha| <= w, unrolled; height -log2(1-|z|)
    let w = 0.8; let (x0, sx) = (7.3, 3.85); let (y0, sy) = (-2.0, 0.65);
    let top = 8.6;
    let pt = |a: f64, u: f64| (x0 + sx * a / w * 1.0, y0 + sy * (u - 2.0));
    let _ = writeln!(t, "\\begin{{scope}}\\clip ({:.3},{:.3}) rectangle ({:.3},{:.3});\\fill[{}] ({:.3},{:.3}) rectangle ({:.3},{:.3});", pt(-w, 0.0).0, pt(0.0, 2.0).1, pt(w, 0.0).0, pt(0.0, top).1, col(2.0), pt(-w, 0.0).0, pt(0.0, 2.0).1, pt(w, 0.0).0, pt(0.0, top).1);
    for i in 0..lv.len() {
        let d = lv[i].0; if d >= 1.99 { continue; }
        let inner = if i + 1 < lv.len() { lv[i + 1].0 } else { d * 0.9 };
        let am = 2.0 * (d / 2.0).asin();
        let mut p: Vec<V> = vec![pt(-am, 12.0)];
        for q in dome(d) { p.push(pt(q.0, (-(q.1.max(1e-4)).log2()).min(12.0))); }
        p.push(pt(am, 12.0));
        let _ = writeln!(t, "\\fill[{}] {};", col((d * inner).sqrt()), poly(&p, true));
    }
    t.push_str("\\end{scope}\n");
    for k in m..=mm { let _ = writeln!(t, "\\draw[black!55,densely dashed,line width=0.35pt] ({:.3},{:.3})--({:.3},{:.3});", pt(-w, 0.0).0, pt(0.0, k as f64).1, pt(w, 0.0).0, pt(0.0, k as f64).1); }
    let _ = writeln!(t, "\\node[left,font=\\footnotesize] at ({:.3},{:.3}) {{$1-s_m$}}; \\node[left,font=\\footnotesize] at ({:.3},{:.3}) {{$1-s_M$}}; \\node[left,font=\\footnotesize] at ({:.3},{:.3}) {{$|z|=1$}};", pt(-w, 0.0).0, pt(0.0, m as f64).1, pt(-w, 0.0).0, pt(0.0, mm as f64).1, pt(-w, 0.0).0, pt(0.0, top).1);
    let _ = writeln!(t, "\\draw[line width=0.5pt] ({:.3},{:.3})--({:.3},{:.3});", pt(-w, 0.0).0, pt(0.0, top).1, pt(w, 0.0).0, pt(0.0, top).1);
    let _ = writeln!(t, "\\fill ({:.3},{:.3}) circle (0.05) node[above] {{$\\gamma$}};", pt(0.0, top).0, pt(0.0, top).1);
    let mut q: Vec<V> = vec![];
    for &(x, y, l) in &steps { if y < -w || x > w { continue; } q.push(pt(x.max(-w), l as f64)); q.push(pt(y.min(w), l as f64)); }
    let _ = writeln!(t, "\\draw[line width=1.1pt,line join=round] {};", poly(&q, false));
    t.push_str("\\end{tikzpicture}\n");
    fs::write(format!("{dir}/steps.tikz"), t).unwrap();
}
/// a singular point with a tangent line, a simple annulus, and the two radii that cut the point off
fn fig_sector(dir: &str) {
    let q = 0.40f64; // scale from one block to the next
    let mut right: Vec<V> = vec![]; let mut left: Vec<V> = vec![];
    // both arcs from the outside to p = 0; block k lives in q^{k+1} <= |x| <= q^k and gets thinner by the factor th^k
    let th = 0.86f64;
    for k in 0..6 {
        let s = q.powi(k); let f = th.powi(k);
        // right arc: a double spiral with centre 0.71 and radius 0.125 f, else a gentle wave
        let rho = 0.125 * f; let c = 0.71;
        for i in 0..10 { let x = 1.0 - (1.0 - c - rho) * i as f64 / 10.0; right.push((s * x, 0.0)); }
        let phi = 14.0 * 1.45f64.powi(k);
        for v in double_spiral(rho, phi, 0.0012) { right.push((s * (c - v.0), s * v.1)); }
        // left arc: folds
        let y = 0.115 * f;
        for v in [(1.0, 0.0), (0.90, 0.0), (0.87, 0.9 * y), (0.60, 0.95 * y), (0.57, 0.62 * y), (0.80, 0.58 * y), (0.80, 0.24 * y), (0.56, 0.24 * y), (0.56, -0.12 * y), (0.84, -0.18 * y), (0.86, -0.8 * y), (0.585, -0.6 * y), (0.53, 0.0)] { left.push((-s * v.0, s * v.1)); }
    }
    let s = q.powi(6); right.push((s, 0.0)); left.push((-s, 0.0));
    let mut all: Vec<V> = left.clone(); all.push((0.0, 0.0)); all.extend(right.iter().rev());
    let ai = { let mut a: Vec<P> = all.iter().map(|v| rd((v.0 * 10.0, v.1 * 10.0))).collect(); a.dedup(); a };
    assert!(simple(&ai, false), "figure 4: arc not simple");
    // the annulus between block 0 and block 1 on both sides
    let r = q * 0.90f64.max(0.71 + 0.125 * th) + 0.002; let rr = 0.53f64.min(0.71 - 0.125) - 0.002;
    println!("figure 4: {} vertices, simple (exact); simple annulus {:.3} <= |z| <= {:.3}, ratio {:.3}", ai.len(), r, rr, rr / r);
    let mx = all.iter().filter(|v| v.0.hypot(v.1) > 1e-9).map(|v| (v.1 / v.0).abs().atan()).fold(0.0, f64::max);
    println!("  half opening of the double sector: {:.2} degrees", mx * 180.0 / PI);
    let e = mx * 1.02; let k = 6.6; let l = 1.08;
    let g = |v: V| (k * v.0, k * v.1);
    let mut t = String::from("\\begin{tikzpicture}[scale=1]\n");
    for sg in [1.0, -1.0] { let _ = writeln!(t, "\\fill[black!7] (0,0)--({:.3},{:.3})--({:.3},{:.3})--cycle;", sg * k * l * e.cos(), k * l * e.sin(), sg * k * l * e.cos(), -k * l * e.sin()); }
    let b = 1.42 * e; // the annulus is drawn in a sector only
    for a0 in [0.0, PI] {
        let mut p = vec![]; for i in 0..=30 { let a = a0 - b * 1.6 + 3.2 * b * i as f64 / 30.0; p.push(g((rr * a.cos(), rr * a.sin()))); }
        for i in (0..=30).rev() { let a = a0 - b * 1.6 + 3.2 * b * i as f64 / 30.0; p.push(g((r * a.cos(), r * a.sin()))); }
        let _ = writeln!(t, "\\fill[discC!18] {};", poly(&p, true));
        let _ = writeln!(t, "\\draw[discC,line width=0.6pt] {};\n\\draw[discC,line width=0.6pt] {};", poly(&p[0..31].to_vec(), false), poly(&p[31..62].to_vec(), false));
    }
    let _ = writeln!(t, "\\draw[line width=0.45pt,line join=round] {};", poly(&all.iter().map(|v| g(*v)).collect::<Vec<_>>(), false));
    let _ = writeln!(t, "\\draw[famC,line width=1.5pt] ({:.3},0)--({:.3},0);", -k * r, k * r);
    // a square with one corner in D(p, r_n) that is much larger than its distance from p does not fit into the sector
    let c0 = (0.16, -0.01); let h = 0.30; let a = 0.62f64; let (u, w) = ((h * a.cos(), h * a.sin()), (-h * a.sin(), h * a.cos()));
    let sq = [c0, (c0.0 + u.0, c0.1 + u.1), (c0.0 + u.0 + w.0, c0.1 + u.1 + w.1), (c0.0 + w.0, c0.1 + w.1)].map(g);
    let _ = writeln!(t, "\\draw[squareC,dashed,line width=0.8pt] {};", poly(&sq, true));
    let _ = writeln!(t, "\\fill (0,0) circle (0.06) node[below=2pt] {{$p$}}; \\fill[famC] ({:.3},0) circle (0.05) ({:.3},0) circle (0.05);", k * r, -k * r);
    let (yl, xl) = (-(rr * (1.6 * b).sin() * k) - 0.28, 1.0);
    let _ = writeln!(t, "\\node[discC!80!black,font=\\footnotesize] at ({:.3},{:.3}) {{$r_n\\le|z-p|\\le Cr_n$}}; \\node[discC!80!black,font=\\footnotesize] at ({:.3},{:.3}) {{$r_n\\le|z-p|\\le Cr_n$}};", xl * k * 0.45, yl, -xl * k * 0.45, yl);
    let _ = writeln!(t, "\\node[famC!80!black,font=\\footnotesize] at ({:.3},-0.62) {{$a_n$}}; \\node[famC!80!black,font=\\footnotesize] at ({:.3},-0.62) {{$b_n$}}; \\draw[famC!80!black,line width=0.3pt] ({:.3},-0.46)--({:.3},-0.07) ({:.3},-0.46)--({:.3},-0.07);", k * r - 0.27, -k * r + 0.27, k * r - 0.2, k * r - 0.02, -k * r + 0.2, -k * r + 0.02);
    t.push_str("\\end{tikzpicture}\n");
    fs::write(format!("{dir}/sector.tikz"), t).unwrap();
}
fn main() {
    let dir = std::env::args().nth(1).expect("output directory");
    // validation: known answers, and a negative case
    let sq: Vec<P> = vec![(0, 0), (10000, 0), (10000, 10000), (0, 10000)];
    assert!(simple(&sq, true));
    assert!(!simple(&[(0, 0), (10000, 10000), (10000, 0), (0, 10000)], true), "negative case");
    let tri: Vec<P> = vec![(0, 0), (30000, 0), (0, 30000)];
    let mut s: Vec<f64> = squares(&tri, 4000, 12345).iter().map(|s| { let (a, b) = (point(&tri, s.0[0], s.1[0]), point(&tri, s.0[1], s.1[1])); (a.0 - b.0).hypot(a.1 - b.1) }).collect();
    s.sort_by(|a, b| a.partial_cmp(b).unwrap());
    println!("validation: the right isosceles triangle with legs 3 has two inscribed squares, of sides sqrt 2 and 3/2; found {s:.4?}");
    assert!(s.len() == 2 && (s[0] - 2f64.sqrt()).abs() < 1e-9 && (s[1] - 1.5).abs() < 1e-9);
    fig1(&dir);
    fig_action(&dir);
    fig_steps(&dir);
    fig_sector(&dir);
}
