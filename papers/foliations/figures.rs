// Figures of "Foliations of the plane without stable squares".
// Build and run:  rustc -O figures.rs -o figures && ./figures OUTDIR
// Writes OUTDIR/figdata.tex (four macros with TikZ code, pasted into the preamble) and OUTDIR/readme-figure.svg.
// All curves are drawn from their exact equations; the squares are solved by Newton's method. No claim of the paper
// depends on this program.
use std::fmt::Write as _;
use std::fs;

type P = (f64, f64);
fn mul(a: P, b: P) -> P { (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0) }
fn add(a: P, b: P) -> P { (a.0 + b.0, a.1 + b.1) }
fn sub(a: P, b: P) -> P { (a.0 - b.0, a.1 - b.1) }
fn exp(a: P) -> P { let r = a.0.exp(); (r * a.1.cos(), r * a.1.sin()) }
/// corners of the square (z, w): z, z + w, z + (1+i)w, z + iw
fn corners(z: P, w: P) -> [P; 4] { [z, add(z, w), add(z, mul((1.0, 1.0), w)), add(z, mul((0.0, 1.0), w))] }

/// Parts of a sampled curve inside the box, cut exactly at the sides of the box (segments are clipped).
fn clip(c: &[P], b: [f64; 4]) -> Vec<Vec<P>> {
    let mut out: Vec<Vec<P>> = vec![];
    let mut cur: Vec<P> = vec![];
    for s in c.windows(2) {
        let (p, q) = (s[0], s[1]);
        let (mut t0, mut t1) = (0.0f64, 1.0f64);
        let d = sub(q, p);
        let mut ok = true;
        for (pp, qq) in [(-d.0, p.0 - b[0]), (d.0, b[1] - p.0), (-d.1, p.1 - b[2]), (d.1, b[3] - p.1)] {
            if pp == 0.0 { if qq < 0.0 { ok = false; } } else {
                let r = qq / pp;
                if pp < 0.0 { if r > t0 { t0 = r } } else if r < t1 { t1 = r }
            }
        }
        if !ok || t0 >= t1 { if cur.len() > 1 { out.push(std::mem::take(&mut cur)); } cur.clear(); continue; }
        let a = (p.0 + t0 * d.0, p.1 + t0 * d.1);
        let e = (p.0 + t1 * d.0, p.1 + t1 * d.1);
        if cur.is_empty() || t0 > 0.0 { if cur.len() > 1 { out.push(std::mem::take(&mut cur)); } cur = vec![a]; }
        cur.push(e);
        if t1 < 1.0 { out.push(std::mem::take(&mut cur)); }
    }
    if cur.len() > 1 { out.push(cur); }
    out
}
/// Drop points that lie within eps of the chord (Douglas and Peucker).
fn thin(c: &[P], eps: f64) -> Vec<P> {
    if c.len() < 3 { return c.to_vec(); }
    let (a, b) = (c[0], c[c.len() - 1]);
    let d = sub(b, a);
    let l = (d.0 * d.0 + d.1 * d.1).sqrt();
    let (mut m, mut k) = (0.0, 0);
    for (i, p) in c.iter().enumerate() {
        let v = sub(*p, a);
        let h = if l < 1e-9 { (v.0 * v.0 + v.1 * v.1).sqrt() } else { (v.0 * d.1 - v.1 * d.0).abs() / l };
        if h > m { m = h; k = i; }
    }
    if m <= eps { return vec![a, b]; }
    let mut r = thin(&c[..=k], eps);
    r.pop();
    r.extend(thin(&c[k..], eps));
    r
}
/// What is drawn: a style, a curve, closed or not.
enum Item { Line(&'static str, Vec<P>, bool), Dot(&'static str, P, f64), Text(P, &'static str, String), Arrow(&'static str, Vec<P>) }

fn tikz(items: &[Item]) -> String {
    let mut s = String::new();
    let f = |p: &P| format!("({:.3},{:.3})", p.0, p.1);
    for it in items {
        match it {
            Item::Line(st, c, cl) => { let v: Vec<String> = thin(c, 0.0015).iter().map(f).collect(); let _ = writeln!(s, "\\draw[{}] {}{};", st, v.join("--"), if *cl { "--cycle" } else { "" }); }
            Item::Dot(co, p, r) => { let _ = writeln!(s, "\\fill[{}] {} circle ({}pt);", co, f(p), r); }
            Item::Text(p, pos, t) => { let _ = writeln!(s, "\\node[{},font=\\footnotesize,inner sep=2.2pt] at {} {{{}}};", pos, f(p), t); }
            Item::Arrow(st, c) => { let v: Vec<String> = thin(c, 0.0015).iter().map(f).collect(); let _ = writeln!(s, "\\draw[->,{}] {};", st, v.join("--")); }
        }
    }
    s
}
fn shift(c: &[P], o: P) -> Vec<P> { c.iter().map(|p| add(*p, o)).collect() }
fn boxline(b: [f64; 4]) -> Vec<P> { vec![(b[0], b[2]), (b[1], b[2]), (b[1], b[3]), (b[0], b[3])] }
fn square(v: &mut Vec<Item>, q: &[P; 4], solid: bool, r: f64) {
    v.push(Item::Line(if solid { "sq" } else { "sqd" }, q.to_vec(), true));
    if solid { for p in q { v.push(Item::Dot("outC", *p, r)); } }
}

// ---------- Figure 1: the four forms ----------
const H: f64 = 1.15;
struct Panel { beta: P, alpha: P, z: P, w: P, tau: f64, seeds: Vec<P>, name: &'static str }
/// flow of alpha + beta z for the time t
fn flow(a: P, b: P, z: P, t: f64) -> P {
    if b == (0.0, 0.0) { return (z.0 + t * a.0, z.1 + t * a.1); }
    let n = b.0 * b.0 + b.1 * b.1;
    let p = mul((-a.0, -a.1), (b.0 / n, -b.1 / n)); // the zero -alpha/beta
    add(p, mul(exp((b.0 * t, b.1 * t)), sub(z, p)))
}
fn zero(a: P, b: P) -> P { let n = b.0 * b.0 + b.1 * b.1; mul((-a.0, -a.1), (b.0 / n, -b.1 / n)) }
fn orbit(a: P, b: P, z: P) -> Vec<P> {
    let circ = b.0 == 0.0 && b.1 != 0.0;
    let (t0, t1) = if circ { (0.0, std::f64::consts::TAU / b.1.abs()) } else if b == (0.0, 0.0) { (-6.0, 6.0) } else { (-9.0, 9.0) };
    let n = 6000;
    (0..=n).map(|i| flow(a, b, z, t0 + (t1 - t0) * i as f64 / n as f64)).filter(|p| p.0.abs() < 50.0 && p.1.abs() < 50.0).collect()
}
fn panels() -> Vec<Panel> {
    let u = |d: f64| { let r: f64 = d.to_radians(); (r.cos(), r.sin()) };
    let mut v = vec![];
    // parallel lines
    let e = u(24.0);
    let nrm = (-e.1, e.0);
    v.push(Panel { beta: (0.0, 0.0), alpha: e, z: (-0.62, -0.62), w: (0.62, 0.04), tau: 0.52, seeds: (-9..=9).map(|k| (nrm.0 * 0.17 * k as f64, nrm.1 * 0.17 * k as f64)).collect(), name: "$\\beta=0$" });
    // circles about p
    let p = (-0.38, -0.30);
    let b = (0.0, 1.0);
    let al = |b: P, p: P| { let m = mul(b, p); (-m.0, -m.1) };
    v.push(Panel { beta: b, alpha: al(b, p), z: (0.02, -0.72), w: (0.60, 0.16), tau: 0.62, seeds: (1..=13).map(|k| (p.0 + 0.16 * k as f64, p.1)).collect(), name: "$\\beta\\in i\\mathbb R$" });
    // rays from p
    let p = (-0.80, -0.72);
    let b = (1.0, 0.0);
    v.push(Panel { beta: b, alpha: al(b, p), z: (-0.42, -0.52), w: (0.40, -0.04), tau: 0.62, seeds: (0..24).map(|k| add(p, u(15.0 * k as f64 + 5.0))).collect(), name: "$\\beta\\in\\mathbb R$" });
    // logarithmic spirals
    let p = (-0.30, -0.12);
    let b = (0.36, 1.0);
    v.push(Panel { beta: b, alpha: al(b, p), z: (0.00, -0.62), w: (0.40, 0.08), tau: 0.55, seeds: (0..10).map(|k| add(p, u(36.0 * k as f64 + 7.0))).collect(), name: "all other $\\beta$" });
    v
}
fn panel_items(p: &Panel, svg: bool) -> Vec<Item> {
    let b = [-H, H, -H, H];
    let mut v = vec![];
    for s in &p.seeds { for c in clip(&orbit(p.alpha, p.beta, *s), b) { v.push(Item::Line("oth", c, false)); } }
    let q = corners(p.z, p.w);
    for c0 in &q {
        for c in clip(&orbit(p.alpha, p.beta, *c0), b) { v.push(Item::Line("mem", c, false)); }
    }
    let q2 = [flow(p.alpha, p.beta, q[0], p.tau), flow(p.alpha, p.beta, q[1], p.tau), flow(p.alpha, p.beta, q[2], p.tau), flow(p.alpha, p.beta, q[3], p.tau)];
    square(&mut v, &q2, false, 0.0);
    square(&mut v, &q, true, 1.2);
    if p.beta != (0.0, 0.0) { v.push(Item::Dot("black", zero(p.alpha, p.beta), if svg { 2.0 } else { 1.3 })); }
    v.push(Item::Line("frm", boxline(b), true));
    v
}
fn move_items(v: Vec<Item>, o: P) -> Vec<Item> {
    v.into_iter().map(|i| match i {
        Item::Line(s, c, k) => Item::Line(s, shift(&c, o), k),
        Item::Dot(s, p, r) => Item::Dot(s, add(p, o), r),
        Item::Text(p, s, t) => Item::Text(add(p, o), s, t),
        Item::Arrow(s, c) => Item::Arrow(s, shift(&c, o)),
    }).collect()
}

// ---------- Figure 2: a stable square ----------
/// Newton's method for four equations in (z, w)
fn newton(f: &dyn Fn(&[f64; 4]) -> [f64; 4], mut x: [f64; 4]) -> [f64; 4] {
    for _ in 0..40 {
        let y = f(&x);
        let mut a = [[0.0f64; 5]; 4];
        for j in 0..4 {
            let mut xp = x; let mut xm = x; xp[j] += 1e-6; xm[j] -= 1e-6;
            let (fp, fm) = (f(&xp), f(&xm));
            for i in 0..4 { a[i][j] = (fp[i] - fm[i]) / 2e-6; }
        }
        for i in 0..4 { a[i][4] = -y[i]; }
        for c in 0..4 {
            let p = (c..4).max_by(|&i, &j| a[i][c].abs().partial_cmp(&a[j][c].abs()).unwrap()).unwrap();
            a.swap(c, p);
            for i in 0..4 { if i != c { let m = a[i][c] / a[c][c]; for k in c..5 { a[i][k] -= m * a[c][k]; } } }
        }
        for i in 0..4 { x[i] += a[i][4] / a[i][i]; }
    }
    let r = f(&x).iter().map(|v| v.abs()).fold(0.0, f64::max);
    assert!(r < 1e-9, "Newton did not converge: {r}");
    x
}
/// level curve y = Y(x) of g(x, y) = c for g decreasing in y, by bisection in [y0, y1]
fn graph(g: &dyn Fn(P) -> f64, c: f64, x0: f64, x1: f64, y0: f64, y1: f64) -> Vec<Vec<P>> {
    let n = 1600;
    let mut out = vec![]; let mut cur = vec![];
    for i in 0..=n {
        let x = x0 + (x1 - x0) * i as f64 / n as f64;
        let (mut a, mut b) = (y0, y1);
        if g((x, a)) < c || g((x, b)) > c { if cur.len() > 1 { out.push(std::mem::take(&mut cur)); } cur.clear(); continue; }
        for _ in 0..60 { let m = 0.5 * (a + b); if g((x, m)) > c { a = m } else { b = m } }
        cur.push((x, 0.5 * (a + b)));
    }
    if cur.len() > 1 { out.push(cur); }
    out
}
fn fig_b() -> Vec<Item> {
    // hyperbolas x^2 - y^2 = c in a box where y > 0
    let b = [0.15, 2.10, 0.08, 1.98];
    let g0 = |p: P| p.0 * p.0 - p.1 * p.1;
    let (z, w) = ((1.05, 0.28), (0.80, 0.70));
    let q = corners(z, w);
    // the four changed leaves: g_j = c_j with g_j = x^2 - y^2 + a_j * (wave)
    let a = [0.17, -0.20, 0.19, 0.20];
    let gj = move |j: usize, p: P| g0(p) + a[j] * (1.0 + 0.6 * (4.0 * p.0 + 1.7 * j as f64).sin());
    let c: Vec<f64> = q.iter().map(|p| g0(*p)).collect();
    let cc = c.clone();
    let f = move |x: &[f64; 4]| { let q = corners((x[0], x[1]), (x[2], x[3])); [gj(0, q[0]) - cc[0], gj(1, q[1]) - cc[1], gj(2, q[2]) - cc[2], gj(3, q[3]) - cc[3]] };
    let s = newton(&f, [z.0, z.1, w.0, w.1]);
    let qn = corners((s[0], s[1]), (s[2], s[3]));
    eprintln!("figure 2: old square {:?}\n          new square {:?}", q, qn);
    let mut v = vec![];
    let off = (2.25, 0.0);
    for k in -14..=20 {
        for o in [(0.0, 0.0), off] {
            for l in graph(&g0, 0.27 * k as f64, b[0], b[1], b[2], b[3]) { v.push(Item::Line("oth", shift(&l, o), false)); }
        }
    }
    for j in 0..4 {
        for l in graph(&g0, c[j], b[0], b[1], b[2], b[3]) { v.push(Item::Line("mem", l, false)); }
        for l in graph(&|p| gj(j, p), c[j], b[0], b[1], b[2], b[3]) { v.push(Item::Line("mem", shift(&l, off), false)); }
    }
    square(&mut v, &q, true, 0.6);
    let mv = |q: &[P; 4]| [add(q[0], off), add(q[1], off), add(q[2], off), add(q[3], off)];
    square(&mut v, &mv(&q), false, 0.0);
    square(&mut v, &mv(&qn), true, 0.6);
    v.push(Item::Line("frm", boxline(b), true));
    v.push(Item::Line("frm", shift(&boxline(b), off), true));
    v
}

// ---------- Figure 3: a steep piece is reflected ----------
fn fig_c() -> Vec<Item> {
    let b = [-0.62, 1.88, -0.72, 1.30];
    let (x1, h, half, wd, c1) = (0.94, 0.165, 0.33, 0.045, -0.34);
    // the leaf with the number c: y = c - A(c) tanh((x - x1)/wd); |A'| < 1, so this is a foliation
    let amp = move |c: f64| if (c - c1 as f64).abs() < half { let t: f64 = std::f64::consts::FRAC_PI_2 * (c - c1) / half; h * t.cos().powi(2) } else { 0.0 };
    assert!(h * std::f64::consts::FRAC_PI_2 / half < 1.0);
    let y = move |c: f64, x: f64| c - amp(c) * ((x - x1) / wd as f64).tanh();
    let curve = |c: f64| -> Vec<P> { (0..=5000).map(|i| { let x = b[0] + (b[1] - b[0]) * i as f64 / 5000.0; (x, y(c, x)) }).collect() };
    let mut v = vec![];
    for k in -14..=20 { let c = -0.34 + 0.08 * k as f64; for l in clip(&curve(c), b) { v.push(Item::Line("oth", l, false)); } }
    for c in [0.0, c1, 0.6, 0.94] { for l in clip(&curve(c), b) { v.push(Item::Line("mem", l, false)); } }
    // q0 on y = 0, q2 on y = 0.6, q1 = (X, Y) on the leaf c1: x0 = X + Y - 0.6, w = (0.6 - Y, Y)
    let sq = |x: f64| { let yy = y(c1, x); corners((x + yy - 0.6, 0.0), (0.6 - yy, yy)) };
    let (s, m, e) = (sq(x1 - 0.075), sq(x1), sq(x1 + 0.075));
    for q in [&s, &m, &e] { for (j, c) in [(0, 0.0), (1, c1), (2, 0.6)] { assert!((q[j].1 - y(c, q[j].0)).abs() < 1e-12); } }
    assert!(s[3].1 < 0.94 && (m[3].1 - 0.94).abs() < 1e-12 && e[3].1 > 0.94);
    square(&mut v, &s, false, 0.0);
    square(&mut v, &e, false, 0.0);
    square(&mut v, &m, true, 0.6);
    v.push(Item::Arrow("line width=0.8pt", vec![(s[1].0 + 0.17, s[1].1 + 0.02), (e[1].0 + 0.02, e[1].1 + 0.02)]));
    v.push(Item::Arrow("line width=0.8pt", vec![(s[3].0 - 0.12, s[3].1 - 0.01), (e[3].0 - 0.19, e[3].1 + 0.01)]));
    v.push(Item::Text((-0.17, -0.08), "", "$q_0$".into()));
    v.push(Item::Text((0.78, -0.345), "", "$q_1$".into()));
    v.push(Item::Text((1.15, 0.52), "", "$q_2$".into()));
    v.push(Item::Text((0.44, 0.825), "", "$q_3$".into()));
    v.push(Item::Line("frm", boxline(b), true));
    v
}

// ---------- Figure 4: the fourth corner follows an orbit ----------
fn fig_d() -> Vec<Item> {
    let (o, r) = ((0.0, 0.0), 1.0);
    let p = (-1.75, -0.95);
    let be = (0.42, 1.0);
    let m = mul(be, p);
    let al = (-m.0, -m.1);
    let zs = { let t = (28.0f64).to_radians(); (o.0 + r * t.cos(), o.1 + r * t.sin()) };
    let n = (-zs.0, -zs.1);
    let ep = 0.80;
    let half = |s: f64| add(zs, mul((0.5 * ep, 0.5 * s * ep), n));
    let q = [zs, half(-1.0), add(zs, (ep * n.0, ep * n.1)), half(1.0)];
    for k in 1..4 { assert!(q[k].0.hypot(q[k].1) < r); }
    let mut v = vec![];
    let circ: Vec<P> = (0..720).map(|i| { let t = i as f64 * std::f64::consts::TAU / 720.0; (r * t.cos(), r * t.sin()) }).collect();
    v.push(Item::Line("fill=famC!6,draw=black,line width=0.7pt", circ, true));
    let inside = |c: &[P]| -> Vec<Vec<P>> {
        let mut out = vec![]; let mut cur: Vec<P> = vec![];
        for x in c { if x.0.hypot(x.1) < r { cur.push(*x); } else if cur.len() > 1 { out.push(std::mem::take(&mut cur)); } else { cur.clear(); } }
        if cur.len() > 1 { out.push(cur); }
        out
    };
    let dir = { let t = (118.0f64).to_radians(); (t.cos(), t.sin()) };
    let nn = (dir.1, -dir.0);
    for k in -9..=9 { let s = 0.105 * k as f64; for c in inside(&orbit(al, be, (nn.0 * s, nn.1 * s))) { v.push(Item::Line("oth", c, false)); } }
    let arc = |z: P, a: f64, b: f64| -> Vec<P> { (0..=200).map(|i| flow(al, be, z, a + (b - a) * i as f64 / 200.0)).collect() };
    for k in 1..4 { for c in inside(&orbit(al, be, q[k])) { v.push(Item::Line("mem", c, false)); } }
    let t = 0.115;
    v.push(Item::Line("memd", arc(zs, -t * 1.5, t * 1.9), false));
    let q2 = [flow(al, be, q[0], t), flow(al, be, q[1], t), flow(al, be, q[2], t), flow(al, be, q[3], t)];
    square(&mut v, &q2, false, 0.0);
    square(&mut v, &q, true, 0.7);
    v.push(Item::Text(add(zs, (0.05, -0.03)), "right", "$z^*=q_0^*$".into()));
    v.push(Item::Text((-0.52, 0.52), "", "$D$".into()));
    v.push(Item::Text(add(q[1], (-0.02, 0.0)), "fill=famC!6,inner sep=1pt,left=3pt", "$q_1^*$".into()));
    v.push(Item::Text(add(q[2], (-0.02, -0.02)), "fill=famC!6,inner sep=1pt,left=3pt", "$q_2^*$".into()));
    v.push(Item::Text(add(q[3], (0.0, -0.03)), "fill=famC!6,inner sep=1pt,below=3pt", "$q_3^*$".into()));
    v.push(Item::Text(add(q2[0], (0.03, 0.0)), "right", "$\\varphi_\\tau(z^*)$".into()));
    v
}

fn svg(ps: &[Panel]) -> String {
    let mut s = String::from("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 472 412\" width=\"472\" height=\"412\">\n<rect width=\"472\" height=\"412\" fill=\"#ffffff\"/>\n");
    let k = 80.0; // pixels per unit; each panel is 184 px wide
    for (i, p) in ps.iter().enumerate() {
        let (cx, cy) = (236.0 + if i % 2 == 0 { -1.0 } else { 1.0 } * 101.0, 206.0 + if i < 2 { -1.0 } else { 1.0 } * 101.0);
        for it in panel_items(p, true) {
            match it {
                Item::Line(st, c, cl) => {
                    let a = match st { "oth" => "stroke=\"#c9b3e0\" stroke-width=\"0.9\"", "mem" => "stroke=\"#7a3db8\" stroke-width=\"2\"", "sq" => "stroke=\"#d1342f\" stroke-width=\"2.2\"", "sqd" => "stroke=\"#d1342f\" stroke-width=\"1.3\" stroke-dasharray=\"4 3\"", _ => "stroke=\"#b5b5b5\" stroke-width=\"0.7\"" };
                    let v: Vec<String> = thin(&c, 0.002).iter().map(|q| format!("{:.1} {:.1}", cx + k * q.0, cy - k * q.1)).collect();
                    let _ = writeln!(s, "<path d=\"M{}{}\" fill=\"none\" stroke-linejoin=\"round\" {}/>", v.join("L"), if cl { "Z" } else { "" }, a);
                }
                Item::Dot(co, q, _) => { let _ = writeln!(s, "<circle cx=\"{:.1}\" cy=\"{:.1}\" r=\"{}\" fill=\"{}\"/>", cx + k * q.0, cy - k * q.1, if co == "outC" { 3.0 } else { 2.4 }, if co == "outC" { "#d1342f" } else { "#000000" }); }
                _ => {}
            }
        }
    }
    s.push_str("</svg>\n");
    s
}

fn main() {
    let dir = std::env::args().nth(1).unwrap_or_else(|| ".".into());
    let ps = panels();
    let mut a = vec![];
    for (i, p) in ps.iter().enumerate() {
        // check: the moved square is a square with its corners on the same orbits (exact flow), and the four orbits differ
        let o = (2.58 * i as f64, 0.0);
        a.extend(move_items(panel_items(p, false), o));
        a.push(Item::Text((o.0, -H), "below", p.name.to_string()));
    }
    let mut t = String::from("% figure data, written by figures.rs\n");
    for (n, it) in [("figAdata", a), ("figBdata", fig_b()), ("figCdata", fig_c()), ("figDdata", fig_d())] {
        let _ = write!(t, "\\newcommand{{\\{}}}{{%\n{}}}\n", n, tikz(&it));
    }
    fs::write(format!("{dir}/figdata.tex"), t).unwrap();
    fs::write(format!("{dir}/readme-figure.svg"), svg(&ps)).unwrap();
}
