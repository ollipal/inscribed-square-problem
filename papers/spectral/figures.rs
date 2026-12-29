// Pictures of "The spectral invariants of Greene and Lobb: construction and bounds".
// Build and run:  rustc -O figures.rs -o figures && ./figures <output directory>
// Writes the TikZ pictures fig1.tikz ... fig5.tikz and readme-figure.svg.
// Everything is computed in floating point: these are pictures, no statement of the paper depends on them.
use std::f64::consts::PI;
use std::fmt::Write as _;
use std::fs;

type P = (f64, f64);

/// A smooth closed curve, given by a function of t in [0,1).
struct Curve { f: Box<dyn Fn(f64) -> P> }

impl Curve {
    fn at(&self, t: f64) -> P { (self.f)(t) }
    fn area(&self) -> f64 {
        let n = 20000;
        (0..n).map(|i| { let a = self.at(i as f64 / n as f64); let b = self.at((i + 1) as f64 / n as f64); 0.5 * (a.0 * b.1 - a.1 * b.0) }).sum()
    }
}

fn sub(a: P, b: P) -> P { (a.0 - b.0, a.1 - b.1) }
fn mid(a: P, b: P) -> P { ((a.0 + b.0) / 2.0, (a.1 + b.1) / 2.0) }
fn cross(a: P, b: P) -> f64 { a.0 * b.1 - a.1 * b.0 }
fn norm(a: P) -> f64 { a.0.hypot(a.1) }

/// A theta-rectangle as parameters (z, z', w, w'): Newton's method for z+w = z'+w', z'-w' = e^{i theta}(z-w).
fn rectangle(c: &Curve, theta: f64, start: [f64; 4]) -> Option<[f64; 4]> {
    let g = |x: &[f64; 4]| -> [f64; 4] {
        let (z, z1, w, w1) = (c.at(x[0]), c.at(x[1]), c.at(x[2]), c.at(x[3]));
        let d = sub(z, w);
        let r = (d.0 * theta.cos() - d.1 * theta.sin(), d.0 * theta.sin() + d.1 * theta.cos());
        [z.0 + w.0 - z1.0 - w1.0, z.1 + w.1 - z1.1 - w1.1, z1.0 - w1.0 - r.0, z1.1 - w1.1 - r.1]
    };
    let mut x = start;
    for _ in 0..60 {
        let y = g(&x);
        let mut m = [[0.0f64; 5]; 4];
        for j in 0..4 {
            let h = 1e-6;
            let (mut p, mut q) = (x, x);
            p[j] += h; q[j] -= h;
            let (gp, gq) = (g(&p), g(&q));
            for i in 0..4 { m[i][j] = (gp[i] - gq[i]) / (2.0 * h); }
        }
        for i in 0..4 { m[i][4] = -y[i]; }
        for i in 0..4 {
            let k = (i..4).max_by(|&a, &b| m[a][i].abs().partial_cmp(&m[b][i].abs()).unwrap()).unwrap();
            m.swap(i, k);
            if m[i][i].abs() < 1e-12 { return None; }
            for r in 0..4 { if r != i { let q = m[r][i] / m[i][i]; for s in i..5 { m[r][s] -= q * m[i][s]; } } }
        }
        let step: Vec<f64> = (0..4).map(|i| m[i][4] / m[i][i]).collect();
        let size = step.iter().fold(0.0f64, |a, b| a.max(b.abs()));
        let damp = if size > 0.02 { 0.02 / size } else { 1.0 };
        for i in 0..4 { x[i] += damp * step[i]; }
        if size < 1e-13 { return Some(x); }
    }
    None
}

/// Area swept from the point m along the arc of the curve from parameter a to parameter b.
fn swept(c: &Curve, m: P, a: f64, b: f64) -> f64 {
    let n = 4000;
    (0..n).map(|i| { let p = sub(c.at(a + (b - a) * i as f64 / n as f64), m); let q = sub(c.at(a + (b - a) * (i + 1) as f64 / n as f64), m); 0.5 * cross(p, q) }).sum()
}

/// The arcs z -> z', w -> w' for which the direction of the chord turns by theta: returns (b1, b2) with z' = c(b1), w' = c(b2).
fn arcs(c: &Curve, x: &[f64; 4], theta: f64) -> (f64, f64) {
    let wrap = |t: f64| t - t.floor();
    for i in -2..3i32 { for j in -2..3i32 {
        let b1 = x[0] + wrap(x[1] - x[0]) + i as f64; let b2 = x[2] + wrap(x[3] - x[2]) + j as f64;
        // the lifted pair must stay in one fundamental strip: t2 - t1 stays between two consecutive integers
        let s0 = (x[2] - x[0]).floor(); let s1 = (b2 - b1).floor();
        if s0 != s1 { continue; }
        let n = 4000; let mut ang = 0.0;
        let mut p = sub(c.at(x[0]), c.at(x[2]));
        for k in 1..=n { let u = k as f64 / n as f64; let q = sub(c.at(x[0] + (b1 - x[0]) * u), c.at(x[2] + (b2 - x[2]) * u)); ang += cross(p, q).atan2(p.0 * q.0 + p.1 * q.1); p = q; }
        if (ang - theta).abs() < 1e-6 { return (b1, b2); }
    } }
    panic!("no arcs found");
}

/// All theta-rectangles up to the swap, with their actions, from a grid of starting points.
fn all_rectangles(c: &Curve, theta: f64, grid: usize) -> Vec<([f64; 4], f64)> {
    let mut out: Vec<([f64; 4], f64, [P; 4])> = vec![];
    let n = grid;
    for i in 0..n { for j in 0..n { for k in 0..n {
        let s = [i as f64 / n as f64, j as f64 / n as f64, i as f64 / n as f64 + 0.5, k as f64 / n as f64];
        if let Some(x) = rectangle(c, theta, s) {
            let q = [c.at(x[0]), c.at(x[1]), c.at(x[2]), c.at(x[3])];
            if norm(sub(q[0], q[2])) < 1e-3 { continue; }
            if out.iter().any(|o| (norm(sub(o.2[0], q[0])) < 1e-6 && norm(sub(o.2[2], q[2])) < 1e-6) || (norm(sub(o.2[0], q[2])) < 1e-6 && norm(sub(o.2[2], q[0])) < 1e-6)) { continue; }
            let m = mid(q[0], q[2]);
            let (b1, b2) = arcs(c, &x, theta);
            let a = swept(c, m, x[0], b1) + swept(c, m, x[2], b2);
            out.push((x, a, q));
        }
    } } }
    let mut v: Vec<([f64; 4], f64)> = out.into_iter().map(|o| (o.0, o.1)).collect();
    v.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap());
    v
}

fn path(pts: &[P], closed: bool) -> String {
    let mut s = String::new();
    for (i, p) in pts.iter().enumerate() { if i > 0 { s.push_str("--"); } write!(s, "({:.3},{:.3})", p.0, p.1).unwrap(); if i % 8 == 7 { s.push('\n'); } }
    if closed { s.push_str("--cycle"); }
    s
}
fn sample(c: &Curve, a: f64, b: f64, n: usize) -> Vec<P> { (0..=n).map(|i| c.at(a + (b - a) * i as f64 / n as f64)).collect() }
fn sector(c: &Curve, m: P, a: f64, b: f64, n: usize) -> Vec<P> { let mut v = vec![m]; v.extend(sample(c, a, b, n)); v }

fn corners(q: &[P; 4]) -> String { q.iter().map(|p| format!("\\fill[squareC] ({:.3},{:.3}) ++(-1.3pt,-1.3pt) rectangle ++(2.6pt,2.6pt);\n", p.0, p.1)).collect() }

/// Figure 1: an oval with its two theta-rectangles of least and largest action.
fn main_figure(dir: &str) {
    // oval with support function h(u) = 1 + 0.19 cos 2u + 0.035 cos(3u+0.6) + 0.004 sin 5u (radius of curvature h + h'' > 0)
    let sup = |u: f64| 1.0 + 0.19 * (2.0 * u).cos() + 0.035 * (3.0 * u + 0.6).cos() + 0.004 * (5.0 * u).sin();
    let dsup = |u: f64| -0.38 * (2.0 * u).sin() - 0.105 * (3.0 * u + 0.6).sin() + 0.02 * (5.0 * u).cos();
    let min_curv = (0..3600).map(|i| { let u = i as f64 * PI / 1800.0; 1.0 - 0.57 * (2.0 * u).cos() - 0.28 * (3.0 * u + 0.6).cos() - 0.096 * (5.0 * u).sin() }).fold(9.0f64, f64::min);
    assert!(min_curv > 0.0, "the curve of figure 1 is not an oval");
    let sc = 2.0;
    let c = Curve { f: Box::new(move |t: f64| { let u = 2.0 * PI * t; let (h, d) = (sup(u), dsup(u)); (sc * (h * u.cos() - d * u.sin()), sc * (h * u.sin() + d * u.cos())) }) };
    let theta = PI / 3.0;
    let rs = all_rectangles(&c, theta, 16);
    let area = c.area();
    println!("figure 1: least radius of curvature {:.3} (must be positive); area {:.4}; {} rectangles, actions {:?}", min_curv, area, rs.len(), rs.iter().map(|r| r.1).collect::<Vec<_>>());
    let pick = [&rs[0], &rs[rs.len() - 1]];
    let mut s = String::from("\\begin{tikzpicture}[line join=round]\n");
    let mut svg = String::from("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 472 412\" font-family=\"serif\">\n<rect width=\"472\" height=\"412\" fill=\"#ffffff\"/>\n");
    for (k, r) in pick.iter().enumerate() {
        let x = &r.0; let q = [c.at(x[0]), c.at(x[1]), c.at(x[2]), c.at(x[3])]; let m = mid(q[0], q[2]);
        let (b1, b2) = arcs(&c, x, theta);
        let col = if k == 0 { "discC" } else { "famC" }; let hex = if k == 0 { "#2A7DE1" } else { "#7A3DB8" };
        writeln!(s, "\\begin{{scope}}[xshift={:.1}cm]", 6.6 * k as f64).unwrap();
        for (a, b) in [(x[0], b1), (x[2], b2)] { writeln!(s, "\\fill[{}!28] {};", col, path(&sector(&c, m, a, b, 40), true)).unwrap(); }
        writeln!(s, "\\draw[line width=1.3pt] {};", path(&sample(&c, 0.0, 1.0, 160)[..160].to_vec(), true)).unwrap();
        writeln!(s, "\\draw[gray,dashed,line width=0.5pt] ({:.3},{:.3})--({:.3},{:.3}) ({:.3},{:.3})--({:.3},{:.3});", q[0].0, q[0].1, q[2].0, q[2].1, q[1].0, q[1].1, q[3].0, q[3].1).unwrap();
        writeln!(s, "\\draw[squareC,line width=0.9pt] ({:.3},{:.3})--({:.3},{:.3})--({:.3},{:.3})--({:.3},{:.3})--cycle;", q[0].0, q[0].1, q[1].0, q[1].1, q[2].0, q[2].1, q[3].0, q[3].1).unwrap();
        s.push_str(&corners(&q));
        let names = ["z", "z'", "w", "w'"];
        for i in 0..4 { let d = sub(q[i], m); let l = norm(d); writeln!(s, "\\node at ({:.3},{:.3}) {{\\small ${}$}};", q[i].0 + 0.27 * d.0 / l, q[i].1 + 0.27 * d.1 / l, names[i]).unwrap(); }
        writeln!(s, "\\node at (0,-2.45) {{\\small shaded area $=\\ell_{}$}};\n\\end{{scope}}", k + 1).unwrap();
        // svg
        let (ox, oy, u) = (170.0, 103.0 + 206.0 * k as f64, 57.0);
        let pt = |p: P| format!("{:.1},{:.1}", ox + u * p.0, oy - u * p.1);
        let poly = |v: &[P]| v.iter().map(|&p| pt(p)).collect::<Vec<_>>().join(" ");
        for (a, b) in [(x[0], b1), (x[2], b2)] { writeln!(svg, "<polygon points=\"{}\" fill=\"{}\" fill-opacity=\"0.25\"/>", poly(&sector(&c, m, a, b, 60)), hex).unwrap(); }
        writeln!(svg, "<polygon points=\"{}\" fill=\"none\" stroke=\"#000000\" stroke-width=\"2.2\" stroke-linejoin=\"round\"/>", poly(&sample(&c, 0.0, 1.0, 240)[..240])).unwrap();
        for (a, b) in [(0, 2), (1, 3)] { writeln!(svg, "<polyline points=\"{} {}\" fill=\"none\" stroke=\"#888888\" stroke-width=\"1\" stroke-dasharray=\"4 3\"/>", pt(q[a]), pt(q[b])).unwrap(); }
        writeln!(svg, "<polygon points=\"{}\" fill=\"none\" stroke=\"#D1342F\" stroke-width=\"1.8\"/>", poly(&q)).unwrap();
        for p in q.iter() { writeln!(svg, "<rect x=\"{:.1}\" y=\"{:.1}\" width=\"7\" height=\"7\" fill=\"#D1342F\"/>", ox + u * p.0 - 3.5, oy - u * p.1 - 3.5).unwrap(); }
        writeln!(svg, "<text x=\"400\" y=\"{:.1}\" font-size=\"17\" text-anchor=\"middle\">area <tspan font-style=\"italic\">ℓ</tspan><tspan font-size=\"12\" dy=\"4\">{}</tspan></text>", oy + 5.0, k + 1).unwrap();
    }
    s.push_str("\\end{tikzpicture}\n"); svg.push_str("</svg>\n");
    fs::write(format!("{}/fig1.tikz", dir), s).unwrap();
    fs::write(format!("{}/readme-figure.svg", dir), svg).unwrap();
}

/// Figure 2: the action of a rectangle on a curve that is not convex.
fn action_figure(dir: &str) {
    let c = Curve { f: Box::new(|t: f64| { let u = 2.0 * PI * t; let r = 1.9 + 0.55 * (2.0 * u + 0.4).cos() + 0.42 * (3.0 * u).cos() + 0.25 * (5.0 * u + 1.0).sin(); (1.25 * r * u.cos(), r * u.sin()) }) };
    let theta = PI / 2.0;
    let rs = all_rectangles(&c, theta, 14);
    let area = c.area();
    println!("figure 2: area {:.4}; {} squares (up to the swap), actions/area {:?}", area, rs.len(), rs.iter().map(|r| r.1 / area).collect::<Vec<_>>());
    let k: usize = std::env::args().nth(2).and_then(|s| s.parse().ok()).unwrap_or(0).min(rs.len() - 1);
    let x = &rs[k].0; let q = [c.at(x[0]), c.at(x[1]), c.at(x[2]), c.at(x[3])]; let m = mid(q[0], q[2]);
    let (b1, b2) = arcs(&c, x, theta);
    let mut s = String::from("\\begin{tikzpicture}[line join=round]\n");
    writeln!(s, "\\fill[discC!28] {};", path(&sector(&c, m, x[0], b1, 70), true)).unwrap();
    writeln!(s, "\\fill[famC!28] {};", path(&sector(&c, m, x[2], b2, 70), true)).unwrap();
    writeln!(s, "\\draw[line width=1.3pt] {};", path(&sample(&c, 0.0, 1.0, 200)[..200].to_vec(), true)).unwrap();
    for (a, b, col) in [(x[0], b1, "discC"), (x[2], b2, "famC")] {
        writeln!(s, "\\draw[{},line width=1.6pt,->] {};", col, path(&sample(&c, a, a + (b - a) * 0.97, 50), false)).unwrap();
        for i in 1..5 { let p = c.at(a + (b - a) * i as f64 / 5.0); writeln!(s, "\\draw[gray!80,line width=0.35pt] ({:.3},{:.3})--({:.3},{:.3});", m.0, m.1, p.0, p.1).unwrap(); }
    }
    writeln!(s, "\\draw[squareC,line width=0.9pt] {};", path(&q, true)).unwrap();
    s.push_str(&corners(&q));
    writeln!(s, "\\fill ({:.3},{:.3}) circle (1.3pt);", m.0, m.1).unwrap();
    let names = ["z", "z'", "w", "w'"];
    for i in 0..4 { let d = sub(q[i], m); let l = norm(d); writeln!(s, "\\node at ({:.3},{:.3}) {{\\small ${}$}};", q[i].0 + 0.3 * d.0 / l, q[i].1 + 0.3 * d.1 / l, names[i]).unwrap(); }
    s.push_str("\\end{tikzpicture}\n");
    fs::write(format!("{}/fig2.tikz", dir), s).unwrap();
}

/// Figure 3: strips near the diagonal, seen in the coordinate z - w: f(s,t) = exp((k pi - eta)(s + i t)), k = 0 and k = 1.
fn diagonal_figure(dir: &str) {
    let eta = 1.15f64;
    let mut s = String::from("\\begin{tikzpicture}[line join=round]\n");
    for (j, k) in [(0usize, 0.0f64), (1, 1.0)] {
        let a = k * PI - eta; // total angle of a slice
        writeln!(s, "\\begin{{scope}}[xshift={:.1}cm]", 7.4 * j as f64).unwrap();
        let big = 2.1;
        let mut sec = vec![(0.0, 0.0)]; for i in 0..=40 { let u = a * i as f64 / 40.0; sec.push((big * u.cos(), big * u.sin())); }
        writeln!(s, "\\fill[{}!16] {};", if j == 0 { "discC" } else { "famC" }, path(&sec, true)).unwrap();
        writeln!(s, "\\draw[line width=1.2pt] (-2.4,0)--(2.4,0);").unwrap();
        writeln!(s, "\\draw[line width=1.2pt,squareC] ({:.3},{:.3})--({:.3},{:.3});", -2.4 * eta.cos(), 2.4 * eta.sin(), 2.4 * eta.cos(), -2.4 * eta.sin()).unwrap();
        for i in 1..6 { // slices s = const
            let r = big * (-(0.42) * (i as f64 - 1.0)).exp();
            let arc: Vec<P> = (0..=30).map(|q| { let u = a * q as f64 / 30.0; (r * u.cos(), r * u.sin()) }).collect();
            writeln!(s, "\\draw[{},line width=0.7pt] {};", if j == 0 { "discC" } else { "famC" }, path(&arc, false)).unwrap();
        }
        for i in 1..4 { // direction of growing s
            let u = a * i as f64 / 4.0; let (r0, r1) = if j == 0 { (1.95, 0.55) } else { (0.55, 1.95) };
            writeln!(s, "\\draw[gray,line width=0.6pt,->] ({:.3},{:.3})--({:.3},{:.3});", r0 * u.cos(), r0 * u.sin(), r1 * u.cos(), r1 * u.sin()).unwrap();
        }
        writeln!(s, "\\fill (0,0) circle (1.6pt); \\node[above left] at (0,0) {{\\small $0$}};").unwrap();
        writeln!(s, "\\node[above] at ({:.2},0.02) {{\\small $t=0$}}; \\node[squareC] at ({:.3},{:.3}) {{\\small $t=1$}};", if j == 0 { 2.25 } else { -2.05 }, if j == 0 { 2.4 * eta.cos() + 0.5 } else { -2.4 * eta.cos() - 0.5 }, if j == 0 { -2.4 * eta.sin() + 0.1 } else { 2.4 * eta.sin() - 0.1 }).unwrap();
        writeln!(s, "\\node at (0,-2.75) {{\\small {}}};\n\\end{{scope}}", if j == 0 { "$k=0$: into the diagonal" } else { "$k=1$: out of the diagonal" }).unwrap();
    }
    s.push_str("\\end{tikzpicture}\n");
    fs::write(format!("{}/fig3.tikz", dir), s).unwrap();
}

/// Figure 4: the two half-moons in the cylinder (drawn with the phi axis horizontal).
fn moons_figure(dir: &str) {
    let e = 0.75;
    let mut s = String::from("\\begin{tikzpicture}[line join=round]\n");
    let x = |y: f64| 1.55 * y; // horizontal scale of phi
    let moon = |a: f64, b: f64| -> Vec<P> { (0..=60).map(|i| { let y = a + (b - a) * i as f64 / 60.0; (x(y), -e * y.sin()) }).collect() };
    writeln!(s, "\\fill[discC!22] {};\n\\fill[famC!22] {};", path(&moon(0.0, PI), true), path(&moon(PI, 2.0 * PI), true)).unwrap();
    writeln!(s, "\\draw[line width=1.2pt] ({:.3},0)--({:.3},0);", x(-0.7), x(2.0 * PI + 0.7)).unwrap();
    writeln!(s, "\\draw[line width=1.2pt,squareC] {};", path(&moon(-0.7, 2.0 * PI + 0.7), false)).unwrap();
    for (a, l) in [(0.0, "x_0"), (PI, "x_1"), (2.0 * PI, "x_0")] { writeln!(s, "\\fill ({:.3},0) circle (2pt); \\node[above right] at ({:.3},0.02) {{\\small ${}$}};", x(a), x(a), l).unwrap(); }
    for (a, b, sg) in [(PI - 0.55, 0.75, -1.0), (PI + 0.55, 2.0 * PI - 0.75, 1.0)] { writeln!(s, "\\draw[->,line width=0.8pt] ({:.3},{:.3})--({:.3},{:.3});", x(a), sg * 0.42 * e, x(b), sg * 0.42 * e).unwrap(); }
    writeln!(s, "\\node[left] at ({:.3},0) {{\\small $L$}}; \\node[left,squareC] at ({:.3},{:.3}) {{\\small $L'$}};", x(-0.72), x(-0.72), e * 0.66).unwrap();
    s.push_str("\\end{tikzpicture}\n");
    fs::write(format!("{}/fig4.tikz", dir), s).unwrap();
}

/// Figure 5: the closed formulas for the ellipse with half axes 2 and 1.
fn graph_figure(dir: &str) {
    let (a, b) = (2.0f64, 1.0f64);
    let (sx, sy) = (2.2, 0.72);
    let l = |r: f64, th: f64| if th >= PI { PI * a * b } else { 2.0 * a * b * (r * (th / 2.0).tan()).atan() };
    let g = |r: f64| -> Vec<P> { (0..=90).map(|i| { let th = PI * i as f64 / 90.0; (sx * th, sy * l(r, th)) }).collect() };
    let mut s = String::from("\\begin{tikzpicture}[line join=round,scale=0.72]\n");
    let (w, h) = (sx * PI, sy * PI * a * b);
    writeln!(s, "\\draw[gray!60,line width=0.4pt] (0,{h:.3})--({w:.3},{h:.3}) ({w:.3},0)--({w:.3},{h:.3});").unwrap();
    writeln!(s, "\\draw[gray,dashed,line width=0.5pt] (0,0)--({:.3},{:.3}) (0,0)--({:.3},{:.3});", sx * 1.35, sy * 1.35 * a * a, sx * 2.2, sy * 2.2 * b * b).unwrap();
    writeln!(s, "\\draw[->,line width=0.6pt] (0,0)--({:.3},0); \\draw[->,line width=0.6pt] (0,0)--(0,{:.3});", w + 0.5, h + 0.5).unwrap();
    writeln!(s, "\\draw[discC,line width=1.3pt] {};\n\\draw[famC,line width=1.3pt] {};", path(&g(b / a), false), path(&g(a / b), false)).unwrap();
    writeln!(s, "\\draw ({:.3},2pt)--({:.3},-2pt) node[below] {{\\small $\\frac\\pi2$}} ({:.3},2pt)--({:.3},-2pt) node[below] {{\\small $\\pi$}} (2pt,{h:.3})--(-2pt,{h:.3}) node[left] {{\\small $A$}};", w / 2.0, w / 2.0, w, w).unwrap();
    writeln!(s, "\\node[below left] at (0,0) {{\\small $0$}}; \\node[right] at ({:.3},0) {{\\small $\\theta$}};", w + 0.5).unwrap();
    writeln!(s, "\\node[famC] at ({:.3},{:.3}) {{\\small $\\ell_2$}}; \\node[discC] at ({:.3},{:.3}) {{\\small $\\ell_1$}};", sx * 1.95, sy * l(a / b, 1.95) + 0.42, sx * 2.35 + 0.3, sy * l(b / a, 2.35) - 0.35).unwrap();
    writeln!(s, "\\node[gray] at ({:.3},{:.3}) {{\\small $a^2\\theta$}}; \\node[gray] at ({:.3},{:.3}) {{\\small $b^2\\theta$}};", sx * 1.05 - 0.35, sy * 1.35 * a * a - 0.25, sx * 2.2 + 0.45, sy * 2.2 - 0.12).unwrap();
    s.push_str("\\end{tikzpicture}\n");
    fs::write(format!("{}/fig5.tikz", dir), s).unwrap();
    // check of duality at a few angles (floating point)
    let worst = (1..60).map(|i| { let t = PI * i as f64 / 60.0; (l(b / a, t) + l(a / b, PI - t) - PI * a * b).abs() }).fold(0.0f64, f64::max);
    println!("figure 5: largest deviation from l1(t) + l2(pi - t) = A: {:.1e}", worst);
}

fn main() {
    // validation: on the unit circle every theta-rectangle has action theta; on the ellipse the closed formulas hold
    let circle = Curve { f: Box::new(|t: f64| ((2.0 * PI * t).cos(), (2.0 * PI * t).sin())) };
    let x = [0.1, 0.1 + 0.2, 0.6, 0.8]; // theta = 0.4 pi
    let th = 0.4 * PI;
    let (b1, b2) = arcs(&circle, &x, th);
    let a = swept(&circle, (0.0, 0.0), x[0], b1) + swept(&circle, (0.0, 0.0), x[2], b2);
    println!("validation: circle, action - theta = {:.1e}", a - th);
    let ell = Curve { f: Box::new(|t: f64| (2.0 * (2.0 * PI * t).cos(), (2.0 * PI * t).sin())) };
    let rs = all_rectangles(&ell, 1.0, 12);
    println!("validation: ellipse 2:1, theta = 1: {} rectangles, actions {:?}, closed formulas {:.10} {:.10}", rs.len(), rs.iter().map(|r| r.1).collect::<Vec<_>>(), 4.0 * (0.5 * 0.5f64.tan()).atan(), 4.0 * (2.0 * 0.5f64.tan()).atan());
    assert!((a - th).abs() < 1e-5 && rs.len() == 2 && (rs[0].1 - 4.0 * (0.5 * 0.5f64.tan()).atan()).abs() < 1e-4, "validation failed");
    let dir = std::env::args().nth(1).unwrap_or(".".into());
    main_figure(&dir); action_figure(&dir); diagonal_figure(&dir); moons_figure(&dir); graph_figure(&dir);
}
