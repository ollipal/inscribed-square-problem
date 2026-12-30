// Pictures of "Folded spirals without inscribed squares". rustc -O figures.rs && ./figures OUTDIR
// Writes fig_double.tex (schematic double spiral), fig_ex.tex (the arc with 28 turns of Section 7, width exaggerated) and readme-figure.svg.
// Pictures only: nothing here is used in a proof.
use std::{env, f64::consts::PI, fmt::Write, fs};
type P = (f64, f64);
fn pol(r: f64, turns: f64) -> P { let a = 2.0 * PI * turns; (r * a.cos(), r * a.sin()) }
fn leg(f: &dyn Fn(f64) -> f64, a: f64, b: f64, n: usize) -> Vec<P> { (0..=n).map(|i| { let t = a + (b - a) * i as f64 / n as f64; pol(f(t), t) }).collect() }
fn tk(p: &[P]) -> String { let mut s = String::new(); for (i, q) in p.iter().enumerate() { if i > 0 { s += "--"; if i % 9 == 0 { s += "\n" } } let _ = write!(s, "({:.3},{:.3})", q.0, q.1); } s }
fn sv(p: &[P], c: P, k: f64) -> String { p.iter().map(|q| format!("{:.1},{:.1}", c.0 + k * q.0, c.1 - k * q.1)).collect::<Vec<_>>().join(" ") }
// the strip, cut into pieces of half a turn
fn strip(lo: &dyn Fn(f64) -> f64, hi: &dyn Fn(f64) -> f64, t: f64, n: usize) -> Vec<Vec<P>> {
    let m = (2.0 * t).ceil() as usize;
    (0..m).map(|i| { let (a, b) = (i as f64 / 2.0, ((i + 1) as f64 / 2.0).min(t)); let mut p = leg(hi, a, b, n); let mut q = leg(lo, a, b, n); q.reverse(); p.extend(q); p }).collect()
}
fn main() {
    let out = env::args().nth(1).unwrap_or(".".into());
    // schematic
    let hi = |t: f64| 1.32 + 0.42 * t + 0.03 * (1.0 - (-3.0 * t).exp()); let lo = |t: f64| hi(t) - 0.085 * t; let t1 = 2.75;
    // example: |z|^2 = 1 + F, drawn at radius 1.25 + 2.35 F / max F
    let (d, phi, b0, b1, be, t2) = (1e-3, 5e-8, 1e-7, 1.65e-5, 5.5e-7, 28.0);
    let f = move |t: f64| d * t - 0.5 * phi * t * t; let b = move |t: f64| b0 + b1 * t - 0.5 * be * t * t; let top = f(t2);
    let ehi = move |t: f64| 1.25 + 2.35 * f(t) / top; let elo = move |t: f64| 1.25 + 2.35 * (f(t) - b(t)) / top;
    let mut s = String::from("\\fill[discC!9,even odd rule] (0,0) circle (2.62) (0,0) circle (1.24);\n\\draw[discC,line width=.4pt] (0,0) circle (2.62) (0,0) circle (1.24);\n");
    for p in strip(&lo, &hi, t1, 28) { let _ = writeln!(s, "\\fill[sqC!28] {}--cycle;", tk(&p)); }
    for l in [leg(&lo, 0.0, t1, 150), leg(&hi, 0.0, t1, 150)] { let _ = writeln!(s, "\\draw[line width=.7pt] {};", tk(&l)); }
    fs::write(format!("{out}/fig_double.tex"), s).unwrap();
    let mut s = String::from("\\begin{scope}[scale=.86]\n\\draw[discC,line width=.4pt] (0,0) circle (3.6) (0,0) circle (1.25);\n");
    for p in strip(&elo, &ehi, t2, 20) { let _ = writeln!(s, "\\fill[sqC!45] {}--cycle;", tk(&p)); }
    for l in [leg(&elo, 0.0, t2, 1344), leg(&ehi, 0.0, t2, 1344)] { let _ = writeln!(s, "\\draw[line width=.22pt] {};", tk(&l)); }
    s += "\\end{scope}\n";
    // two windows of the unrolled annulus: one full turn, turns k0 to k0 + 3, radial distance D of two turns drawn as 0.62
    for (k0, y0) in [(2.0, -2.75), (24.0, 0.45)] {
        let y = |v: f64| y0 + 0.62 * (v - f(k0)) / d; let pts = |inner: bool, k: f64| -> Vec<P> { (0..=40).map(|i| { let u = i as f64 / 40.0; let t = k + u; (4.3 + 7.6 * u, y(if inner { f(t) - b(t) } else { f(t) })) }).collect() };
        for j in 0..4 { let k = k0 + j as f64; if k + 1.0 > t2 + 1e-9 { continue } let (o, i) = (pts(false, k), pts(true, k)); let mut p = o.clone(); let mut q = i.clone(); q.reverse(); p.extend(q);
            let _ = writeln!(s, "\\fill[sqC!45] {}--cycle;\n\\draw[line width=.5pt] {};\n\\draw[line width=.5pt] {};", tk(&p), tk(&o), tk(&i)); }
        let _ = writeln!(s, "\\node[above right,inner sep=1pt] at (4.3,{:.2}) {{\\footnotesize turns {} to {}}};", y0 + 2.12, k0 as i32 + 1, k0 as i32 + 4);
    }
    fs::write(format!("{out}/fig_ex.tex"), s).unwrap();
    // card
    let mut s = String::from("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 1000 372\" font-family=\"Georgia, 'Times New Roman', serif\"><rect width=\"1000\" height=\"372\" fill=\"#fff\"/>\n");
    let (c1, k1, c2, k2) = ((270.0, 172.0), 60.0, (730.0, 172.0), 44.0);
    let _ = writeln!(s, "<circle cx=\"{}\" cy=\"{}\" r=\"{}\" fill=\"#E9F2FC\" stroke=\"#2A7DE1\"/><circle cx=\"{}\" cy=\"{}\" r=\"{}\" fill=\"#fff\" stroke=\"#2A7DE1\"/>", c1.0, c1.1, 2.62 * k1, c1.0, c1.1, 1.24 * k1);
    for p in strip(&lo, &hi, t1, 28) { let _ = writeln!(s, "<polygon fill=\"#F2B9B8\" points=\"{}\"/>", sv(&p, c1, k1)); }
    for l in [leg(&lo, 0.0, t1, 150), leg(&hi, 0.0, t1, 150)] { let _ = writeln!(s, "<polyline fill=\"none\" stroke=\"#000\" stroke-width=\"1.4\" points=\"{}\"/>", sv(&l, c1, k1)); }
    for p in strip(&elo, &ehi, t2, 20) { let _ = writeln!(s, "<polygon fill=\"#E88E8C\" points=\"{}\"/>", sv(&p, c2, k2)); }
    for l in [leg(&elo, 0.0, t2, 1344), leg(&ehi, 0.0, t2, 1344)] { let _ = writeln!(s, "<polyline fill=\"none\" stroke=\"#000\" stroke-width=\"0.5\" points=\"{}\"/>", sv(&l, c2, k2)); }
    s += "<text x=\"270\" y=\"357\" text-anchor=\"middle\" font-size=\"17\">a double spiral and its strip</text><text x=\"730\" y=\"357\" text-anchor=\"middle\" font-size=\"17\">28 turns, no inscribed square (width exaggerated)</text></svg>\n";
    fs::write(format!("{out}/readme-figure.svg"), s).unwrap();
}
