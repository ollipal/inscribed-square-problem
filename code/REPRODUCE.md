# How to repeat the computations

The programs compute with integers and rational numbers, or with intervals: every number is replaced by an interval that contains it, and
every operation is rounded outwards. No theorem depends on a line of output that says "floating point". You need Rust (edition 2024,
version 1.85 or later). Run all commands in this directory, `code/`, so that
the paths `results/...` are found. Build once:

    cargo build --release --manifest-path rust/Cargo.toml

The times below were measured on one core of a desktop computer. The time lines in the output differ from run to run; every other line
must be the same. For the formal proofs see [`lean/README.md`](lean/README.md).

## Jordan curves of finite 2-variation are Liouville regular

No theorem of this paper needs a computation. The program of Figure 1 computes the polygon and checks in integer arithmetic that it is simple and
that the corners of the square and of the two rectangles lie on it:

    rustc -O -o figure1 ../papers/variation/figure1.rs
    ./figure1 4 3500 polygon.txt > rectangles.txt

Time: under a minute. The second line of the output is `steps 4 vertices 1024 simple true`. The other lines list the inscribed squares (`1:1`) and rectangles
(`2:1`, `3:1`) whose first diagonal joins two distant sides; the figure shows one of each kind.

## Inscribed squares can be small

**The computation behind Theorem 3 (a)** (Appendix C.1 of the paper). The only other statement of that paper that needs a computation is Proposition 23, see below.

    rust/target/release/ringnice exact results/ringnice/final_B.spec

Time: about 2 seconds. Expected output: [`results/ringnice/final_B.certificate.txt`](results/ringnice/final_B.certificate.txt). The lines to look at are

    cells examined 9032
    closed by SIDE 379, by DISTANCE 4035, by the LEMMA 152
    ok    cells left open: 0
    PROVED: for every R with 1 + sqrt2 < R <= 483/200, ...

**The tests of the program**, among them two cases in which it must fail.

    rust/target/release/ringnice validate

Time: about 10 minutes. Expected output: [`results/ringnice/validation.txt`](results/ringnice/validation.txt); each of the six
validations ends with `PASSED`. The last two lines of the stored file, `total time` and `exit`, come from the shell, not from the program.

**The computation behind Proposition 23** (Appendix C.2 of the paper).

    rust/target/release/wideannulus fam results/wideannulus/F17t.fam

Time: about six minutes of processor time. Expected output: [`results/wideannulus/F17t.out`](results/wideannulus/F17t.out); the
last line is `CERTIFIED`. The program first runs its tests, among them cases in which it must fail.

**The single 21-gon** mentioned after Proposition 23.

    rust/target/release/wideannulus poly results/wideannulus/R4s.poly

Time: a few minutes of processor time. Expected output: [`results/wideannulus/R4s.out`](results/wideannulus/R4s.out).

**Input data.** `results/ringnice/final_B.spec` describes the curve. `results/ringnice/nice9.spec` is a second curve, used in the
tests. `results/tvcells/records/n214_i8.txt` lists the 100 lattice points of the grid curve of Proposition 27, which is checked in Lean.

**The figures.** The program computes the coordinates in the figures and prints them.

    rustc -O -C debug-assertions=on -o figures ../papers/small/figures.rs
    ./figures results/tvcells/records/n214_i8.txt OUTPUT_DIRECTORY

## Foliations of the plane without stable squares

No theorem of this paper needs a computation. The program draws the figures (floating point; it proves nothing):

    rustc -O -o figures ../papers/foliations/figures.rs
    mkdir pictures && ./figures pictures

## Inscribed squares near a spiral point

No theorem of this paper needs a computation. The program computes the figures and checks the claims of the caption of Figure 1 in integer arithmetic, in a few seconds:

    rustc -O -o figures ../papers/onearm/figures.rs
    mkdir pictures && ./figures pictures

## Limit shapes of spirals without inscribed squares

No theorem of this paper needs a computation. The program draws the figures and finds squares on the spirals of the examples. The search is in floating point; every square that is counted is then verified in interval arithmetic, so the counts in the paper are lower bounds:

    rustc -O -o figures ../papers/limits/figures.rs
    mkdir pictures && ./figures pictures 4 1

## The midpoint gap and the size of inscribed squares

Three statements rest on computations in rational arithmetic: Proposition 6.1 on the 13-gon, which gives Theorem C (2), and two remarks on polygons with 41 and 51 vertices. Run in `code/`, with `rust/target/release/` in front of the names:

| Command | For | Expected output | Time |
|---|---|---|---|
| `maxsq "$(tail -1 results/sharp/gon13.poly)"` | the largest square of the 13-gon: side² = 784 = 28² | [`results/gapmid/maxsq_gon13.txt`](results/gapmid/maxsq_gon13.txt) | 6 s |
| `gapmid --name gon13 --glo 28 --file results/sharp/gon13.poly` | the same polygon: g = 28 exactly, ρ > 35.5316 | [`results/gapmid/gon13.txt`](results/gapmid/gon13.txt) | 22 s |
| `sharp41` | the 41-gon: S = g exactly | [`results/sharp41/sharp41.txt`](results/sharp41/sharp41.txt) | 3 s |
| `gapmid --name gon41 --eps 1/10000 --file results/sharp41/gon41.poly` | the 41-gon: 0.7637 < g/ρ < 0.7639 | [`results/gapmid/gon41.txt`](results/gapmid/gon41.txt) | 24 s |
| `gapmid --name sharp_51 --eps 1/10000 --file results/sharp/sharp_51.poly` | the 51-gon: 1.086 < g/ρ < 1.087, 1 < S/g < 1.001 | [`results/gapmid/sharp_51.txt`](results/gapmid/sharp_51.txt) | 30 s |
| `gapmid --file results/sharp/figure1.poly` | the numbers in the caption of Figure 1 | [`results/gapmid/figure1.txt`](results/gapmid/figure1.txt) | 54 s |

`sharp41` reads the polygon from `results/sharp41/gon41.poly` and a certificate from `results/sharp41/gon41.cert`.

## The sharp size of a square inscribed between two Lipschitz graphs

No theorem of this paper needs a computation. The program computes the squares of the drawn curves in rational arithmetic and prints the data of the figures; only the function in Figure 1 and the square in Figure 2 are floating point:

    rustc -O -C overflow-checks=on -o figures ../papers/strands/figures.rs
    mkdir pictures && ./figures pictures

## Arcs and spirals without inscribed squares

These programs use interval arithmetic and no library, and each can be compiled alone, as the paper says. Each first prints a validation and stops if a part of it fails.
The paper needs the first three; the others belong to remarks.

| Command (after the build above, with `rust/target/release/` in front) | For | Expected output | Time |
|---|---|---|---|
| `beads_cert` | Lemma 10, on which Theorem A rests | [`results/beads/beads_cert.txt`](results/beads/beads_cert.txt) | 4.5 minutes |
| `refbeads` | Lemma 10, second and independent program | [`results/beads/refbeads.txt`](results/beads/refbeads.txt) | 21 minutes |
| `steepcert` | Proposition 22 | [`results/steepcert/steepcert.txt`](results/steepcert/steepcert.txt) | 32 s |
| `refbeadconst` | numerical constants in Sections 3 and 5 | [`results/beads/refbeadconst.txt`](results/beads/refbeadconst.txt) | under a second |
| `reachtx_tip` | the remark that T₀ = 1 is possible in Lemma 15 | [`results/reach-tx/tip/tip.out`](results/reach-tx/tip/tip.out) | 1 s |
| `spiralcert 2000` | the pitch κ∗ of Figure 4 | [`results/spiral/spiralcert_2000.txt`](results/spiral/spiralcert_2000.txt) | 10 minutes |

The number of undecided boxes must be 0 in the parts for Lemma 10 and for λ = 43/10. `reachtb_iv` is the interval arithmetic that `reachtx_tip` uses; on its own it prints a test of itself.

**The figures.** `rustc -O -o figures ../papers/nosquare/figures.rs && ./figures OUTPUT_DIRECTORY` draws them (floating point; it proves nothing).

## Very rough Jordan curves without small inscribed squares

No theorem of this paper needs a computation. The program draws the figures (floating point; it proves nothing):

    rustc -O -o figures ../papers/rough/figures.rs
    mkdir pictures && ./figures pictures

## A local degree for arcs of Jordan curves, and an odd number of inscribed squares

No theorem depends on this computation. The program finds, in rational arithmetic, all inscribed squares of an arc of index 1 closed by a cap, and draws the pictures. Floating point is used only to discard sides that are far apart.
In `code/`, with `rust/target/release/` in front of the name:

    index_figs spiral 14 3 15 -4 -1 4 70
    index_figs spiral 11 3 12 -10 -1 10 70
    index_figs spiral 14 3 15 -1 0 1 70
    index_figs draw OUTPUT_DIRECTORY

Expected output of the four commands: [`results/index_figs.out`](results/index_figs.out). Time: about 5 s for the first three, 2 s for the last.

## Inscribed squares on Jordan curves with singular points

No theorem of this paper needs a computation. The program computes the pictures and checks in integer arithmetic that the drawn polygons are simple and that the corners of the drawn squares lie on them:

    rustc -O -o figures ../papers/singular/figures.rs
    mkdir pictures && ./figures pictures 4

## Inscribed rectangles on Jordan curves that are regular off finitely many spiral points

No theorem of this paper needs a computation. The program computes the pictures. It checks in integer and rational arithmetic that the polygon of Figure 1 is simple and that the corners of the square lie on it; the rest is floating point:

    rustc -O -o figures ../papers/spirals/figures.rs
    mkdir pictures && ./figures pictures

## The spectral invariants of Greene and Lobb: construction and bounds

No result of this paper depends on a computation. The program of the pictures (floating point) is `papers/spectral/figures.rs`:

    rustc -O -o figures ../papers/spectral/figures.rs
    mkdir pictures && ./figures pictures

## Inscribed rhombi of a Jordan curve

No theorem depends on a computation. `rhombi_figs` computes all inscribed rhombi of the drawn polygons; whether a rhombus exists is decided in integer arithmetic. It needs no library.
In `code/`, with `rust/target/release/` in front of the name:

    rhombi_figs check
    rhombi_figs draw OUTPUT_DIRECTORY
    rhombi_figs limit OUTPUT_DIRECTORY

The first command tests polygons with a known answer (two triangles; a rectangle must be refused) and Theorem C at 1088 pairs of a circle and a point on other polygons. Expected output: [`results/rhombi_figs_check.txt`](results/rhombi_figs_check.txt). Time: 2 s. The other two write the figures; `draw` takes 10 s, `limit` 6 minutes. If the arithmetic cannot decide a case, the program says so and draws another random polygon; this happens once in `limit`, and for the polygons in the figures everything is decided.

## What a Jordan curve without inscribed squares must look like

No result proved in this paper depends on a computation. The program of the pictures checks in integer arithmetic that the drawn polygons are simple and that the corners of the drawn squares lie on them:

    rustc -O -o figures ../papers/profile/figures.rs
    mkdir pictures && ./figures pictures

## Folded spirals without inscribed squares

No theorem of this paper needs a computation. **The three arcs without squares in Section 7** are certified in interval arithmetic by two programs with different methods. `ribchk` works with intervals that contain the decimal numbers of the table; `ribbon33` works with the binary numbers next to them.

    rust/target/release/ribchk -d 1e-3 -phi 5e-8 -b0 1e-7 -b1 1.65e-5 -b2 -5.5e-7 -t 28
    rust/target/release/ribchk -d 1e-4 -phi 5e-10 -b0 1e-9 -b1 5.2e-7 -b2 -5.6e-9 -t 90
    rust/target/release/ribchk -d 1e-5 -phi 5e-12 -b0 1e-10 -b1 1.644e-8 -b2 -5.6e-11 -t 285

(`-d` is κ and `-b2` is −β in the paper.) Time in the stored runs: 7 seconds, 37 seconds and 15 minutes. Expected output: [`results/ribchk/D1e-3_T28.out`](results/ribchk/D1e-3_T28.out),
[`D1e-4_T90.out`](results/ribchk/D1e-4_T90.out), [`D1e-5_T285.out`](results/ribchk/D1e-5_T285.out). Look at `embedded: true; 0 squares (...), 0 undecided`.

The first program takes the same options after the word `one`, for example

    rust/target/release/ribbon33 one -d 1e-3 -phi 5e-8 -b0 1e-7 -b1 1.65e-5 -b2 -5.5e-7 -t 28

Expected output: [`results/ribbon33/one_D1e-3_T28.out`](results/ribbon33/one_D1e-3_T28.out), [`one_D1e-4_T90.out`](results/ribbon33/one_D1e-4_T90.out), [`one_D1e-5_T285.out`](results/ribbon33/one_D1e-5_T285.out). Look at `0 squares (...), 0 undecided` and at `embedded: true; cap lemma (...): true`.
Both programs first run their tests. Only the measured times may differ from the stored files. The last line of the files of `ribchk`, `exit 0; arguments: ...`, was written by the shell, not by the program.

The figures (floating point; they prove nothing):

    rustc -O -o figures ../papers/foldedspirals/figures.rs
    mkdir pictures && ./figures pictures
