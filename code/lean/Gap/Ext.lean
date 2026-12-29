import Mathlib
import JordanExt.JordanCurve.Brouwer

/-!
# Brouwer's theorem in the plane

`brouwer_plane` is taken from `JordanExt`, which is the work of others; see `JordanExt/SOURCE.md`.
-/

namespace Gap.Ext

/-- **Brouwer fixed point theorem in the plane**: every continuous self-map of a nonempty
compact convex subset of `ℝ²` has a fixed point. -/
theorem brouwer_plane (s : Set (EuclideanSpace ℝ (Fin 2))) (hconv : Convex ℝ s)
    (hcomp : IsCompact s) (hne : s.Nonempty) (f : C(s, s)) : ∃ x, f x = x :=
  JordanCurve.Brouwer.brouwerFPT s hconv hcomp hne f

end Gap.Ext

