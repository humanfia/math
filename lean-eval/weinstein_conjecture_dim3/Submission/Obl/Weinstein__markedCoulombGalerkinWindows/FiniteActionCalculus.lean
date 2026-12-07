-- Adapted from this LOT tree, o070/x0171 at deb4397, FiniteActionCalculus.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, FiniteActionCalculus.lean.
-- Adapted from this LOT tree, o060/x0156 at 4daffe9, FiniteActionCalculus.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinAction

/-! # Joint smoothness for the finite interpolated physical action -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinAction

open scoped ContDiff RealInnerProductSpace

variable {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem smooth_energy (J T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (f : ℝ →L[ℝ] Y) :
    ContDiff ℝ ∞ (fun q : ℝ × X => energy J T B (f q.1) q.2) := by
  have j : ContDiff ℝ ∞ (fun q : ℝ × X => J q.2) := J.contDiff.comp contDiff_snd
  have t : ContDiff ℝ ∞ (fun q : ℝ × X => T q.2) := T.contDiff.comp contDiff_snd
  have b : ContDiff ℝ ∞ (fun q : ℝ × X => B q.2 q.2) := (B.contDiff.comp contDiff_snd).clm_apply contDiff_snd
  unfold energy
  exact ((contDiff_const.mul (t.inner ℝ j)).add (contDiff_const.mul (b.inner ℝ j))).add
    ((f.contDiff.comp contDiff_fst).inner ℝ j)

theorem smooth_lift (J T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (f : ℝ →L[ℝ] Y) (L : V →L[ℝ] X) :
    ContDiff ℝ ∞ (fun q : ℝ × V => energy J T B (f q.1) (L q.2)) :=
  (smooth_energy J T B f).comp (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd))

theorem smooth_interpolate {a b : ℝ × V → X} {c : V → X} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × V =>
      (1-z.1.1) • a (z.1.2.1,z.2) + z.1.1 • b (z.1.2.1,z.2) + z.1.2.2 • c z.2) := by
  have cp : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × V => (z.1.2.1,z.2)) :=
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)
  have c₁ : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × V => z.1.1) := contDiff_fst.comp contDiff_fst
  have c₂ : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × V => z.1.2.2) := contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  exact (((contDiff_const.sub c₁).smul (ha.comp cp)).add (c₁.smul (hb.comp cp))).add (c₂.smul (hc.comp contDiff_snd))

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinAction
