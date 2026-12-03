/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/NativeSheetSignal.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/NativeSheetSignal.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeSafeCores
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.LowCurvatureRoot

/-! The actual corrected root and residual on one of the two analytic native sheets. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_quadratic_atlas_normalization

noncomputable section

/-- The corrected root's derivative chooses a measurable sign in {1,-1}. -/
def nativeRootSign (Q : Poly) (B : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  sgn (B⁻¹ * eval (nativeRootPoint Q x) (pderiv 3 Q))

theorem measurable_nativeRootSign (Q : Poly) (B : ℝ) : Measurable (nativeRootSign Q B) := by
  have hd : Measurable (fun x => B⁻¹ * eval (nativeRootPoint Q x) (pderiv 3 Q)) :=
    ((pderiv 3 Q).continuous_eval.measurable.comp (measurable_nativeRootPoint Q)).const_mul _
  exact Measurable.ite (measurableSet_le measurable_const hd) measurable_const measurable_const

theorem nativeRootSign_sq (Q : Poly) (B : ℝ) (x : Fin 4 → ℝ) :
    nativeRootSign Q B x ^ 2 = 1 := sgn_sq _

theorem nativeRootSign_mem (Q : Poly) (B : ℝ) (x : Fin 4 → ℝ) :
    nativeRootSign Q B x = 1 ∨ nativeRootSign Q B x = -1 := by
  unfold nativeRootSign sgn
  split_ifs <;> simp

/-- The nearby root is EXACTLY a canonical analytic sheet value. Applying
the accepted root-error estimate at the corrected exact root makes its
error zero, so no derivative-sign transfer formula is needed. -/
theorem native_root_eq_simpleSheet {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) {B : ℝ} (hB : B ≠ 0)
    (hdeg : (p.test b).totalDegree ≤ 2) (z : Incidence)
    (hroot : eval (nativeRootPoint (p.test b) (point z.1 z.2)) (p.test b) = 0)
    (hsimple : eval (nativeRootPoint (p.test b) (point z.1 z.2)) (pderiv 3 (p.test b)) ≠ 0)
    (hdisc : 0 ≤ eval (originalUnitBaseEncoding p b hQ hκ (basePoint z))
      (unitNativeDiscriminant p b B)) :
    simpleSheet (unitNativeTest p b B (p.test b))
      (nativeRootSign (p.test b) B (point z.1 z.2))
      (emb (WithLp.toLp 2 (originalUnitBaseEncoding p b hQ hκ (basePoint z)))) =
        (nativeRootPoint (p.test b) (point z.1 z.2) 3 : ℂ) := by
  let x := originalUnitBaseEncoding p b hQ hκ (basePoint z)
  let y := nativeRootPoint (p.test b) (point z.1 z.2)
  have hupd : Function.update (point z.1 z.2) 3 (y 3) = y := by simp [y,nativeRootPoint]
  have hvalue : eval (Fin.snoc x (y 3)) (unitNativeTest p b B (p.test b)) = 0 := by
    rw [eval_unitNativeTest_at_original,hupd,hroot,mul_zero]
  have hder : eval (Fin.snoc x (y 3)) (pderiv 3 (unitNativeTest p b B (p.test b))) =
      B⁻¹ * eval y (pderiv 3 (p.test b)) := by
    rw [pderiv_unitNativeTest,eval_unitNativeTest_at_original,hupd]
  have hder0 : eval (Fin.snoc x (y 3)) (pderiv 3 (unitNativeTest p b B (p.test b))) ≠ 0 := by
    rw [hder]
    exact mul_ne_zero (inv_ne_zero hB) hsimple
  have hσ : nativeRootSign (p.test b) B (point z.1 z.2) *
      eval (Fin.snoc x (y 3)) (pderiv 3 (unitNativeTest p b B (p.test b))) =
      |eval (Fin.snoc x (y 3)) (pderiv 3 (unitNativeTest p b B (p.test b)))| := by
    rw [hder]
    exact sgn_mul_self _
  have hD : 0 ≤ eval x (disc (unitNativeTest p b B (p.test b))) := by
    rw [disc_unitNativeTest p b B hdeg]
    exact hdisc
  have herr := simpleSheet_error (unitNativeTest p b B (p.test b))
    ((unitNativeTest_degree p b B (p.test b)).trans hdeg)
    (nativeRootSign (p.test b) B (point z.1 z.2)) (nativeRootSign_sq _ _ _)
    (WithLp.toLp 2 x) (y 3) hD hder0 hσ
  rw [hvalue,abs_zero,mul_zero,zero_div] at herr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp herr)

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

include hp in
theorem actual_low_curvature_root_sheet (b : Fin p.C) (hB : 0 < B (p.world b))
    (z : Incidence) (hz : z ∈ p.counted b)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b)^2/(8*p.κ^3*delta Nk (p.r (p.lev b)))) :
    simpleSheet (unitNativeTest p b (B (p.world b)) (p.test b))
      (nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2))
      (emb (WithLp.toLp 2 (originalUnitBaseEncoding p b (hp.chart b).1
        (zero_lt_one.trans_le hp.one_le_slack) (basePoint z)))) =
      (nativeRootPoint (p.test b) (point z.1 z.2) 3 : ℂ) := by
  have hs := hp.counted_support b z hz
  have hwhole := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hroot := native_root_correction (p.test b) (hp.chart b).2.2.2.2.1 (point z.1 z.2)
    hB hκ (Submission.Lib.K4XInterface.gδ_pos _ _) hwhole.2.1 hs.2.2.2 hsmall
  apply native_root_eq_simpleSheet p b (hp.chart b).1 hκ hB.ne' (hp.chart b).2.2.2.2.1
    z hroot.1 hroot.2.1
  rw [eval_unitNativeDiscriminant]
  exact (by positivity : (0 : ℝ) ≤ 1/(2*p.κ^2)).trans
    (original_native_discriminant_floor hp b hB z hz hsmall)

variable {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- The actual old own-intercept fit holds on one of two canonical
analytic native sheets, evaluated using a genuine quadratic signal. -/
theorem actual_low_curvature_sheet_own_fit (hNk : 0 < Nk)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (z : Incidence)
    (hzv : z ∈ a.counted v) (hzb : z ∈ p.counted b)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b)^2/(8*p.κ^3*delta Nk (p.r (p.lev b))))
    (hgap : 2*p.κ^2*delta Nk (p.r (p.lev b)) ≤ delta Nk (p.r a.level)) :
    let u := originalUnitBaseEncoding p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) (basePoint z)
    let φ := simpleSheet (unitNativeTest p b (B (p.world b)) (p.test b))
      (nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2))
    |eval (Fin.snoc u (φ (emb (WithLp.toLp 2 u))).re)
      (unitNativeTest p b 1 (residualTest (p.test (a.original v)) (a.potential v) 0)) -
        a.ownIntercept v z.1| ≤
      4*Nk^α*p.κ^2*delta Nk (p.r (p.lev b)) +
        Nk^α*delta Nk (p.r a.level + e*(Real.log ((2 : ℝ)^p.T a.level)/Real.log Nk)) := by
  dsimp only
  rw [actual_low_curvature_root_sheet hp b hB z hzb hsmall,Complex.ofReal_re,
    eval_unitNativeTest_at_original,inv_one,one_mul]
  have hupd : Function.update (point z.1 z.2) 3
      (nativeRootPoint (p.test b) (point z.1 z.2) 3) =
      nativeRootPoint (p.test b) (point z.1 z.2) := by simp [nativeRootPoint]
  rw [hupd]
  exact (actual_low_curvature_root_own_fit hp ha hNk v b hw hB z hzv hzb hsmall hgap).2.2

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
