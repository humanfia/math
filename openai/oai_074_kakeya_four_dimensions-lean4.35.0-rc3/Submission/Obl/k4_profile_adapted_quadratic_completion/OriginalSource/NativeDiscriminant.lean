/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/NativeDiscriminant.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/NativeDiscriminant.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativePacketBaseCap
import Submission.Obl.k4_stable_native_signal_oscillation.BasePolynomials

/-! Base discriminants bounded by actual original chart tests, independent of raw coefficients. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_quadratic_atlas_normalization
open Submission.Obl.k4_stable_native_signal_oscillation

noncomputable section

/-- The genuine BASE discriminant in the original hidden scale B. -/
def nativeDiscriminant (Q : Poly) (B : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C ((B ^ 2)⁻¹) * baseDiscriminant Q

theorem nativeDiscriminant_degree (Q : Poly) (hQ : Q.totalDegree ≤ 2) (B : ℝ) :
    (nativeDiscriminant Q B).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using baseDiscriminant_degree Q hQ)

theorem nativeDiscriminant_eval (Q : Poly) (hQ : Q.totalDegree ≤ 2) (B : ℝ)
    (x : Fin 4 → ℝ) :
    eval (x ∘ Fin.castSucc) (nativeDiscriminant Q B) =
      ((eval x (pderiv 3 Q)) ^ 2 - 2 * curvature Q 3 * eval x Q) / B ^ 2 := by
  have hx : Fin.snoc (x ∘ Fin.castSucc) (x 3) = x := by
    ext j
    fin_cases j <;> rfl
  rw [nativeDiscriminant,map_mul,eval_C,eval_baseDiscriminant Q hQ _ (x 3),hx,
    discriminant_eval]
  change (B ^ 2)⁻¹ * ((eval x (pderiv 3 Q)) ^ 2 - 2 * curvature Q 3 * eval x Q) = _
  ring

/-- The pointwise original value/hidden-jet tests give a uniform bound for
the base discriminant, with NO coefficient or hidden-position radius. -/
theorem nativeDiscriminant_bound (Q : Poly) (hQ : Q.totalDegree ≤ 2)
    (x : Fin 4 → ℝ) {B κ δ : ℝ} (hB : 0 < B) (hκ : 0 ≤ κ) (hδ : 0 < δ)
    (hval : |eval x Q| ≤ κ * δ)
    (hfirst : |eval x (pderiv 3 Q)| ≤ κ * B)
    (hsecond : |eval x (pderiv 3 (pderiv 3 Q))| ≤ κ * B ^ 2 / δ) :
    |eval (x ∘ Fin.castSucc) (nativeDiscriminant Q B)| ≤ 3 * κ ^ 2 := by
  have hc : |curvature Q 3| ≤ κ * B ^ 2 / δ := by
    simpa only [second_pderiv_eq_curvature Q hQ 3,eval_C] using hsecond
  have hprod : |curvature Q 3| * |eval x Q| ≤ κ ^ 2 * B ^ 2 := by
    calc
      _ ≤ (κ * B ^ 2 / δ) * (κ * δ) :=
        mul_le_mul hc hval (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hsq : (eval x (pderiv 3 Q)) ^ 2 ≤ κ ^ 2 * B ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hfirst 2
    simpa only [sq_abs,mul_pow] using hh
  rw [nativeDiscriminant_eval Q hQ B x,abs_div,abs_of_pos (sq_pos_of_pos hB)]
  apply (div_le_iff₀ (sq_pos_of_pos hB)).mpr
  calc
    _ ≤ |(eval x (pderiv 3 Q)) ^ 2| + |2 * curvature Q 3 * eval x Q| := abs_sub _ _
    _ = (eval x (pderiv 3 Q)) ^ 2 + 2 * (|curvature Q 3| * |eval x Q|) := by
      rw [abs_pow,abs_mul,abs_mul]
      norm_num
      ring
    _ ≤ _ := by nlinarith only [hsq,hprod]

/-- A native low-curvature packet has a quantitative positive base
discriminant on every ACTUAL counted source point. -/
theorem nativeDiscriminant_floor (Q : Poly) (hQ : Q.totalDegree ≤ 2)
    (x : Fin 4 → ℝ) {B κ δ : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hδ : 0 < δ)
    (hval : |eval x Q| ≤ κ * δ)
    (hfirst : B / κ ≤ |eval x (pderiv 3 Q)|)
    (hsmall : |curvature Q 3| ≤ B ^ 2 / (8 * κ ^ 3 * δ)) :
    1 / (2 * κ ^ 2) ≤ eval (x ∘ Fin.castSucc) (nativeDiscriminant Q B) := by
  have hprod : 2 * |curvature Q 3 * eval x Q| ≤ B ^ 2 / (4 * κ ^ 2) := by
    rw [abs_mul]
    calc
      _ ≤ 2 * ((B ^ 2 / (8 * κ ^ 3 * δ)) * (κ * δ)) := by gcongr
      _ = _ := by field_simp; ring
  have hsq : B ^ 2 / κ ^ 2 ≤ (eval x (pderiv 3 Q)) ^ 2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ B / κ) hfirst 2
    simpa only [div_pow,sq_abs] using hh
  have hp : 2 * curvature Q 3 * eval x Q ≤ B ^ 2 / (4 * κ ^ 2) := by
    exact (by nlinarith only [le_abs_self (curvature Q 3 * eval x Q)] :
      2 * curvature Q 3 * eval x Q ≤ 2 * |curvature Q 3 * eval x Q|).trans hprod
  rw [nativeDiscriminant_eval Q hQ B x]
  apply (le_div_iff₀ (sq_pos_of_pos hB)).mpr
  have hid : (1 / (2 * κ ^ 2)) * B ^ 2 = (B ^ 2 / κ ^ 2) / 2 := by ring
  rw [hid]
  have heq : B ^ 2 / (4 * κ ^ 2) = (B ^ 2 / κ ^ 2) / 4 := by ring
  rw [heq] at hp
  have hnonneg : 0 ≤ B ^ 2 / κ ^ 2 := by positivity
  nlinarith only [hsq,hp,hnonneg]

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

include hp in
theorem original_native_discriminant_bound (b : Fin p.C) (hB : 0 < B (p.world b))
    (l : Trajectory) (hl : l ∈ p.assigned b) (t : ℝ)
    (ht : t ∈ Icc ((p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b))
      (((p.bin b : ℝ)+1) / (2 : ℝ) ^ p.T (p.lev b))) :
    |eval (point l t ∘ Fin.castSucc) (nativeDiscriminant (p.test b) (B (p.world b)))| ≤
      3 * p.κ ^ 2 := by
  have hh := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 l hl).2.2 t ht
  exact nativeDiscriminant_bound _ (hp.chart b).2.2.2.2.1 _ hB
    (zero_lt_one.trans_le hp.one_le_slack).le (Submission.Lib.K4XInterface.gδ_pos _ _)
    hh.2.1 hh.2.2.1 hh.2.2.2

include hp in
theorem original_native_discriminant_floor (b : Fin p.C) (hB : 0 < B (p.world b))
    (z : Incidence) (hz : z ∈ p.counted b)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b) ^ 2 / (8 * p.κ ^ 3 * delta Nk (p.r (p.lev b)))) :
    1 / (2 * p.κ ^ 2) ≤
      eval (point z.1 z.2 ∘ Fin.castSucc) (nativeDiscriminant (p.test b) (B (p.world b))) := by
  have hs := hp.counted_support b z hz
  have hh := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  exact nativeDiscriminant_floor _ (hp.chart b).2.2.2.2.1 _ hB
    (zero_lt_one.trans_le hp.one_le_slack) (Submission.Lib.K4XInterface.gδ_pos _ _)
    hh.2.1 hs.2.2.2 hsmall

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
