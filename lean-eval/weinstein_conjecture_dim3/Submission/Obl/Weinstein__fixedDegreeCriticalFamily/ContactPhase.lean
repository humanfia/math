import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.UnitaryGauge
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ChartCurvature
import Submission.Lib.FramedWeitzenbock.SpinReaction

/-! # The smooth phase determined by a nowhere-zero positive contact projection -/

noncomputable section

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnit

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Lib.ReebFlow (contMDiff_oneForm_apply)
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a h : OneForm I (M := M)} {c : BoxCover I M}

/-- A smooth global unit eigenspinor of the contact covector. -/
structure ContactLift (g : Background a c) (σ : M → Spinor) : Prop where
  smooth : ContMDiff I 𝓘(ℝ,Spinor) ∞ σ
  unit : ∀ x, realPair (σ x) (σ x) = 1
  moment_eq : ∀ x j, moment j (σ x) = g.frame.components a x j

/-- Normalize the smooth positive projection wherever its modulus does not vanish. -/
theorem exists_contact_lift (g : Background a c) (u : Configuration I M)
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hn : ∀ x, alpha g u x ≠ 0) :
    ∃ σ, ContactLift g σ := by
  let v x := positiveSpinorMap (g.frame.components a x) (u.spinor x)
  have hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (g.frame.components a) :=
    contMDiff_pi_module_iff.mpr fun j => contMDiff_oneForm_apply a (g.frame.vec j)
  have hv : ContMDiff I 𝓘(ℝ,Spinor) ∞ v := (contDiff_positiveSpinorMap.contMDiff.comp hc).clm_apply hu
  have leng (x : M) : realPair (v x) (v x) = (alpha g u x)^2 := by
    obtain ⟨h₁,h₂⟩ := spinor_length_identities g u x
    dsimp only [v]
    rw [positiveSpinorMap_apply, realPair_smul_self, projected_norm, g.unit, ← h₁, ← h₂]
    ring
  have mom (x : M) (j : Fin 3) : moment j (v x) = (alpha g u x)^2 * g.frame.components a x j := by
    obtain ⟨h₁,h₂⟩ := spinor_length_identities g u x
    dsimp only [v]
    rw [positiveSpinorMap_apply, moment_real_smul, projected_moment, g.unit, ← h₁, ← h₂]
    ring
  have hsm := Submission.Lib.FramedWeitzenbock.spinPair_smooth hv hv
  simp only [Submission.Lib.FramedWeitzenbock.spinPair_value] at hsm
  have ha : ContMDiff I 𝓘(ℝ) ∞ (alpha g u) := by
    have eqn : alpha g u = fun x => Real.sqrt (realPair (v x) (v x)) := by
      funext x
      rw [leng, Real.sqrt_sq (show 0 ≤ alpha g u x from Real.sqrt_nonneg _)]
    rw [eqn]
    intro x
    exact (Real.contDiffAt_sqrt (by rw [leng]; exact pow_ne_zero _ (hn x))).contMDiffAt.comp x (hsm x)
  refine ⟨fun x => (alpha g u x)⁻¹ • v x, (ha.inv₀ hn).smul hv, ?_, ?_⟩
  · intro x
    rw [realPair_smul_self, leng, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (hn x))]
  · intro x j
    rw [moment_real_smul, mom, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (hn x)), one_mul]

/-- In this phase the complex positive projection equals its nonnegative real length. -/
def Aligned (g : Background a c) (σ : M → Spinor) (u : Configuration I M) : Prop :=
  ∀ x, (toContact (σ x) (u.spinor x)).1 = (alpha g u x : ℂ)

theorem ContactLift.lengths {g : Background a c} {σ : M → Spinor} (hs : ContactLift g σ)
    (u : Configuration I M) (x : M) :
    ‖(toContact (σ x) (u.spinor x)).1‖ = alpha g u x ∧
    ‖(toContact (σ x) (u.spinor x)).2‖ = beta g u x := by
  have first := first_length (σ x) (u.spinor x)
  have second := second_length (σ x) (u.spinor x)
  simp only [hs.unit, one_mul, hs.moment_eq] at first second
  exact ⟨(Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt first),
    (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt second)⟩

/-- Dividing the modulus by the nowhere-zero first projection gives a smooth
global gauge change making the first component real positive. -/
theorem exists_aligning_phase {g : Background a c} {σ : M → Spinor} (hs : ContactLift g σ)
    (u : Configuration I M) (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (hn : ∀ x, alpha g u x ≠ 0) :
    ∃ (q : M → ℂ) (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q),
      (∀ x, q x * star (q x) = 1) ∧ Aligned g σ (gaugeChange hq u) := by
  let z x := (toContact (σ x) (u.spinor x)).1
  let q x : ℂ := ‖z x‖ / z x
  have hz : ContMDiff I 𝓘(ℝ,ℂ) ∞ z :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.comp
      (smooth_toContact.contMDiff.comp (hs.smooth.prodMk_space hu)))
  have zn (x : M) : ‖z x‖ ≠ 0 := (hs.lengths u x).1 ▸ hn x
  have z₀ (x : M) : z x ≠ 0 := norm_ne_zero_iff.mp (zn x)
  have hnorm : ContMDiff I 𝓘(ℝ) ∞ (fun x => ‖z x‖) := fun x =>
    ((contDiffAt_id (x := z x)).norm ℂ (z₀ x)).contMDiffAt.comp x (hz x)
  have hzinv : ContMDiff I 𝓘(ℝ,ℂ) ∞ (fun y => (z y)⁻¹) := fun x =>
    ((contDiffAt_id (𝕜 := ℝ) (x := z x)).inv (z₀ x)).contMDiffAt.comp x (hz x)
  have hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q := by
    change ContMDiff I 𝓘(ℝ,ℂ) ∞ (fun x => (‖z x‖ : ℂ) * (z x)⁻¹)
    exact (ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff.contMDiff.comp
      ((Complex.ofRealCLM.contDiff.contMDiff.comp hnorm).prodMk_space hzinv)
  have qn (x : M) : ‖q x‖ = 1 := by
    rw [show q x = (‖z x‖ : ℂ) / z x from rfl, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (zn x)]
  have h₁ (x : M) : q x * star (q x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', qn, Complex.ofReal_one, one_pow]
  refine ⟨q,hq,h₁,?_⟩
  intro x
  rw [(lengths_gaugeChange g hq h₁ u x).1, ← (hs.lengths u x).1]
  change (toContact (σ x) (q x • u.spinor x)).1 = (‖z x‖ : ℂ)
  rw [← toContactL_apply, map_smul]
  change q x * z x = _
  exact div_mul_cancel₀ _ (z₀ x)

/-- The adapted spin frame reconstructs a spinor with an error bounded by
the changes in its two complex components. -/
theorem aligned_spinor_difference {g : Background a c} {σ : M → Spinor}
    {u : Configuration I M} (hs : ContactLift g σ) (hu : Aligned g σ u) (x : M) :
    ‖u.spinor x - σ x‖ ≤ |alpha g u x - 1| + beta g u x := by
  let w := toContact (σ x) (u.spinor x)
  have hσ := hs.unit x
  rw [realPair_self_eq_sq_norms] at hσ
  have z₁ : ‖(σ x).1‖ ≤ 1 := by nlinarith only [hσ, sq_nonneg ‖(σ x).2‖, sq_nonneg (‖(σ x).1‖-1)]
  have z₂ : ‖(σ x).2‖ ≤ 1 := by nlinarith only [hσ, sq_nonneg ‖(σ x).1‖, sq_nonneg (‖(σ x).2‖-1)]
  have he : u.spinor x - σ x = fromContact (σ x) (w.1-1,w.2) := by
    have hr := fromContact_toContact (hs.unit x) (u.spinor x)
    change fromContact (σ x) w = _ at hr
    rw [← hr]
    ext1 <;> simp [fromContact] <;> ring
  have d₁ : ‖w.1-1‖ = |alpha g u x-1| := by
    rw [show w.1 = _ from hu x, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have d₂ : ‖w.2‖ = beta g u x := (hs.lengths u x).2
  rw [he, Prod.norm_def, max_le_iff, ← d₁, ← d₂]
  constructor
  · apply (norm_sub_le _ _).trans
    simp only [norm_mul, norm_star]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) z₁) (mul_le_of_le_one_left (norm_nonneg _) z₂)
  · apply (norm_add_le _ _).trans
    simp only [norm_mul, norm_star]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) z₂) (mul_le_of_le_one_left (norm_nonneg _) z₁)

/-- For a near-unit aligned solution, the spinor itself tends uniformly to the
chosen unit lift as the admissible modulus defect and inverse coupling decrease. -/
theorem aligned_spinor_close {g : Background a c} {σ : M → Spinor} {u : Configuration I M}
    {L ε s : ℝ} (hs : ContactLift g σ) (ha : Aligned g σ u)
    (hL : 1 ≤ L) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hs₁ : 1 ≤ s) (hεs : 1 ≤ ε*s)
    (hp : Pointwise g L (s^2) u) (hn : ∀ x, 1-ε^2 ≤ alpha g u x) (x : M) :
    ‖u.spinor x - σ x‖ ≤ 3*L*ε := by
  have hh := hp x
  have hs₀ := zero_lt_one.trans_le hs₁
  have hL₀ := zero_le_one.trans hL
  have scale : 1/s ≤ ε := (div_le_iff₀ hs₀).mpr hεs
  have sc : L/s^2 ≤ L*ε := calc
    _ ≤ L/s := div_le_div_of_nonneg_left hL₀ hs₀ (by nlinarith only [mul_le_mul_of_nonneg_left hs₁ hs₀.le])
    _ ≤ _ := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left scale hL₀
  have ab : |alpha g u x-1| ≤ L*ε := abs_le.mpr
    ⟨by nlinarith only [hn x,mul_le_mul_of_nonneg_left hε₁ hε.le,mul_le_mul_of_nonneg_right hL hε.le],
     by linarith only [hh.1,sc]⟩
  have bb := ChartCurvature.component_sizes hL (one_le_pow₀ hs₁ (n := 2)) hh.2
  rw [Real.sqrt_sq hs₀.le] at bb
  have db : 2*L/s ≤ 2*L*ε := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left scale (show 0 ≤ 2*L by positivity)
  linarith only [aligned_spinor_difference hs ha x, ab, bb, db]

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnit
