import Submission.Lib.RegularPlaneDisk.SimpleZeros
import Submission.Lib.RegularPlaneDisk.RotationFill

/-! # Repair of an axial frame with evenly many regular defects

Translate each linear factor to the center of the disk. The change on the
boundary extends to a nonvanishing scalar on the whole disk. The product of
the centered factors has a continuous square root when their number is even.
-/

noncomputable section

namespace Submission.Lib.RegularPlaneDisk
namespace DiskRepair

open SimpleZeros RotationFill Complex Set

/-- On the exterior, `z - p = u z * z`, where `u` extends as a unit even at
the origin. The truncated denominator keeps the correction strictly below one. -/
theorem recenter {p : ℂ} {R : ℝ} (hp : ‖p‖ < R) :
    ∃ u : ℂ → ℂ, Continuous u ∧ (∀ z, u z ≠ 0) ∧
      ∀ z, R ≤ ‖z‖ → z-p = u z * z := by
  have hR := (norm_nonneg p).trans_lt hp
  let d (z : ℂ) := max R ‖z‖
  have hd (z : ℂ) : 0 < d z := lt_max_of_lt_left hR
  let t (z : ℂ) := p * star z / (d z : ℂ)^2
  have hdc : Continuous d := continuous_const.max continuous_norm
  have hnum : Continuous (fun z : ℂ => p * star z) := continuous_const.mul continuous_star
  have hdC : Continuous (fun z : ℂ => (d z : ℂ)^2) := (Complex.continuous_ofReal.comp hdc).pow 2
  have hnC (z : ℂ) : (d z : ℂ)^2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr (hd z).ne')
  have ht : Continuous t := hnum.div hdC hnC
  have hsmall (z : ℂ) : ‖t z‖ < 1 := by
    rw [show ‖t z‖ = ‖p‖ * ‖z‖ / d z ^ 2 by simp [t, abs_of_pos (hd z)],
      div_lt_one (sq_pos_of_pos (hd z)), sq]
    exact (mul_le_mul_of_nonneg_left (le_max_right R ‖z‖) (norm_nonneg p)).trans_lt
      (mul_lt_mul_of_pos_right (hp.trans_le (le_max_left R ‖z‖)) (hd z))
  refine ⟨fun z => 1-t z, continuous_const.sub ht, fun z h => ?_, ?_⟩
  · simpa [(sub_eq_zero.mp h).symm] using hsmall z
  · intro z hz
    have he : (d z : ℂ)^2 = star z * z := by
      rw [← ofReal_pow, show d z = ‖z‖ by exact max_eq_right hz, Complex.sq_norm, normSq_eq_conj_mul_self]
      rfl
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hR.trans_le hz)
    have hc : star z ≠ 0 := star_ne_zero.mpr hz0
    have hquot : t z = p / z := by
      change p * star z / (d z : ℂ)^2 = p / z
      rw [he, div_eq_div_iff (mul_ne_zero hc hz0) hz0]
      ring
    change z-p = (1 - t z) * z
    rw [hquot, sub_mul, one_mul, div_mul_cancel₀ _ hz0]

/-- Square root of a product of centered factors of either orientation. In
the odd-odd case the mixed pair contributes the real factor `‖z‖`. -/
theorem centered_square {ι : Type*} (P : Finset ι) (σ : ι → Bool) (he : Even P.card) :
    ∃ w : ℂ → ℂ, Continuous w ∧ ∀ z, w z ^ 2 = ∏ p ∈ P, signed (σ p) z := by
  classical
  let A := P.filter fun p => σ p = true
  let B := P.filter fun p => ¬ σ p = true
  have hcard : A.card + B.card = P.card := Finset.card_filter_add_card_filter_not _
  have hprod (z : ℂ) : (∏ p ∈ P, signed (σ p) z) = z^A.card * star z ^ B.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => σ p = true)]
    have ha : (∏ p ∈ A, signed (σ p) z) = ∏ _p ∈ A, z := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
      rfl
    have hb : (∏ p ∈ B, signed (σ p) z) = ∏ _p ∈ B, star z := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hp).2]
      rfl
    rw [ha,hb,Finset.prod_const,Finset.prod_const]
  obtain ⟨k,hk⟩ := he
  let a (z : ℂ) := z^(A.card/2) * star z ^ (B.card/2)
  have hc : Continuous a := (continuous_id.pow _).mul (continuous_star.pow _)
  by_cases h : A.card % 2 = 0
  · refine ⟨a,hc,fun z => ?_⟩
    rw [hprod, show A.card = A.card/2*2 by omega, show B.card = B.card/2*2 by omega,
      pow_mul,pow_mul]
    exact mul_pow ..
  · refine ⟨fun z => (‖z‖ : ℂ) * a z, (continuous_ofReal.comp continuous_norm).mul hc, fun z => ?_⟩
    have hnorm : (‖z‖ : ℂ)^2 = star z * z := by rw [← ofReal_pow, Complex.sq_norm, normSq_eq_conj_mul_self]; rfl
    change ((‖z‖ : ℂ) * a z)^2 = _
    rw [hprod, show A.card = A.card/2*2+1 by omega, show B.card = B.card/2*2+1 by omega,
      pow_succ z, pow_succ (star z), pow_mul z, pow_mul (star z), mul_pow, hnorm]
    dsimp [a]
    ring

/-- Replace the axial matrix of a complex function with an invertible continuous
matrix on the entire domain, preserving it outside the repair disk. -/
theorem fill_regular {D : Set ℂ} {R : ℝ} (hR : 0 < R) (P : Finset ℂ)
    {f : ℂ → ℂ} (hf : ContinuousOn f D) (hPD : (P : Set ℂ) ⊆ D)
    (hpR : ∀ p ∈ P, ‖p‖ < R) (hzero : ∀ z ∈ D, f z = 0 ↔ z ∈ P)
    (hreg : ∀ p ∈ P, ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt f L p ∧ Function.Injective L)
    (he : Even P.card) :
    ∃ B : ℂ → Triple, ContinuousOn B D ∧ (∀ z ∈ D, IsUnit (B z)) ∧
      ∀ z ∈ D, R ≤ ‖z‖ → B z = axialMatrix (f z) := by
  classical
  obtain ⟨σ,g,hg,hgn,hgf⟩ := factor_regular_zeros P hf hPD hpR hzero hreg
  choose u huc hun hueq using fun p (hp : p ∈ P) => recenter (hpR p hp)
  let a (z : ℂ) := ∏ p : P, signed (σ p) (u p p.2 z)
  have hac : Continuous a := continuous_finsetProd _ fun p _ => (signed (σ p)).continuous.comp (huc p p.2)
  have han (z : ℂ) : a z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ =>
    (signed (σ p)).map_ne_zero_iff.mpr (hun p p.2 z)
  obtain ⟨w,hw,hw2⟩ := centered_square P σ he
  have hwn (z : ℂ) (hz : R ≤ ‖z‖) : w z ≠ 0 := by
    have hn : z ≠ 0 := norm_pos_iff.mp (hR.trans_le hz)
    have ht : (∏ p ∈ P, signed (σ p) z) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun p _ => (signed (σ p)).map_ne_zero_iff.mpr hn)
    intro heq
    exact ht (by simp [← hw2, heq])
  obtain ⟨C,hC,hCn,hCeq⟩ := fill_square hw hwn
  refine ⟨fun z => axialMatrix (g z * a z) * C z,
    (continuous_rotation.comp_continuousOn (hg.mul hac.continuousOn)).mul hC.continuousOn,
    fun z hz => (rotation_isUnit (mul_ne_zero (hgn z hz) (han z))).mul (hCn z), ?_⟩
  intro z hz hzR
  change axialMatrix (g z * a z) * C z = _
  rw [hCeq z hzR, ← rotation_mul, hgf z hz hzR, mul_assoc, hw2]
  congr 2
  rw [← Finset.prod_attach P (fun p => signed (σ p) z), ← Finset.prod_attach P (fun p => signed (σ p) (z-p))]
  change (∏ p : P, _) * (∏ p : P, _) = ∏ p : P, _
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => by rw [← signed_mul, ← hueq p p.2 z hzR]

end DiskRepair
end Submission.Lib.RegularPlaneDisk
