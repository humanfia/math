import Mathlib

/-! # Removing simple zeros of a real differentiable complex function

At an invertible real derivative exactly one of its complex-linear and
conjugate-linear parts dominates. This controls division off the zero by a
linear factor of the same orientation. A local change at that zero makes the
quotient continuous and nonzero there.
-/

noncomputable section

namespace Submission.Lib.RegularPlaneDisk
namespace SimpleZeros

open Complex Set Filter Metric
open scoped Topology

/-- The two possible orientations of a linear factor. -/
def signed : Bool → ℂ ≃L[ℝ] ℂ
  | true => ContinuousLinearEquiv.refl ℝ ℂ
  | false => Complex.conjCLE

@[simp] theorem norm_signed (s : Bool) (z : ℂ) : ‖signed s z‖ = ‖z‖ := by
  cases s <;> simp [signed]

@[simp] theorem signed_mul (s : Bool) (z w : ℂ) : signed s (z*w) = signed s z * signed s w := by
  cases s <;> simp [signed]

/-- Relative to complex coordinates an injective real derivative has a dominant
similarity; the operator norm of the other summand is strictly smaller. -/
theorem dominant_part (L : ℂ →L[ℝ] ℂ) (hi : Function.Injective L) :
    ∃ s : Bool, ∃ c : ℂ, ∃ k : ℝ, k < ‖c‖ ∧
      ∀ z : ℂ, ‖L z - c * signed s z‖ = k * ‖z‖ := by
  let c := (L 1 - I * L I) / 2
  let d := (L 1 + I * L I) / 2
  have hrep (z : ℂ) : L z = c*z + d*star z := by
    have hz : z = z.re • (1 : ℂ) + z.im • I := by
      simp [Complex.real_smul]
    conv_lhs => rw [hz, map_add, map_smul, map_smul]
    apply Complex.ext <;>
      simp [c, d, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, div_ofNat_re, div_ofNat_im] <;> ring
  have hd : ‖c‖ ≠ ‖d‖ := by
    intro he
    have hnorm : c * star c = d * star d := by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
    have hk : L (star c - d) = 0 := by
      rw [hrep, star_sub, star_star]
      linear_combination hnorm
    have heq : star c = d := sub_eq_zero.mp (hi (hk.trans (map_zero L).symm))
    have hj : L (I * star c) = 0 := by
      rw [hrep, ← heq, star_mul', star_star, show star I = -I from Complex.conj_I]
      ring
    have hc : c = 0 := by
      have h := hi (hj.trans (map_zero L).symm)
      simpa using (mul_eq_zero.mp h).resolve_left I_ne_zero
    have h1 : L 1 = 0 := by simp [hrep, ← heq, hc]
    exact one_ne_zero (hi (h1.trans (map_zero L).symm))
  rcases lt_or_gt_of_ne hd with h | h
  · exact ⟨false, d, ‖c‖, h, fun z => by rw [hrep]; change ‖c*z + d*star z - d*star z‖ = _; simp⟩
  · exact ⟨true, c, ‖d‖, h, fun z => by rw [hrep]; simp [signed]⟩

/-- The relative error in the dominant factor stays strictly below one near
a regular zero, uniformly in the direction of approach. -/
theorem local_factor_estimate {f : ℂ → ℂ} {p : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hfp : f p = 0) (hf : HasFDerivAt f L p) (hi : Function.Injective L) :
    ∃ s : Bool, ∃ c : ℂ, ∃ b : ℝ, 0 ≤ b ∧ b < ‖c‖ ∧
      ∀ᶠ z in 𝓝 p, ‖f z - c * signed s (z-p)‖ ≤ b * ‖z-p‖ := by
  obtain ⟨s,c,k,hk,hL⟩ := dominant_part L hi
  obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr hk)
  have hk0 : 0 ≤ k := by simpa [hL] using (norm_nonneg (L 1 - c * signed s 1))
  refine ⟨s,c,k+ε,by positivity,by linarith, ?_⟩
  filter_upwards [hf.isLittleO.def hε] with z hz
  simp only [hfp, sub_zero] at hz
  calc
    ‖f z - c * signed s (z-p)‖ ≤ ‖f z - L (z-p)‖ + ‖L (z-p) - c * signed s (z-p)‖ :=
      by simpa [dist_eq_norm] using dist_triangle (f z) (L (z-p)) (c * signed s (z-p))
    _ ≤ ε * ‖z-p‖ + k * ‖z-p‖ := by rw [hL]; gcongr
    _ = (k+ε) * ‖z-p‖ := by ring

/-- Divide off one oriented linear factor. Outside the chosen neighborhood the
result agrees locally with the ordinary quotient, including near every other
zero. Inside the neighborhood its zero at `p` has been removed. -/
theorem remove_zero {D U : Set ℂ} {p : ℂ} (hU : U ∈ 𝓝 p)
    {f : ℂ → ℂ} (hf : ContinuousOn f D) (hfp : f p = 0)
    {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt f L p) (hi : Function.Injective L) :
    ∃ s : Bool, ∃ g : ℂ → ℂ, ContinuousOn g D ∧
      (∀ z, g z = 0 ↔ f z = 0 ∧ z ≠ p) ∧
      ∀ z ∉ U, g =ᶠ[𝓝 z] fun y => f y / signed s (y-p) := by
  obtain ⟨s,c,b,hb,hbc,hest⟩ := local_factor_estimate hfp hL hi
  obtain ⟨r,hr,hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU hest)
  let φ : ContDiffBump p := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let q (z : ℂ) := f z / signed s (z-p)
  let g (z : ℂ) := c + ((1 - φ z : ℝ) : ℂ) * (q z - c)
  have hgp : g =ᶠ[𝓝 p] fun _ => c := by
    filter_upwards [φ.eventuallyEq_one] with z hz
    simp [g, show φ z = 1 from hz]
  have hden {z : ℂ} (hz : z ≠ p) : signed s (z-p) ≠ 0 :=
    (signed s).map_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  have hgc : ContinuousOn g D := by
    intro z hz
    by_cases he : z = p
    · subst z
      exact (continuousAt_const.congr hgp.symm).continuousWithinAt
    · have hsc : Continuous (fun y => signed s (y-p)) := (signed s).continuous.comp (continuous_id.sub continuous_const)
      have hq : ContinuousWithinAt q D z := (hf z hz).div hsc.continuousWithinAt (hden he)
      dsimp [g]
      exact continuousWithinAt_const.add ((Complex.continuous_ofReal.comp
        (continuous_const.sub φ.continuous)).continuousWithinAt.mul (hq.sub continuousWithinAt_const))
  have hquot {z : ℂ} (hz : z ∈ closedBall p r) (hne : z ≠ p) : ‖q z - c‖ ≤ b := by
    have hd := hden hne
    have he : q z - c = (f z - c * signed s (z-p)) / signed s (z-p) := by
      dsimp [q]
      field_simp
    rw [he, norm_div, norm_signed, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
    exact (hrsub hz).2
  have hgout {z : ℂ} (hz : z ∉ closedBall p r) : g =ᶠ[𝓝 z] q := by
    have hφ : z ∉ tsupport φ := by simpa [φ.tsupport_eq] using hz
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hφ] with y hy
    simp [g, show φ y = 0 from hy]
  refine ⟨s,g,hgc,?_,fun z hz => hgout (fun h => hz (hrsub h).1)⟩
  intro z
  by_cases he : z = p
  · subst z
    simp [hgp.self_of_nhds, norm_pos_iff.mp (hb.trans_lt hbc)]
  by_cases hz : z ∈ closedBall p r
  · have hq := hquot hz he
    have hg : ‖g z - c‖ ≤ b := by
      simp only [g, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr φ.le_one)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [φ.nonneg' z])).trans hq
    have hn (v : ℂ) (hv : ‖v-c‖ ≤ b) : v ≠ 0 := by
      rintro rfl
      exact (not_le_of_gt hbc) (by simpa using hv)
    have hfn : f z ≠ 0 := fun h => hn _ hq (by simp [q, h])
    simp [hn _ hg, hfn]
  · rw [(hgout hz).self_of_nhds]
    simp [q, -map_sub, hden he, he]

/-- Factor all regular zeros out of the boundary data while retaining a
nonvanishing factor on the whole domain. The radius can be any radius strictly
larger than the norm of each zero. -/
theorem factor_regular_zeros {D : Set ℂ} {R : ℝ} (P : Finset ℂ)
    {f : ℂ → ℂ} (hf : ContinuousOn f D) (hPD : (P : Set ℂ) ⊆ D)
    (hpR : ∀ p ∈ P, ‖p‖ < R) (hzero : ∀ z ∈ D, f z = 0 ↔ z ∈ P)
    (hreg : ∀ p ∈ P, ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt f L p ∧ Function.Injective L) :
    ∃ σ : ℂ → Bool, ∃ g : ℂ → ℂ, ContinuousOn g D ∧ (∀ z ∈ D, g z ≠ 0) ∧
      ∀ z ∈ D, R ≤ ‖z‖ → f z = g z * ∏ p ∈ P, signed (σ p) (z-p) := by
  classical
  induction P using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨fun _ => true, f, hf, fun z hz => by simpa using hzero z hz, by simp⟩
  | @insert p P hp ih =>
    have hr := hpR p (Finset.mem_insert_self p P)
    let U := ball (0 : ℂ) R \ (P : Set ℂ)
    have hU : U ∈ 𝓝 p :=
      (isOpen_ball.sdiff P.finite_toSet.isClosed).mem_nhds ⟨mem_ball_zero_iff.mpr hr, hp⟩
    have hfp := (hzero p (hPD (Finset.mem_insert_self p P))).2 (Finset.mem_insert_self p P)
    obtain ⟨L,hL,hi⟩ := hreg p (Finset.mem_insert_self p P)
    obtain ⟨s,q,hqc,hqz,hqeq⟩ := remove_zero hU hf hfp hL hi
    have hqreg (z : ℂ) (hz : z ∈ P) :
        ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt q A z ∧ Function.Injective A := by
      have hzp : z ≠ p := fun e => hp (e ▸ hz)
      have hden := (signed s).map_ne_zero_iff.mpr (sub_ne_zero.mpr hzp)
      have hdiff : DifferentiableAt ℝ (fun y => (signed s (y-p))⁻¹) z :=
        ((signed s).differentiableAt.comp z (differentiableAt_id.sub_const p)).inv hden
      have hm : z ∈ insert p P := Finset.mem_insert_of_mem hz
      obtain ⟨A,hA,hAi⟩ := hreg z hm
      have hfz := (hzero z (hPD hm)).2 hm
      refine ⟨(signed s (z-p))⁻¹ • A, ?_, ?_⟩
      · apply HasFDerivAt.congr_of_eventuallyEq _ (hqeq z (fun hu => hu.2 hz))
        simpa only [div_eq_mul_inv, hfz, zero_smul, zero_add, Pi.mul_def] using hA.mul hdiff.hasFDerivAt
      · exact fun x y he => hAi (mul_left_cancel₀ (inv_ne_zero hden) he)
    have hqzero (z : ℂ) (hz : z ∈ D) : q z = 0 ↔ z ∈ P := by
      rw [hqz, hzero z hz, Finset.mem_insert]
      exact ⟨fun ⟨h,hne⟩ => h.resolve_left hne, fun h => ⟨Or.inr h, fun e => hp (e ▸ h)⟩⟩
    obtain ⟨σ,g,hg,hgn,hgf⟩ := ih hqc (fun z hz => hPD (Finset.mem_insert_of_mem hz))
      (fun z hz => hpR z (Finset.mem_insert_of_mem hz)) hqzero hqreg
    refine ⟨Function.update σ p s,g,hg,hgn,?_⟩
    intro z hz hzR
    have hzp : z ≠ p := fun he => hr.not_ge (he ▸ hzR)
    have he := (hqeq z (fun hu => hzR.not_gt (mem_ball_zero_iff.mp hu.1))).self_of_nhds
    have hden := (signed s).map_ne_zero_iff.mpr (sub_ne_zero.mpr hzp)
    have hprod : (∏ y ∈ P, signed (Function.update σ p s y) (z-y)) =
        ∏ y ∈ P, signed (σ y) (z-y) := by
      apply Finset.prod_congr rfl
      intro y hy
      have hne : y ≠ p := fun e => hp (e ▸ hy)
      rw [Function.update_of_ne hne]
    rw [Finset.prod_insert hp, Function.update_self, hprod, mul_left_comm,
      ← hgf z hz hzR, he]
    exact (mul_div_cancel₀ (f z) hden).symm

end SimpleZeros
end Submission.Lib.RegularPlaneDisk
