import Submission.Obl.Weinstein__interiorSpinorGradients.Frame

noncomputable section
namespace Submission.Obl.Weinstein__interiorSpinorGradients
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Metric Set Complex Filter
open scoped ContDiff Topology

private def cutoff : ContDiffBump (0 : Coords) := ⟨5/4, 3/2, by norm_num, by norm_num⟩

private def shrink (z : Coords) := cutoff z • z
private lemma shrink_smooth : ContDiff ℝ ∞ shrink := cutoff.contDiff.smul contDiff_id
private lemma shrink_mem (z : Coords) : shrink z ∈ ball (0 : Coords) 2 := by
  rw [mem_ball, dist_zero_right]
  by_cases h : ‖z‖ < 3/2
  · calc
      ‖shrink z‖ = cutoff z * ‖z‖ := by rw [shrink, norm_smul, Real.norm_of_nonneg cutoff.nonneg]
      _ ≤ 1 * ‖z‖ := by gcongr; exact cutoff.le_one
      _ < 2 := by linarith
  · simp [shrink, cutoff.zero_of_le_dist (by simpa [cutoff] using le_of_not_gt h)]
private lemma shrink_id {z : Coords} (hz : ‖z‖ ≤ 1) : shrink =ᶠ[𝓝 z] id := by
  have hn := cutoff.eventuallyEq_one_of_mem_ball (x := z) (by
    simp only [mem_ball, dist_zero_right]; change ‖z‖ < 5/4; linarith)
  filter_upwards [hn] with y hy
  simp [shrink, show cutoff y = 1 from hy]

theorem local_divergence_estimate : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (f : Coords → ℂ) (g : Fin 3 → Coords → ℂ) (U B H : ℝ),
      ContDiffOn ℝ ∞ f (ball 0 2) → (∀ i, ContDiffOn ℝ ∞ (g i) (ball 0 2)) →
      0 ≤ U → 0 ≤ B → 0 ≤ H →
      (∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ U) →
      (∀ z, ‖z‖ ≤ 1 → ‖∑ i, part i (g i) z‖ ≤ B) →
      (∀ i z, ‖z‖ ≤ 1 → ‖part i f z - g i z‖ ≤ H * ‖z‖) →
      ∀ j, ‖part j f 0‖ ≤ C * (U+B+H) := by
  obtain ⟨C,hC,est⟩ := divergence_gradient_estimate
  refine ⟨C,hC,?_⟩
  intro f g U B H hf hg hU hB hH hu hb he j
  have sm {a : Coords → ℂ} (ha : ContDiffOn ℝ ∞ a (ball 0 2)) : ContDiff ℝ ∞ (a ∘ shrink) :=
    contDiffOn_univ.mp (ha.comp shrink_smooth.contDiffOn (fun z _ ↦ shrink_mem z))
  have val (a : Coords → ℂ) {z : Coords} (hz : ‖z‖ ≤ 1) : (a ∘ shrink) z = a z :=
    congrArg a (shrink_id hz).self_of_nhds
  have der (a : Coords → ℂ) (i : Fin 3) {z : Coords} (hz : ‖z‖ ≤ 1) :
      part i (a ∘ shrink) z = part i a z :=
    congrArg (fun L : Coords →L[ℝ] ℂ ↦ L (axis i)) ((shrink_id hz).fun_comp a).fderiv_eq
  have e := est (f ∘ shrink) (fun i ↦ g i ∘ shrink) U B H (sm hf) (fun i ↦ sm (hg i)) hU hB hH
    (fun z hz ↦ by rw [val _ hz]; exact hu z hz)
    (fun z hz ↦ by simpa only [der _ _ hz] using hb z hz)
    (fun i z hz ↦ by rw [der _ _ hz, val _ hz]; exact he i z hz) j
  rwa [der _ _ (by simp)] at e

def phase (χ : BoxSpace → ℝ) (x : BoxSpace) := Complex.exp (χ x * I)
def gauged (χ : BoxSpace → ℝ) (f : BoxSpace → ℂ) (x : BoxSpace) := phase χ x * f x

lemma phase_norm (χ : BoxSpace → ℝ) (x : BoxSpace) : ‖phase χ x‖ = 1 := norm_exp_ofReal_mul_I _
lemma gauged_norm (χ : BoxSpace → ℝ) (f : BoxSpace → ℂ) (x : BoxSpace) : ‖gauged χ f x‖ = ‖f x‖ := by
  simp [gauged, phase_norm]

lemma gauged_smooth {S : Set BoxSpace} {χ : BoxSpace → ℝ} {f : BoxSpace → ℂ}
    (hc : ContDiffOn ℝ ∞ χ S) (hf : ContDiffOn ℝ ∞ f S) : ContDiffOn ℝ ∞ (gauged χ f) S := by
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn hc).mul contDiffOn_const).cexp.mul hf

lemma gauge_error (A : Potential) {χ : BoxSpace → ℝ} {f : BoxSpace → ℂ} {p : BoxSpace}
    (hc : DifferentiableAt ℝ χ p) (hf : DifferentiableAt ℝ f p) (v : BoxSpace) :
    ‖fderiv ℝ (gauged χ f) p v - phase χ p * cov A f p v‖ ≤
      ‖A p - fderiv ℝ χ p‖ * ‖v‖ * ‖f p‖ := by
  have hh := (((Complex.ofRealCLM.hasFDerivAt.comp p hc.hasFDerivAt).mul_const I).cexp.mul hf.hasFDerivAt)
  have eqn : fderiv ℝ (gauged χ f) p v - phase χ p * cov A f p v = -phase χ p * I * (((A p - fderiv ℝ χ p) v : ℝ) : ℂ) * f p := by
    rw [show fderiv ℝ (gauged χ f) p = _ from hh.fderiv]
    simp [phase, cov]; ring
  rw [eqn, norm_mul, norm_mul, norm_mul, norm_neg, phase_norm, norm_I, one_mul, one_mul, norm_real]
  gcongr
  exact (A p - fderiv ℝ χ p).le_opNorm _

def place (p : BoxSpace) (h : ℝ) (L : Coords →L[ℝ] BoxSpace) (z : Coords) := p + h • L z
lemma place_der (p : BoxSpace) (h : ℝ) (L : Coords →L[ℝ] BoxSpace) (z : Coords) :
    HasFDerivAt (place p h L) (h • L) z := (L.hasFDerivAt.const_smul h).const_add p

def flux (L : Coords →L[ℝ] BoxSpace) (V : Fin 3 → BoxSpace → BoxSpace)
    (k : Fin 3 → BoxSpace → ℂ) (j : Fin 3) (x : BoxSpace) : ℂ :=
  ∑ i, L.inverse (V i x) j • k i x

lemma flux_smooth (L : Coords →L[ℝ] BoxSpace) {S : Set BoxSpace}
    {V : Fin 3 → BoxSpace → BoxSpace} {k : Fin 3 → BoxSpace → ℂ}
    (hv : ∀ i, ContDiffOn ℝ ∞ (V i) S) (hk : ∀ i, ContDiffOn ℝ ∞ (k i) S) (j : Fin 3) :
    ContDiffOn ℝ ∞ (flux L V k j) S := by
  apply ContDiffOn.sum
  intro i _
  exact ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp_contDiffOn
    (L.inverse.contDiff.comp_contDiffOn (hv i))).smul (hk i)

lemma flux_div (L : Coords →L[ℝ] BoxSpace) (inv : L.IsInvertible)
    (V : Fin 3 → BoxSpace → BoxSpace) (k : Fin 3 → BoxSpace → ℂ) (x : BoxSpace)
    (hv : ∀ i, DifferentiableAt ℝ (V i) x) (hk : ∀ i, DifferentiableAt ℝ (k i) x) :
    ∑ j, fderiv ℝ (flux L V k j) x (L (axis j)) = (∑ i, fderiv ℝ (k i) x (V i x)) +
      ∑ i, ∑ j, (L.inverse (fderiv ℝ (V i) x (L (axis j))) j) • k i x := by
  let P (j : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
  have hd i j := (((P j).comp L.inverse).hasFDerivAt.comp x (hv i).hasFDerivAt).smul (hk i).hasFDerivAt
  have d j : fderiv ℝ (flux L V k j) x = _ := (HasFDerivAt.fun_sum (fun i _ ↦ hd i j)).fderiv
  simp_rw [d]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, P, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs =>
    arg 2
    rw [← inv.self_apply_inverse (V i x)]
    arg 2
    rw [← coord_expand (L.inverse (V i x))]
  simp [map_sum]

end Submission.Obl.Weinstein__interiorSpinorGradients
