import Submission.Obl.Weinstein__interiorSpinorGradients.Local

noncomputable section
namespace Submission.Obl.Weinstein__interiorSpinorGradients
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Metric Set Complex Filter
open scoped ContDiff Topology

lemma norm_sum_three {F : Type*} [NormedAddCommGroup F] (a : Fin 3 → F) {C : ℝ}
    (h : ∀ i, ‖a i‖ ≤ C) : ‖∑ i, a i‖ ≤ 3*C := by
  apply (norm_sum_le ..).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)

def components (χ : BoxSpace → ℝ) (A : Potential) (f : BoxSpace → ℂ)
    (V : Fin 3 → BoxSpace → BoxSpace) (i : Fin 3) := gauged χ (cd A f (V i))

/-- Compare a gauged gradient and its coordinate divergence flux with the frame frozen at p. -/
theorem flux_bounds {τ N : ℝ} {q : BoxFrame} (b : FrameBounds τ q N) (ht : 0 < τ)
    {A : Potential} {f : BoxSpace → ℂ} {χ : BoxSpace → ℝ}
    (hA : ContDiffOn ℝ ∞ A wideBox) (hf : ContDiffOn ℝ ∞ f wideBox) (hc : ContDiffOn ℝ ∞ χ region)
    {p x : BoxSpace} (hp : p ∈ region) (hx : x ∈ region)
    {R U G B : ℝ} (hr : ‖A x - fderiv ℝ χ x‖ ≤ R) (hu : ‖f x‖ ≤ U)
    (hg : ‖cdMap A f x‖ ≤ G) (hb : ‖covLap (vec τ q) A f x‖ ≤ B) :
    let L := frameMap τ q p
    let V := vec τ q
    let k := components χ A f V
    (∀ j, ‖fderiv ℝ (gauged χ f) x (L (axis j)) - flux L V k j x‖ ≤
       R*N*U + ‖x-p‖*(N+3*N^3)*G) ∧
    ‖∑ j, fderiv ℝ (flux L V k j) x (L (axis j))‖ ≤ B + 3*R*N^2*G + 9*N^4*G := by
  let L := frameMap τ q p
  let V := vec τ q
  let k := components χ A f V
  have inv := frameMap_invertible ht q (region_wide hp)
  have la (i) : L (axis i) = V i p := frameMap_axis ..
  have lp i : ‖L (axis i)‖ ≤ N := (la i) ▸ b.vec_le hp i
  have lv i : ‖V i x‖ ≤ N := b.vec_le hx i
  have iv : ‖L.inverse‖ ≤ N := b.inv p hp
  have n₀ : 0 ≤ N := by linarith [b.one]
  have g₀ := (norm_nonneg _).trans hg
  have r₀ := (norm_nonneg _).trans hr
  have u₀ := (norm_nonneg _).trans hu
  have hn := isOpen_ball.mem_nhds (region_wide hx)
  have dχ := (hc.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have df := (hf.contDiffAt hn).differentiableAt (by simp)
  have sc i : ContDiffOn ℝ ∞ (cd A f (V i)) wideBox := cd_smooth hA hf (vec_smooth τ q i)
  have dc i := ((sc i).contDiffAt hn).differentiableAt (by simp)
  have gnorm i : ‖cd A f (V i) x‖ ≤ G*N := by
    change ‖cov A f x (V i x)‖ ≤ _
    rw [← cdMap_apply]
    exact ((cdMap A f x).le_opNorm _).trans (mul_le_mul hg (lv i) (norm_nonneg _) g₀)
  have knorm i : ‖k i x‖ ≤ G*N := by
    change ‖gauged χ (cd A f (V i)) x‖ ≤ _
    rw [gauged_norm]; exact gnorm i
  have verr i : ‖V i x - V i p‖ ≤ N*‖x-p‖ := b.change_le hp hx i
  have coeff i j : ‖axis i j - L.inverse (V i x) j‖ ≤ N^2*‖x-p‖ := by
    have eqi : L.inverse (V i p) = axis i := (la i) ▸ inv.inverse_apply_self (axis i)
    rw [← eqi]
    calc
      _ ≤ ‖L.inverse (V i p) - L.inverse (V i x)‖ := norm_le_pi_norm _ j
      _ = ‖L.inverse (V i x - V i p)‖ := by rw [map_sub, norm_sub_rev]
      _ ≤ N*(N*‖x-p‖) := (L.inverse.le_opNorm _).trans
        (mul_le_mul iv (verr i) (norm_nonneg _) n₀)
      _ = _ := by ring
  constructor
  · intro j
    have near : ‖fderiv ℝ (gauged χ f) x (L (axis j)) - phase χ x * cov A f x (L (axis j))‖ ≤ R*N*U :=
      (gauge_error A dχ df _).trans (mul_le_mul (mul_le_mul hr (lp j) (norm_nonneg _) r₀)
        hu (norm_nonneg _) (mul_nonneg r₀ n₀))
    have val : k j x = phase χ x * cov A f x (V j x) := rfl
    have shift : ‖phase χ x * cov A f x (L (axis j)) - k j x‖ ≤ G*(N*‖x-p‖) := by
      rw [val, ← mul_sub, norm_mul, phase_norm, one_mul, la, ← cdMap_apply, ← cdMap_apply, ← map_sub]
      apply ((cdMap A f x).le_opNorm _).trans
      exact mul_le_mul hg (by simpa only [norm_sub_rev (V j p)] using verr j) (norm_nonneg _) g₀
    have heq : k j x - flux L V k j x = ∑ i, (axis i j - L.inverse (V i x) j) • k i x := by
      simp only [sub_smul, Finset.sum_sub_distrib, flux, axis, Pi.single_apply, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have diff : ‖k j x - flux L V k j x‖ ≤ 3*((N^2*‖x-p‖)*(G*N)) := by
      rw [heq]
      apply norm_sum_three
      intro i
      rw [norm_smul]
      exact mul_le_mul (coeff i j) (knorm i) (norm_nonneg _) (by positivity)
    have hh := dist_triangle (fderiv ℝ (gauged χ f) x (L (axis j))) (phase χ x * cov A f x (L (axis j))) (flux L V k j x)
    have h₂ := dist_triangle (phase χ x * cov A f x (L (axis j))) (k j x) (flux L V k j x)
    simp only [dist_eq_norm] at hh h₂
    change ‖fderiv ℝ (gauged χ f) x (L (axis j)) - flux L V k j x‖ ≤ _
    linarith only [near, shift, diff, hh, h₂]
  · have dv i := ((vec_smooth τ q i).contDiffAt hn).differentiableAt (by simp)
    have dk i : DifferentiableAt ℝ (k i) x :=
      ((gauged_smooth hc ((sc i).mono region_wide)).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    have err i : ‖fderiv ℝ (k i) x (V i x) - phase χ x * cd A (cd A f (V i)) (V i) x‖ ≤
        R*N*(G*N) := (gauge_error A dχ (dc i) _).trans
      (mul_le_mul (mul_le_mul hr (lv i) (norm_nonneg _) r₀) (gnorm i) (norm_nonneg _) (mul_nonneg r₀ n₀))
    have sumErr := norm_sum_three _ err
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at sumErr
    have lnorm : ‖phase χ x * (∑ i, cd A (cd A f (V i)) (V i) x)‖ ≤ B := by
      rw [norm_mul, phase_norm, one_mul]; exact hb
    have ls := norm_add_le ((∑ i, fderiv ℝ (k i) x (V i x)) - phase χ x * covLap V A f x)
      (phase χ x * covLap V A f x)
    rw [sub_add_cancel] at ls
    have terms i j : ‖(L.inverse (fderiv ℝ (V i) x (L (axis j))) j) • k i x‖ ≤
        (N*(N*N))*(G*N) := by
      rw [norm_smul]
      refine mul_le_mul ((norm_le_pi_norm _ _).trans ((L.inverse.le_opNorm _).trans ?_))
        (knorm i) (norm_nonneg _) (by positivity)
      exact mul_le_mul iv (((fderiv ℝ (V i) x).le_opNorm _).trans
        (mul_le_mul (b.derivative i x hx) (lp j) (norm_nonneg _) n₀)) (norm_nonneg _) n₀
    have fr := norm_sum_three _ (fun i ↦ norm_sum_three _ (terms i))
    change ‖∑ j, fderiv ℝ (flux L V k j) x (L (axis j))‖ ≤ _
    rw [flux_div L inv V k x dv dk]
    apply (norm_add_le ..).trans
    unfold covLap at ls
    linarith only [ls, sumErr, lnorm, fr]

end Submission.Obl.Weinstein__interiorSpinorGradients
