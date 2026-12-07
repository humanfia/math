import Submission.Obl.Weinstein__interiorSpinorGradients.Flux
import Submission.Lib.RadialGauge

noncomputable section
namespace Submission.Obl.Weinstein__interiorSpinorGradients
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Metric Set Complex Filter
open scoped ContDiff Topology

lemma place_sub_le {N h : ℝ} {p : BoxSpace} {L : Coords →L[ℝ] BoxSpace}
    (hL : ‖L‖ ≤ N) (hh : 0 ≤ h) (z : Coords) : ‖place p h L z - p‖ ≤ h*N*‖z‖ := by
  simp only [place, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((L.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) hh

private def scalarRhs (N h F U G B : ℝ) :=
  U + h^2*(B + 3*(F*(h*N))*N^2*G + 9*N^4*G) + h^2*N*(F*N*U + (N+3*N^3)*G)

private lemma scalar_estimate {τ N : ℝ} {q : BoxFrame} (b : FrameBounds τ q N) (ht : 0 < τ) :
    ∃ J : ℝ, 1 ≤ J ∧
    ∀ (p : BoxSpace) (h F U G B : ℝ) (A : Potential) (f : BoxSpace → ℂ),
      let L := frameMap τ q p
      let P := place p h L
      p ∈ region → 0 < h → 0 ≤ F → 0 ≤ U → 0 ≤ G → 0 ≤ B →
      MapsTo P (ball 0 2) region → ContDiffOn ℝ ∞ A wideBox → ContDiffOn ℝ ∞ f wideBox →
      (∀ x ∈ region, ∀ v w, |curv A x v w| ≤ F*‖v‖*‖w‖) →
      (∀ z, ‖z‖ ≤ 1 → ‖f (P z)‖ ≤ U ∧ ‖cdMap A f (P z)‖ ≤ G ∧ ‖covLap (vec τ q) A f (P z)‖ ≤ B) →
      h * ‖cdMap A f p‖ ≤ J * scalarRhs N h F U G B := by
  obtain ⟨c,hc,est⟩ := local_divergence_estimate
  have n := b.one
  have n₀ : 0 ≤ N := by linarith
  refine ⟨3*N*c, by nlinarith [mul_nonneg (sub_nonneg.mpr n) (sub_nonneg.mpr hc)], ?_⟩
  intro p h F U G B A f L P hp hh hF hU hG hB hdom hA hf hcurv data
  obtain ⟨χ, hsχ, _, gauge⟩ := Submission.Lib.RadialGauge.exists_radialGauge
    isOpen_ball (convex_ball 0 (7/4)) (hA.mono region_wide) hp hF hcurv
  have res (x) (hx : x ∈ region) : ‖A x - fderiv ℝ χ x‖ ≤ F*‖x-p‖ :=
    (gauge x hx).2.2.trans (by nlinarith [mul_nonneg hF (norm_nonneg (x-p))])
  let V := vec τ q
  let k := components χ A f V
  let T := fun j ↦ flux L V k j
  let a := gauged χ f
  have smA : ContDiffOn ℝ ∞ a region := gauged_smooth hsχ (hf.mono region_wide)
  have smT j : ContDiffOn ℝ ∞ (T j) region := flux_smooth L
    (fun i ↦ (vec_smooth τ q i).mono region_wide)
    (fun i ↦ gauged_smooth hsχ ((cd_smooth hA hf (vec_smooth τ q i)).mono region_wide)) j
  have smP : ContDiff ℝ ∞ P := contDiff_const.add ((h • L).contDiff)
  have inner {z : Coords} (hz : ‖z‖ ≤ 1) : P z ∈ region :=
    hdom (by rw [mem_ball, dist_zero_right]; linarith)
  have dev (z : Coords) : ‖P z - p‖ ≤ h*N*‖z‖ := place_sub_le (b.direct p hp) hh.le z
  let t := fun j z ↦ h • T j (P z)
  have der {g : BoxSpace → ℂ} (hg : ContDiffOn ℝ ∞ g region)
      (i : Fin 3) (z : Coords) (hz : ‖z‖ ≤ 1) :
      part i (g ∘ P) z = h • fderiv ℝ g (P z) (L (axis i)) := by
    have hd := ((hg.contDiffAt (isOpen_ball.mem_nhds (inner hz))).differentiableAt
      (by simp)).hasFDerivAt.comp z (place_der p h L z)
    unfold part; rw [hd.fderiv]; simp
  have derT i z (hz : ‖z‖ ≤ 1) : part i (t i) z = h^2 • fderiv ℝ (T i) (P z) (L (axis i)) := by
    have hd := ((smT i).contDiffAt (isOpen_ball.mem_nhds (inner hz))).differentiableAt
      (by simp) |>.hasFDerivAt.comp z (place_der p h L z)
    unfold part
    rw [show fderiv ℝ (t i) z = _ from (hd.const_smul h).fderiv]
    simp [pow_two, smul_smul]
  have rhs z (hz : ‖z‖ ≤ 1) :=
    flux_bounds b ht hA hf hsχ hp (inner hz) (res _ (inner hz))
      (data z hz).1 (data z hz).2.1 (data z hz).2.2
  let M := h^2*(B + 3*(F*(h*N))*N^2*G + 9*N^4*G)
  let H := h^2*N*(F*N*U+(N+3*N^3)*G)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have J := est (a ∘ P) t U M H (smA.comp smP.contDiffOn hdom)
    (fun j ↦ (contDiffOn_const (c := h)).smul ((smT j).comp smP.contDiffOn hdom))
    hU hM hH (fun z hz ↦ by simpa only [Function.comp_apply, a, gauged_norm] using (data z hz).1)
  have div (z : Coords) (hz : ‖z‖ ≤ 1) : ‖∑ i, part i (t i) z‖ ≤ M := by
    simp_rw [derT _ _ hz, ← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (sq_nonneg h)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
    apply (rhs z hz).2.trans
    have hdist : ‖P z - p‖ ≤ h*N := (dev z).trans (by
      simpa using mul_le_mul_of_nonneg_left hz (mul_nonneg hh.le n₀))
    gcongr
  have err (j : Fin 3) (z : Coords) (hz : ‖z‖ ≤ 1) : ‖part j (a ∘ P) z - t j z‖ ≤ H*‖z‖ := by
    rw [der smA j z hz]
    change ‖h • fderiv ℝ a (P z) (L (axis j)) - h • T j (P z)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hh.le]
    apply (mul_le_mul_of_nonneg_left ((rhs z hz).1 j) hh.le).trans
    calc
      _ ≤ h*(F*(h*N*‖z‖)*N*U + h*N*‖z‖*(N+3*N^3)*G) := by gcongr <;> exact dev z
      _ = _ := by dsimp [H]; ring
  have center : P 0 = p := by simp [P, place]
  have zeroR : A p - fderiv ℝ χ p = 0 := norm_le_zero_iff.mp (by simpa using res p hp)
  have at_p (j : Fin 3) : fderiv ℝ a p (L (axis j)) = phase χ p * cov A f p (L (axis j)) := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    simpa only [zeroR, norm_zero, zero_mul] using gauge_error A
      ((hsχ.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp))
      ((hf.contDiffAt (isOpen_ball.mem_nhds (region_wide hp))).differentiableAt (by simp)) (L (axis j))
  have axisB (j : Fin 3) : ‖(h • cdMap A f p) (V j p)‖ ≤ c*scalarRhs N h F U G B := by
    have eqj := J div err j
    rw [der smA j 0 (by simp), center, at_p, norm_smul, Real.norm_of_nonneg hh.le, norm_mul,
      phase_norm, one_mul, show L (axis j) = V j p from frameMap_axis ..] at eqj
    simpa only [smul_apply, norm_smul, Real.norm_of_nonneg hh.le, cdMap_apply, M, H, scalarRhs] using eqj
  have rpos : 0 ≤ scalarRhs N h F U G B := by dsimp [scalarRhs]; positivity
  have all := b.from_axes ht hp (h • cdMap A f p) (mul_nonneg (by linarith) rpos) axisB
  rw [← show ‖h • cdMap A f p‖ = h * ‖cdMap A f p‖ by rw [norm_smul, Real.norm_of_nonneg hh.le]]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  convert all v using 1; ring


private def coeff (N C : ℝ) := 2*C+C^2*N^2 + (C+3*C*N^3+9*N^4+N*(N+3*N^3))

private lemma rhs_bound {N C s h G : ℝ} (n : 1 ≤ N) (c : 1 ≤ C) (hs : 1 ≤ s) (hh : 0 < h)
    (small : h*s ≤ 1) (hg : 0 ≤ G) :
    scalarRhs N h (C*s^2) C G (C*(s^2+s*G)) ≤ coeff N C * (1+(h*s)*(h*G)) := by
  let t := h*s
  let Z := h*G
  have n₀ : 0 ≤ N := by linarith
  have c₀ : 0 ≤ C := by linarith
  have t₀ : 0 ≤ t := mul_nonneg hh.le (by linarith)
  have z₀ : 0 ≤ Z := mul_nonneg hh.le hg
  have t₁ : t ≤ 1 := small
  have ht : h ≤ t := by dsimp [t]; nlinarith only [mul_le_mul_of_nonneg_left hs hh.le]
  have tt : t^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr t₁) (show 0 ≤ 1+t by linarith)]
  have tz : t^2*Z ≤ t*Z := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg t₀ (sub_nonneg.mpr t₁)]) z₀
  have h₁ := mul_le_mul_of_nonneg_right ht z₀
  calc
    _ = C + C*t^2 + C*(t*Z) + (3*C*N^3)*(t^2*Z) + (9*N^4)*(h*Z) + (C^2*N^2)*t^2 +
        (N*(N+3*N^3))*(h*Z) := by dsimp [scalarRhs,t,Z]; ring
    _ ≤ C + C*1 + C*(t*Z) + (3*C*N^3)*(t*Z) + (9*N^4)*(t*Z) + (C^2*N^2)*1 +
        (N*(N+3*N^3))*(t*Z) := by gcongr
    _ ≤ coeff N C*(1+t*Z) := by
      dsimp [coeff]
      linarith only [show 0 ≤ C+3*C*N^3+9*N^4+N*(N+3*N^3) by positivity,
        mul_nonneg (show 0 ≤ 2*C+C^2*N^2 by positivity) (mul_nonneg t₀ z₀)]

/-- The scale times the gradient is bounded by a constant and a first-order error
with a factor of the scale times the square root of the coupling. -/
theorem scaled_scalar_estimate {τ N C : ℝ} {q : BoxFrame} (b : FrameBounds τ q N) (ht : 0 < τ)
    (hc : 1 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (p : BoxSpace) (s h G : ℝ) (A : Potential) (f : BoxSpace → ℂ),
      let P := place p h (frameMap τ q p)
      p ∈ region → 1 ≤ s → 0 < h → h*s ≤ 1 → 0 ≤ G →
      MapsTo P (ball 0 2) region → ContDiffOn ℝ ∞ A wideBox → ContDiffOn ℝ ∞ f wideBox →
      (∀ x ∈ region, ∀ v w, |curv A x v w| ≤ C*s^2*‖v‖*‖w‖) →
      (∀ z, ‖z‖ ≤ 1 → ‖f (P z)‖ ≤ C ∧ ‖cdMap A f (P z)‖ ≤ G ∧
        ‖covLap (vec τ q) A f (P z)‖ ≤ C*(s^2 + s*G)) →
      h * ‖cdMap A f p‖ ≤ D * (1+(h*s)*(h*G)) := by
  obtain ⟨J,hJ,est⟩ := scalar_estimate b ht
  refine ⟨max 1 (J*coeff N C), le_max_left .., ?_⟩
  intro p s h G A f P hp hs hh small hg hm hA hf hcurv data
  have e := est p h (C*s^2) C G (C*(s^2+s*G)) A f hp hh (by positivity) (by linarith)
    hg (by positivity) hm hA hf hcurv data
  apply e.trans
  calc
    _ ≤ J*(coeff N C*(1+(h*s)*(h*G))) :=
      mul_le_mul_of_nonneg_left (rhs_bound b.one hc hs hh small hg) (by linarith)
    _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_right ..

end Submission.Obl.Weinstein__interiorSpinorGradients
