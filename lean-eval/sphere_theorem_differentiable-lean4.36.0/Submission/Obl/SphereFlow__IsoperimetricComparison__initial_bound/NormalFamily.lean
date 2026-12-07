import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.NormalLinear
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.MetricFamily
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.QuantitativeInverse

open Set Filter Metric
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

noncomputable local instance normalFamilyNorm0 : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance normalFamilySpace0 : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance normalFamilyNorm1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance normalFamilySpace1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance normalFamilyNorm2 : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance normalFamilySpace2 : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance normalFamilyNorm3 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance normalFamilySpace3 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable def centeredNormalMap (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (p : E) (L : (ℝ × ℝ) ≃L[ℝ] E) (z : ℝ × ℝ) : E :=
  p + normalCoordinateMap (chartChristoffel G p) (L z)

lemma centeredNormalMap_contDiff (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (p : E) (L : (ℝ × ℝ) ≃L[ℝ] E) : ContDiff ℝ ∞ (centeredNormalMap G p L) :=
  contDiff_const.add ((normalCoordinateMap_contDiff _).comp L.contDiff)

lemma centeredNormalMap_zero (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (p : E) (L : (ℝ × ℝ) ≃L[ℝ] E) : centeredNormalMap G p L 0 = p := by
  simp [centeredNormalMap, normalCoordinateMap_zero]

lemma chartChristoffel_symm {G : E → E →L[ℝ] E →L[ℝ] ℝ} {p : E}
    (hG : DifferentiableAt ℝ G p) (hsym : ∀ᶠ q in 𝓝 p, ∀ a b, G q a b = G q b a) :
    ∀ a b, chartChristoffel G p a b = chartChristoffel G p b a := by
  let Gp : E → E →L[ℝ] E →L[ℝ] ℝ := fun v => G (p + v)
  have hd : HasFDerivAt Gp (fderiv ℝ G p) 0 := by
    have hg' : HasFDerivAt G (fderiv ℝ G p) (p + 0) := by simpa using hG.hasFDerivAt
    simpa only [Gp, Function.comp_def, ContinuousLinearMap.comp_id] using
      hg'.comp (0:E) ((hasFDerivAt_id (0:E)).const_add p)
  have ht : Tendsto (fun v : E => p + v) (𝓝 0) (𝓝 p) := by
    simpa only [id_eq, add_zero] using (continuous_id.const_add p).tendsto (0:E)
  exact metricChristoffel_symmetric _ (metric_derivative_symmetric hd (ht hsym))

lemma centeredNormalMap_hasFDerivAt (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (p : E) (L : (ℝ × ℝ) ≃L[ℝ] E)
    (hsym : ∀ a b, chartChristoffel G p a b = chartChristoffel G p b a) (z : ℝ × ℝ) :
    HasFDerivAt (centeredNormalMap G p L)
      ((ContinuousLinearMap.id ℝ E - chartChristoffel G p (L z)).comp L.toContinuousLinearMap) z :=
  ((normalCoordinateMap_hasFDerivAt _ hsym (L z)).comp z L.hasFDerivAt).const_add p

/-- Simultaneous centered, orthonormal, quadratic coordinate corrections over
any compact subset of one metric chart. -/
theorem exists_uniform_centered_normalMaps (hdim : Module.finrank ℝ E = 2)
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U K : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hinv : ∀ p ∈ U, (G p).IsInvertible)
    (hsym : ∀ p ∈ U, ∀ a b, G p a b = G p b a)
    (hpos : ∀ p ∈ U, ∀ a, a ≠ 0 → 0 < G p a a)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ p ∈ K,
      ∃ L : (ℝ × ℝ) ≃L[ℝ] E,
        (∀ a b, G p (L a) (L b) = a.1 * b.1 + a.2 * b.2) ∧
        MapsTo (centeredNormalMap G p L) (closedBall 0 R) U ∧
        InjOn (centeredNormalMap G p L) (ball 0 R) ∧
        (∀ z ∈ ball 0 R, Function.Injective (fderiv ℝ (centeredNormalMap G p L) z)) ∧
        ∀ z ∈ ball 0 R, ∀ a b,
          |G (centeredNormalMap G p L z)
            (fderiv ℝ (centeredNormalMap G p L) z a)
            (fderiv ℝ (centeredNormalMap G p L) z b) - (a.1*b.1 + a.2*b.2)| ≤
            C * ‖z‖ ^ 2 * ‖a‖ * ‖b‖ := by
  have hGa (p : E) (hp : p ∈ U) := (hG p hp).contDiffAt (hU.mem_nhds hp)
  have hΓc : ContinuousOn (chartChristoffel G) K := by
    intro p hp
    exact (contDiffAt_chartChristoffel (hGa p (hKU hp)) (hinv p (hKU hp))).continuousAt.continuousWithinAt
  obtain ⟨A₀, hA₀⟩ := hK.exists_bound_of_continuousOn hΓc
  let A := max A₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hΓA (p : E) (hp : p ∈ K) : ‖chartChristoffel G p‖ ≤ A :=
    (hA₀ p hp).trans (le_max_left _ _)
  obtain ⟨c, hc, hcoer⟩ :=
    Submission.Obl.SphereFlow__PoissonSurface__weak_solution.compact_coercivity hK
      (hG.continuousOn.mono hKU) (fun p hp => hpos p (hKU hp))
  let D : ℝ := 2 / Real.sqrt c
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨r, C, hr, hC, hmap, hb⟩ :=
    exists_uniform_normalMetric_bound hU hG hinv hsym hK hKU
  let S := min r (1 / (2 * (A + 1)))
  have hS : 0 < S := lt_min hr (by positivity)
  have hΓS (p : E) (hp : p ∈ K) : ‖chartChristoffel G p‖ * S ≤ 1/2 := by
    calc
      _ ≤ (A+1) * (1 / (2*(A+1))) :=
        mul_le_mul ((hΓA p hp).trans (by linarith)) (min_le_right _ _) hS.le (by positivity)
      _ = 1/2 := by field_simp
  refine ⟨S / (2 * D), C * D ^ 4, by positivity, by positivity, ?_⟩
  intro p hp
  obtain ⟨L, hL⟩ := exists_plane_normalizing_equiv hdim (G p) (hsym p (hKU hp)) (hpos p (hKU hp))
  have hLn := normalizing_equiv_norm_le (G p) L hL hc (hcoer p hp)
  have hLv (z : ℝ × ℝ) : ‖L z‖ ≤ D * ‖z‖ :=
    (L.toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hLn (norm_nonneg z))
  have hLS (z : ℝ × ℝ) (hz : z ∈ closedBall 0 (S/(2*D))) : L z ∈ ball (0:E) S := by
    rw [mem_ball_zero_iff]
    have hz' : ‖z‖ ≤ S/(2*D) := mem_closedBall_zero_iff.mp hz
    calc
      ‖L z‖ ≤ D * ‖z‖ := hLv z
      _ ≤ D * (S/(2*D)) := mul_le_mul_of_nonneg_left hz' hD.le
      _ = S/2 := by field_simp
      _ < S := by linarith
  have hLr (z : ℝ × ℝ) (hz : z ∈ closedBall 0 (S/(2*D))) : L z ∈ ball (0:E) r :=
    ball_subset_ball (min_le_left _ _) (hLS z hz)
  have hΓsym := chartChristoffel_symm ((hGa p (hKU hp)).differentiableAt (by simp))
    (Filter.mem_of_superset (hU.mem_nhds (hKU hp)) (fun q hq => hsym q hq))
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨e, he, hes, _, _⟩ := normalCoordinateMap_quantitative_inverse
    (chartChristoffel G p) hS (hΓS p hp)
  refine ⟨L, hL, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hmap p hp (L z) (ball_subset_closedBall (hLr z hz))
  · intro z hz w hw hzw
    apply L.injective
    apply e.injOn
    · rw [hes]; exact hLS z (ball_subset_closedBall hz)
    · rw [hes]; exact hLS w (ball_subset_closedBall hw)
    · rw [he]
      exact add_left_cancel hzw
  · intro z hz
    rw [(centeredNormalMap_hasFDerivAt G p L hΓsym z).fderiv]
    have hi := normalCoordinateMap_fderiv_injective _ hΓsym (hΓS p hp)
      (hLS z (ball_subset_closedBall hz))
    rw [(normalCoordinateMap_hasFDerivAt _ hΓsym (L z)).fderiv] at hi
    exact hi.comp L.injective
  · intro z hz a b
    rw [(centeredNormalMap_hasFDerivAt G p L hΓsym z).fderiv]
    have hdiff : G (centeredNormalMap G p L z)
        (((ContinuousLinearMap.id ℝ E - chartChristoffel G p (L z)).comp L.toContinuousLinearMap) a)
        (((ContinuousLinearMap.id ℝ E - chartChristoffel G p (L z)).comp L.toContinuousLinearMap) b) -
        (a.1*b.1+a.2*b.2) = (normalMetric G p (L z) - G p) (L a) (L b) := by
      rw [sub_apply, sub_apply, hL]
      rfl
    rw [hdiff, ← Real.norm_eq_abs]
    calc
      _ ≤ ‖normalMetric G p (L z) - G p‖ * ‖L a‖ * ‖L b‖ :=
        (normalMetric G p (L z) - G p).le_opNorm₂ _ _
      _ ≤ (C * ‖L z‖ ^ 2) * ‖L a‖ * ‖L b‖ := by
        gcongr
        exact hb p hp (L z) (hLr z (ball_subset_closedBall hz))
      _ ≤ (C * (D * ‖z‖) ^ 2) * (D * ‖a‖) * (D * ‖b‖) := by gcongr <;> apply hLv
      _ = _ := by ring

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
