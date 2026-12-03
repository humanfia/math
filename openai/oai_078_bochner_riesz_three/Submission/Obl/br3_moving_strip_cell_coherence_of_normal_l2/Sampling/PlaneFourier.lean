-- Adapted from this LOT tree, o016, session x0179, commit f1f3ffc00ce9,
-- Submission/Obl/br3_measurable_oscillatory_of_ren_wang/PlaneFourier.lean. Namespace and imports adapted.
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling.FourierWeights
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling.AffineJets

open Set MeasureTheory
open scoped BigOperators ContDiff ComplexConjugate

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling

abbrev ModePlane := EuclideanSpace ℝ (Fin 2)

noncomputable def boxPlaneMap (V : ModePlane) (r : ℝ) : (Fin 2 → ℝ) → ModePlane :=
  fun z => V + r • WithLp.toLp 2 z

noncomputable def boxPlaneCoords (V : ModePlane) (r : ℝ) (v : ModePlane) : Fin 2 → ℝ :=
  r⁻¹ • WithLp.ofLp (v - V)

noncomputable def planeMode (V : ModePlane) (r : ℝ) (n : Fin 2 → ℤ) (v : ModePlane) : ℂ :=
  (BoxFourier.box (fun _ => -(1 / 2 : ℝ))).indicator
    (fun z => conj (BoxFourier.boxExp n z)) (boxPlaneCoords V r v)

theorem boxPlaneCoords_map (V : ModePlane) {r : ℝ} (hr : r ≠ 0) (z : Fin 2 → ℝ) :
    boxPlaneCoords V r (boxPlaneMap V r z) = z := by
  simp [boxPlaneCoords, boxPlaneMap, ← WithLp.ofLp_smul, smul_smul, hr]

theorem integral_boxPlaneMap (F : ModePlane → ℂ) (V : ModePlane) {r : ℝ} (hr : 0 < r) :
    ∫ z : Fin 2 → ℝ, F (boxPlaneMap V r z) = ((r ^ 2)⁻¹ : ℝ) • ∫ v, F v := by
  calc
    _ = ∫ z : ModePlane, F (V + r • z) :=
      (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.measurableEmbedding _
    _ = _ := Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet.integral_comp_affine F V hr

theorem norm_planeMode_le (V : ModePlane) (r : ℝ) (n : Fin 2 → ℤ) (v : ModePlane) :
    ‖planeMode V r n v‖ ≤ 1 := by
  classical
  dsimp only [planeMode]
  by_cases hmem : boxPlaneCoords V r v ∈ BoxFourier.box (fun _ => -(1 / 2 : ℝ))
  · simp only [Set.indicator_of_mem hmem, Complex.norm_conj, BoxFourier.norm_boxExp, le_refl]
  · simp only [Set.indicator_of_notMem hmem, norm_zero, zero_le_one]

theorem measurable_planeMode (V : ModePlane) (r : ℝ) (n : Fin 2 → ℤ) :
    Measurable (planeMode V r n) := by
  have hc : Continuous (boxPlaneCoords V r) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).continuous.comp
      (continuous_id.sub continuous_const)).const_smul r⁻¹
  have he : Measurable (fun z : Fin 2 → ℝ => conj (BoxFourier.boxExp n z)) :=
    Complex.continuous_conj.measurable.comp (by unfold BoxFourier.boxExp; fun_prop)
  exact (he.indicator (BoxFourier.measurableSet_box _)).comp hc.measurable

theorem integral_planeMode_map (F : ModePlane → ℂ) (V : ModePlane) {r : ℝ}
    (hr : 0 < r) (n : Fin 2 → ℤ) :
    (∫ z in BoxFourier.box (fun _ => -(1 / 2 : ℝ)),
      conj (BoxFourier.boxExp n z) * F (boxPlaneMap V r z)) =
    ((r ^ 2)⁻¹ : ℝ) • ∫ v, planeMode V r n v * F v := by
  rw [← integral_boxPlaneMap _ V hr, ← integral_indicator (BoxFourier.measurableSet_box _)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  change _ = planeMode V r n (boxPlaneMap V r z) * F (boxPlaneMap V r z)
  rw [show (planeMode V r n (boxPlaneMap V r z)) =
    (BoxFourier.box (fun _ => -(1 / 2 : ℝ))).indicator
      (fun z => conj (BoxFourier.boxExp n z)) z by
        dsimp only [planeMode]; rw [boxPlaneCoords_map V hr.ne']]
  by_cases hz : z ∈ BoxFourier.box (fun _ => -(1 / 2 : ℝ))
  · simp only [Set.indicator_of_mem hz]
  · simp only [Set.indicator_of_notMem hz, zero_mul]

theorem memLp_two_boxPlaneMap {F : ModePlane → ℂ} (hFm : Measurable F)
    (hF : MemLp F 2 volume) (V : ModePlane) {r : ℝ} (hr : 0 < r) :
    MemLp (fun z => F (boxPlaneMap V r z)) 2 volume := by
  have hcont : Continuous (boxPlaneMap V r) :=
    continuous_const.add ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.const_smul r)
  have hm : AEStronglyMeasurable (fun z => F (boxPlaneMap V r z)) volume :=
    (hFm.comp hcont.measurable).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hInt := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hAff : Integrable (fun z : ModePlane => ‖F (V + r • z)‖ ^ 2) :=
    (hInt.comp_add_left V).comp_smul hr.ne'
  exact (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_of_integrable hAff

/-- The common-mode comparison in physical velocity coordinates. The modes
have modulus at most one, regardless of their index and the physical scale. -/
theorem exists_uniform_physical_mode_comparison (A : ℕ → ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (V : ModePlane) (r : ℝ), 0 < r →
      ∀ a : (Fin 2 → ℝ) → ℂ, ContDiff ℝ ∞ a →
      tsupport a ⊆ Metric.closedBall 0 (1 / 4 : ℝ) →
      (∀ j z, ‖iteratedFDeriv ℝ j a z‖ ≤ A j) →
      ∀ F : ModePlane → ℂ, Measurable F → MemLp F 2 volume →
      ‖∫ v, conj (a (boxPlaneCoords V r v)) * F v‖ ^ 2 ≤
        D * ∑' n : Fin 2 → ℤ, fourierWeight n * ‖∫ v, planeMode V r n v * F v‖ ^ 2 := by
  obtain ⟨D, hD, hcomp⟩ := exists_uniform_common_mode_comparison A
  refine ⟨D, hD, ?_⟩
  intro V r hr a ha haS haJ F hFm hF
  have hh := (memLp_two_boxPlaneMap hFm hF V hr).restrict
    (BoxFourier.box (fun _ => -(1 / 2 : ℝ)))
  have hb := hcomp a ha haS haJ (fun z => F (boxPlaneMap V r z)) hh
  have hpair : (∫ z in BoxFourier.box (fun _ => -(1 / 2 : ℝ)),
      conj (a z) * F (boxPlaneMap V r z)) =
      ((r ^ 2)⁻¹ : ℝ) • ∫ v, conj (a (boxPlaneCoords V r v)) * F v := by
    rw [← integral_boxPlaneMap _ V hr]
    have hzero : ∀ z ∉ BoxFourier.box (fun _ => -(1 / 2 : ℝ)),
        conj (a z) * F (boxPlaneMap V r z) = 0 := by
      intro z hz
      have hanz : a z = 0 := by
        by_contra hn
        have hball := haS (subset_tsupport a hn)
        rw [Metric.mem_closedBall, dist_zero_right] at hball
        apply hz
        intro i
        have hzi : ‖z i‖ ≤ 1 / 4 := (norm_le_pi_norm z i).trans hball
        rw [Real.norm_eq_abs] at hzi
        have hi := abs_le.mp hzi
        constructor <;> linarith
      simp only [hanz, map_zero, zero_mul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      dsimp only
      rw [boxPlaneCoords_map V hr.ne']
  rw [hpair] at hb
  simp_rw [integral_planeMode_map F V hr] at hb
  have hscale : ∀ z : ℂ, ‖((r ^ 2)⁻¹ : ℝ) • z‖ ^ 2 = (r ^ 2)⁻¹ ^ 2 * ‖z‖ ^ 2 := by
    intro z
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (r ^ 2)⁻¹), mul_pow]
  simp_rw [hscale] at hb
  have hsum : (∑' n : Fin 2 → ℤ, fourierWeight n * ((r ^ 2)⁻¹ ^ 2 *
      ‖∫ v, planeMode V r n v * F v‖ ^ 2)) =
      (r ^ 2)⁻¹ ^ 2 * ∑' n : Fin 2 → ℤ, fourierWeight n * ‖∫ v, planeMode V r n v * F v‖ ^ 2 := by
    simp_rw [mul_left_comm (fourierWeight _) ((r ^ 2)⁻¹ ^ 2)]
    exact tsum_mul_left
  rw [hsum, ← mul_assoc, mul_comm D ((r ^ 2)⁻¹ ^ 2), mul_assoc] at hb
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (r ^ 2)⁻¹ ^ 2)).mp (by simpa only [mul_comm ((r ^ 2)⁻¹ ^ 2)] using hb)

/-- A single enlargement puts every supported plane window in the quarter
unit box. The jet sequence is fixed before choosing the window. -/
theorem exists_uniform_plane_window_pullback (R : ℝ) (M : ℕ → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∃ B : ℕ → ℝ, ∀ a : ModePlane → ℂ,
      ContDiff ℝ ∞ a → tsupport a ⊆ Metric.closedBall 0 R →
      (∀ j z, ‖iteratedFDeriv ℝ j a z‖ ≤ M j) →
      ContDiff ℝ ∞ (fun z : Fin 2 → ℝ => conj (a (L • WithLp.toLp 2 z))) ∧
      tsupport (fun z : Fin 2 → ℝ => conj (a (L • WithLp.toLp 2 z))) ⊆
        Metric.closedBall 0 (1 / 4 : ℝ) ∧
      ∀ j z, ‖iteratedFDeriv ℝ j (fun z : Fin 2 → ℝ => conj (a (L • WithLp.toLp 2 z))) z‖ ≤ B j := by
  let L : ℝ := 4 * (|R| + 1)
  have hL : 0 < L := by dsimp only [L]; positivity
  let T : (Fin 2 → ℝ) →L[ℝ] ModePlane :=
    L • (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  refine ⟨L, hL, fun j => M j * ‖T‖ ^ j, ?_⟩
  intro a ha haS haJ
  have hc : ContDiff ℝ ∞ (fun z : Fin 2 → ℝ => a (L • WithLp.toLp 2 z)) :=
    ha.comp T.contDiff
  refine ⟨Complex.conjCLE.contDiff.comp hc, ?_, ?_⟩
  · change closure (Function.support (fun z : Fin 2 → ℝ => conj (a (L • WithLp.toLp 2 z)))) ⊆ _
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    have hnz : a (L • WithLp.toLp 2 z) ≠ 0 := by
      intro heq
      exact hz (by simp only [heq, map_zero])
    have hb := haS (subset_tsupport a hnz)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hL.le] at hb
    have hzle : ‖z‖ ≤ ‖(WithLp.toLp 2 z : ModePlane)‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      exact PiLp.norm_apply_le (WithLp.toLp 2 z : ModePlane) i
    rw [Metric.mem_closedBall, dist_zero_right]
    have hbound : L * ‖z‖ ≤ R := (mul_le_mul_of_nonneg_left hzle hL.le).trans hb
    dsimp only [L] at hbound
    have hRabs : R ≤ |R| := le_abs_self R
    nlinarith [norm_nonneg z]
  · intro j z
    change ‖iteratedFDeriv ℝ j (Complex.conjLIE ∘ (fun z => a (T z))) z‖ ≤ M j * ‖T‖ ^ j
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
    have hb := norm_iteratedFDeriv_affine_le a ha T 0 j z
    have hJ := mul_le_mul_of_nonneg_right (haJ j (T z)) (pow_nonneg (norm_nonneg T) j)
    have hb' : ‖iteratedFDeriv ℝ j (fun y => a (T y)) z‖ ≤
        ‖iteratedFDeriv ℝ j a (T z)‖ * ‖T‖ ^ j := by simpa only [zero_add] using hb
    exact hb'.trans hJ


end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Sampling
