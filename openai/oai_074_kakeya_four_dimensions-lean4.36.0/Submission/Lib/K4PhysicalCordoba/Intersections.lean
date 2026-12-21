/- Adapted from: here:o290
   Original proofs by session x1054, commit 756dc013,
   Submission/Obl/k4_profile_adapted_quadratic_completion/PhysicalCordoba/Intersections.lean.
   Physical strip geometry and weighted second moments; no outside formal code. -/
import Mathlib
import Submission.Lib.K4PolynomialNorming.ProductSectionMass

namespace Submission.Lib.K4PhysicalCordoba

open MeasureTheory Set Metric

/-- A physical strip about an affine graph, restricted to ordinary unit time. -/
def physicalStrip (a v δ : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ |z.2 - a - z.1 * v| ≤ δ}

theorem measurableSet_physicalStrip (a v δ : ℝ) : MeasurableSet (physicalStrip a v δ) := by
  have hM : Measurable (fun z : ℝ × ℝ => |z.2 - a - z.1 * v|) := by fun_prop
  exact (measurableSet_Icc.preimage measurable_fst).inter (measurableSet_Iic.preimage hM)

private theorem vertical_section_bound (a v δ t : ℝ) :
    volume {y : ℝ | |y - a - t * v| ≤ δ} = ENNReal.ofReal (2 * δ) := by
  have he : {y : ℝ | |y - a - t * v| ≤ δ} = closedBall (a + t * v) δ := by
    ext y
    simp only [mem_ofPred_eq, mem_closedBall, Real.dist_eq]
    rw [show y - a - t * v = y - (a + t * v) by ring]
  rw [he, Real.volume_closedBall]

private theorem product_window_mass_le (J : Set ℝ) (F : Set (ℝ × ℝ)) (b : ENNReal)
    (hF : MeasurableSet F) (hsup : ∀ z ∈ F, z.1 ∈ J)
    (hrow : ∀ t : ℝ, volume (Prod.mk t ⁻¹' F) ≤ b) :
    ((volume : Measure ℝ).prod volume) F ≤ b * volume J := by
  let P : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod volume).restrict F
  have hP : P ≤ (1 : ENNReal) • ((volume.restrict J).prod volume) := by
    rw [one_smul, Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_mono_set _ (fun z hz => ⟨hsup z hz, trivial⟩)
  have h := Submission.Lib.K4PolynomialNorming.dominated_product_section_mass_bound
    (volume.restrict J) volume P 1 1 b hP F hF (fun t => by simpa using hrow t)
  simpa only [one_mul, P, Measure.restrict_apply_self, Measure.restrict_apply_univ, mul_comm] using h

/-- A full physical strip has area at most twice its vertical radius. -/
theorem physicalStrip_volume_le (a v δ : ℝ) :
    ((volume : Measure ℝ).prod volume) (physicalStrip a v δ) ≤ ENNReal.ofReal (2 * δ) := by
  have hh := product_window_mass_le
    (Icc (0 : ℝ) 1) (physicalStrip a v δ) (ENNReal.ofReal (2 * δ))
    (measurableSet_physicalStrip a v δ) (fun z hz => hz.1) ?_
  · simpa using hh
  · intro t
    calc
      _ ≤ volume {y : ℝ | |y - a - t * v| ≤ δ} :=
        measure_mono (μ := volume) (s := Prod.mk t ⁻¹' physicalStrip a v δ)
          (t := {y : ℝ | |y - a - t * v| ≤ δ}) (fun y hy => hy.2)
      _ = _ := vertical_section_bound a v δ t

/-- Two physical strips can intersect only during an interval whose
length is inversely proportional to their actual slope separation. -/
theorem physicalStrip_inter_volume_le {a b v w δ : ℝ} (hδ : 0 ≤ δ) (hvw : v ≠ w) :
    ((volume : Measure ℝ).prod volume) (physicalStrip a v δ ∩ physicalStrip b w δ) ≤
      ENNReal.ofReal (8 * δ ^ 2 / |v - w|) := by
  have hA : v - w ≠ 0 := sub_ne_zero.mpr hvw
  have hApos : 0 < |v - w| := abs_pos.mpr hA
  let J : Set ℝ := closedBall (-(a - b) / (v - w)) (2 * δ / |v - w|)
  have htime : ∀ z ∈ physicalStrip a v δ ∩ physicalStrip b w δ, z.1 ∈ J := by
    intro z hz
    have hd : |a - b + z.1 * (v - w)| ≤ 2 * δ := by
      calc
        _ = |(z.2 - b - z.1 * w) - (z.2 - a - z.1 * v)| := by congr 1; ring
        _ ≤ |z.2 - b - z.1 * w| + |z.2 - a - z.1 * v| := abs_sub _ _
        _ ≤ 2 * δ := by linarith [hz.1.2, hz.2.2]
    change z.1 ∈ closedBall (-(a - b) / (v - w)) (2 * δ / |v - w|)
    rw [mem_closedBall, Real.dist_eq, le_div_iff₀ hApos]
    have he : (z.1 - -(a - b) / (v - w)) * (v - w) =
        a - b + z.1 * (v - w) := by field_simp; ring
    rw [← abs_mul, he]
    exact hd
  have hsec (t : ℝ) :
      volume {y : ℝ | (t, y) ∈ physicalStrip a v δ ∩ physicalStrip b w δ} ≤
        ENNReal.ofReal (2 * δ) := by
    calc
      _ ≤ volume {y : ℝ | |y - a - t * v| ≤ δ} :=
        measure_mono (μ := volume) (s := {y : ℝ | (t, y) ∈ physicalStrip a v δ ∩ physicalStrip b w δ})
          (t := {y : ℝ | |y - a - t * v| ≤ δ}) (fun y hy => hy.1.2)
      _ = _ := vertical_section_bound a v δ t
  calc
    _ ≤ ENNReal.ofReal (2 * δ) * volume J :=
      product_window_mass_le J _ _
        ((measurableSet_physicalStrip a v δ).inter (measurableSet_physicalStrip b w δ)) htime hsec
    _ = ENNReal.ofReal (2 * δ) * ENNReal.ofReal (2 * (2 * δ / |v - w|)) := by
      dsimp only [J]
      rw [Real.volume_closedBall]
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * δ)]
      congr 1
      ring

end Submission.Lib.K4PhysicalCordoba
