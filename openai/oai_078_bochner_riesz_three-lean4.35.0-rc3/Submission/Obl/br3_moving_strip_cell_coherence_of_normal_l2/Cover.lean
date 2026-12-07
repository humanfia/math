import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Model
import Submission.Obl.br3_continuous_normal_strip_l2.StripRows

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2

open MeasureTheory Finset

theorem measurableSet_rectangle (U : Plane →ₗᵢ[ℝ] Plane) (X : Plane) (s d : ℝ) :
    MeasurableSet {x | Rectangle U X s d x} := by
  have h0 : Continuous (fun x => |(U (x - X)) 0|) := by fun_prop
  have h1 : Continuous (fun x => |(U (x - X)) 1|) := by fun_prop
  exact (isClosed_le h0 continuous_const).measurableSet.inter
    (isClosed_le h1 continuous_const).measurableSet

noncomputable def rectangleCoverCenter (U : Plane →ₗᵢ[ℝ] Plane) (X : Plane)
    (s d : ℝ) (b : Bool × Bool) : Plane :=
  X + (br3_continuous_normal_strip_l2.frameCoordinates U).symm
    (if b.1 then s else -s, if b.2 then d else -d)

/-- Four translates cover the doubled oriented rectangle, with no change
of velocity strip or frequency. -/
theorem rectangle_four_cover (U : Plane →ₗᵢ[ℝ] Plane) (X x : Plane)
    {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hx : Rectangle U X (2 * s) (2 * d) x) :
    ∃ b : Bool × Bool, Rectangle U (rectangleCoverCenter U X s d b) s d x := by
  have hq (p : ℝ × ℝ) :
      (U ((br3_continuous_normal_strip_l2.frameCoordinates U).symm p)) 0 = p.1 ∧
      (U ((br3_continuous_normal_strip_l2.frameCoordinates U).symm p)) 1 = p.2 :=
    ⟨congrArg Prod.fst ((br3_continuous_normal_strip_l2.frameCoordinates U).apply_symm_apply p),
      congrArg Prod.snd ((br3_continuous_normal_strip_l2.frameCoordinates U).apply_symm_apply p)⟩
  have hshift (b : Bool × Bool) :
      (U (x - rectangleCoverCenter U X s d b)) 0 =
        (U (x - X)) 0 - (if b.1 then s else -s) ∧
      (U (x - rectangleCoverCenter U X s d b)) 1 =
        (U (x - X)) 1 - (if b.2 then d else -d) := by
    simp [rectangleCoverCenter, sub_add_eq_sub_sub, map_sub, PiLp.sub_apply,
      (hq _).1, (hq _).2]
  have hx0 := abs_le.mp hx.1
  have hx1 := abs_le.mp hx.2
  by_cases h0 : 0 ≤ (U (x - X)) 0 <;> by_cases h1 : 0 ≤ (U (x - X)) 1
  · refine ⟨(true, true), ?_⟩
    unfold Rectangle
    rw [(hshift _).1, (hshift _).2]
    change |(U (x - X)) 0 - s| ≤ s ∧ |(U (x - X)) 1 - d| ≤ d
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  · refine ⟨(true, false), ?_⟩
    unfold Rectangle
    rw [(hshift _).1, (hshift _).2]
    change |(U (x - X)) 0 - s| ≤ s ∧ |(U (x - X)) 1 - -d| ≤ d
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  · refine ⟨(false, true), ?_⟩
    unfold Rectangle
    rw [(hshift _).1, (hshift _).2]
    change |(U (x - X)) 0 - -s| ≤ s ∧ |(U (x - X)) 1 - d| ≤ d
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  · refine ⟨(false, false), ?_⟩
    unfold Rectangle
    rw [(hshift _).1, (hshift _).2]
    change |(U (x - X)) 0 - -s| ≤ s ∧ |(U (x - X)) 1 - -d| ≤ d
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Integrating a nonnegative function over a finite cover costs the sum
of the covered integrals. Integrability on the large set follows from the cover. -/
theorem setIntegral_le_sum_of_cover {α I : Type*} [MeasurableSpace α] [Fintype I]
    (μ : Measure α) (T : Set α) (S : I → Set α) (F : α → ℝ)
    (hT : MeasurableSet T) (hS : ∀ i, MeasurableSet (S i))
    (hm : AEStronglyMeasurable F μ) (hF : ∀ x, 0 ≤ F x)
    (hi : ∀ i, IntegrableOn F (S i) μ)
    (hcover : ∀ x ∈ T, ∃ i, x ∈ S i) :
    (∫ x in T, F x ∂μ) ≤ ∑ i, ∫ x in S i, F x ∂μ := by
  classical
  have hI (i : I) : Integrable ((S i).indicator F) μ :=
    (integrable_indicator_iff (hS i)).mpr (hi i)
  have hsum : Integrable (fun x => ∑ i, (S i).indicator F x) μ :=
    integrable_finsetSum _ (fun i _ => hI i)
  have hnon (S : Set α) (x : α) : 0 ≤ S.indicator F x := by
    by_cases hx : x ∈ S <;> simp [hx, hF x]
  have hpoint (x : α) : T.indicator F x ≤ ∑ i, (S i).indicator F x := by
    by_cases hx : x ∈ T
    · obtain ⟨i, hi⟩ := hcover x hx
      rw [Set.indicator_of_mem hx]
      calc
        F x = (S i).indicator F x := (Set.indicator_of_mem hi _).symm
        _ ≤ _ := single_le_sum (fun j _ => hnon (S j) x) (mem_univ i)
    · simp only [Set.indicator_of_notMem hx]
      exact sum_nonneg fun i _ => hnon (S i) x
  have hTi : Integrable (T.indicator F) μ :=
    hsum.mono' (hm.indicator hT) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hnon T x)]
      exact hpoint x)
  calc
    _ = ∫ x, T.indicator F x ∂μ := (integral_indicator hT).symm
    _ ≤ ∫ x, (∑ i, (S i).indicator F x) ∂μ := integral_mono hTi hsum hpoint
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hI i)]
      simp_rw [integral_indicator (hS _)]

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2
