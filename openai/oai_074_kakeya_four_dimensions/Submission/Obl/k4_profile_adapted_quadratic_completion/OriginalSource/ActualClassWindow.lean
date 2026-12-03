import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassCoreSlab
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CoreGraphGeometry

/-! One actual source point anchors a whole original marked reference in
the globally fixed class window. The constant uses the SAME native maximal
gradient as the slab cutoff, and is independent of the intercept code. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing

set_option autoImplicit false
noncomputable section

def classWindowConstant (N α η E₀ : ℝ) : ℝ := η + 8 * N ^ α * (E₀ + 6)

def classWindowCenter (B : ℝ) (P : Poly) (offset : ℝ) (positive : Bool) (x : Base) : ℝ :=
  B * realRootGraph (P - C offset) positive (fun j => x j)

theorem measurable_classWindowCenter (B : ℝ) (P : Poly) (offset : ℝ) (positive : Bool) :
    Measurable (classWindowCenter B P offset positive) := by
  have hc : Continuous (fun x : Base => (fun j : Fin 3 => x j)) := by fun_prop
  exact ((measurable_realRootGraph _ _).comp hc.measurable).const_mul B

theorem classWindowCenter_at_incidence (B : ℝ) (P : Poly) (offset : ℝ) (positive : Bool)
    (z : Incidence) :
    classWindowCenter B P offset positive (basePoint z) =
      B * realRootGraph (P - C offset) positive (Fin.init (point z.1 z.2)) := by
  unfold classWindowCenter
  congr 2
  funext j
  fin_cases j <;> rfl

theorem classWindowConstant_nonneg {N : ℝ} (hN : 0 < N) (α : ℝ) {η E₀ : ℝ}
    (hη : 0 ≤ η) (hE : 0 ≤ E₀) : 0 ≤ classWindowConstant N α η E₀ := by
  unfold classWindowConstant
  positivity

theorem class_window_amplitude_bound {N B δ η E₀ amplitude : ℝ} (hN : 0 < N)
    (α : ℝ) (hB : 0 < B) (hδ : 0 < δ) (hη : 0 ≤ η) (hE : 0 ≤ E₀) :
    η * δ + 2 * B * (E₀ * δ + 6 * amplitude) / (B / (4 * N ^ α)) ≤
      classWindowConstant N α η E₀ * δ * max 1 (amplitude / δ) := by
  let G := max 1 (amplitude / δ)
  have hδG : δ ≤ δ * G := le_mul_of_one_le_right hδ.le (le_max_left _ _)
  have hamp : amplitude ≤ δ * G := by
    have h := (div_le_iff₀ hδ).mp (le_max_right 1 (amplitude / δ))
    simpa only [mul_comm] using h
  have heq : η * δ + 2 * B * (E₀ * δ + 6 * amplitude) / (B / (4 * N ^ α)) =
      η * δ + 8 * N ^ α * (E₀ * δ + 6 * amplitude) := by
    field_simp
    <;> ring
  rw [heq]
  calc
    _ ≤ η * (δ * G) + 8 * N ^ α * (E₀ * (δ * G) + 6 * (δ * G)) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hδG hη)
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left hδG hE)
        (mul_le_mul_of_nonneg_left hamp (by norm_num))
    _ = _ := by unfold classWindowConstant G; ring

/-- Positive marked mass supplies a witness satisfying any inherited
almost-everywhere geometry; no support or probability normalization is used. -/
theorem exists_mem_positive_restriction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : Set X) (hT : MeasurableSet T) (hpositive : μ T ≠ 0)
    {P : X → Prop} (hP : ∀ᵐ z ∂μ.restrict T, P z) : ∃ z ∈ T, P z := by
  have hh := (ae_restrict_iff' hT).mp hP
  have hm : μ (T ∩ {z | P z}) = μ T := by
    apply measure_congr
    filter_upwards [hh] with z hz
    exact propext ⟨And.left, fun ht => ⟨ht, hz ht⟩⟩
  exact nonempty_of_measure_ne_zero (hm.trans_ne hpositive)

/-- A fixed refined mark has one intrinsic class-hidden sign, read at
the core origin before any intercept code. The almost-everywhere norming
conclusion therefore supplies universal core geometry for full references. -/
theorem whole_core_of_positive_restriction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : Set X) (hT : MeasurableSet T) (hpositive : μ T ≠ 0)
    (Q : Poly) (c : Base) (r : ℝ) (hidden : Base → ℝ) (floor : ℝ) (sign : X → Bool)
    (hgood : ∀ᵐ z ∂μ.restrict T, DiscPosOn Q c (2 * r) ∧
      ∀ x ∈ closedBall (0 : Base) 1, floor ≤ |hidden x| ∧ decide (0 ≤ hidden x) = sign z) :
    DiscPosOn Q c (2 * r) ∧ ∀ x ∈ closedBall (0 : Base) 1,
      floor ≤ |hidden x| ∧ decide (0 ≤ hidden x) = decide (0 ≤ hidden 0) := by
  obtain ⟨z, _, hz⟩ := exists_mem_positive_restriction μ T hT hpositive hgood
  refine ⟨hz.1, fun x hx => ⟨(hz.2 x hx).1, ?_⟩⟩
  exact (hz.2 x hx).2.trans (hz.2 0 (by simp)).2.symm

/-- A positive CURRENT marked portion supplies its own anchor. The
conclusion concerns EVERY point of the OLD marked reference, including
points outside the selected intercept class. -/
theorem actual_class_window_from_positive_part {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hframe : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (Q P : Poly) (hQ : Q.totalDegree ≤ 2) (hP : P.totalDegree ≤ 2)
    {N B δ r σ : ℝ} (hN : 0 < N) (α : ℝ) (hB : 0 < B) (hδ : 0 < δ)
    (c : Base) (hr : 0 < r) (hσ : σ ^ 2 = 1) (hpos : DiscPosOn Q c (2 * r))
    (g : SignalGradientData (coreSheetSignal Q (unitNativeTest p b 1 P) c r σ))
    (positive : Bool)
    (hclassFloor : ∀ x ∈ closedBall (0 : Base) 1,
      B / (4 * N ^ α) ≤ |coreSheetSignal Q (unitNativeTest p b 1 (pderiv (3 : Fin 4) P)) c r σ x|)
    (hclassSign : ∀ x ∈ closedBall (0 : Base) 1,
      decide (0 ≤ coreSheetSignal Q (unitNativeTest p b 1 (pderiv (3 : Fin 4) P)) c r σ x) = positive)
    (μ : Measure Incidence) (T : Set Incidence) (hT : MeasurableSet T) (hpositive : μ T ≠ 0)
    (offset E₀ mhidden Uhidden cutoff η : ℝ) (hE : 0 ≤ E₀) (hη : 0 ≤ η)
    (hsource : ∀ᵐ z ∂μ.restrict T, quarterNativePoint p b hframe hκ c r z ∈
      regularCoreBand Q (unitNativeTest p b 1 P) c r σ g.coordinate offset
        (E₀ * δ) mhidden Uhidden cutoff)
    (events : Set Incidence)
    (hcore : ∀ z ∈ events, quarterNativePoint p b hframe hκ c r z ∈ closedBall (0 : Base) 1)
    (hnear : ∀ z ∈ events, |B * point z.1 z.2 3 - B * realCoreSheet Q c r σ
      (quarterNativePoint p b hframe hκ c r z)| ≤ η * δ) :
    ∀ z ∈ events,
      |B * point z.1 z.2 3 - classWindowCenter B P offset positive (basePoint z)| ≤
        classWindowConstant N α η E₀ * δ * max 1 (g.amplitude / δ) := by
  obtain ⟨anchor, _, ha⟩ := exists_mem_positive_restriction μ T hT hpositive hsource
  intro z hz
  rw [classWindowCenter_at_incidence]
  have hw := core_graph_class_window p b hframe hκ Q hQ B hB c hr hσ hpos P hP g positive
    (by positivity : 0 < B / (4 * N ^ α)) hclassFloor hclassSign ha.1 ha.2.1 z
    (hcore z hz) (hnear z hz)
  exact hw.trans (class_window_amplitude_bound hN α hB hδ hη hE)

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
