module

public import Mathlib.Topology.Sequences
public import Poincare.Geometrization.Chapter04.FiniteRadialNumerics

@[expose] public section

/-!
# GC blueprint, Chapter 4: limits of finite distance configurations

This file supplies the compactness and realization steps used in AC31.
All compactness occurs in a finite array of real distances.  Its limit is
a pseudometric on the labels, and the separation quotient realizes that
array in a metric space even when some labels collide.

Comparison-angle convergence is used only when both limiting central
sides are nonzero.  If a central side vanishes, the two adjacent raw angles
are zero and the remaining angle is at most `π`; this separately proves
the four-point inequality in every collision case.
-/

open Set Filter Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- A labelled real distance array.  AC31 uses five labels. -/
abbrev FiniteDistanceArray (ι : Type*) := ι → ι → ℝ

namespace FiniteDistanceArray

/-- The closed conditions defining a pseudometric distance array. -/
structure IsPseudoMetric {ι : Type*} (d : FiniteDistanceArray ι) : Prop where
  dist_nonneg : ∀ i j, 0 ≤ d i j
  dist_self : ∀ i, d i i = 0
  dist_comm : ∀ i j, d i j = d j i
  dist_triangle : ∀ i j k, d i k ≤ d i j + d j k

/-- The comparison angle written entirely in terms of a labelled array. -/
def angle {ι : Type*} (d : FiniteDistanceArray ι) (q x y : ι) : ℝ :=
  Real.arccos (hyperbolicComparisonCosine (d q x) (d q y) (d x y))

/-- Four-point lower comparison at `-1`, on all label quadruples. -/
def HasFourPointComparison {ι : Type*} (d : FiniteDistanceArray ι) : Prop :=
  ∀ q x y z, angle d q x y + angle d q y z + angle d q z x ≤ 2 * Real.pi

theorem angle_nonneg {ι : Type*} (d : FiniteDistanceArray ι) (q x y : ι) :
    0 ≤ angle d q x y := Real.arccos_nonneg _

theorem angle_le_pi {ι : Type*} (d : FiniteDistanceArray ι) (q x y : ι) :
    angle d q x y ≤ Real.pi := Real.arccos_le_pi _

theorem angle_eq_zero_of_left_eq_zero
    {ι : Type*} {d : FiniteDistanceArray ι} {q x y : ι} (h : d q x = 0) :
    angle d q x y = 0 := by
  simp [angle, hyperbolicComparisonCosine, h]

theorem angle_eq_zero_of_right_eq_zero
    {ι : Type*} {d : FiniteDistanceArray ι} {q x y : ι} (h : d q y = 0) :
    angle d q x y = 0 := by
  simp [angle, hyperbolicComparisonCosine, h]

/-- Metric distances on a labelled family form a pseudometric array,
including when the family is not injective. -/
theorem isPseudoMetric_dist
    {ι X : Type*} [PseudoMetricSpace X] (p : ι → X) :
    IsPseudoMetric (fun i j ↦ dist (p i) (p j)) where
  dist_nonneg _ _ := dist_nonneg
  dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _
  dist_triangle _ _ _ := dist_triangle _ _ _

/-- Four-point comparison passes from a metric region to any labelled
family of points in that region. -/
theorem hasFourPointComparison_dist
    {ι X : Type*} [MetricSpace X] {Ω : Set X}
    (hfour : HasFourPointLowerComparisonAtMinusOneOn Ω)
    (p : ι → X) (hp : ∀ i, p i ∈ Ω) :
    HasFourPointComparison (fun i j ↦ dist (p i) (p j)) := by
  intro q x y z
  exact hfour (p q) (hp q) (p x) (hp x) (p y) (hp y) (p z) (hp z)

/-- A fresh carrier for the label pseudometric, avoiding interference with
any preexisting metric instance on the label type. -/
structure Label {ι : Type*} (d : FiniteDistanceArray ι) (_h : IsPseudoMetric d) where
  val : ι

instance labelPseudoMetricSpace
    {ι : Type*} {d : FiniteDistanceArray ι} (h : IsPseudoMetric d) :
    PseudoMetricSpace (Label d h) where
  dist x y := d x.val y.val
  dist_self x := h.dist_self x.val
  dist_comm x y := h.dist_comm x.val y.val
  dist_triangle x y z := h.dist_triangle x.val y.val z.val

/-- The metric quotient identifies precisely the zero-distance labels. -/
abbrev Realization {ι : Type*} {d : FiniteDistanceArray ι} (h : IsPseudoMetric d) :=
  SeparationQuotient (Label d h)

/-- The point of the metric realization represented by a label. -/
def point {ι : Type*} {d : FiniteDistanceArray ι}
    (h : IsPseudoMetric d) (i : ι) : Realization h :=
  SeparationQuotient.mk ⟨i⟩

@[simp] theorem dist_point_eq
    {ι : Type*} {d : FiniteDistanceArray ι} (h : IsPseudoMetric d) (i j : ι) :
    dist (point h i) (point h j) = d i j := rfl

theorem point_surjective
    {ι : Type*} {d : FiniteDistanceArray ι} (h : IsPseudoMetric d) :
    Function.Surjective (point h) := by
  intro x
  obtain ⟨⟨i⟩, rfl⟩ := SeparationQuotient.surjective_mk x
  exact ⟨i, rfl⟩

instance realizationFinite
    {ι : Type*} [Finite ι] {d : FiniteDistanceArray ι} (h : IsPseudoMetric d) :
    Finite (Realization h) :=
  Finite.of_surjective (point h) (point_surjective h)

@[simp] theorem point_eq_iff
    {ι : Type*} {d : FiniteDistanceArray ι} (h : IsPseudoMetric d) (i j : ι) :
    point h i = point h j ↔ d i j = 0 := by
  rw [← dist_eq_zero, dist_point_eq]

@[simp] theorem comparisonAngle_point_eq
    {ι : Type*} {d : FiniteDistanceArray ι} (h : IsPseudoMetric d) (q x y : ι) :
    hyperbolicComparisonAngle (point h q) (point h x) (point h y) = angle d q x y := by
  simp only [hyperbolicComparisonAngle, dist_point_eq, angle]

/-- Raw four-point comparison holds on the whole quotient realization,
including every quadruple involving colliding labels. -/
theorem four_point_realization
    {ι : Type*} {d : FiniteDistanceArray ι}
    (h : IsPseudoMetric d) (hfour : HasFourPointComparison d) :
    HasFourPointLowerComparisonAtMinusOneOn (Set.univ : Set (Realization h)) := by
  intro q _hq x _hx y _hy z _hz
  obtain ⟨q, rfl⟩ := point_surjective h q
  obtain ⟨x, rfl⟩ := point_surjective h x
  obtain ⟨y, rfl⟩ := point_surjective h y
  obtain ⟨z, rfl⟩ := point_surjective h z
  simpa only [comparisonAngle_point_eq] using hfour q x y z

/-- The scalar comparison angle is continuous under convergence of its
three side lengths when the two limiting central sides are nonzero.
No strict triangle inequality is required. -/
theorem tendsto_raw_comparisonAngle
    {κ : Type*} {F : Filter κ} {a b c : κ → ℝ} {a₀ b₀ c₀ : ℝ}
    (ha : Tendsto a F (𝓝 a₀)) (hb : Tendsto b F (𝓝 b₀))
    (hc : Tendsto c F (𝓝 c₀)) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) :
    Tendsto (fun k ↦ Real.arccos (hyperbolicComparisonCosine (a k) (b k) (c k)))
      F (𝓝 (Real.arccos (hyperbolicComparisonCosine a₀ b₀ c₀))) := by
  have hnum := (((Real.continuous_cosh.tendsto a₀).comp ha).mul
    ((Real.continuous_cosh.tendsto b₀).comp hb)).sub
      ((Real.continuous_cosh.tendsto c₀).comp hc)
  have hden := ((Real.continuous_sinh.tendsto a₀).comp ha).mul
    ((Real.continuous_sinh.tendsto b₀).comp hb)
  have hquot := hnum.div hden
    (mul_ne_zero (Real.sinh_ne_zero.mpr ha₀) (Real.sinh_ne_zero.mpr hb₀))
  apply (Real.continuous_arccos.tendsto _).comp
  rw [hyperbolicComparisonCosine, ite_eq_right (not_or_intro ha₀ hb₀)]
  refine hquot.congr' ?_
  filter_upwards [ha.eventually (eventually_ne_nhds ha₀),
    hb.eventually (eventually_ne_nhds hb₀)] with k hak hbk
  simp only [hyperbolicComparisonCosine, ite_eq_right (not_or_intro hak hbk),
    Pi.div_apply, Function.comp_apply]

/-- Entrywise array convergence gives angle convergence away from zero
central sides. -/
theorem tendsto_angle
    {ι κ : Type*} {F : Filter κ}
    {d : κ → FiniteDistanceArray ι} {l : FiniteDistanceArray ι}
    (hlim : ∀ i j, Tendsto (fun k ↦ d k i j) F (𝓝 (l i j)))
    {q x y : ι} (hqx : l q x ≠ 0) (hqy : l q y ≠ 0) :
    Tendsto (fun k ↦ angle (d k) q x y) F (𝓝 (angle l q x y)) :=
  tendsto_raw_comparisonAngle (hlim q x) (hlim q y) (hlim x y) hqx hqy

/-- A bounded sequence of finite real distance arrays has an entrywise
convergent subsequence.  This is compactness of a real box, not of any
source metric space. -/
theorem exists_bounded_subsequence
    {ι : Type*} [Fintype ι] (d : ℕ → FiniteDistanceArray ι) {B : ℝ}
    (hbound : ∀ k i j, d k i j ∈ Set.Icc 0 B) :
    ∃ l : FiniteDistanceArray ι, (∀ i j, l i j ∈ Set.Icc 0 B) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ i j, Tendsto (fun k ↦ d (φ k) i j) atTop (𝓝 (l i j)) := by
  let K : Set (FiniteDistanceArray ι) := Set.Icc (fun _ _ ↦ 0) (fun _ _ ↦ B)
  have hK : IsCompact K := isCompact_Icc
  have hdK : ∀ k, d k ∈ K := by
    intro k
    exact ⟨fun i j ↦ (hbound k i j).1, fun i j ↦ (hbound k i j).2⟩
  obtain ⟨l, hl, φ, hφ, hlim⟩ := hK.tendsto_subseq hdK
  refine ⟨l, fun i j ↦ ⟨hl.1 i j, hl.2 i j⟩, φ, hφ, ?_⟩
  intro i j
  exact (hlim.apply_nhds i).apply_nhds j

/-- The pseudometric axioms pass to an entrywise limit. -/
theorem isPseudoMetric_of_tendsto
    {ι : Type*} {d : ℕ → FiniteDistanceArray ι} {l : FiniteDistanceArray ι}
    (hd : ∀ k, IsPseudoMetric (d k))
    (hlim : ∀ i j, Tendsto (fun k ↦ d k i j) atTop (𝓝 (l i j))) :
    IsPseudoMetric l where
  dist_nonneg i j := ge_of_tendsto' (hlim i j) (fun k ↦ (hd k).dist_nonneg i j)
  dist_self i := by
    have hzero : (fun k ↦ d k i i) = fun _ ↦ (0 : ℝ) :=
      funext fun k ↦ (hd k).dist_self i
    have h := hlim i i
    rw [hzero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  dist_comm i j := by
    have hEq : (fun k ↦ d k i j) = fun k ↦ d k j i :=
      funext fun k ↦ (hd k).dist_comm i j
    have h := hlim i j
    rw [hEq] at h
    exact tendsto_nhds_unique h (hlim j i)
  dist_triangle i j k := le_of_tendsto_of_tendsto' (hlim i k)
    ((hlim i j).add (hlim j k)) (fun n ↦ (hd n).dist_triangle i j k)

/-- Four-point comparison passes to an entrywise limit.  Continuity is
used only if all three limiting central sides are nonzero.  In every
other case two raw angles are zero and the remaining angle is at most `π`.
-/
theorem hasFourPointComparison_of_tendsto
    {ι : Type*} {d : ℕ → FiniteDistanceArray ι} {l : FiniteDistanceArray ι}
    (hfour : ∀ k, HasFourPointComparison (d k))
    (hlim : ∀ i j, Tendsto (fun k ↦ d k i j) atTop (𝓝 (l i j))) :
    HasFourPointComparison l := by
  intro q x y z
  by_cases hqx : l q x = 0
  · have hxy : angle l q x y = 0 := angle_eq_zero_of_left_eq_zero hqx
    have hzx : angle l q z x = 0 := angle_eq_zero_of_right_eq_zero hqx
    rw [hxy, hzx]
    linarith [angle_le_pi l q y z, Real.pi_pos]
  by_cases hqy : l q y = 0
  · have hxy : angle l q x y = 0 := angle_eq_zero_of_right_eq_zero hqy
    have hyz : angle l q y z = 0 := angle_eq_zero_of_left_eq_zero hqy
    rw [hxy, hyz]
    linarith [angle_le_pi l q z x, Real.pi_pos]
  by_cases hqz : l q z = 0
  · have hyz : angle l q y z = 0 := angle_eq_zero_of_right_eq_zero hqz
    have hzx : angle l q z x = 0 := angle_eq_zero_of_left_eq_zero hqz
    rw [hyz, hzx]
    linarith [angle_le_pi l q x y, Real.pi_pos]
  exact le_of_tendsto'
    (((tendsto_angle hlim hqx hqy).add (tendsto_angle hlim hqy hqz)).add
      (tendsto_angle hlim hqz hqx)) (fun k ↦ hfour k q x y z)

end FiniteDistanceArray

end

end Poincare.Geometrization.Chapter04
