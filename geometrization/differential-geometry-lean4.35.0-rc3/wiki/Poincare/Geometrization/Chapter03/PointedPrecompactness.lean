module

public import Poincare.Geometrization.Chapter03.CompactPrecompactness
public import Mathlib.Topology.MetricSpace.Completion

@[expose] public section

/-!
# GC blueprint, Chapter 3: pointed precompactness

This file formalizes MC13.  The construction fixes finite labels at a
countable cofinal collection of radii and accuracies, extracts one subsequence
on which every labelled distance converges, and builds the pointed limit from
the resulting pseudometric.
-/

open Filter Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- A finite net in a closed ball, presented by at most `K` labelled centers.
Labels may repeat; this is equivalent to the source's cardinality-at-most-`K`
form and is the form needed by the distance-matrix construction. -/
structure IndexedLocalNet
    (X : Type*) [PseudoMetricSpace X] (p : X) (R η : ℝ) (K : ℕ) where
  center : Fin K → X
  center_mem : ∀ a, center a ∈ Metric.closedBall p R
  isCover : ∀ x ∈ Metric.closedBall p R, ∃ a, dist x (center a) ≤ η

namespace IndexedLocalNet

variable {Z : Type*} [PseudoMetricSpace Z] {z : Z} {R η : ℝ} {K : ℕ}

/-- Interpret `none` as the basepoint and `some a` as the `a`-th center. -/
def optionCenter (N : IndexedLocalNet Z z R η K) : Option (Fin K) → Z
  | none => z
  | some a => N.center a

/-- Choose a covering label, reserving `none` for the basepoint itself. -/
def nearestLabel (N : IndexedLocalNet Z z R η K)
    {r : ℝ} (hrR : r ≤ R) (x : Metric.closedBall z r) : Option (Fin K) := by
  classical
  exact if hx : (x : Z) = z then none else some (Classical.choose
    (N.isCover (x : Z) ((Metric.mem_closedBall.mp x.2).trans hrR)))

theorem dist_nearestLabel_le (N : IndexedLocalNet Z z R η K)
    {r : ℝ} (hrR : r ≤ R) (hη : 0 ≤ η) (x : Metric.closedBall z r) :
    dist (x : Z) (N.optionCenter (N.nearestLabel hrR x)) ≤ η := by
  classical
  by_cases hx : (x : Z) = z
  · simp [nearestLabel, optionCenter, hx, hη]
  · simpa only [nearestLabel, optionCenter, hx, dite_false, Option.some.injEq] using
      (Classical.choose_spec
        (N.isCover (x : Z) ((Metric.mem_closedBall.mp x.2).trans hrR)))

@[simp] theorem nearestLabel_center
    (N : IndexedLocalNet Z z R η K)
    {r : ℝ} (hrR : r ≤ R) (hR : 0 ≤ r) :
    N.nearestLabel hrR (⟨z, Metric.mem_closedBall_self hR⟩ : Metric.closedBall z r) = none := by
  simp [nearestLabel]

end IndexedLocalNet

/-- The literal finite-subset formulation of the eventual local-net
hypothesis in the source. -/
def HasEventuallyUniformLocalWitnessedNets
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] (p : ∀ i, X i) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ η : ℝ≥0, η ≠ 0 →
    ∃ K I : ℕ, ∀ i, I ≤ i →
      ∃ N : WitnessedFiniteNet η (Metric.closedBall (p i) R),
        N.centers.ncard ≤ K

/-- Pad a nonempty finite set of at most `K` centers by repetitions to get
exactly `K` labels. -/
def WitnessedFiniteNet.toIndexedLocalNet
    {Z : Type*} [PseudoMetricSpace Z] {z : Z} {R : ℝ} {η : ℝ≥0}
    (N : WitnessedFiniteNet η (Metric.closedBall z R))
    (hR : 0 ≤ R) (K : ℕ) (hcard : N.centers.ncard ≤ K) :
    IndexedLocalNet Z z R η K := by
  classical
  have hball : (Metric.closedBall z R).Nonempty :=
    ⟨z, Metric.mem_closedBall_self hR⟩
  have hcenters := N.centers_nonempty hball
  let c0 : N.centers := ⟨hcenters.choose, hcenters.choose_spec⟩
  letI : Fintype N.centers := N.finite_centers.fintype
  let e := Finite.equivFin N.centers
  have hcard' : Nat.card N.centers ≤ K := by
    rw [Nat.card_coe_set_eq]
    exact hcard
  let center : Fin K → Z := fun a ↦
    if ha : a.val < Nat.card N.centers then
      ((e.symm ⟨a.val, ha⟩ : N.centers) : Z)
    else (c0 : Z)
  refine
    { center := center
      center_mem := ?_
      isCover := ?_ }
  · intro a
    dsimp only [center]
    split
    · exact N.centers_subset (e.symm _).2
    · exact N.centers_subset c0.2
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := N.isCover hx
    let c' : N.centers := ⟨c, hc⟩
    let k : Fin (Nat.card N.centers) := e c'
    have hkK : k.val < K := k.isLt.trans_le hcard'
    let a : Fin K := ⟨k.val, hkK⟩
    refine ⟨a, ?_⟩
    have hcenter : center a = c := by
      dsimp only [center]
      rw [dite_eq_left k.isLt]
      change ((e.symm k : N.centers) : Z) = c
      rw [e.symm_apply_apply]
    rw [hcenter]
    change edist x c ≤ (η : ℝ≥0∞) at hxc
    rw [edist_dist] at hxc
    exact ENNReal.ofReal_le_coe.mp hxc

/-- The eventual local-net hypothesis of the MC13 refinement.  Both the
cardinality bound and the exceptional prefix may depend on radius and
accuracy, but not on the later sequence index. -/
def HasEventuallyUniformLocalNets
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] (p : ∀ i, X i) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
    ∃ K I : ℕ, ∀ i, I ≤ i → Nonempty (IndexedLocalNet (X i) (p i) R η K)

/-- The finite-subset and fixed-label versions of the eventual hypothesis
agree in the direction used by MC13. -/
theorem HasEventuallyUniformLocalWitnessedNets.toIndexed
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {p : ∀ i, X i}
    (h : HasEventuallyUniformLocalWitnessedNets X p) :
    HasEventuallyUniformLocalNets X p := by
  intro R hR η hη
  let ηnn : ℝ≥0 := ⟨η, hη.le⟩
  have hηnn : ηnn ≠ 0 := by
    apply ne_of_gt
    exact hη
  obtain ⟨K, I, hKI⟩ := h R hR ηnn hηnn
  refine ⟨K, I, fun i hi ↦ ?_⟩
  obtain ⟨N, hNcard⟩ := hKI i hi
  exact ⟨N.toIndexedLocalNet hR.le K hNcard⟩

/-- The no-exceptional-prefix specialization printed in the first MC13
theorem. -/
def HasUniformLocalNets
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] (p : ∀ i, X i) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η →
    ∃ K : ℕ, ∀ i, Nonempty (IndexedLocalNet (X i) (p i) R η K)

/-- The literal no-exceptional-prefix finite-subset hypothesis in the first
MC13 theorem. -/
def HasUniformLocalWitnessedNets
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] (p : ∀ i, X i) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ η : ℝ≥0, η ≠ 0 →
    ∃ K : ℕ, ∀ i,
      ∃ N : WitnessedFiniteNet η (Metric.closedBall (p i) R),
        N.centers.ncard ≤ K

theorem HasUniformLocalWitnessedNets.eventually
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {p : ∀ i, X i}
    (h : HasUniformLocalWitnessedNets X p) :
    HasEventuallyUniformLocalWitnessedNets X p := by
  intro R hR η hη
  obtain ⟨K, hK⟩ := h R hR η hη
  exact ⟨K, 0, fun i _ ↦ hK i⟩

theorem HasUniformLocalNets.eventually
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {p : ∀ i, X i}
    (h : HasUniformLocalNets X p) : HasEventuallyUniformLocalNets X p := by
  intro R hR η hη
  obtain ⟨K, hK⟩ := h R hR η hη
  exact ⟨K, 0, fun i _ ↦ hK i⟩

/-- A finite exceptional prefix can be absorbed when all source spaces are
proper.  The enlarged bound still depends on the requested radius and
accuracy. -/
theorem HasEventuallyUniformLocalWitnessedNets.uniform_of_proper
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, ProperSpace (X i)]
    {p : ∀ i, X i} (h : HasEventuallyUniformLocalWitnessedNets X p) :
    HasUniformLocalWitnessedNets X p := by
  intro R hR η hη
  obtain ⟨K, I, htail⟩ := h R hR η hη
  have hearlyExists (k : Fin I) :
      Nonempty (WitnessedFiniteNet η (Metric.closedBall (p k) R)) := by
    obtain ⟨S, hSball, hSfinite, hScover⟩ :=
      Metric.exists_finite_isCover_of_totallyBounded hη
        (isCompact_closedBall (p k) R).totallyBounded
    exact ⟨⟨S, hSball, hSfinite, hScover⟩⟩
  let earlyNet (k : Fin I) :
      WitnessedFiniteNet η (Metric.closedBall (p k) R) :=
    Classical.choice (hearlyExists k)
  let earlyMax : ℕ := Finset.univ.sup fun k : Fin I ↦
    (earlyNet k).centers.ncard
  refine ⟨max K earlyMax, fun i ↦ ?_⟩
  by_cases hi : I ≤ i
  · obtain ⟨N, hN⟩ := htail i hi
    exact ⟨N, hN.trans (le_max_left _ _)⟩
  · have hiI : i < I := Nat.lt_of_not_ge hi
    let k : Fin I := ⟨i, hiI⟩
    refine ⟨earlyNet k, ?_⟩
    apply (Finset.le_sup (f := fun k : Fin I ↦ (earlyNet k).centers.ncard)
      (Finset.mem_univ k)).trans
    exact le_max_right _ _

/-- Radius used at level `m`; these radii tend to infinity. -/
def pointedLevelRadius (m : ℕ) : ℝ := m + 1

/-- Net accuracy used at level `m`; these accuracies tend to zero. -/
def pointedLevelAccuracy (m : ℕ) : ℝ := 1 / (m + 1 : ℝ)

theorem pointedLevelRadius_pos (m : ℕ) : 0 < pointedLevelRadius m := by
  dsimp only [pointedLevelRadius]
  positivity

theorem pointedLevelAccuracy_pos (m : ℕ) : 0 < pointedLevelAccuracy m := by
  dsimp only [pointedLevelAccuracy]
  positivity

theorem tendsto_pointedLevelRadius :
    Tendsto pointedLevelRadius atTop atTop := by
  apply tendsto_atTop.2
  intro R
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with m hm
  dsimp only [pointedLevelRadius]
  linarith

theorem tendsto_pointedLevelAccuracy :
    Tendsto pointedLevelAccuracy atTop (𝓝 0) := by
  change Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

variable {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] (p : ∀ i, X i)
  (hnets : HasEventuallyUniformLocalNets X p)

/-- One cardinality bound selected for level `m`. -/
def pointedLevelCard (m : ℕ) : ℕ :=
  Classical.choose (hnets (pointedLevelRadius m) (pointedLevelRadius_pos m)
    (pointedLevelAccuracy m) (pointedLevelAccuracy_pos m))

/-- The exceptional-prefix bound selected for level `m`. -/
def pointedLevelStart (m : ℕ) : ℕ :=
  Classical.choose (Classical.choose_spec
    (hnets (pointedLevelRadius m) (pointedLevelRadius_pos m)
      (pointedLevelAccuracy m) (pointedLevelAccuracy_pos m)))

theorem pointedLevel_spec (m i : ℕ) (hi : pointedLevelStart p hnets m ≤ i) :
    Nonempty (IndexedLocalNet (X i) (p i) (pointedLevelRadius m)
      (pointedLevelAccuracy m) (pointedLevelCard p hnets m)) := by
  exact Classical.choose_spec (Classical.choose_spec
    (hnets (pointedLevelRadius m) (pointedLevelRadius_pos m)
      (pointedLevelAccuracy m) (pointedLevelAccuracy_pos m))) i hi

/-- The selected net at a level and an index beyond its exceptional prefix. -/
def pointedLevelNet (m i : ℕ) (hi : pointedLevelStart p hnets m ≤ i) :
    IndexedLocalNet (X i) (p i) (pointedLevelRadius m)
      (pointedLevelAccuracy m) (pointedLevelCard p hnets m) :=
  Classical.choice (pointedLevel_spec p hnets m i hi)

/-- The common countable label type: `none` is the basepoint and a label
`some ⟨m,a⟩` is the `a`-th center of the level-`m` net. -/
abbrev PointedLabel := Option (Σ m : ℕ, Fin (pointedLevelCard p hnets m))

/-- A uniform radial bound attached to each label. -/
def pointedLabelRadius : PointedLabel p hnets → ℝ
  | none => 0
  | some a => pointedLevelRadius a.1

/-- The realization of a fixed label in the `i`-th source space.  Before a
level's exceptional prefix, its labels are harmlessly placed at the
basepoint. -/
def pointedLabelPoint (i : ℕ) : PointedLabel p hnets → X i
  | none => p i
  | some a => if hi : pointedLevelStart p hnets a.1 ≤ i then
      (pointedLevelNet p hnets a.1 i hi).center a.2
    else p i

theorem dist_basepoint_pointedLabelPoint_le (i : ℕ) (a : PointedLabel p hnets) :
    dist (p i) (pointedLabelPoint p hnets i a) ≤ pointedLabelRadius p hnets a := by
  cases a with
  | none => simp [pointedLabelPoint, pointedLabelRadius]
  | some a =>
      by_cases hi : pointedLevelStart p hnets a.1 ≤ i
      · rw [pointedLabelPoint, dite_eq_left hi]
        rw [dist_comm]
        exact Metric.mem_closedBall.mp
          ((pointedLevelNet p hnets a.1 i hi).center_mem a.2)
      · simp [pointedLabelPoint, pointedLabelRadius, hi,
          (pointedLevelRadius_pos a.1).le]

/-- The compact product in which all labelled distance matrices live. -/
abbrev PointedDistanceMatrix :=
  (a : PointedLabel p hnets × PointedLabel p hnets) →
    Set.Icc (0 : ℝ)
      (pointedLabelRadius p hnets a.1 + pointedLabelRadius p hnets a.2)

/-- The bounded labelled distance matrix of the `i`-th source space. -/
def pointedDistanceMatrix (i : ℕ) : PointedDistanceMatrix p hnets := fun a ↦
  ⟨dist (pointedLabelPoint p hnets i a.1) (pointedLabelPoint p hnets i a.2),
    dist_nonneg,
    (dist_triangle _ (p i) _).trans (add_le_add
      (by simpa only [dist_comm] using
        dist_basepoint_pointedLabelPoint_le p hnets i a.1)
      (dist_basepoint_pointedLabelPoint_le p hnets i a.2))⟩

/-- One diagonal subsequence makes every labelled distance converge. -/
theorem exists_pointedDistanceMatrix_subseq :
    ∃ M : PointedDistanceMatrix p hnets, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (pointedDistanceMatrix p hnets ∘ φ) atTop (𝓝 M) := by
  exact CompactSpace.tendsto_subseq (pointedDistanceMatrix p hnets)

/-- The single convergent labelled matrix and the subsequence producing it. -/
structure PointedMatrixLimit where
  matrix : PointedDistanceMatrix p hnets
  subseq : ℕ → ℕ
  strictMono_subseq : StrictMono subseq
  tendsto_matrix :
    Tendsto (pointedDistanceMatrix p hnets ∘ subseq) atTop (𝓝 matrix)

theorem exists_pointedMatrixLimit : Nonempty (PointedMatrixLimit p hnets) := by
  obtain ⟨M, φ, hφ, hM⟩ := exists_pointedDistanceMatrix_subseq p hnets
  exact ⟨⟨M, φ, hφ, hM⟩⟩

namespace PointedMatrixLimit

variable (L : PointedMatrixLimit p hnets)

/-- Coordinatewise form of convergence of the labelled matrices. -/
theorem tendsto_dist (a b : PointedLabel p hnets) :
    Tendsto
      (fun j ↦ dist
        (pointedLabelPoint p hnets (L.subseq j) a)
        (pointedLabelPoint p hnets (L.subseq j) b))
      atTop (𝓝 ((L.matrix (a, b) :
        Set.Icc (0 : ℝ)
          (pointedLabelRadius p hnets a + pointedLabelRadius p hnets b)) : ℝ)) := by
  have hcont : Continuous (fun M : PointedDistanceMatrix p hnets ↦
      ((M (a, b) : Set.Icc (0 : ℝ)
        (pointedLabelRadius p hnets a + pointedLabelRadius p hnets b)) : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply (a, b))
  have h := Filter.Tendsto.comp hcont.continuousAt L.tendsto_matrix
  simpa only [Function.comp_def, pointedDistanceMatrix] using h

theorem matrix_self (a : PointedLabel p hnets) :
    ((L.matrix (a, a) :
      Set.Icc (0 : ℝ)
        (pointedLabelRadius p hnets a + pointedLabelRadius p hnets a)) : ℝ) = 0 := by
  apply tendsto_nhds_unique (tendsto_dist p hnets L a a)
  simpa only [dist_self] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))

theorem matrix_comm (a b : PointedLabel p hnets) :
    ((L.matrix (a, b) :
      Set.Icc (0 : ℝ)
        (pointedLabelRadius p hnets a + pointedLabelRadius p hnets b)) : ℝ) =
    ((L.matrix (b, a) :
      Set.Icc (0 : ℝ)
        (pointedLabelRadius p hnets b + pointedLabelRadius p hnets a)) : ℝ) := by
  apply tendsto_nhds_unique (tendsto_dist p hnets L a b)
  simpa only [dist_comm] using tendsto_dist p hnets L b a

theorem matrix_triangle (a b c : PointedLabel p hnets) :
    ((L.matrix (a, c) :
      Set.Icc (0 : ℝ)
        (pointedLabelRadius p hnets a + pointedLabelRadius p hnets c)) : ℝ) ≤
      ((L.matrix (a, b) :
        Set.Icc (0 : ℝ)
          (pointedLabelRadius p hnets a + pointedLabelRadius p hnets b)) : ℝ) +
      ((L.matrix (b, c) :
        Set.Icc (0 : ℝ)
          (pointedLabelRadius p hnets b + pointedLabelRadius p hnets c)) : ℝ) := by
  apply le_of_tendsto_of_tendsto' (tendsto_dist p hnets L a c)
    ((tendsto_dist p hnets L a b).add (tendsto_dist p hnets L b c))
  intro j
  exact dist_triangle _ _ _

/-- A type synonym carrying the limiting pseudometric on the common label
set. -/
def Premetric (_L : PointedMatrixLimit p hnets) := PointedLabel p hnets

instance : PseudoMetricSpace (Premetric p hnets L) where
  dist a b := L.matrix (a, b)
  dist_self := matrix_self p hnets L
  dist_comm := matrix_comm p hnets L
  dist_triangle := matrix_triangle p hnets L

/-- Quotient the zero-distance labels and complete.  This is the metric
space underlying the pointed limit. -/
abbrev Space := UniformSpace.Completion
  (SeparationQuotient (Premetric p hnets L))

/-- The canonical image of a label in the completed metric quotient. -/
def label (a : PointedLabel p hnets) : Space p hnets L :=
  ((SeparationQuotient.mk (show Premetric p hnets L from a) :
    SeparationQuotient (Premetric p hnets L)) : Space p hnets L)

/-- Distances between canonical labels are exactly the limiting matrix
entries. -/
theorem dist_label (a b : PointedLabel p hnets) :
    dist (label p hnets L a) (label p hnets L b) = L.matrix (a, b) := by
  rw [label, label, UniformSpace.Completion.dist_eq,
    SeparationQuotient.dist_mk]
  rfl

/-- The distinguished point is the image of the separate basepoint label. -/
def basepoint : Space p hnets L := label p hnets L none

/-- A center at level `m`, regarded as a common label. -/
def levelLabel (m : ℕ) (a : Fin (pointedLevelCard p hnets m)) :
    PointedLabel p hnets := some ⟨m, a⟩

/-- The basepoint together with all center labels at one fixed level. -/
def levelOptionLabel (m : ℕ) : Option (Fin (pointedLevelCard p hnets m)) →
    PointedLabel p hnets
  | none => none
  | some a => levelLabel p hnets m a

theorem pointedLabelPoint_levelOptionLabel
    (m i : ℕ) (hi : pointedLevelStart p hnets m ≤ i)
    (a : Option (Fin (pointedLevelCard p hnets m))) :
    pointedLabelPoint p hnets i (levelOptionLabel p hnets m a) =
      (pointedLevelNet p hnets m i hi).optionCenter a := by
  cases a with
  | none => rfl
  | some a => simp [levelOptionLabel, levelLabel, pointedLabelPoint, hi,
      IndexedLocalNet.optionCenter]

/-- On a tail, the complete finite distance matrix at level `m` is within
`δ` of its limiting matrix.  Including `none` makes all radial estimates
part of the same statement. -/
theorem eventually_level_matrix_close
    (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ a b : Option (Fin (pointedLevelCard p hnets m)),
      |dist
          (pointedLabelPoint p hnets (L.subseq j)
            (levelOptionLabel p hnets m a))
          (pointedLabelPoint p hnets (L.subseq j)
            (levelOptionLabel p hnets m b)) -
        dist
          (label p hnets L (levelOptionLabel p hnets m a))
          (label p hnets L (levelOptionLabel p hnets m b))| < δ := by
  rw [eventually_all]
  intro a
  rw [eventually_all]
  intro b
  have h := (Metric.tendsto_nhds.1
    (tendsto_dist p hnets L (levelOptionLabel p hnets m a)
      (levelOptionLabel p hnets m b))) δ hδ
  simpa only [Real.dist_eq, dist_label] using h

theorem exists_levelLabel_nearCore
    (m : ℕ) (b : PointedLabel p hnets)
    (hb : dist (basepoint p hnets L) (label p hnets L b) <
      pointedLevelRadius m) :
    ∃ a : Fin (pointedLevelCard p hnets m),
      dist (label p hnets L b) (label p hnets L (levelLabel p hnets m a)) ≤
        pointedLevelAccuracy m := by
  by_contra hnear
  push Not at hnear
  have hbMatrix :
      ((L.matrix (none, b) : Set.Icc (0 : ℝ)
        (pointedLabelRadius p hnets none + pointedLabelRadius p hnets b)) : ℝ) <
        pointedLevelRadius m := by
    simpa only [basepoint, dist_label] using hb
  have hinside : ∀ᶠ j in atTop,
      dist (p (L.subseq j))
        (pointedLabelPoint p hnets (L.subseq j) b) < pointedLevelRadius m := by
    have h := (tendsto_order.1 (tendsto_dist p hnets L none b)).2
      (pointedLevelRadius m) hbMatrix
    simpa only [pointedLabelPoint] using h
  have hfar : ∀ᶠ j in atTop,
      ∀ a : Fin (pointedLevelCard p hnets m),
        pointedLevelAccuracy m <
          dist (pointedLabelPoint p hnets (L.subseq j) b)
            (pointedLabelPoint p hnets (L.subseq j) (levelLabel p hnets m a)) := by
    rw [eventually_all]
    intro a
    have haMatrix : pointedLevelAccuracy m <
        ((L.matrix (b, levelLabel p hnets m a) : Set.Icc (0 : ℝ)
          (pointedLabelRadius p hnets b +
            pointedLabelRadius p hnets (levelLabel p hnets m a))) : ℝ) := by
      simpa only [dist_label] using hnear a
    exact (tendsto_order.1
      (tendsto_dist p hnets L b (levelLabel p hnets m a))).1
        (pointedLevelAccuracy m) haMatrix
  have hstart : ∀ᶠ j in atTop,
      pointedLevelStart p hnets m ≤ L.subseq j :=
    L.strictMono_subseq.tendsto_atTop.eventually_ge_atTop
      (pointedLevelStart p hnets m)
  obtain ⟨j, hjinside, hjfar, hjstart⟩ :=
    (hinside.and (hfar.and hstart)).exists
  let N := pointedLevelNet p hnets m (L.subseq j) hjstart
  have hbBall : pointedLabelPoint p hnets (L.subseq j) b ∈
      Metric.closedBall (p (L.subseq j)) (pointedLevelRadius m) := by
    rw [Metric.mem_closedBall, dist_comm]
    exact hjinside.le
  obtain ⟨a, ha⟩ := N.isCover _ hbBall
  have hfar' := hjfar a
  rw [levelLabel, pointedLabelPoint, dite_eq_left hjstart] at hfar'
  exact (not_lt_of_ge ha) hfar'

theorem exists_levelLabel_nearCompletionCore
    (m : ℕ) (y : Space p hnets L)
    (hy : dist (basepoint p hnets L) y < pointedLevelRadius m) :
    ∃ a : Fin (pointedLevelCard p hnets m),
      dist y (label p hnets L (levelLabel p hnets m a)) <
        2 * pointedLevelAccuracy m := by
  let δ := min
    ((pointedLevelRadius m - dist (basepoint p hnets L) y) / 2)
    (pointedLevelAccuracy m)
  have hgap : 0 < pointedLevelRadius m - dist (basepoint p hnets L) y :=
    sub_pos.mpr hy
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min (div_pos hgap (by norm_num)) (pointedLevelAccuracy_pos m)
  have hδacc : δ ≤ pointedLevelAccuracy m := min_le_right _ _
  obtain ⟨s, hys⟩ :=
    (UniformSpace.Completion.denseRange_coe : DenseRange
      ((↑) : SeparationQuotient (Premetric p hnets L) → Space p hnets L)).exists_dist_lt
      y hδ
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk s
  have hys' : dist y (label p hnets L b) < δ := by
    simpa only [label] using hys
  have hb : dist (basepoint p hnets L) (label p hnets L b) <
      pointedLevelRadius m := by
    apply (dist_triangle (basepoint p hnets L) y (label p hnets L b)).trans_lt
    have hδgap : δ ≤
        (pointedLevelRadius m - dist (basepoint p hnets L) y) / 2 :=
      min_le_left _ _
    linarith
  obtain ⟨a, ha⟩ := exists_levelLabel_nearCore p hnets L m b hb
  refine ⟨a, (dist_triangle y (label p hnets L b)
    (label p hnets L (levelLabel p hnets m a))).trans_lt ?_⟩
  linarith [pointedLevelAccuracy_pos m]

/-- A sufficiently fine level and a sufficiently late matrix index produce
the actual closed-ball approximation required by the definition of pointed
GH convergence. -/
def approximationOfLevel
    (m j : ℕ) (R ε : ℝ)
    (hR : 0 < R) (hε : 0 < ε) (hεR : ε < R)
    (hRlevel : R < pointedLevelRadius m)
    (h4ηε : 4 * pointedLevelAccuracy m < ε)
    (hstart : pointedLevelStart p hnets m ≤ L.subseq j)
    (hmatrix : ∀ a b : Option (Fin (pointedLevelCard p hnets m)),
      |dist
          (pointedLabelPoint p hnets (L.subseq j)
            (levelOptionLabel p hnets m a))
          (pointedLabelPoint p hnets (L.subseq j)
            (levelOptionLabel p hnets m b)) -
        dist
          (label p hnets L (levelOptionLabel p hnets m a))
          (label p hnets L (levelOptionLabel p hnets m b))| <
            pointedLevelAccuracy m) :
    ClosedBallApproximation (p (L.subseq j)) (basepoint p hnets L) R ε := by
  let N := pointedLevelNet p hnets m (L.subseq j) hstart
  let chooseLabel : Metric.closedBall (p (L.subseq j)) R →
      Option (Fin (pointedLevelCard p hnets m)) :=
    N.nearestLabel hRlevel.le
  refine
    { error_pos := hε
      error_lt_radius := hεR
      map := fun x ↦ label p hnets L (levelOptionLabel p hnets m (chooseLabel x))
      map_basepoint := ?_
      distortion := ?_
      covers := ?_ }
  · change label p hnets L
      (levelOptionLabel p hnets m
        (chooseLabel (closedBallCenter (p (L.subseq j)) R ε hε hεR))) =
      basepoint p hnets L
    have hc : chooseLabel (closedBallCenter (p (L.subseq j)) R ε hε hεR) = none := by
      dsimp only [chooseLabel]
      simpa only [closedBallCenter] using
        N.nearestLabel_center hRlevel.le hR.le
    rw [hc]
    rfl
  · intro x x'
    let a := chooseLabel x
    let b := chooseLabel x'
    have hxa : dist (x : X (L.subseq j)) (N.optionCenter a) ≤
        pointedLevelAccuracy m := by
      exact N.dist_nearestLabel_le hRlevel.le (pointedLevelAccuracy_pos m).le x
    have hxb : dist (x' : X (L.subseq j)) (N.optionCenter b) ≤
        pointedLevelAccuracy m := by
      exact N.dist_nearestLabel_le hRlevel.le (pointedLevelAccuracy_pos m).le x'
    have hpa := pointedLabelPoint_levelOptionLabel p hnets m (L.subseq j) hstart a
    have hpb := pointedLabelPoint_levelOptionLabel p hnets m (L.subseq j) hstart b
    have hmat := hmatrix a b
    rw [hpa, hpb] at hmat
    have hcross := abs_dist_sub_dist_le_cross
      (N.optionCenter a) (x : X (L.subseq j))
      (N.optionCenter b) (x' : X (L.subseq j))
    have hcross' :
        |dist (N.optionCenter a) (N.optionCenter b) -
          dist (x : X (L.subseq j)) (x' : X (L.subseq j))| ≤
            2 * pointedLevelAccuracy m := by
      apply hcross.trans
      rw [dist_comm (N.optionCenter a) (x : X (L.subseq j)),
        dist_comm (N.optionCenter b) (x' : X (L.subseq j))]
      linarith
    have htriangle :
        |dist
            (label p hnets L (levelOptionLabel p hnets m a))
            (label p hnets L (levelOptionLabel p hnets m b)) -
          dist (x : X (L.subseq j)) (x' : X (L.subseq j))| ≤
        |dist
            (label p hnets L (levelOptionLabel p hnets m a))
            (label p hnets L (levelOptionLabel p hnets m b)) -
          dist (N.optionCenter a) (N.optionCenter b)| +
        |dist (N.optionCenter a) (N.optionCenter b) -
          dist (x : X (L.subseq j)) (x' : X (L.subseq j))| := by
      calc
        |dist
            (label p hnets L (levelOptionLabel p hnets m a))
            (label p hnets L (levelOptionLabel p hnets m b)) -
          dist (x : X (L.subseq j)) (x' : X (L.subseq j))| =
          |(dist
              (label p hnets L (levelOptionLabel p hnets m a))
              (label p hnets L (levelOptionLabel p hnets m b)) -
            dist (N.optionCenter a) (N.optionCenter b)) +
           (dist (N.optionCenter a) (N.optionCenter b) -
            dist (x : X (L.subseq j)) (x' : X (L.subseq j)))| := by ring
        _ ≤ _ := abs_add_le _ _
    apply htriangle.trans_lt
    have hmat' :
        |dist
            (label p hnets L (levelOptionLabel p hnets m a))
            (label p hnets L (levelOptionLabel p hnets m b)) -
          dist (N.optionCenter a) (N.optionCenter b)| <
            pointedLevelAccuracy m := by
      simpa only [abs_sub_comm] using hmat
    linarith
  · intro y hy
    have hyRadius : dist (basepoint p hnets L) y < pointedLevelRadius m := by
      have hy' : dist (basepoint p hnets L) y ≤ R - ε := by
        rw [dist_comm]
        exact Metric.mem_closedBall.mp hy
      exact hy'.trans_lt (by linarith)
    obtain ⟨a, hya⟩ := exists_levelLabel_nearCompletionCore p hnets L m y hyRadius
    let za := label p hnets L (levelLabel p hnets m a)
    have hqza : dist (basepoint p hnets L) za <
        R - ε + 2 * pointedLevelAccuracy m := by
      apply (dist_triangle (basepoint p hnets L) y za).trans_lt
      have hy' : dist (basepoint p hnets L) y ≤ R - ε := by
        rw [dist_comm]
        exact Metric.mem_closedBall.mp hy
      simpa only [za] using add_lt_add_of_le_of_lt hy' hya
    have hradMat := hmatrix none (some a)
    rw [pointedLabelPoint_levelOptionLabel p hnets m (L.subseq j) hstart none,
      pointedLabelPoint_levelOptionLabel p hnets m (L.subseq j) hstart (some a)] at hradMat
    have hsourceRad : dist (p (L.subseq j)) (N.center a) < R := by
      have hupper := (abs_lt.mp hradMat).2
      change dist (p (L.subseq j)) (N.center a) -
        dist (basepoint p hnets L) za < pointedLevelAccuracy m at hupper
      linarith
    let x : Metric.closedBall (p (L.subseq j)) R :=
      ⟨N.center a, Metric.mem_closedBall.mpr (by simpa only [dist_comm] using hsourceRad.le)⟩
    refine ⟨x, ?_⟩
    let b := chooseLabel x
    have hxb : dist (x : X (L.subseq j)) (N.optionCenter b) ≤
        pointedLevelAccuracy m :=
      N.dist_nearestLabel_le hRlevel.le (pointedLevelAccuracy_pos m).le x
    have habMat := hmatrix (some a) b
    rw [pointedLabelPoint_levelOptionLabel p hnets m (L.subseq j) hstart (some a),
      pointedLabelPoint_levelOptionLabel p hnets m (L.subseq j) hstart b] at habMat
    have hzab : dist za
        (label p hnets L (levelOptionLabel p hnets m b)) <
          2 * pointedLevelAccuracy m := by
      have hlower := (abs_lt.mp habMat).1
      change -pointedLevelAccuracy m <
        dist (N.center a) (N.optionCenter b) -
          dist za (label p hnets L (levelOptionLabel p hnets m b)) at hlower
      have hxb' : dist (N.center a) (N.optionCenter b) ≤
          pointedLevelAccuracy m := by
        simpa only [x] using hxb
      linarith
    apply (dist_triangle y za
      (label p hnets L (levelOptionLabel p hnets m b))).trans_lt
    dsimp only [b, chooseLabel]
    linarith

/-- Every common label lying strictly inside the radius of level `m` is
within that level's net accuracy of a level-`m` label in the limit space. -/
theorem exists_levelLabel_near
    (m : ℕ) (b : PointedLabel p hnets)
    (hb : dist (basepoint p hnets L) (label p hnets L b) <
      pointedLevelRadius m) :
    ∃ a : Fin (pointedLevelCard p hnets m),
      dist (label p hnets L b) (label p hnets L (levelLabel p hnets m a)) ≤
        pointedLevelAccuracy m :=
  exists_levelLabel_nearCore p hnets L m b hb

/-- The finite labels at a sufficiently large level approximate every point
of the completion lying strictly inside that level's radius. -/
theorem exists_levelLabel_near_completion
    (m : ℕ) (y : Space p hnets L)
    (hy : dist (basepoint p hnets L) y < pointedLevelRadius m) :
    ∃ a : Fin (pointedLevelCard p hnets m),
      dist y (label p hnets L (levelLabel p hnets m a)) <
        2 * pointedLevelAccuracy m :=
  exists_levelLabel_nearCompletionCore p hnets L m y hy

/-- Every closed ball about the limit basepoint is totally bounded. -/
theorem totallyBounded_closedBall_basepoint (R : ℝ) :
    TotallyBounded (Metric.closedBall (basepoint p hnets L) R) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hlarge : ∀ᶠ m in atTop, R + 1 < pointedLevelRadius m :=
    (tendsto_pointedLevelRadius.eventually_gt_atTop (R + 1))
  have hsmall : ∀ᶠ m in atTop, pointedLevelAccuracy m < ε / 2 :=
    (tendsto_order.1 tendsto_pointedLevelAccuracy).2 (ε / 2) (by linarith)
  obtain ⟨m, hmR, hmε⟩ := (hlarge.and hsmall).exists
  let t : Set (Space p hnets L) :=
    Set.range (fun a : Fin (pointedLevelCard p hnets m) ↦
      label p hnets L (levelLabel p hnets m a))
  refine ⟨t, Set.finite_range _, ?_⟩
  intro y hy
  have hyR : dist (basepoint p hnets L) y ≤ R := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp hy
  have hyLevel : dist (basepoint p hnets L) y < pointedLevelRadius m :=
    hyR.trans_lt (by linarith)
  obtain ⟨a, ha⟩ := exists_levelLabel_near_completion p hnets L m y hyLevel
  apply Set.mem_iUnion₂.2
  refine ⟨label p hnets L (levelLabel p hnets m a), ⟨a, rfl⟩, ?_⟩
  rw [Metric.mem_ball]
  exact ha.trans (by linarith)

theorem isCompact_closedBall_basepoint (R : ℝ) :
    IsCompact (Metric.closedBall (basepoint p hnets L) R) := by
  rw [isCompact_iff_totallyBounded_isComplete]
  exact ⟨totallyBounded_closedBall_basepoint p hnets L R,
    Metric.isClosed_closedBall.isComplete⟩

/-- The completed distance-matrix limit is proper. -/
theorem properSpace : ProperSpace (Space p hnets L) := by
  apply ProperSpace.of_seq_closedBall (β := ℕ) (l := atTop)
    (x := basepoint p hnets L) (r := fun n : ℕ ↦ (n : ℝ))
  · exact tendsto_natCast_atTop_atTop
  · exact Eventually.of_forall fun n ↦
      isCompact_closedBall_basepoint p hnets L (n : ℝ)

/-- The extracted subsequence converges pointedly to the completed
distance-matrix limit. -/
theorem pointedGHConverges :
    PointedGHConverges
      (fun j ↦ X (L.subseq j)) (fun j ↦ p (L.subseq j))
      (Space p hnets L) (basepoint p hnets L) := by
  intro R hR ε hε hεR
  have hlarge : ∀ᶠ m in atTop, R < pointedLevelRadius m :=
    tendsto_pointedLevelRadius.eventually_gt_atTop R
  have hsmall : ∀ᶠ m in atTop, pointedLevelAccuracy m < ε / 4 :=
    (tendsto_order.1 tendsto_pointedLevelAccuracy).2 (ε / 4) (by linarith)
  obtain ⟨m, hmR, hmε⟩ := (hlarge.and hsmall).exists
  have h4ηε : 4 * pointedLevelAccuracy m < ε := by linarith
  have hstart : ∀ᶠ j in atTop,
      pointedLevelStart p hnets m ≤ L.subseq j :=
    L.strictMono_subseq.tendsto_atTop.eventually_ge_atTop
      (pointedLevelStart p hnets m)
  filter_upwards [hstart,
    eventually_level_matrix_close p hnets L m (pointedLevelAccuracy m)
      (pointedLevelAccuracy_pos m)] with j hjstart hjmatrix
  exact ⟨approximationOfLevel p hnets L m j R ε hR hε hεR hmR h4ηε
    hjstart hjmatrix⟩

end PointedMatrixLimit

/-- The complete output package of MC13: one strictly increasing
subsequence, its complete proper metric limit, its basepoint, and all-radii
closed-ball approximation data. -/
structure PointedPrecompactnessResult
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] (p : ∀ i, X i)
    (hnets : HasEventuallyUniformLocalNets X p) where
  limitData : PointedMatrixLimit p hnets
  proper_limit : ProperSpace
    (PointedMatrixLimit.Space p hnets limitData)
  converges : PointedGHConverges
    (fun j ↦ X (limitData.subseq j)) (fun j ↦ p (limitData.subseq j))
    (PointedMatrixLimit.Space p hnets limitData)
    (PointedMatrixLimit.basepoint p hnets limitData)

/-- MC13 refinement: eventual uniform local finite nets suffice for pointed
precompactness.  No completeness, properness, length, volume, or dimension
hypothesis is imposed on the source spaces. -/
theorem eventual_local_nets_pointed_precompactness :
    Nonempty (PointedPrecompactnessResult p hnets) := by
  let L := Classical.choice (exists_pointedMatrixLimit p hnets)
  exact ⟨
    { limitData := L
      proper_limit := PointedMatrixLimit.properSpace p hnets L
      converges := PointedMatrixLimit.pointedGHConverges p hnets L }⟩

/-- MC13 refinement in the literal finite-subset formulation printed in the
source. -/
theorem eventual_local_witnessed_nets_pointed_precompactness
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] (p : ∀ i, X i)
    (hnets : HasEventuallyUniformLocalWitnessedNets X p) :
    Nonempty (PointedPrecompactnessResult p hnets.toIndexed) :=
  eventual_local_nets_pointed_precompactness p hnets.toIndexed

/-- Indexed-label form of the MC13 source specialization. -/
theorem pointed_precompactness_indexed
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]
    [∀ i, ProperSpace (X i)] (p : ∀ i, X i)
    (hnets : HasUniformLocalNets X p) :
    Nonempty (PointedPrecompactnessResult p hnets.eventually) :=
  eventual_local_nets_pointed_precompactness p hnets.eventually

/-- MC13 source specialization for complete proper pointed metric spaces,
stated with actual finite subsets of uniformly bounded cardinality. -/
theorem pointed_precompactness
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]
    [∀ i, ProperSpace (X i)] (p : ∀ i, X i)
    (hnets : HasUniformLocalWitnessedNets X p) :
    Nonempty (PointedPrecompactnessResult p hnets.eventually.toIndexed) :=
  eventual_local_nets_pointed_precompactness p hnets.eventually.toIndexed

end


end Poincare.Geometrization.Chapter03
