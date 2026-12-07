/-
Adapted from this LOT tree, o147, session x0498, commit 5dd59d875729,
Submission/Obl/k4_local_remainder_horizon_transfer/ObservableLists.lean.
Earlier provenance is preserved below.
-/
import Submission.Obl.k4_remainder_pure_profile_normalization.AtlasSequence

/-!
The frozen lists need not be measurable. Actual observation images of the
polynomial-format chart events are Borel, and give measurable replacement lists.
-/

namespace Submission.Obl.k4_remainder_pure_profile_normalization

open Set MeasureTheory

theorem locallyClosed_sigmaCompact {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {S : Set X}
    (hS : IsLocallyClosed S) : IsSigmaCompact S := by
  letI : LocallyCompactSpace S := hS.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

theorem sigmaCompact_inter_locallyClosed {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
    {S T : Set X} (hS : IsSigmaCompact S) (hT : IsLocallyClosed T) :
    IsSigmaCompact (S ∩ T) := by
  obtain ⟨K, hK, hcov⟩ := hS
  rw [← hcov, iUnion_inter]
  exact isSigmaCompact_iUnion _ fun n =>
    locallyClosed_sigmaCompact ((hK n).isClosed.isLocallyClosed.inter hT)

theorem sigmaCompact_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [T2Space X] {S : Set X} (hS : IsSigmaCompact S) :
    MeasurableSet S := by
  obtain ⟨K, hK, hcov⟩ := hS
  rw [← hcov]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- A finite Boolean combination of closed sign tests is a finite union of
locally closed sets, hence sigma compact. -/
theorem boolean_sign_sigmaCompact {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {m : ℕ}
    (f : Fin m → X → ℝ) (hf : ∀ i, Continuous (f i)) (b : (Fin m → Bool) → Bool) :
    IsSigmaCompact {x | b (fun i => decide (0 ≤ f i x)) = true} := by
  classical
  let cell : (Fin m → Bool) → Set X := fun u =>
    {x | ∀ i, u i = true → 0 ≤ f i x} ∩ {x | ∀ i, u i = false → f i x < 0}
  have hcell : ∀ u, IsSigmaCompact (cell u) := by
    intro u
    have hC : IsClosed {x | ∀ i, u i = true → 0 ≤ f i x} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (hf i)
    have hO : IsOpen {x | ∀ i, u i = false → f i x < 0} := by
      simp only [setOf_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_iInter_of_finite fun _ => isOpen_lt (hf i) continuous_const
    exact locallyClosed_sigmaCompact (hC.isLocallyClosed.inter hO.isLocallyClosed)
  have heq : ∀ u, cell u = {x | ∀ i, decide (0 ≤ f i x) = u i} := by
    intro u
    ext x
    constructor
    · rintro ⟨hc, ho⟩ i
      cases hui : u i
      · exact decide_eq_false (not_le.mpr (ho i hui))
      · exact decide_eq_true (hc i hui)
    · intro hx
      constructor
      · intro i hui
        exact of_decide_eq_true ((hx i).trans hui)
      · intro i hui
        exact lt_of_not_ge (of_decide_eq_false ((hx i).trans hui))
  have hcov : {x | b (fun i => decide (0 ≤ f i x)) = true} =
      ⋃ u : Fin m → Bool, ⋃ _ : b u = true, cell u := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hx
      refine ⟨(fun i => decide (0 ≤ f i x)), hx, ?_⟩
      rw [heq]
      exact fun _ => rfl
    · rintro ⟨u, hu, hx⟩
      rw [heq] at hx
      have hxu : (fun i => decide (0 ≤ f i x)) = u := funext hx
      rw [hxu]
      exact hu
  rw [hcov]
  apply isSigmaCompact_iUnion
  intro u
  by_cases hu : b u = true
  · simpa [hu] using hcell u
  · simpa [hu] using (isSigmaCompact_empty : IsSigmaCompact (∅ : Set X))

/-- Coefficient magnitudes and degrees are immaterial for this topological fact. -/
theorem fmt_sigmaCompact {n D : ℕ} {H : ℝ} {A : Set (Fin n → ℝ)}
    (h : fmt n H D A) : IsSigmaCompact A := by
  obtain ⟨m, _, p, _, b, hb⟩ := h
  have heq : A = {x | b (fun i => decide (0 ≤ MvPolynomial.eval x (p i))) = true} :=
    Set.ext hb
  rw [heq]
  exact boolean_sign_sigmaCompact (fun i x => MvPolynomial.eval x (p i))
    (fun i => (p i).continuous_eval) b

private def incidenceOfCoordinates (i : ℕ) (z : Fin 7 → ℝ) : Incidence :=
  ((i, fun j => z j.castSucc), z 6)

private def incidenceCoordinates (p : Incidence) : Fin 7 → ℝ :=
  ![p.1.2 0, p.1.2 1, p.1.2 2, p.1.2 3, p.1.2 4, p.1.2 5, p.2]

private theorem incidenceOf_incidenceCoordinates (p : Incidence) :
    incidenceOfCoordinates p.1.1 (incidenceCoordinates p) = p := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext j
      fin_cases j <;> rfl
  · rfl

private noncomputable def coordinateHidden (B a : ℝ) (z : Fin 7 → ℝ) : ℝ :=
  B * (z 2 + z 6 * z 5) / a

private def coordinateObservation (j : ℤ) (z : Fin 7 → ℝ) : Observation :=
  (WithLp.toLp 2 ![z 6, z 0 + z 6 * z 3, z 1 + z 6 * z 4], j)

private theorem continuous_coordinateObservation (j : ℤ) : Continuous (coordinateObservation j) := by
  unfold coordinateObservation
  fun_prop

private theorem obs_incidenceOfCoordinates (B a : ℝ) (i : ℕ) (z : Fin 7 → ℝ) :
    obs B a (incidenceOfCoordinates i z) =
      coordinateObservation ⌊coordinateHidden B a z⌋ z := rfl

/-- Original chart event images are Borel, despite the missing measurability
assumption on the supplied terminal-observation lists. -/
theorem fmt_observation_image_measurable {H : ℝ} {D : ℕ} {F : Set Incidence}
    (hF : ∀ i, fmt 7 H D {z : Fin 7 → ℝ | incidenceOfCoordinates i z ∈ F})
    (B a : ℝ) : MeasurableSet (obs B a '' F) := by
  classical
  let bin : ℤ → Set (Fin 7 → ℝ) := fun j =>
    {z | (j : ℝ) ≤ coordinateHidden B a z ∧ coordinateHidden B a z < (j : ℝ) + 1}
  have hbin : ∀ j, IsLocallyClosed (bin j) := by
    intro j
    have hh : Continuous (coordinateHidden B a) := by unfold coordinateHidden; fun_prop
    exact (isClosed_le continuous_const hh).isLocallyClosed.inter
      (isOpen_lt hh continuous_const).isLocallyClosed
  have hcov : obs B a '' F = ⋃ i : ℕ, ⋃ j : ℤ,
      coordinateObservation j '' ({z : Fin 7 → ℝ | incidenceOfCoordinates i z ∈ F} ∩ bin j) := by
    ext o
    simp only [mem_iUnion]
    constructor
    · rintro ⟨p, hp, rfl⟩
      let z := incidenceCoordinates p
      let j : ℤ := ⌊coordinateHidden B a z⌋
      refine ⟨p.1.1, j, z, ⟨?_, ?_⟩, ?_⟩
      · change incidenceOfCoordinates p.1.1 (incidenceCoordinates p) ∈ F
        rwa [incidenceOf_incidenceCoordinates]
      · exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      · rw [← obs_incidenceOfCoordinates B a p.1.1 z, incidenceOf_incidenceCoordinates]
    · rintro ⟨i, j, z, ⟨hz, hj⟩, ho⟩
      refine ⟨incidenceOfCoordinates i z, hz, ?_⟩
      rw [obs_incidenceOfCoordinates]
      have hfloor : ⌊coordinateHidden B a z⌋ = j := Int.floor_eq_iff.mpr hj
      rw [hfloor]
      exact ho
  apply sigmaCompact_measurable
  rw [hcov]
  apply isSigmaCompact_iUnion
  intro i
  apply isSigmaCompact_iUnion
  intro j
  exact (sigmaCompact_inter_locallyClosed (fmt_sigmaCompact (hF i)) (hbin j)).image
    (continuous_coordinateObservation j)

/-- Canonical lists record actual observable images, with the original world label. -/
noncomputable def Atlas.observationList {p : Data} {k : ℕ} (a : Atlas p k)
    (γ : Fin (p.W k)) (o : Observation) : Finset (Fin a.C) :=
  @Finset.filter (Fin a.C)
    (fun b => a.γ b = γ ∧ o ∈ obs (p.B k γ) (δ (p.N k) p.L) '' a.F b)
    (fun _ => Classical.propDecidable _) Finset.univ

theorem Atlas.mem_observationList {p : Data} {k : ℕ} (a : Atlas p k)
    (γ : Fin (p.W k)) (o : Observation) (b : Fin a.C) :
    b ∈ a.observationList γ o ↔
      a.γ b = γ ∧ o ∈ obs (p.B k γ) (δ (p.N k) p.L) '' a.F b := by
  classical
  unfold Atlas.observationList
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every known atlas has measurable replacement lists with the same cardinality
bound and pointwise knowledge on every original selected incidence. -/
theorem Atlas.KnownAt.measurable_lists {p : Data} {k M D : ℕ} {a : Atlas p k} {r : ℝ}
    (ha : a.KnownAt M D r) :
    ∃ lst : Fin (p.W k) → Observation → Finset (Fin a.C),
      (∀ γ b, MeasurableSet {o | b ∈ lst γ o}) ∧
      (∀ γ o, ((lst γ o).card : ℝ) ≤ a.κ) ∧
      (∀ b q, q ∈ a.F b →
        b ∈ lst (a.γ b) (obs (p.B k (a.γ b)) (δ (p.N k) p.L) q)) := by
  classical
  obtain ⟨old, _, _, hcard, hchart, _⟩ := ha
  have himage : ∀ b, MeasurableSet (obs (p.B k (a.γ b)) (δ (p.N k) p.L) '' a.F b) := by
    intro b
    exact fmt_observation_image_measurable
      (fun i => ((hchart b).2.2.2.2.2.2.2.2.1 i).2) _ _
  refine ⟨a.observationList, ?_, ?_, ?_⟩
  · intro γ b
    by_cases heq : a.γ b = γ
    · have him := himage b
      rw [heq] at him
      simpa only [Atlas.mem_observationList, heq, true_and, setOf_mem_eq] using him
    · have he : {o | b ∈ a.observationList γ o} = ∅ := by
        ext o
        simp only [mem_setOf_eq, Atlas.mem_observationList, heq, false_and, mem_empty_iff_false]
      rw [he]
      exact MeasurableSet.empty
  · intro γ o
    have hsub : a.observationList γ o ⊆ old γ o := by
      intro b hb
      obtain ⟨heq, q, hq, hobs⟩ := (a.mem_observationList γ o b).mp hb
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hknown⟩ := hchart b
      have hmem := hknown q hq
      rw [heq, hobs] at hmem
      exact hmem
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcard γ o)
  · intro b q hq
    exact (a.mem_observationList _ _ b).mpr ⟨rfl, q, hq, rfl⟩

end Submission.Obl.k4_remainder_pure_profile_normalization
