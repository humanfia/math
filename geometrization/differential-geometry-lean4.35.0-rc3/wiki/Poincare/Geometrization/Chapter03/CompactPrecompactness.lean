module

public import Poincare.Geometrization.Chapter03.PointedConvergence

@[expose] public section

/-!
# GC blueprint, Chapter 3: compact precompactness

This file formalizes MC12.  The hypothesis keeps the source's quantifier
order: for every positive scale there is one cardinality bound valid for
every member of the family.  Mathlib's distance-matrix compactness theorem
is applied only after transporting those actual finite nets to representatives
of points in `GromovHausdorff.GHSpace`.
-/

open Filter Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- At every positive scale, one finite cardinality bound works for a
finite internal net in every space of the sequence. -/
def HasUniformlyBoundedFiniteNets
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] : Prop :=
  ∀ ε : ℝ≥0, ε ≠ 0 → ∃ K : ℕ, ∀ n : ℕ,
    ∃ N : WitnessedFiniteNet ε (Set.univ : Set (X n)), N.centers.ncard ≤ K

/-- Pull a witnessed finite net back along an isometric equivalence. -/
def WitnessedFiniteNet.comapIsometryEquiv
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ≥0} (e : X ≃ᵢ Y)
    (N : WitnessedFiniteNet ε (Set.univ : Set Y)) :
    WitnessedFiniteNet ε (Set.univ : Set X) where
  centers := e ⁻¹' N.centers
  centers_subset := fun _ _ ↦ Set.mem_univ _
  finite_centers := N.finite_centers.preimage e.injective.injOn
  isCover := by
    intro x _
    obtain ⟨c, hc, hxc⟩ := N.isCover (Set.mem_univ (e x))
    refine ⟨e.symm c, ?_, ?_⟩
    · change e (e.symm c) ∈ N.centers
      simpa only [e.apply_symm_apply] using hc
    · change edist x (e.symm c) ≤ (ε : ℝ≥0∞)
      change edist (e x) c ≤ (ε : ℝ≥0∞) at hxc
      calc
        edist x (e.symm c) = edist (e x) (e (e.symm c)) :=
          (e.edist_eq x (e.symm c)).symm
        _ = edist (e x) c := by rw [e.apply_symm_apply]
        _ ≤ (ε : ℝ≥0∞) := hxc

theorem WitnessedFiniteNet.ncard_comapIsometryEquiv
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ≥0} (e : X ≃ᵢ Y)
    (N : WitnessedFiniteNet ε (Set.univ : Set Y)) :
    (N.comapIsometryEquiv e).centers.ncard = N.centers.ncard := by
  apply Set.ncard_preimage_of_injective_subset_range e.injective
  simpa only [e.surjective.range_eq] using (Set.subset_univ N.centers)

/-- A sequence satisfying the printed diameter and uniform-net bounds has a
strictly increasing subsequence converging in compact GH distance to the
canonical compact representative of a point of `GHSpace`. -/
theorem compact_precompactness
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)]
    (D : ℝ)
    (hdiam : ∀ n, Metric.diam (Set.univ : Set (X n)) ≤ D)
    (hnets : HasUniformlyBoundedFiniteNets X) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : GromovHausdorff.GHSpace,
      CompactGHConverges (fun j ↦ X (φ j)) z.Rep := by
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let ρ : ℕ → ℝ≥0 := fun n ↦
    ⟨u n / 2, div_nonneg (by positivity) (by norm_num)⟩
  have hρ : ∀ n, ρ n ≠ 0 := by
    intro n
    apply ne_of_gt
    change 0 < u n / 2
    exact div_pos (by dsimp only [u]; positivity) (by norm_num)
  let K : ℕ → ℕ := fun n ↦ Classical.choose (hnets (ρ n) (hρ n))
  have hK : ∀ n i, ∃ N : WitnessedFiniteNet (ρ n) (Set.univ : Set (X i)),
      N.centers.ncard ≤ K n := by
    intro n i
    exact Classical.choose_spec (hnets (ρ n) (hρ n)) i
  let t : Set GromovHausdorff.GHSpace :=
    Set.range (fun i ↦ GromovHausdorff.toGHSpace (X i))
  have htDiam : ∀ z ∈ t,
      Metric.diam (Set.univ : Set z.Rep) ≤ D := by
    intro z hz
    obtain ⟨i, rfl⟩ := hz
    have heq : GromovHausdorff.toGHSpace
        (GromovHausdorff.GHSpace.Rep (GromovHausdorff.toGHSpace (X i))) =
        GromovHausdorff.toGHSpace (X i) :=
      GromovHausdorff.GHSpace.toGHSpace_rep _
    obtain ⟨e⟩ :=
      GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp heq
    calc
      Metric.diam (Set.univ : Set (GromovHausdorff.GHSpace.Rep
          (GromovHausdorff.toGHSpace (X i)))) =
          Metric.diam (Set.range e) := e.isometry.diam_range.symm
      _ = Metric.diam (Set.univ : Set (X i)) := by rw [e.surjective.range_eq]
      _ ≤ D := hdiam i
  have htCover : ∀ z ∈ t, ∀ n : ℕ,
      ∃ s : Set z.Rep, Cardinal.mk s ≤ K n ∧
        Set.univ ⊆ ⋃ x ∈ s, Metric.ball x (u n) := by
    intro z hz n
    obtain ⟨i, rfl⟩ := hz
    have heq : GromovHausdorff.toGHSpace
        (GromovHausdorff.GHSpace.Rep (GromovHausdorff.toGHSpace (X i))) =
        GromovHausdorff.toGHSpace (X i) :=
      GromovHausdorff.GHSpace.toGHSpace_rep _
    obtain ⟨e⟩ :=
      GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp heq
    obtain ⟨N, hNcard⟩ := hK n i
    let M := N.comapIsometryEquiv e
    refine ⟨M.centers, ?_, ?_⟩
    · rw [← Set.cast_ncard (s := M.centers) M.finite_centers]
      have hMcard : M.centers.ncard = N.centers.ncard := by
        simpa only [M] using N.ncard_comapIsometryEquiv e
      exact_mod_cast (hMcard ▸ hNcard)
    · intro x _
      obtain ⟨c, hc, hxc⟩ := M.isCover (Set.mem_univ x)
      apply Set.mem_iUnion₂.2
      refine ⟨c, hc, ?_⟩
      rw [Metric.mem_ball]
      have hdist : dist x c ≤ (ρ n : ℝ) := by
        change edist x c ≤ (ρ n : ℝ≥0∞) at hxc
        rw [edist_dist] at hxc
        exact ENNReal.ofReal_le_coe.mp hxc
      change dist x c < u n
      change dist x c ≤ u n / 2 at hdist
      exact hdist.trans_lt (by
        have : 0 < u n := by dsimp only [u]; positivity
        linarith)
  have ht : TotallyBounded t :=
    GromovHausdorff.totallyBounded hu htDiam htCover
  have hcompact : IsCompact (closure t) :=
    ht.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨z, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (x := fun n ↦ GromovHausdorff.toGHSpace (X n))
    (fun n ↦ subset_closure ⟨n, rfl⟩)
  refine ⟨φ, hφ, z, ?_⟩
  apply (compactGHConverges_iff_tendsto_toGHSpace _ _).2
  rw [GromovHausdorff.GHSpace.toGHSpace_rep]
  change Tendsto ((fun n ↦ GromovHausdorff.toGHSpace (X n)) ∘ φ) atTop (𝓝 z)
  exact hlim

end

end Poincare.Geometrization.Chapter03
