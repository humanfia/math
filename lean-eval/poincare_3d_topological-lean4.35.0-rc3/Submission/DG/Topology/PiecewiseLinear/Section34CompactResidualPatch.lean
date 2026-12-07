-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CircleArcCycle.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualForeign.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualPatch.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CircleArcSplit
import Submission.DG.Topology.PiecewiseLinear.SphereCircleCapSplit
import Submission.DG.Topology.PiecewiseLinear.Section34CompactResidualBall

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CircleArcCycle.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Cycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLSphere_one_iUnion_union_iUnion_of_cycle {m : ℕ} {r β : Fin (m + 2) → Set E}
    {ρ σ : Fin (m + 2) → ℝ → E} (hρ : ∀ k, IsPLHomeomorphOn (ρ k) (Icc 0 1) (r k))
    (hσ : ∀ k, IsPLHomeomorphOn (σ k) (Icc 0 1) (β k)) (hσ0 : ∀ k, σ k 0 = ρ k 1)
    (hσ1 : ∀ k, σ k 1 = ρ (k + 1) 0) (hrβ : ∀ k, r k ∩ β k = {ρ k 1})
    (hβr : ∀ k, β k ∩ r (k + 1) = {σ k 1}) (hrr : ∀ k l, k ≠ l → Disjoint (r k) (r l))
    (hββ : ∀ k l, k ≠ l → Disjoint (β k) (β l))
    (hrβfar : ∀ k l, l ≠ k → l + 1 ≠ k → Disjoint (r k) (β l)) :
    IsPLSphere 1 ((⋃ k, r k) ∪ ⋃ k, β k) := by
  let f : ℕ → Fin (m + 2) := fun i => Fin.ofNat (m + 2) (i / 2)
  let A : ℕ → Set E := fun i => if i % 2 = 0 then r (f i) else β (f i)
  let γ : ℕ → ℝ → E := fun i => if i % 2 = 0 then ρ (f i) else σ (f i)
  have hAe : ∀ i, i % 2 = 0 → A i = r (f i) := fun i h => ite_eq_left h
  have hAo : ∀ i, i % 2 ≠ 0 → A i = β (f i) := fun i h => ite_eq_right h
  have hγe : ∀ i, i % 2 = 0 → γ i = ρ (f i) := fun i h => ite_eq_left h
  have hγo : ∀ i, i % 2 ≠ 0 → γ i = σ (f i) := fun i h => ite_eq_right h
  have hfv : ∀ i, i / 2 < m + 2 → (f i).val = i / 2 := fun i hi => by
    change (i / 2) % (m + 2) = i / 2
    exact Nat.mod_eq_of_lt hi
  have hfe : ∀ i, i % 2 = 0 → f (i + 1) = f i := fun i h => by
    change Fin.ofNat (m + 2) ((i + 1) / 2) = Fin.ofNat (m + 2) (i / 2)
    congr 1
    omega
  have hfo : ∀ i, i % 2 ≠ 0 → f (i + 1) = f i + 1 := fun i h => by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one]
    change ((i + 1) / 2) % (m + 2) = ((i / 2) % (m + 2) + 1) % (m + 2)
    rw [show (i + 1) / 2 = i / 2 + 1 by omega, Nat.add_mod (i / 2) 1,
      Nat.one_mod_eq_one.mpr (by omega)]
  have hlast : f (2 * m + 3) + 1 = f 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one, hfv _ (by omega), hfv _ (by omega)]
    rw [show (2 * m + 3) / 2 + 1 = m + 2 by omega, Nat.mod_self]
  have hne : ∀ i j, i / 2 < m + 2 → j / 2 < m + 2 → i / 2 ≠ j / 2 → f i ≠ f j :=
    fun i j hi hj h h' => h (by rw [← hfv i hi, ← hfv j hj, h'])
  have h := isPLSphere_one_biUnion_of_cycle (A := A) (γ := γ) (2 * m + 1)
    (fun i hi => by
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [hγe i h, hAe i h]
        exact hρ _
      · rw [hγo i (by omega), hAo i (by omega)]
        exact hσ _)
    (fun i hi => by
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [hγo (i + 1) (by omega), hγe i h, hfe i h]
        exact hσ0 _
      · rw [hγe (i + 1) (by omega), hγo i (by omega), hfo i (by omega)]
        exact (hσ1 _).symm)
    (by
      rw [hγo (2 * m + 1 + 2) (by omega), hγe 0 (by omega), hσ1, ← hlast])
    (fun i hi => by
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [hAe i h, hAo (i + 1) (by omega), hγe i h, hfe i h]
        exact hrβ _
      · rw [hAo i (by omega), hAe (i + 1) (by omega), hγo i (by omega), hfo i (by omega)]
        exact hβr _)
    (by
      rw [hAe 0 (by omega), hAo (2 * m + 1 + 2) (by omega), hγe 0 (by omega), inter_comm,
        ← hlast]
      have h3 := hβr (f (2 * m + 1 + 2))
      rw [hσ1] at h3
      exact h3)
    (fun i j hj hij hne' => by
      have hi2 : i / 2 < m + 2 := by omega
      have hj2 : j / 2 < m + 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
        rcases Nat.mod_two_eq_zero_or_one j with hj' | hj'
      · rw [hAe i hi, hAe j hj']
        exact hrr _ _ (hne i j hi2 hj2 (by omega))
      · rw [hAe i hi, hAo j (by omega)]
        refine hrβfar _ _ (hne j i hj2 hi2 (by omega)) fun h' => ?_
        have hv := congrArg Fin.val h'
        rw [Fin.val_add, Fin.val_one, hfv j hj2, hfv i hi2] at hv
        rcases Nat.lt_or_ge (j / 2 + 1) (m + 2) with h'' | h''
        · rw [Nat.mod_eq_of_lt h''] at hv
          omega
        · rw [show j / 2 + 1 = m + 2 by omega, Nat.mod_self] at hv
          exact hne' (by rw [Prod.mk.injEq]; omega)
      · rw [hAo i (by omega), hAe j hj']
        refine (hrβfar _ _ (hne i j hi2 hj2 (by omega)) fun h' => ?_).symm
        have hv := congrArg Fin.val h'
        rw [Fin.val_add, Fin.val_one, hfv j hj2, hfv i hi2,
          Nat.mod_eq_of_lt (by omega : i / 2 + 1 < m + 2)] at hv
        omega
      · rw [hAo i (by omega), hAo j (by omega)]
        exact hββ _ _ (hne i j hi2 hj2 (by omega)))
  convert h using 1
  ext x
  simp only [mem_union, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨2 * k.val, by omega, ?_⟩
      have h3 : f (2 * k.val) = k := Fin.ext (by rw [hfv _ (by omega)]; omega)
      rw [hAe _ (by omega), h3]
      exact hk
    · refine ⟨2 * k.val + 1, by omega, ?_⟩
      have h3 : f (2 * k.val + 1) = k := Fin.ext (by rw [hfv _ (by omega)]; omega)
      rw [hAo _ (by omega), h3]
      exact hk
  · rintro ⟨i, -, hx⟩
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
    · rw [hAe i h2] at hx
      exact Or.inl ⟨_, hx⟩
    · rw [hAo i (by omega)] at hx
      exact Or.inr ⟨_, hx⟩

end Cycle

theorem exists_split_of_runs {m : ℕ} {B₁ : Set E3} (hB₁ : IsPLBall 3 B₁)
    {H r : Fin (m + 2) → Set E3}
    {rH : Fin (m + 2) → (Fin 3 → ℝ) → E3} {ρ : Fin (m + 2) → ℝ → E3}
    (hrH : ∀ k, IsPLHomeomorphOn (rH k) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (H k))
    (hHB : ∀ k, H k ⊆ frontier B₁) (hHdisj : Pairwise fun k l => Disjoint (H k) (H l))
    (hρ : ∀ k, IsPLHomeomorphOn (ρ k) (Icc 0 1) (r k)) (hrB : ∀ k, r k ⊆ frontier B₁)
    (hrr : Pairwise fun k l => Disjoint (r k) (r l))
    (hout : ∀ k, r k ∩ H k = {ρ k 1}) (hin : ∀ k, r (k + 1) ∩ H k = {ρ (k + 1) 0})
    (hfar : ∀ k l, l ≠ k → l + 1 ≠ k → r k ∩ H l = ∅)
    (hbout : ∀ k, ρ k 1 ∈ rH k '' stdSimplexBoundary 2)
    (hbin : ∀ k, ρ (k + 1) 0 ∈ rH k '' stdSimplexBoundary 2) :
    ∃ (X Y : Set E3) (qX qY : (Fin 3 → ℝ) → E3) (β : Fin (m + 2) → Set E3)
      (σ τ : Fin (m + 2) → ℝ → E3),
      IsPLHomeomorphOn qX (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) X ∧
      IsPLHomeomorphOn qY (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Y ∧
      X ∪ Y ∪ (⋃ k, H k) = frontier B₁ ∧ X ∩ Y = ⋃ k, r k ∧
      (∀ k, IsPLHomeomorphOn (σ k) (Icc 0 1) (β k) ∧ σ k 0 = ρ k 1 ∧ σ k 1 = ρ (k + 1) 0) ∧
      (∀ k, IsPLHomeomorphOn (τ k) (Icc 0 1) (closure (rH k '' stdSimplexBoundary 2 \ β k)) ∧
        τ k 0 = ρ k 1 ∧ τ k 1 = ρ (k + 1) 0) ∧
      (∀ k, β k ⊆ rH k '' stdSimplexBoundary 2) ∧
      (∀ k, (X ∩ H k = β k ∧ Y ∩ H k = closure (rH k '' stdSimplexBoundary 2 \ β k)) ∨
        (X ∩ H k = closure (rH k '' stdSimplexBoundary 2 \ β k) ∧ Y ∩ H k = β k)) ∧
      qX '' stdSimplexBoundary 2 = (⋃ k, r k) ∪ ⋃ k, (X ∩ H k) ∧
      qY '' stdSimplexBoundary 2 = (⋃ k, r k) ∪ ⋃ k, (Y ∩ H k) := by
  have hbH : ∀ k, rH k '' stdSimplexBoundary 2 ⊆ H k := fun k => by
    rw [← (hrH k).image_eq]
    exact image_mono fun x hx => hx.1
  have hne : ∀ k, ρ k 1 ≠ ρ (k + 1) 0 := by
    intro k h
    have h1 : ρ k 1 ∈ r k := (hρ k).bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
    have h2 : ρ (k + 1) 0 ∈ r (k + 1) := (hρ (k + 1)).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
    have hk : k ≠ k + 1 := by
      intro hk
      have hv := congrArg Fin.val hk
      rw [Fin.val_add, Fin.val_one] at hv
      rcases Nat.lt_or_ge (k.val + 1) (m + 2) with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at hv
        omega
      · have hk2 : k.val + 1 = m + 2 := by omega
        rw [hk2, Nat.mod_self] at hv
        omega
    exact Set.disjoint_left.mp (hrr hk) h1 (h ▸ h2)
  have harc : ∀ k, ∃ (β : Set E3) (σ τ : ℝ → E3), IsPLHomeomorphOn σ (Icc 0 1) β ∧
      σ 0 = ρ k 1 ∧ σ 1 = ρ (k + 1) 0 ∧ β ⊆ rH k '' stdSimplexBoundary 2 ∧
      IsPLHomeomorphOn τ (Icc 0 1) (closure (rH k '' stdSimplexBoundary 2 \ β)) ∧
      τ 0 = ρ k 1 ∧ τ 1 = ρ (k + 1) 0 := by
    intro k
    obtain ⟨A, B', γ, δ', h⟩ := exists_arc_decomposition_of_isPLSphere_one
      ((hrH k).isPLSphere_image_stdSimplexBoundary (n := 1)) (hbout k) (hbin k) (hne k)
    obtain ⟨hγ, hδ, hγ0, hγ1, hδ0, hδ1, hAB, hABi⟩ := h
    have hcl : closure (rH k '' stdSimplexBoundary 2 \ A) = B' := by
      have hdiff : rH k '' stdSimplexBoundary 2 \ A = B' \ {δ' 0, δ' 1} := by
        rw [← hAB, hδ0, hδ1, ← hABi]
        ext z
        simp only [mem_sdiff, mem_union, mem_inter_iff]
        tauto
      rw [hdiff]
      exact hδ.closure_sdiff_endpoints zero_lt_one
    refine ⟨A, γ, δ', hγ, hγ0, hγ1, ?_, ?_, hδ0, hδ1⟩
    · rw [← hAB]
      exact subset_union_left
    · rw [hcl]
      exact hδ
  choose β σ τ hσ hσ0 hσ1 hβb hτ hτ0 hτ1 using harc
  have hβH : ∀ k, β k ⊆ H k := fun k => (hβb k).trans (hbH k)
  have hρ0 : ∀ k, ρ k 0 ∈ r k := fun k => (hρ k).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hρ1 : ∀ k, ρ k 1 ∈ r k := fun k => (hρ k).bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hσ0m : ∀ k, σ k 0 ∈ β k := fun k => (hσ k).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hσ1m : ∀ k, σ k 1 ∈ β k := fun k => (hσ k).bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hrβ : ∀ k, r k ∩ β k = {ρ k 1} := by
    intro k
    apply Subset.antisymm
    · rw [← hout k]
      exact inter_subset_inter_right _ (hβH k)
    · rintro z rfl
      exact ⟨hρ1 k, hσ0 k ▸ hσ0m k⟩
  have hβr : ∀ k, β k ∩ r (k + 1) = {σ k 1} := by
    intro k
    rw [hσ1 k]
    apply Subset.antisymm
    · rw [← hin k, inter_comm (β k)]
      exact inter_subset_inter_right _ (hβH k)
    · rintro z rfl
      exact ⟨hσ1 k ▸ hσ1m k, hρ0 (k + 1)⟩
  have hJ := isPLSphere_one_iUnion_union_iUnion_of_cycle hρ hσ hσ0 hσ1 hrβ hβr
    (fun k l hkl => hrr hkl) (fun k l hkl => (hHdisj hkl).mono (hβH k) (hβH l))
    (fun k l h1 h2 => by
      rw [Set.disjoint_iff_inter_eq_empty]
      exact subset_eq_empty (inter_subset_inter_right _ (hβH l)) (hfar k l h1 h2))
  set J := (⋃ k, r k) ∪ ⋃ k, β k
  have hJS : J ⊆ frontier B₁ :=
    union_subset (iUnion_subset hrB) (iUnion_subset fun k => (hβH k).trans (hHB k))
  have hends : ∀ k, ({σ k 0, σ k 1} : Set E3) ⊆ ⋃ l, r l := by
    intro k z hz
    rcases hz with rfl | hz
    · exact mem_iUnion.mpr ⟨k, hσ0 k ▸ hρ1 k⟩
    · rw [mem_singleton_iff.mp hz, hσ1 k]
      exact mem_iUnion.mpr ⟨k + 1, hρ0 (k + 1)⟩
  have hrHl : ∀ k l, r k ∩ H l ⊆ {σ l 0, σ l 1} := by
    intro k l z hz
    by_cases hlk : l = k
    · subst hlk
      rw [hout l] at hz
      rw [mem_singleton_iff.mp hz, ← hσ0 l]
      exact mem_insert _ _
    · by_cases hlk' : l + 1 = k
      · subst hlk'
        rw [hin l] at hz
        rw [mem_singleton_iff.mp hz, ← hσ1 l]
        exact mem_insert_of_mem _ (mem_singleton _)
      · rw [hfar k l hlk hlk'] at hz
        exact hz.elim
  have hHJ : ∀ k, H k ∩ J = β k := by
    intro k
    apply Subset.antisymm
    · rintro z ⟨hzH, hz | hz⟩
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hz
        rcases hrHl l k ⟨hl, hzH⟩ with h | h
        · rw [h]
          exact hσ0m k
        · rw [mem_singleton_iff.mp h]
          exact hσ1m k
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hz
        by_cases hlk : l = k
        · rw [← hlk]
          exact hl
        · exact absurd hzH (Set.disjoint_left.mp (hHdisj hlk) (hβH l hl))
    · intro z hz
      exact ⟨hβH k hz, Or.inr (mem_iUnion.mpr ⟨k, hz⟩)⟩
  obtain ⟨X, Y, qX, qY, hqX, hqY, hXY, hXYi, hXH, hqXb, hqYb⟩ :=
    hB₁.isPLSphere_frontier.exists_split_of_circle_caps hJ hJS hrH hHB hHdisj hσ hβb hHJ
  have hJβ : J \ ⋃ k, (β k \ {σ k 0, σ k 1}) = ⋃ k, r k := by
    apply Subset.antisymm
    · rintro z ⟨hz | hz, hzn⟩
      · exact hz
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
        by_contra hzr
        exact hzn (mem_iUnion.mpr ⟨k, hk, fun h => hzr (hends k h)⟩)
    · intro z hz
      refine ⟨Or.inl hz, fun h => ?_⟩
      obtain ⟨l, hl, hln⟩ := mem_iUnion.mp h
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact hln (hrHl k l ⟨hk, hβH l hl⟩)
  rw [hJβ] at hXYi hqXb hqYb
  exact ⟨X, Y, qX, qY, β, σ, τ, hqX, hqY, hXY, hXYi, fun k => ⟨hσ k, hσ0 k, hσ1 k⟩,
    fun k => ⟨hτ k, hτ0 k, hτ1 k⟩, hβb, hXH, hqXb, hqYb⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CircleArcCycle.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualForeign.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}
  {fblBd tgtD tgtDBd : Section34CompactSimplexIndex K 3 → Set E3}
  {tgtA tgtABd : Section34CompactArcIndex K K' → Set E3}
  {tgtP : Section34CompactMarkIndex K K' → Set E3}

theorem Section34CompactCutFrame.vertexBallImage_inter_inter_eq_empty
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    {w₁ w₂ w₃ : Section34CompactVertexIndex K K'} (h₁₂ : w₁ ≠ w₂) (h₁₃ : w₁ ≠ w₃)
    (h₂₃ : w₂ ≠ w₃) :
    section34CompactVertexBallImage src f₁ w₁ ∩ section34CompactVertexBallImage src f₁ w₂ ∩
      section34CompactVertexBallImage src f₁ w₃ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hx
  obtain ⟨e, hxe⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁ h₁₂ hx₁ hx₂
  obtain ⟨a, b, -, habe, -⟩ := hcut.splitDiskImage_eq_inter hf₁ e
  have hw : ∀ w : Section34CompactVertexIndex K K',
      x ∈ section34CompactVertexBallImage src f₁ w → w = a ∨ w = b := fun w hxw =>
    eq_or_eq_of_section34CompactVertexIndex_subset e habe
      (hcut.subset_of_mem_splitDiskImage hf₁ hxe hxw)
  rcases hw w₁ hx₁ with h1 | h1 <;> rcases hw w₂ hx₂ with h2 | h2 <;>
    rcases hw w₃ hx₃ with h3 | h3
  all_goals first
    | exact h₁₂ (h1.trans h2.symm)
    | exact h₁₃ (h1.trans h3.symm)
    | exact h₂₃ (h2.trans h3.symm)

theorem Section34CompactCutFrame.exists_mem_nhds_frontier_subset_residual
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    {t : Section34CompactSimplexIndex K 4} {R W : Set E3} (hR : IsPLBall 3 R)
    (hfr : frontier R ⊆ (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34CompactVertexIndex K K')
      (_ : Section34Incident w.1 t.1), section34CompactVertexBallImage src f₁ w))
    (hDc : ∀ s, IsClosed (tgtD s)) (hW : IsPLBall 3 W)
    (hWt : W ⊆ ⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
      section34CompactVertexBallImage src f₁ w)
    {y : E3} (hyR : y ∈ R) (hyW : y ∈ frontier W)
    (hyV : ∀ w : Section34CompactVertexIndex K K', Section34Incident w.1 t.1 →
      y ∈ section34CompactVertexBallImage src f₁ w → section34CompactVertexBallImage src f₁ w ⊆ W)
    (hyD : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 → y ∉ tgtD s) :
    ∃ U ∈ 𝓝 y, U ∩ frontier W ⊆ R ∧ U \ W ⊆ interior R := by
  obtain ⟨-, hKfin, hK'fin, -⟩ := id hcut
  have _ := finite_section34CompactGraphIndex hK'fin (section34CompactGraphSkeleton K) 1
  have _ := finite_section34CompactSimplexIndex hKfin 3
  have hVc : ∀ u, IsClosed (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isCompact.isClosed
  have hFc : IsClosed ((⋃ (u : Section34CompactVertexIndex K K')
      (_ : y ∉ section34CompactVertexBallImage src f₁ u),
        section34CompactVertexBallImage src f₁ u) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s) :=
    (isClosed_iUnion_of_finite fun u => isClosed_iUnion_of_finite fun _ => hVc u).union
      (isClosed_iUnion_of_finite fun s => isClosed_iUnion_of_finite fun _ => hDc s)
  refine hW.exists_mem_nhds_of_inter_frontier_subset hR hFc.isOpen_compl ?_
    (hint.mono_right (interior_subset.trans hWt)) ?_ hyR hyW
  · rintro z ⟨hzF, hzR⟩
    rcases hfr hzR with hz | hz
    · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz
      by_cases hyu : y ∈ section34CompactVertexBallImage src f₁ u
      · exact hyV u hu hyu hzu
      · exact (hzF (Or.inl (mem_iUnion₂.mpr ⟨u, hyu, hzu⟩))).elim
    · exact (hzF (Or.inr hz)).elim
  · rintro (hy | hy)
    · obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.mp hy
      exact hu hyu
    · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp hy
      exact hyD s hs hys

theorem Section34CompactCutFrame.residual_inter_vertexBallImage_eq_empty
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {h : E3 → E3} {fbl : Section34CompactSimplexIndex K 3 → Set E3}
    (hext : Section34CompactExterior K K' h (section34CompactVertexBallImage src f₁) fbl)
    (hDfbl : ∀ s, tgtD s ⊆ fbl s)
    (hcore : ∀ w : Section34CompactVertexIndex K K',
      h '' (w.1 : Set E3) ⊆ interior (section34CompactVertexBallImage src f₁ w))
    {t : Section34CompactSimplexIndex K 4} {R : Set E3} (hR : IsPLBall 3 R)
    (hfr : frontier R ⊆ (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34CompactVertexIndex K K')
      (_ : Section34Incident w.1 t.1), section34CompactVertexBallImage src f₁ w))
    {w' : Section34CompactVertexIndex K K'} (hw' : ¬ Section34Incident w'.1 t.1) :
    R ∩ section34CompactVertexBallImage src f₁ w' = ∅ := by
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by simp
  have hRc : IsClosed R := hR.isPolyhedron.isClosed
  have hVball : ∀ u, IsPLBall 3 (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isPLBall_three
  obtain ⟨hD1, -, -, -, -, -, -, hD8, -⟩ := hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hnot : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
      ¬ Section34Incident w'.1 s.1 := fun s hs hws =>
    hw' fun z hz => convexHull_min hs (convex_convexHull ℝ _) (hws hz)
  have hDV : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
      ∀ z ∈ section34CompactVertexBallImage src f₁ w', z ∉ tgtD s := by
    intro s hs z hzV hzD
    have h0 : z ∈ tgtD s ∩ section34CompactVertexBallImage src f₁ w' := ⟨hzD, hzV⟩
    rw [hD8 s w' (hnot s hs)] at h0
    exact h0
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp w'.2.2.1
  have hpw : p ∈ (w'.1 : Set E3) := by
    rw [hp]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self p)
  have hyint : h p ∈ interior (section34CompactVertexBallImage src f₁ w') :=
    hcore w' ⟨p, hpw, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : Set E3,
      O = section34CompactTetraObstacle (section34CompactVertexBallImage src f₁) fbl t :=
    ⟨_, rfl⟩
  have hfrO : frontier R ⊆ O := by
    rw [hO]
    intro z hz
    rcases hfr hz with hz | hz
    · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz
      exact Or.inl (mem_iUnion₂.mpr ⟨⟨(t, u), hu⟩, rfl, hzu⟩)
    · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.mp hz
      exact Or.inr (mem_iUnion₂.mpr ⟨s, hs, hDfbl s hzs⟩)
  have hunb : ¬ Bornology.IsBounded (connectedComponentIn Oᶜ (h p)) := by
    rw [hO]
    exact hext t w' hw' (h p) ⟨p, hpw, rfl⟩
  have hyO : h p ∈ Oᶜ := by
    intro hyO
    apply hunb
    rw [connectedComponentIn_eq_empty (F := Oᶜ) fun h' => h' hyO]
    exact Bornology.isBounded_empty
  have hyR : h p ∉ R := by
    rcases subset_interior_or_subset_compl_of_disjoint_frontier hRc
      (isPreconnected_connectedComponentIn (F := Oᶜ) (x := h p))
      (Set.disjoint_left.mpr fun z hz hzR =>
        connectedComponentIn_subset Oᶜ (h p) hz (hfrO hzR)) with hsub | hsub
    · exact absurd (hR.isPolyhedron.isCompact.isBounded.subset
        (hsub.trans interior_subset)) hunb
    · exact hsub (mem_connectedComponentIn hyO)
  have hintV : interior (section34CompactVertexBallImage src f₁ w') ⊆ Rᶜ := by
    have hdisj : Disjoint (interior (section34CompactVertexBallImage src f₁ w'))
        (frontier R) := by
      refine Set.disjoint_left.mpr fun z hz hzR => ?_
      rcases hfr hzR with hz' | hz'
      · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz'
        have hne : w' ≠ u := by
          rintro rfl
          exact hw' hu
        exact Set.disjoint_left.mp (hcut.disjoint_interior_vertexBallImage hf₁ hne) hz hzu
      · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.mp hz'
        exact hDV s hs z (interior_subset hz) hzs
    rcases subset_interior_or_subset_compl_of_disjoint_frontier hRc
      ((hVball w').isConnected_interior_of_finrank hdim).isPreconnected hdisj with hsub | hsub
    · exact absurd (interior_subset (hsub hyint)) hyR
    · exact hsub
  have hRVfr : ∀ z ∈ R, z ∈ section34CompactVertexBallImage src f₁ w' → z ∈ frontier R := by
    intro z hzR hzV
    refine ⟨subset_closure hzR, fun hzi => ?_⟩
    have hzc : z ∈ closure (interior (section34CompactVertexBallImage src f₁ w')) := by
      rw [(hVball w').closure_interior_of_finrank hdim]
      exact hzV
    obtain ⟨q, hqR, hqV⟩ := mem_closure_iff.mp hzc (interior R) isOpen_interior hzi
    exact hintV hqV (interior_subset hqR)
  refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  obtain ⟨hzR, hzV⟩ := hz
  rcases hfr (hRVfr z hzR hzV) with hz' | hz'
  · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz'
    have hne : u ≠ w' := by
      rintro rfl
      exact hw' hu
    have hzfr : z ∈ frontier (section34CompactVertexBallImage src f₁ u) :=
      ⟨subset_closure hzu, fun hzi =>
        Set.disjoint_left.mp (hcut.disjoint_interior_vertexBallImage hf₁ hne) hzi hzV⟩
    obtain ⟨U, hU, -, hUR⟩ := hcut.exists_mem_nhds_frontier_subset_residual hf₁ hR hfr hint hDc
      (hVball u) (subset_iUnion₂_of_subset u hu subset_rfl) hzR hzfr
      (fun v hv hzv => by
        by_cases hvu : v = u
        · subst hvu
          exact subset_rfl
        · have hvw : v ≠ w' := by
            rintro rfl
            exact hw' hv
          have h0 : z ∈ section34CompactVertexBallImage src f₁ v ∩
              section34CompactVertexBallImage src f₁ u ∩
              section34CompactVertexBallImage src f₁ w' := ⟨⟨hzv, hzu⟩, hzV⟩
          rw [hcut.vertexBallImage_inter_inter_eq_empty hf₁ hvu hvw hne] at h0
          exact h0.elim)
      (fun s hs => hDV s hs z hzV)
    have hzc : z ∈ closure (interior (section34CompactVertexBallImage src f₁ w')) := by
      rw [(hVball w').closure_interior_of_finrank hdim]
      exact hzV
    obtain ⟨q, hqU, hqV⟩ := mem_closure_iff_nhds.mp hzc U hU
    have hqu : q ∉ section34CompactVertexBallImage src f₁ u := fun hqu =>
      Set.disjoint_left.mp (hcut.disjoint_interior_vertexBallImage hf₁ hne.symm) hqV hqu
    exact hintV hqV (interior_subset (hUR ⟨hqU, hqu⟩))
  · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.mp hz'
    exact hDV s hs z hzV hzs

theorem Section34CompactCutFrame.residual_inter_splitDiskImage_eq_empty
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    {t : Section34CompactSimplexIndex K 4} {R : Set E3}
    (h7 : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
      R ∩ section34CompactVertexBallImage src f₁ w = ∅)
    {e : Section34CompactEdgeIndex K K'} (he : ¬ Section34Incident e.1 t.1) :
    R ∩ section34CompactSplitDiskImage src f₁ e = ∅ := by
  obtain ⟨a, b, -, habe, hE⟩ := hcut.splitDiskImage_eq_inter hf₁ e
  rw [hE]
  by_cases ha : Section34Incident a.1 t.1
  · by_cases hb : Section34Incident b.1 t.1
    · refine absurd ?_ he
      change (e.1 : Set E3) ⊆ _
      rw [habe]
      exact union_subset ha hb
    · exact subset_eq_empty (inter_subset_inter_right _ inter_subset_right) (h7 b hb)
  · exact subset_eq_empty (inter_subset_inter_right _ inter_subset_left) (h7 a ha)

theorem Section34CompactCutFrame.exists_mem_nhds_sdiff_iUnion_subset_residual
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    {t : Section34CompactSimplexIndex K 4} {R : Set E3} (hR : IsPLBall 3 R)
    (hfr : frontier R ⊆ (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34CompactVertexIndex K K')
      (_ : Section34Incident w.1 t.1), section34CompactVertexBallImage src f₁ w))
    (hDc : ∀ s, IsClosed (tgtD s))
    (h7 : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
      R ∩ section34CompactVertexBallImage src f₁ w = ∅)
    {z : E3} (hzR : z ∈ R)
    (hzfr : z ∈ frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
    (hzD : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 → z ∉ tgtD s) :
    ∃ U ∈ 𝓝 z, U \ ⋃ w, section34CompactVertexBallImage src f₁ w ⊆ interior R := by
  obtain ⟨-, -, hK'fin, -⟩ := id hcut
  have _ := finite_section34CompactGraphIndex hK'fin (section34CompactGraphSkeleton K) 1
  have hVball : ∀ u, IsPLBall 3 (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isPLBall_three
  have hUc : IsClosed (⋃ w, section34CompactVertexBallImage src f₁ w) :=
    isClosed_iUnion_of_finite fun u => (hVball u).isPolyhedron.isClosed
  have hinc : ∀ u, z ∈ section34CompactVertexBallImage src f₁ u → Section34Incident u.1 t.1 := by
    intro u hzu
    by_contra hu
    have h0 : z ∈ R ∩ section34CompactVertexBallImage src f₁ u := ⟨hzR, hzu⟩
    rw [h7 u hu] at h0
    exact h0
  have hfrW : ∀ {W : Set E3}, W ⊆ ⋃ w, section34CompactVertexBallImage src f₁ w → z ∈ W →
      z ∈ frontier W := fun hW hzW => ⟨subset_closure hzW, fun hzi => hzfr.2 (interior_mono hW hzi)⟩
  obtain ⟨u, hzu⟩ := mem_iUnion.mp (hUc.frontier_subset hzfr)
  have hu := hinc u hzu
  by_cases h2 : ∃ u', u' ≠ u ∧ z ∈ section34CompactVertexBallImage src f₁ u'
  · obtain ⟨u', hu'u, hzu'⟩ := h2
    have hu' := hinc u' hzu'
    obtain ⟨e, hze⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁ hu'u.symm hzu hzu'
    have hue := hcut.subset_of_mem_splitDiskImage hf₁ hze hzu
    have hu'e := hcut.subset_of_mem_splitDiskImage hf₁ hze hzu'
    have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hu'u.symm hue hu'e
    obtain ⟨q, hq, -⟩ := (hcut.isPLCellOn_splitDiskImage hf₁ e).exists_isPLHomeomorphOn_stdSimplex
    have hWball : IsPLBall 3 (section34CompactVertexBallImage src f₁ u ∪
        section34CompactVertexBallImage src f₁ u') :=
      isPLBall_union_of_inter_eq_of_subset_frontier (hVball u) (hVball u') ⟨q, hq⟩ hinter
        (hcut.splitDiskImage_subset_frontier hf₁ hu'e)
    have hWU : section34CompactVertexBallImage src f₁ u ∪
        section34CompactVertexBallImage src f₁ u' ⊆ ⋃ w, section34CompactVertexBallImage src f₁ w :=
      union_subset (subset_iUnion _ u) (subset_iUnion _ u')
    obtain ⟨U, hU, -, hUR⟩ := hcut.exists_mem_nhds_frontier_subset_residual hf₁ hR hfr hint hDc
      hWball (union_subset (subset_iUnion₂_of_subset u hu subset_rfl)
        (subset_iUnion₂_of_subset u' hu' subset_rfl)) hzR (hfrW hWU (Or.inl hzu))
      (fun v _ hzv => by
        by_cases hvu : v = u
        · subst hvu
          exact subset_union_left
        · by_cases hvu' : v = u'
          · subst hvu'
            exact subset_union_right
          · have h0 : z ∈ section34CompactVertexBallImage src f₁ v ∩
                section34CompactVertexBallImage src f₁ u ∩
                section34CompactVertexBallImage src f₁ u' := ⟨⟨hzv, hzu⟩, hzu'⟩
            rw [hcut.vertexBallImage_inter_inter_eq_empty hf₁ hvu hvu' hu'u.symm] at h0
            exact h0.elim)
      hzD
    exact ⟨U, hU, fun y hy => hUR ⟨hy.1, fun hyW => hy.2 (hWU hyW)⟩⟩
  · obtain ⟨U, hU, -, hUR⟩ := hcut.exists_mem_nhds_frontier_subset_residual hf₁ hR hfr hint hDc
      (hVball u) (subset_iUnion₂_of_subset u hu subset_rfl) hzR (hfrW (subset_iUnion _ u) hzu)
      (fun v _ hzv => by
        by_cases hvu : v = u
        · subst hvu
          exact subset_rfl
        · exact absurd ⟨v, hvu, hzv⟩ h2)
      hzD
    exact ⟨U, hU, fun y hy => hUR ⟨hy.1, fun hyW => hy.2 (subset_iUnion _ u hyW)⟩⟩

theorem Section34CompactCutFrame.residual_inter_faceDisk_eq_empty
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34CompactSimplexIndex K 4} {R : Set E3} (hR : IsPLBall 3 R)
    (hfr : frontier R ⊆ (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34CompactVertexIndex K K')
      (_ : Section34Incident w.1 t.1), section34CompactVertexBallImage src f₁ w))
    (h7 : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
      R ∩ section34CompactVertexBallImage src f₁ w = ∅)
    {s : Section34CompactSimplexIndex K 3} (hs : ¬ Section34Incident s.1 t.1) :
    R ∩ tgtD s = ∅ := by
  classical
  have hRc : IsClosed R := hR.isPolyhedron.isClosed
  obtain ⟨hD1, -, hD3, hD4, hD5, -⟩ := id hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  obtain ⟨x, hxs, hxt⟩ := not_subset.mp hs
  obtain ⟨y, hys, hyx⟩ := Finset.exists_mem_ne (by rw [s.2.2]; norm_num) x
  have hxyK : ({x, y} : Finset E3) ∈ K.faces :=
    K.down_closed s.2.1 (Finset.insert_subset hxs (Finset.singleton_subset_iff.mpr hys))
      (Finset.insert_nonempty x {y})
  obtain ⟨n, w, e, hn, hw0, -⟩ := hcut.exists_vertexIndex_path hyx.symm hxyK
  have hw0s : Section34Incident (w 0).1 s.1 := by
    change ((w 0).1 : Set E3) ⊆ _
    rw [hw0, Finset.coe_singleton, singleton_subset_iff]
    exact subset_convexHull ℝ _ hxs
  have hw0t : ¬ Section34Incident (w 0).1 t.1 := by
    change ¬ ((w 0).1 : Set E3) ⊆ _
    rw [hw0, Finset.coe_singleton, singleton_subset_iff]
    exact hxt
  obtain ⟨z₀, hz₀⟩ := (hdisk.2.2.2.2.2.1 ⟨(s, w 0), hw0s⟩).nonempty
  rw [← hdisk.faceDisk_inter_vertexBallImage_eq ⟨(s, w 0), hw0s⟩] at hz₀
  have hz₀R : z₀ ∉ R := fun hz₀R => by
    have h0 : z₀ ∈ R ∩ section34CompactVertexBallImage src f₁ (w 0) := ⟨hz₀R, hz₀.2⟩
    rw [h7 (w 0) hw0t] at h0
    exact h0
  obtain ⟨q, hq, hqb⟩ := (hD1 s).exists_isPLHomeomorphOn_stdSimplex
  have hconn : IsConnected (tgtD s \ tgtDBd s) := by
    rw [hqb]
    exact hq.isConnected_sdiff_image_stdSimplexBoundary (n := 1)
  have hcl : closure (tgtD s \ tgtDBd s) = tgtD s := by
    rw [hqb]
    exact hq.closure_sdiff_image_stdSimplexBoundary (n := 1)
  have hDsV : ∀ z ∈ tgtD s \ tgtDBd s, z ∉ ⋃ w, section34CompactVertexBallImage src f₁ w :=
    fun z hz hzV => hz.2 (by rw [← hD3 s]; exact ⟨hz.1, hzV⟩)
  have hdisj : Disjoint (tgtD s \ tgtDBd s) (frontier R) := by
    refine Set.disjoint_left.mpr fun z hz hzR => ?_
    rcases hfr hzR with hz' | hz'
    · obtain ⟨u, -, hzu⟩ := mem_iUnion₂.mp hz'
      exact hDsV z hz (mem_iUnion.mpr ⟨u, hzu⟩)
    · obtain ⟨s', hs', hzs'⟩ := mem_iUnion₂.mp hz'
      have hne : s ≠ s' := by
        rintro rfl
        exact hs hs'
      exact Set.disjoint_left.mp (hD5 s s' hne) hz.1 hzs'
  have hout : tgtD s \ tgtDBd s ⊆ Rᶜ := by
    rcases subset_interior_or_subset_compl_of_disjoint_frontier hRc hconn.isPreconnected hdisj
      with hsub | hsub
    · refine absurd ?_ hz₀R
      have h := closure_mono (hsub.trans interior_subset) (hcl.symm.subset hz₀.1)
      rwa [hRc.closure_eq] at h
    · exact hsub
  refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  obtain ⟨hzR, hzD⟩ := hz
  by_cases hzb : z ∈ tgtDBd s
  · obtain ⟨U, hU, hUR⟩ := hcut.exists_mem_nhds_sdiff_iUnion_subset_residual hf₁ hR hfr hint hDc
      h7 hzR (hD4 s hzb) (fun s' hs' hzs' => by
        have hne : s ≠ s' := by
          rintro rfl
          exact hs hs'
        exact Set.disjoint_left.mp (hD5 s s' hne) hzD hzs')
    have hzc : z ∈ closure (tgtD s \ tgtDBd s) := by
      rw [hcl]
      exact hzD
    obtain ⟨q', hq'U, hq'D⟩ := mem_closure_iff_nhds.mp hzc U hU
    exact hout hq'D (interior_subset (hUR ⟨hq'U, hDsV q' hq'D⟩))
  · exact hout ⟨hzD, hzb⟩ hzR

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualForeign.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualPatch.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section General

variable {X : Type*} [TopologicalSpace X]

theorem subset_or_disjoint_of_isPreconnected_of_locally_subset {A P : Set X}
    (hA : IsPreconnected A) (hP : IsClosed P)
    (hloc : ∀ y ∈ A, y ∈ P → ∃ U ∈ 𝓝 y, U ∩ A ⊆ P) : A ⊆ P ∨ Disjoint A P := by
  have hsep : ∀ y ∈ A, y ∈ P → y ∉ closure (A \ P) := by
    intro y hyA hyP hycl
    obtain ⟨U, hU, hUA⟩ := hloc y hyA hyP
    obtain ⟨z, hzU, hzA, hzP⟩ := mem_closure_iff_nhds.mp hycl U hU
    exact hzP (hUA ⟨hzU, hzA⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hA P (closure (A \ P)) hP
    isClosed_closure (fun y hy => by
      by_cases hyP : y ∈ P
      · exact Or.inl hyP
      · exact Or.inr (subset_closure ⟨hy, hyP⟩))
    (eq_empty_iff_forall_notMem.mpr fun y hy => hsep y hy.1 hy.2.1 hy.2.2) with h | h
  · exact Or.inl h
  · exact Or.inr (Set.disjoint_left.mpr fun y hyA hyP => hsep y hyA hyP (h hyA))

theorem mem_frontier_union_of_notMem {A B : Set X} (hB : IsClosed B) {q : X}
    (hq : q ∈ frontier A) (hqB : q ∉ B) : q ∈ frontier (A ∪ B) := by
  refine ⟨closure_mono subset_union_left hq.1, fun hqi => hq.2 ?_⟩
  refine mem_interior.mpr ⟨interior (A ∪ B) ∩ Bᶜ, fun z hz => ?_,
    isOpen_interior.inter hB.isOpen_compl, ⟨hqi, hqB⟩⟩
  rcases interior_subset hz.1 with h | h
  · exact h
  · exact absurd h hz.2

theorem union_closure_sdiff_eq_of_subset {S T : Set X} (hS : IsClosed S) (hT : T ⊆ S) :
    T ∪ closure (S \ T) = S := by
  refine Subset.antisymm (union_subset hT (closure_minimal sdiff_subset hS)) fun z hz => ?_
  by_cases hzT : z ∈ T
  · exact Or.inl hzT
  · exact Or.inr (subset_closure ⟨hz, hzT⟩)

end General

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}
  {fblBd tgtD tgtDBd : Section34CompactSimplexIndex K 3 → Set E3}
  {tgtA tgtABd : Section34CompactArcIndex K K' → Set E3}
  {tgtP : Section34CompactMarkIndex K K' → Set E3}

theorem residual_inter_vertexBallImage_subset_frontier {t : Section34CompactSimplexIndex K 4}
    {R : Set E3} (hR : IsPLBall 3 R)
    (hint : Disjoint (interior R) (⋃ (w : Section34CompactVertexIndex K K')
      (_ : Section34Incident w.1 t.1), section34CompactVertexBallImage src f₁ w))
    {w : Section34CompactVertexIndex K K'} (hw : Section34Incident w.1 t.1) :
    R ∩ section34CompactVertexBallImage src f₁ w ⊆
      frontier (section34CompactVertexBallImage src f₁ w) := by
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by simp
  rintro z ⟨hzR, hzV⟩
  refine ⟨subset_closure hzV, fun hzi => ?_⟩
  have hzc : z ∈ closure (interior R) := by
    rw [hR.closure_interior_of_finrank hdim]
    exact hzR
  obtain ⟨q, hqV, hqR⟩ := mem_closure_iff.mp hzc _ isOpen_interior hzi
  exact Set.disjoint_left.mp hint hqR (mem_iUnion₂.mpr ⟨w, hw, interior_subset hqV⟩)

theorem Section34CompactCutFrame.residual_inter_splitDiskImage_subset
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    {t : Section34CompactSimplexIndex K 4} {R : Set E3} (hR : IsPLBall 3 R)
    (hint : Disjoint (interior R) (⋃ (w : Section34CompactVertexIndex K K')
      (_ : Section34Incident w.1 t.1), section34CompactVertexBallImage src f₁ w))
    (h7 : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
      R ∩ section34CompactVertexBallImage src f₁ w = ∅)
    (e : Section34CompactEdgeIndex K K') :
    R ∩ section34CompactSplitDiskImage src f₁ e ⊆ section34CompactSplitDiskImage srcBd f₁ e := by
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by simp
  intro y hy
  by_contra hyb
  have hyi := hcut.splitDiskImage_sdiff_subset_interior hf₁ e ⟨hy.2, hyb⟩
  have hyc : y ∈ closure (interior R) := by
    rw [hR.closure_interior_of_finrank hdim]
    exact hy.1
  obtain ⟨q, hqV, hqR⟩ := mem_closure_iff.mp hyc _ isOpen_interior hyi
  obtain ⟨u, hqu⟩ := mem_iUnion.mp (interior_subset hqV)
  by_cases hu : Section34Incident u.1 t.1
  · exact Set.disjoint_left.mp hint hqR (mem_iUnion₂.mpr ⟨u, hu, hqu⟩)
  · have h0 : q ∈ R ∩ section34CompactVertexBallImage src f₁ u := ⟨interior_subset hqR, hqu⟩
    rw [h7 u hu] at h0
    exact h0

theorem Section34CompactFaceDiskFamily.exists_faceArc_runs
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34CompactSimplexIndex K 4} {w : Section34CompactVertexIndex K K'} {m : ℕ}
    {sK : Fin (m + 2) → Section34CompactSimplexIndex K 3}
    {eK : Fin (m + 2) → Section34CompactEdgeIndex K K'}
    (hsK : ∀ k, Section34Incident (sK k).1 t.1) (hwsK : ∀ k, Section34Incident w.1 (sK k).1)
    (hweK : ∀ k, w.1 ⊆ (eK k).1) (heinj : Function.Injective eK)
    (hinc : ∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k)
    (hecomp : ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
      ∃ k, e = eK k) (k : Fin (m + 2)) :
    ∃ ρ : ℝ → E3, IsPLHomeomorphOn ρ (Icc 0 1) (tgtA ⟨(sK k, w), hwsK k⟩) ∧
      tgtD (sK k) ∩ section34CompactSplitDiskImage src f₁ (eK k) = {ρ 1} ∧
      ∀ l, l + 1 = k → tgtD (sK k) ∩ section34CompactSplitDiskImage src f₁ (eK l) = {ρ 0} := by
  obtain ⟨-, -, -, -, -, hA6, -, -, -, -, -, hA12⟩ := id hdisk
  have hEsub : ∀ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 →
      section34CompactSplitDiskImage src f₁ e ⊆ section34CompactVertexBallImage src f₁ w :=
    fun e he => (hcut.splitDiskImage_subset_frontier hf₁ he).trans
      (hcut.isPLCellOn_vertexBallImage hf₁ w).isCompact.isClosed.frontier_subset
  have hrV : tgtA ⟨(sK k, w), hwsK k⟩ =
      tgtD (sK k) ∩ section34CompactVertexBallImage src f₁ w :=
    (hdisk.faceDisk_inter_vertexBallImage_eq ⟨(sK k, w), hwsK k⟩).symm
  obtain ⟨p, hp, -⟩ := hdisk.exists_faceDisk_inter_splitDiskImage_eq_singleton hcut hf₁ (sK k)
    (eK k) ((hinc k k).mpr (Or.inl rfl))
  obtain ⟨q, hq, -⟩ := hdisk.exists_faceDisk_inter_splitDiskImage_eq_singleton hcut hf₁ (sK k)
    (eK (k - 1)) ((hinc k (k - 1)).mpr (Or.inr (sub_add_cancel k 1)))
  have hpred : ∀ l, l + 1 = k → l = k - 1 := fun l hl => by rw [← hl, add_sub_cancel_right]
  have hpD : p ∈ tgtD (sK k) := (hp.symm.subset (mem_singleton p)).1
  have hpE : p ∈ section34CompactSplitDiskImage src f₁ (eK k) :=
    (hp.symm.subset (mem_singleton p)).2
  have hqD : q ∈ tgtD (sK k) := (hq.symm.subset (mem_singleton q)).1
  have hqE : q ∈ section34CompactSplitDiskImage src f₁ (eK (k - 1)) :=
    (hq.symm.subset (mem_singleton q)).2
  have hne : k - 1 ≠ k := fun h => one_ne_zero (sub_eq_self.mp h)
  have hqp : q ≠ p := fun h => Set.disjoint_left.mp
    (hcut.disjoint_splitDiskImage hf₁ (heinj.ne hne)) hqE (by rw [h]; exact hpE)
  have hbd : tgtABd ⟨(sK k, w), hwsK k⟩ = {q, p} := by
    rw [hA12, hrV]
    apply Subset.antisymm
    · rintro z ⟨⟨hzD, hzV⟩, hzE⟩
      obtain ⟨e, hze⟩ := mem_iUnion.mp hzE
      have hwe := hcut.subset_of_mem_splitDiskImage hf₁ hze hzV
      have hse : Section34Incident e.1 (sK k).1 := by
        by_contra hse
        have h0 : z ∈ tgtD (sK k) ∩ section34CompactSplitDiskImage src f₁ e := ⟨hzD, hze⟩
        rw [hdisk.faceDisk_inter_splitDiskImage_eq_empty hcut hf₁ hse] at h0
        exact h0
      have het : Section34Incident e.1 t.1 := fun x hx =>
        convexHull_min (hsK k) (convex_convexHull ℝ _) (hse hx)
      obtain ⟨l, rfl⟩ := hecomp e het hwe
      rcases (hinc k l).mp hse with hl | hl
      · rw [hl] at hze
        exact Or.inr (hp.subset ⟨hzD, hze⟩)
      · rw [hpred l hl] at hze
        exact Or.inl (hq.subset ⟨hzD, hze⟩)
    · rintro z (hz | hz)
      · rw [hz]
        exact ⟨⟨hqD, hEsub (eK (k - 1)) (hweK (k - 1)) hqE⟩, mem_iUnion.mpr ⟨_, hqE⟩⟩
      · rw [mem_singleton_iff.mp hz]
        exact ⟨⟨hpD, hEsub (eK k) (hweK k) hpE⟩, mem_iUnion.mpr ⟨_, hpE⟩⟩
  obtain ⟨γ, hγ, hγb⟩ := (hA6 ⟨(sK k, w), hwsK k⟩).exists_isPLHomeomorphOn_Icc
  rw [hbd] at hγb
  rcases Set.pair_eq_pair_iff.mp hγb with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨γ, hγ, by rw [hp, h1], fun l hl => by rw [hpred l hl, hq, h0]⟩
  · obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ → E3, ρ = fun x => γ (1 - x) := ⟨_, rfl⟩
    have hρ : IsPLHomeomorphOn ρ (Icc 0 1) (tgtA ⟨(sK k, w), hwsK k⟩) := by
      rw [hρdef]
      exact isPLHomeomorphOn_comp_one_sub hγ
    have hρ0 : ρ 0 = γ 1 := by
      rw [hρdef]
      norm_num
    have hρ1 : ρ 1 = γ 0 := by
      rw [hρdef]
      norm_num
    exact ⟨ρ, hρ, by rw [hρ1, hp, h1], fun l hl => by rw [hρ0, hpred l hl, hq, h0]⟩

theorem Section34CompactCutFrame.residual_inter_vertexBallImage_eq_of_sides
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34CompactSimplexIndex K 4} {R : Set E3} (hR : IsPLBall 3 R)
    (hfr : frontier R ⊆ (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34CompactVertexIndex K K')
      (_ : Section34Incident w.1 t.1), section34CompactVertexBallImage src f₁ w))
    (h7 : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
      R ∩ section34CompactVertexBallImage src f₁ w = ∅)
    {w : Section34CompactVertexIndex K K'} (hw : Section34Incident w.1 t.1) {m : ℕ}
    {sK : Fin (m + 2) → Section34CompactSimplexIndex K 3}
    {eK : Fin (m + 2) → Section34CompactEdgeIndex K K'}
    (hwsK : ∀ k, Section34Incident w.1 (sK k).1) (hweK : ∀ k, w.1 ⊆ (eK k).1)
    (heKt : ∀ k, Section34Incident (eK k).1 t.1)
    (hscomp : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
      Section34Incident w.1 s.1 → ∃ k, s = sK k)
    {A B : Set E3} {qA qB : (Fin 3 → ℝ) → E3}
    (hqA : IsPLHomeomorphOn qA (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A)
    (hqB : IsPLHomeomorphOn qB (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B)
    (hAB : A ∪ B ∪ (⋃ k, section34CompactSplitDiskImage src f₁ (eK k)) =
      frontier (section34CompactVertexBallImage src f₁ w))
    (hABi : A ∩ B = ⋃ k, tgtA ⟨(sK k, w), hwsK k⟩)
    (hH : ∀ k, A ∩ section34CompactSplitDiskImage src f₁ (eK k) ∪
      B ∩ section34CompactSplitDiskImage src f₁ (eK k) =
        section34CompactSplitDiskImage srcBd f₁ (eK k))
    (hqBb : qB '' stdSimplexBoundary 2 = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
      ⋃ k, B ∩ section34CompactSplitDiskImage src f₁ (eK k))
    (hAR : A \ qA '' stdSimplexBoundary 2 ⊆ R)
    (hBR : Disjoint (B \ qB '' stdSimplexBoundary 2) R) :
    R ∩ section34CompactVertexBallImage src f₁ w = A ∧
      ∀ k, R ∩ section34CompactSplitDiskImage src f₁ (eK k) =
        A ∩ section34CompactSplitDiskImage src f₁ (eK k) := by
  have hRc : IsClosed R := hR.isPolyhedron.isClosed
  have hVball : ∀ u, IsPLBall 3 (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isPLBall_three
  have hVc : ∀ u, IsClosed (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hVball u).isPolyhedron.isClosed
  obtain ⟨hD1, -⟩ := id hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hAR' : A ⊆ R := fun z hz => closure_minimal hAR hRc
    ((hqA.closure_sdiff_image_stdSimplexBoundary (n := 1)).symm.subset hz)
  have hAS : A ⊆ frontier (section34CompactVertexBallImage src f₁ w) := fun z hz =>
    hAB.subset (Or.inl (Or.inl hz))
  have hBS : B ⊆ frontier (section34CompactVertexBallImage src f₁ w) := fun z hz =>
    hAB.subset (Or.inl (Or.inr hz))
  have hArun : ∀ k, tgtA ⟨(sK k, w), hwsK k⟩ ⊆ A := fun k z hz =>
    (hABi.symm.subset (mem_iUnion.mpr ⟨k, hz⟩)).1
  have hBEA : ∀ k, ∀ y ∈ R, y ∈ B ∩ section34CompactSplitDiskImage src f₁ (eK k) → y ∈ A := by
    intro k y hyR hyBE
    by_contra hyA
    obtain ⟨a, b, hab, habe, -⟩ := hcut.splitDiskImage_eq_inter hf₁ (eK k)
    have hae : a.1 ⊆ (eK k).1 := by
      have h : (a.1 : Set E3) ⊆ (eK k).1 := by
        rw [habe]
        exact subset_union_left
      exact Finset.coe_subset.mp h
    have hbe : b.1 ⊆ (eK k).1 := by
      have h : (b.1 : Set E3) ⊆ (eK k).1 := by
        rw [habe]
        exact subset_union_right
      exact Finset.coe_subset.mp h
    obtain ⟨w', hww', hw'e⟩ : ∃ w' : Section34CompactVertexIndex K K', w ≠ w' ∧
        w'.1 ⊆ (eK k).1 := by
      rcases eq_or_eq_of_section34CompactVertexIndex_subset (eK k) habe (hweK k) with h | h
      · exact ⟨b, by rw [h]; exact hab, hbe⟩
      · exact ⟨a, by rw [h]; exact hab.symm, hae⟩
    have hw't : Section34Incident w'.1 t.1 := fun z hz => heKt k (hw'e hz)
    have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww' (hweK k) hw'e
    obtain ⟨qE, hqE, -⟩ :=
      (hcut.isPLCellOn_splitDiskImage hf₁ (eK k)).exists_isPLHomeomorphOn_stdSimplex
    have hW := isPLBall_union_of_inter_eq_of_subset_frontier (hVball w) (hVball w') ⟨qE, hqE⟩
      hinter (hcut.splitDiskImage_subset_frontier hf₁ hw'e)
    have hyEb := hcut.residual_inter_splitDiskImage_subset hf₁ hR hint h7 (eK k) ⟨hyR, hyBE.2⟩
    have hyW : y ∈ frontier (section34CompactVertexBallImage src f₁ w ∪
        section34CompactVertexBallImage src f₁ w') :=
      boundary_subset_frontier_union_of_inter_eq (hVball w) (hVball w')
        (hcut.isPLCellOn_splitDiskImage hf₁ (eK k)) hinter
        (hcut.splitDiskImage_subset_frontier hf₁ (hweK k)) hyEb
    have hyww' : y ∈ section34CompactVertexBallImage src f₁ w ∩
        section34CompactVertexBallImage src f₁ w' := by
      rw [hinter]
      exact hyBE.2
    obtain ⟨U, hU, hUR, -⟩ := hcut.exists_mem_nhds_frontier_subset_residual hf₁ hR hfr hint hDc
      hW (union_subset (subset_iUnion₂_of_subset w hw subset_rfl)
        (subset_iUnion₂_of_subset w' hw't subset_rfl)) hyR hyW
      (fun u _ hyu => by
        by_cases huw : u = w
        · rw [huw]
          exact subset_union_left
        · by_cases huw' : u = w'
          · rw [huw']
            exact subset_union_right
          · have h0 : y ∈ section34CompactVertexBallImage src f₁ u ∩
                section34CompactVertexBallImage src f₁ w ∩
                section34CompactVertexBallImage src f₁ w' := ⟨⟨hyu, hyww'.1⟩, hyww'.2⟩
            rw [hcut.vertexBallImage_inter_inter_eq_empty hf₁ huw huw' hww'] at h0
            exact h0.elim)
      (fun s hs hys => by
        have hse : Section34Incident (eK k).1 s.1 := by
          by_contra hse
          have h0 : y ∈ tgtD s ∩ section34CompactSplitDiskImage src f₁ (eK k) := ⟨hys, hyBE.2⟩
          rw [hdisk.faceDisk_inter_splitDiskImage_eq_empty hcut hf₁ hse] at h0
          exact h0
        have hws : Section34Incident w.1 s.1 := fun z hz => hse (hweK k hz)
        obtain ⟨j, rfl⟩ := hscomp s hs hws
        exact hyA (hArun j ((hdisk.faceDisk_inter_vertexBallImage_eq ⟨(sK j, w), hwsK j⟩).subset
          ⟨hys, hyww'.1⟩)))
    have hyB : y ∈ closure (B \ qB '' stdSimplexBoundary 2) := by
      rw [hqB.closure_sdiff_image_stdSimplexBoundary (n := 1)]
      exact hyBE.1
    obtain ⟨q, hqU, hqB'⟩ := mem_closure_iff_nhds.mp hyB U hU
    have hqS : q ∈ frontier (section34CompactVertexBallImage src f₁ w) := hBS hqB'.1
    have hqw' : q ∉ section34CompactVertexBallImage src f₁ w' := fun hq => hqB'.2 (by
      rw [hqBb]
      refine Or.inr (mem_iUnion.mpr ⟨k, hqB'.1, ?_⟩)
      rw [← hinter]
      exact ⟨(hVc w).frontier_subset hqS, hq⟩)
    exact Set.disjoint_left.mp hBR hqB'
      (hUR ⟨hqU, mem_frontier_union_of_notMem (hVc w') hqS hqw'⟩)
  have hRE : ∀ k, R ∩ section34CompactSplitDiskImage src f₁ (eK k) =
      A ∩ section34CompactSplitDiskImage src f₁ (eK k) := by
    intro k
    apply Subset.antisymm
    · intro y hy
      have hyEb := hcut.residual_inter_splitDiskImage_subset hf₁ hR hint h7 (eK k) hy
      rw [← hH k] at hyEb
      rcases hyEb with hyA | hyB
      · exact hyA
      · exact ⟨hBEA k y hy.1 hyB, hy.2⟩
    · exact fun y hy => ⟨hAR' hy.1, hy.2⟩
  refine ⟨Subset.antisymm ?_ fun y hy => ⟨hAR' hy, (hVc w).frontier_subset (hAS hy)⟩, hRE⟩
  intro y hy
  have hyS := residual_inter_vertexBallImage_subset_frontier hR hint hw hy
  rw [← hAB] at hyS
  rcases hyS with (hyA | hyB) | hyE
  · exact hyA
  · by_cases hyb : y ∈ qB '' stdSimplexBoundary 2
    · rw [hqBb] at hyb
      rcases hyb with hyr | hyBE
      · rw [← hABi] at hyr
        exact hyr.1
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hyBE
        exact hBEA k y hy.1 hk
    · exact absurd hy.1 (Set.disjoint_left.mp hBR ⟨hyB, hyb⟩)
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hyE
    have h0 : y ∈ R ∩ section34CompactSplitDiskImage src f₁ (eK k) := ⟨hy.1, hk⟩
    rw [hRE k] at h0
    exact h0.1

theorem Section34CompactCutFrame.residual_sides
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34CompactSimplexIndex K 4} {R : Set E3} (hR : IsPLBall 3 R)
    (hDR : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
      tgtD s ⊆ frontier R)
    (hfr : frontier R ⊆ (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34CompactVertexIndex K K')
      (_ : Section34Incident w.1 t.1), section34CompactVertexBallImage src f₁ w))
    (hio : ∀ a : Section34CompactArcIndex K K', Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34CompactEdgeIndex K K', y ∉ section34CompactSplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∈ R ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∉ R)
    (h7 : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
      R ∩ section34CompactVertexBallImage src f₁ w = ∅)
    {w : Section34CompactVertexIndex K K'} {m : ℕ}
    {sK : Fin (m + 2) → Section34CompactSimplexIndex K 3}
    {eK : Fin (m + 2) → Section34CompactEdgeIndex K K'}
    (hsK : ∀ k, Section34Incident (sK k).1 t.1) (hwsK : ∀ k, Section34Incident w.1 (sK k).1)
    (hsinj : Function.Injective sK)
    (hscomp : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
      Section34Incident w.1 s.1 → ∃ k, s = sK k)
    (hecomp : ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
      ∃ k, e = eK k)
    {X Y : Set E3} {qX qY : (Fin 3 → ℝ) → E3}
    (hqX : IsPLHomeomorphOn qX (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) X)
    (hqY : IsPLHomeomorphOn qY (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Y)
    (hXY : X ∪ Y ∪ (⋃ k, section34CompactSplitDiskImage src f₁ (eK k)) =
      frontier (section34CompactVertexBallImage src f₁ w))
    (hqXb : qX '' stdSimplexBoundary 2 = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
      ⋃ k, X ∩ section34CompactSplitDiskImage src f₁ (eK k))
    (hqYb : qY '' stdSimplexBoundary 2 = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
      ⋃ k, Y ∩ section34CompactSplitDiskImage src f₁ (eK k)) :
    (X \ qX '' stdSimplexBoundary 2 ⊆ R ∧ Disjoint (Y \ qY '' stdSimplexBoundary 2) R) ∨
      (Y \ qY '' stdSimplexBoundary 2 ⊆ R ∧ Disjoint (X \ qX '' stdSimplexBoundary 2) R) := by
  have hw : Section34Incident w.1 t.1 := fun z hz =>
    convexHull_min (hsK 0) (convex_convexHull ℝ _) (hwsK 0 hz)
  have hRc : IsClosed R := hR.isPolyhedron.isClosed
  have hVc : ∀ u, IsClosed (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isCompact.isClosed
  have hEc : ∀ e, IsClosed (section34CompactSplitDiskImage src f₁ e) := fun e =>
    (hcut.isPLCellOn_splitDiskImage hf₁ e).isCompact.isClosed
  obtain ⟨hD1, -, -, -, hD5, hA6, -, hD8, -⟩ := id hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hAc : ∀ a, IsClosed (tgtA a) := fun a => (hA6 a).isCompact.isClosed
  have hrD : ∀ k, tgtA ⟨(sK k, w), hwsK k⟩ ⊆ tgtD (sK k) := fun k z hz =>
    ((hdisk.faceDisk_inter_vertexBallImage_eq ⟨(sK k, w), hwsK k⟩).symm.subset hz).1
  have hgen : ∀ (Z : Set E3) (qZ : (Fin 3 → ℝ) → E3),
      Z ⊆ frontier (section34CompactVertexBallImage src f₁ w) →
      qZ '' stdSimplexBoundary 2 = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
        ⋃ k, Z ∩ section34CompactSplitDiskImage src f₁ (eK k) →
      ∀ y ∈ Z \ qZ '' stdSimplexBoundary 2, y ∈ R →
        ∃ U ∈ 𝓝 y, U ∩ (Z \ qZ '' stdSimplexBoundary 2) ⊆ R := by
    intro Z qZ hZS hqZb y hy hyR
    have hyS := hZS hy.1
    have hyV := (hVc w).frontier_subset hyS
    obtain ⟨U, hU, hUR, -⟩ := hcut.exists_mem_nhds_frontier_subset_residual hf₁ hR hfr hint hDc
      ((hcut.isPLCellOn_vertexBallImage hf₁ w).isPLBall_three)
      (subset_iUnion₂_of_subset w hw subset_rfl) hyR hyS
      (fun u _ hyu => by
        by_cases huw : u = w
        · exact (congrArg (section34CompactVertexBallImage src f₁) huw).subset
        · exfalso
          obtain ⟨e, hye⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁ huw hyu hyV
          have hwe := hcut.subset_of_mem_splitDiskImage hf₁ hye hyV
          by_cases het : Section34Incident e.1 t.1
          · obtain ⟨l, rfl⟩ := hecomp e het hwe
            exact hy.2 (by
              rw [hqZb]
              exact Or.inr (mem_iUnion.mpr ⟨l, hy.1, hye⟩))
          · have h0 : y ∈ R ∩ section34CompactSplitDiskImage src f₁ e := ⟨hyR, hye⟩
            rw [hcut.residual_inter_splitDiskImage_eq_empty hf₁ h7 het] at h0
            exact h0)
      (fun s hs hys => by
        have hws : Section34Incident w.1 s.1 := by
          by_contra hws
          have h0 : y ∈ tgtD s ∩ section34CompactVertexBallImage src f₁ w := ⟨hys, hyV⟩
          rw [hD8 s w hws] at h0
          exact h0
        obtain ⟨j, rfl⟩ := hscomp s hs hws
        exact hy.2 (by
          rw [hqZb]
          exact Or.inl (mem_iUnion.mpr ⟨j, (hdisk.faceDisk_inter_vertexBallImage_eq
            ⟨(sK j, w), hwsK j⟩).subset ⟨hys, hyV⟩⟩)))
    exact ⟨U, hU, fun z hz => hUR ⟨hz.1, hZS hz.2.1⟩⟩
  have hXS : X ⊆ frontier (section34CompactVertexBallImage src f₁ w) := fun z hz =>
    hXY.subset (Or.inl (Or.inl hz))
  have hYS : Y ⊆ frontier (section34CompactVertexBallImage src f₁ w) := fun z hz =>
    hXY.subset (Or.inl (Or.inr hz))
  have hXo : X \ qX '' stdSimplexBoundary 2 ⊆ R ∨
      Disjoint (X \ qX '' stdSimplexBoundary 2) R :=
    subset_or_disjoint_of_isPreconnected_of_locally_subset
      (hqX.isConnected_sdiff_image_stdSimplexBoundary (n := 1)).isPreconnected hRc
      (hgen X qX hXS hqXb)
  have hYo : Y \ qY '' stdSimplexBoundary 2 ⊆ R ∨
      Disjoint (Y \ qY '' stdSimplexBoundary 2) R :=
    subset_or_disjoint_of_isPreconnected_of_locally_subset
      (hqY.isConnected_sdiff_image_stdSimplexBoundary (n := 1)).isPreconnected hRc
      (hgen Y qY hYS hqYb)
  obtain ⟨y₀, hy₀A, hy₀E⟩ := hdisk.exists_mem_faceArc_notMem_splitDiskImage ⟨(sK 0, w), hwsK 0⟩
  have hFc : IsClosed ((⋃ k, section34CompactSplitDiskImage src f₁ (eK k)) ∪
      ⋃ (k : Fin (m + 2)) (_ : k ≠ 0), tgtA ⟨(sK k, w), hwsK k⟩) :=
    (isClosed_iUnion_of_finite fun k => hEc (eK k)).union
      (isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => hAc _)
  have hy₀F : y₀ ∉ (⋃ k, section34CompactSplitDiskImage src f₁ (eK k)) ∪
      ⋃ (k : Fin (m + 2)) (_ : k ≠ 0), tgtA ⟨(sK k, w), hwsK k⟩ := by
    rintro (hy | hy)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      exact hy₀E (eK k) hk
    · obtain ⟨k, hk0, hk⟩ := mem_iUnion₂.mp hy
      exact Set.disjoint_left.mp (hD5 (sK 0) (sK k) (hsinj.ne (Ne.symm hk0))) (hrD 0 hy₀A)
        (hrD k hk)
  obtain ⟨⟨z, hzU, hzS, hzR, hzD⟩, z', hz'U, hz'S, hz'R⟩ :=
    hio ⟨(sK 0, w), hwsK 0⟩ (hsK 0) y₀ hy₀A hy₀E _ (hFc.isOpen_compl.mem_nhds hy₀F)
  have hclass : ∀ x ∈ ((⋃ k, section34CompactSplitDiskImage src f₁ (eK k)) ∪
      ⋃ (k : Fin (m + 2)) (_ : k ≠ 0), tgtA ⟨(sK k, w), hwsK k⟩)ᶜ,
      x ∈ frontier (section34CompactVertexBallImage src f₁ w) → x ∉ tgtD (sK 0) →
      x ∈ X \ qX '' stdSimplexBoundary 2 ∨ x ∈ Y \ qY '' stdSimplexBoundary 2 := by
    intro x hxF hxS hxD
    have hxE : ∀ k, x ∉ section34CompactSplitDiskImage src f₁ (eK k) := fun k hk =>
      hxF (Or.inl (mem_iUnion.mpr ⟨k, hk⟩))
    have hxr : ∀ k, x ∉ tgtA ⟨(sK k, w), hwsK k⟩ := fun k hk => by
      by_cases hk0 : k = 0
      · subst hk0
        exact hxD (hrD 0 hk)
      · exact hxF (Or.inr (mem_iUnion₂.mpr ⟨k, hk0, hk⟩))
    rw [← hXY] at hxS
    rcases hxS with (hxX | hxY) | hxE'
    · refine Or.inl ⟨hxX, fun hb => ?_⟩
      rw [hqXb] at hb
      rcases hb with hb | hb
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hb
        exact hxr k hk
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hb
        exact hxE k hk.2
    · refine Or.inr ⟨hxY, fun hb => ?_⟩
      rw [hqYb] at hb
      rcases hb with hb | hb
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hb
        exact hxr k hk
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hb
        exact hxE k hk.2
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hxE'
      exact absurd hk (hxE k)
  have hz'D : z' ∉ tgtD (sK 0) := fun h =>
    hz'R (hRc.frontier_subset (hDR (sK 0) (hsK 0) h))
  rcases hclass z hzU hzS hzD with hzX | hzY
  · rcases hXo with hXR | hXR
    · rcases hclass z' hz'U hz'S hz'D with hz'X | hz'Y
      · exact absurd (hXR hz'X) hz'R
      · rcases hYo with hYR | hYR
        · exact absurd (hYR hz'Y) hz'R
        · exact Or.inl ⟨hXR, hYR⟩
    · exact absurd hzR (Set.disjoint_left.mp hXR hzX)
  · rcases hYo with hYR | hYR
    · rcases hclass z' hz'U hz'S hz'D with hz'X | hz'Y
      · rcases hXo with hXR | hXR
        · exact absurd (hXR hz'X) hz'R
        · exact Or.inr ⟨hYR, hXR⟩
      · exact absurd (hYR hz'Y) hz'R
    · exact absurd hzR (Set.disjoint_left.mp hYR hzY)

theorem Section34CompactCutFrame.exists_residualPatch
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34CompactSimplexIndex K 4} {R : Set E3} (hR : IsPLBall 3 R)
    (hDR : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
      tgtD s ⊆ frontier R)
    (hfr : frontier R ⊆ (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34CompactVertexIndex K K')
      (_ : Section34Incident w.1 t.1), section34CompactVertexBallImage src f₁ w))
    (hio : ∀ a : Section34CompactArcIndex K K', Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34CompactEdgeIndex K K', y ∉ section34CompactSplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∈ R ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∉ R)
    (h7 : ∀ w : Section34CompactVertexIndex K K', ¬ Section34Incident w.1 t.1 →
      R ∩ section34CompactVertexBallImage src f₁ w = ∅)
    {w : Section34CompactVertexIndex K K'} {m : ℕ}
    {sK : Fin (m + 2) → Section34CompactSimplexIndex K 3}
    {eK : Fin (m + 2) → Section34CompactEdgeIndex K K'}
    (hsK : ∀ k, Section34Incident (sK k).1 t.1) (hwsK : ∀ k, Section34Incident w.1 (sK k).1)
    (hweK : ∀ k, w.1 ⊆ (eK k).1) (hsinj : Function.Injective sK)
    (heinj : Function.Injective eK)
    (hinc : ∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k)
    (hscomp : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident s.1 t.1 →
      Section34Incident w.1 s.1 → ∃ k, s = sK k)
    (hecomp : ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 t.1 → w.1 ⊆ e.1 →
      ∃ k, e = eK k) :
    (∃ q : (Fin 3 → ℝ) → E3, IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        (R ∩ section34CompactVertexBallImage src f₁ w) ∧
      q '' stdSimplexBoundary 2 = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
        ⋃ k, R ∩ section34CompactSplitDiskImage src f₁ (eK k)) ∧
    ∀ k, ∃ γ : ℝ → E3,
      IsPLHomeomorphOn γ (Icc 0 1) (R ∩ section34CompactSplitDiskImage src f₁ (eK k)) ∧
      tgtD (sK k) ∩ section34CompactSplitDiskImage src f₁ (eK k) = {γ 0} ∧
      tgtD (sK (k + 1)) ∩ section34CompactSplitDiskImage src f₁ (eK k) = {γ 1} := by
  have hw : Section34Incident w.1 t.1 := fun z hz =>
    convexHull_min (hsK 0) (convex_convexHull ℝ _) (hwsK 0 hz)
  have heKt : ∀ k, Section34Incident (eK k).1 t.1 := fun k z hz =>
    convexHull_min (hsK k) (convex_convexHull ℝ _) (((hinc k k).mpr (Or.inl rfl)) hz)
  have hVball : ∀ u, IsPLBall 3 (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isPLBall_three
  have hVc : ∀ u, IsClosed (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hVball u).isPolyhedron.isClosed
  obtain ⟨-, -, -, hD4, hD5, -, hA7, -⟩ := id hdisk
  have hEsub : ∀ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 →
      section34CompactSplitDiskImage src f₁ e ⊆ section34CompactVertexBallImage src f₁ w :=
    fun e he => (hcut.splitDiskImage_subset_frontier hf₁ he).trans (hVc w).frontier_subset
  have hrV : ∀ k, tgtA ⟨(sK k, w), hwsK k⟩ =
      tgtD (sK k) ∩ section34CompactVertexBallImage src f₁ w := fun k =>
    (hdisk.faceDisk_inter_vertexBallImage_eq ⟨(sK k, w), hwsK k⟩).symm
  have hrD : ∀ k, tgtA ⟨(sK k, w), hwsK k⟩ ⊆ tgtD (sK k) := fun k z hz => ((hrV k).subset hz).1
  choose ρ hρ hρ1 hρ0 using
    hdisk.exists_faceArc_runs hcut hf₁ hsK hwsK hweK heinj hinc hecomp
  choose rH hrH hrHb using fun k =>
    (hcut.isPLCellOn_splitDiskImage hf₁ (eK k)).exists_isPLHomeomorphOn_stdSimplex
  have hmarkb : ∀ k l, ∀ x, tgtD (sK k) ∩ section34CompactSplitDiskImage src f₁ (eK l) = {x} →
      x ∈ rH l '' stdSimplexBoundary 2 := by
    intro k l x hx
    have h := hdisk.faceDisk_inter_splitDiskImage_subset hcut hf₁ (sK k) (eK l)
      (hx.symm.subset (mem_singleton x))
    rw [← hrHb l]
    exact h.2
  have hrB : ∀ k, tgtA ⟨(sK k, w), hwsK k⟩ ⊆
      frontier (section34CompactVertexBallImage src f₁ w) := by
    intro k z hz
    have hz' : z ∈ tgtDBd (sK k) ∩ section34CompactVertexBallImage src f₁ w :=
      (hA7 ⟨(sK k, w), hwsK k⟩).symm.subset hz
    exact ⟨subset_closure hz'.2, fun hzi =>
      (hD4 (sK k) hz'.1).2 (interior_mono (subset_iUnion _ w) hzi)⟩
  have hout : ∀ k, tgtA ⟨(sK k, w), hwsK k⟩ ∩ section34CompactSplitDiskImage src f₁ (eK k) =
      {ρ k 1} := fun k => by
    rw [hrV k, inter_assoc, inter_eq_right.mpr (hEsub _ (hweK k)), hρ1 k]
  have hin : ∀ k, tgtA ⟨(sK (k + 1), w), hwsK (k + 1)⟩ ∩
      section34CompactSplitDiskImage src f₁ (eK k) = {ρ (k + 1) 0} := fun k => by
    rw [hrV (k + 1), inter_assoc, inter_eq_right.mpr (hEsub _ (hweK k)), hρ0 (k + 1) k rfl]
  have hfar : ∀ k l, l ≠ k → l + 1 ≠ k →
      tgtA ⟨(sK k, w), hwsK k⟩ ∩ section34CompactSplitDiskImage src f₁ (eK l) = ∅ :=
    fun k l hlk hlk' => by
      rw [hrV k, inter_assoc, inter_eq_right.mpr (hEsub _ (hweK l)),
        hdisk.faceDisk_inter_splitDiskImage_eq_empty hcut hf₁
          (fun h => ((hinc k l).mp h).elim hlk hlk')]
  obtain ⟨X, Y, qX, qY, β, σ, τ, hqX, hqY, hXY, hXYi, hσ, hτ, hβb, hXH, hqXb, hqYb⟩ :=
    exists_split_of_runs (hVball w) (H := fun k => section34CompactSplitDiskImage src f₁ (eK k))
      (r := fun k => tgtA ⟨(sK k, w), hwsK k⟩) hrH
      (fun k => hcut.splitDiskImage_subset_frontier hf₁ (hweK k))
      (fun k l hkl => hcut.disjoint_splitDiskImage hf₁ (heinj.ne hkl)) hρ hrB
      (fun k l hkl => (hD5 _ _ (hsinj.ne hkl)).mono (hrD k) (hrD l)) hout hin hfar
      (fun k => hmarkb k k _ (hρ1 k)) (fun k => hmarkb (k + 1) k _ (hρ0 (k + 1) k rfl))
  have hXY' : X ∪ Y ∪ (⋃ k, section34CompactSplitDiskImage src f₁ (eK k)) =
      frontier (section34CompactVertexBallImage src f₁ w) := hXY
  have hXYi' : X ∩ Y = ⋃ k, tgtA ⟨(sK k, w), hwsK k⟩ := hXYi
  have hXH' : ∀ k, (X ∩ section34CompactSplitDiskImage src f₁ (eK k) = β k ∧
      Y ∩ section34CompactSplitDiskImage src f₁ (eK k) =
        closure (rH k '' stdSimplexBoundary 2 \ β k)) ∨
      (X ∩ section34CompactSplitDiskImage src f₁ (eK k) =
        closure (rH k '' stdSimplexBoundary 2 \ β k) ∧
        Y ∩ section34CompactSplitDiskImage src f₁ (eK k) = β k) := hXH
  have hqXb' : qX '' stdSimplexBoundary 2 = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
      ⋃ k, X ∩ section34CompactSplitDiskImage src f₁ (eK k) := hqXb
  have hqYb' : qY '' stdSimplexBoundary 2 = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
      ⋃ k, Y ∩ section34CompactSplitDiskImage src f₁ (eK k) := hqYb
  have hHk : ∀ k, X ∩ section34CompactSplitDiskImage src f₁ (eK k) ∪
      Y ∩ section34CompactSplitDiskImage src f₁ (eK k) =
        section34CompactSplitDiskImage srcBd f₁ (eK k) := fun k => by
    have hcl : IsClosed (rH k '' stdSimplexBoundary 2) :=
      ((hrH k).isPLSphere_image_stdSimplexBoundary (n := 1)).isPolyhedron.isClosed
    rw [hrHb k]
    rcases hXH' k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact union_closure_sdiff_eq_of_subset hcl (hβb k)
    · rw [h1, h2, union_comm]
      exact union_closure_sdiff_eq_of_subset hcl (hβb k)
  have hkey : ∃ (A : Set E3) (qA : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn qA (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A ∧
      qA '' stdSimplexBoundary 2 = (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
        ⋃ k, A ∩ section34CompactSplitDiskImage src f₁ (eK k) ∧
      R ∩ section34CompactVertexBallImage src f₁ w = A ∧
      (∀ k, R ∩ section34CompactSplitDiskImage src f₁ (eK k) =
        A ∩ section34CompactSplitDiskImage src f₁ (eK k)) ∧
      ∀ k, A ∩ section34CompactSplitDiskImage src f₁ (eK k) = β k ∨
        A ∩ section34CompactSplitDiskImage src f₁ (eK k) =
          closure (rH k '' stdSimplexBoundary 2 \ β k) := by
    rcases hcut.residual_sides hf₁ hdisk hR hDR hfr hint hio h7 hsK hwsK hsinj hscomp hecomp
      hqX hqY hXY' hqXb' hqYb' with ⟨hXR, hYR⟩ | ⟨hYR, hXR⟩
    · obtain ⟨hRV, hRE⟩ := hcut.residual_inter_vertexBallImage_eq_of_sides hf₁ hdisk hR hfr
        hint h7 hw hwsK hweK heKt hscomp hqX hqY hXY' hXYi' hHk hqYb' hXR hYR
      refine ⟨X, qX, hqX, hqXb', hRV, hRE, fun k => ?_⟩
      rcases hXH' k with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · have hYX : Y ∪ X ∪ (⋃ k, section34CompactSplitDiskImage src f₁ (eK k)) =
          frontier (section34CompactVertexBallImage src f₁ w) := by
        rw [union_comm Y X]
        exact hXY'
      have hYXi : Y ∩ X = ⋃ k, tgtA ⟨(sK k, w), hwsK k⟩ := by
        rw [inter_comm]
        exact hXYi'
      have hHk' : ∀ k, Y ∩ section34CompactSplitDiskImage src f₁ (eK k) ∪
          X ∩ section34CompactSplitDiskImage src f₁ (eK k) =
            section34CompactSplitDiskImage srcBd f₁ (eK k) := fun k => by
        rw [union_comm]
        exact hHk k
      obtain ⟨hRV, hRE⟩ := hcut.residual_inter_vertexBallImage_eq_of_sides hf₁ hdisk hR hfr
        hint h7 hw hwsK hweK heKt hscomp hqY hqX hYX hYXi hHk' hqXb' hYR hXR
      refine ⟨Y, qY, hqY, hqYb', hRV, hRE, fun k => ?_⟩
      rcases hXH' k with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2
  obtain ⟨A, qA, hqA, hqAb, hRV, hRE, hAE⟩ := hkey
  refine ⟨⟨qA, by rw [hRV]; exact hqA, ?_⟩, fun k => ?_⟩
  · rw [hqAb]
    congr 1
    exact iUnion_congr fun k => (hRE k).symm
  · have harc : ∃ γ : ℝ → E3,
        IsPLHomeomorphOn γ (Icc 0 1) (A ∩ section34CompactSplitDiskImage src f₁ (eK k)) ∧
        γ 0 = ρ k 1 ∧ γ 1 = ρ (k + 1) 0 := by
      rcases hAE k with h | h
      · rw [h]
        exact ⟨σ k, hσ k⟩
      · rw [h]
        exact ⟨τ k, hτ k⟩
    obtain ⟨γ, hγ, hγ0, hγ1⟩ := harc
    refine ⟨γ, by rw [hRE k]; exact hγ, by rw [hγ0]; exact hρ1 k, ?_⟩
    rw [hγ1]
    exact hρ0 (k + 1) k rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualPatch.lean ======
