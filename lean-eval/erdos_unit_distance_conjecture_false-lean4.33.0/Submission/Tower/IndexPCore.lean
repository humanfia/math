import Submission.Tower.GeneratorRankQuotientBound

/-!
# The intersection of the open normal index-`p` subgroups

For a finitely generated pro-`p` group, killing elements in this core does
not decrease generator rank.  Only the defining intersection property is
used; no identification with Mathlib's abstract Frattini subgroup is needed.
-/

set_option linter.style.haveILetI false

namespace Submission.Tower

open Subgroup

/-- Open normal subgroups of index `p`, bundled as a finite-stage index
type. -/
def IndexPOpenNormalSubgroup
    (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Type :=
  {H : Subgroup G // H.Normal ∧ IsOpen (H : Set G) ∧ H.index = p}

/-- The intersection of all open normal subgroups of index `p`. -/
def indexPCore
    (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Subgroup G :=
  ⨅ H : IndexPOpenNormalSubgroup p G, H.1

instance indexPCore_normal
    (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] :
    (indexPCore p G).Normal :=
  Subgroup.normal_iInf_normal (fun H : IndexPOpenNormalSubgroup p G => H.2.1)

/-- The core is contained in each open normal index-`p` subgroup. -/
theorem indexPCore_le
    (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    (H : Subgroup G) (hHnormal : H.Normal) (hHopen : IsOpen (H : Set G))
    (hHindex : H.index = p) :
    indexPCore p G ≤ H := by
  exact iInf_le_of_le
    (⟨H, hHnormal, hHopen, hHindex⟩ : IndexPOpenNormalSubgroup p G) le_rfl

/-- A finite intersection of open normal index-`p` subgroups is open. -/
theorem indexPCore_isOpen
    (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [Finite (IndexPOpenNormalSubgroup p G)] :
    IsOpen (indexPCore p G : Set G) := by
  rw [indexPCore, Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite (fun H => H.2.2.1)

/-- Quotienting by the closed normal closure of elements in the index-`p`
core preserves generator rank. -/
theorem generatorRank_quotient_eq_of_range_mem_indexPCore
    (p : ℕ) [Fact p.Prime]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup p G)
    {k : ℕ} (g : Fin k → G)
    (hg : ∀ i, g i ∈ indexPCore p G) :
    generatorRank (G ⧸ closedNormalClosureRange g) = generatorRank G := by
  classical
  let Q : ProPQuotient p G := proPQuotientOfElements G p hG g
  have hQ : IsFinitelyGeneratedProPGroup p Q.Q := Q.isFinitelyGenerated hG
  have hle : generatorRank Q.Q ≤ generatorRank G :=
    generatorRank_quotient_le hG Q
  apply Nat.le_antisymm hle
  rcases generatorRank_spec hQ with ⟨T, hTcard, hTtop⟩
  let lift : Q.Q → G := fun q => Classical.choose (Q.surjective q)
  have hlift : ∀ q : Q.Q, Q.map (lift q) = q := fun q =>
    Classical.choose_spec (Q.surjective q)
  let S : Finset G := T.image lift
  have hStop : (Subgroup.closure (S : Set G)).topologicalClosure = ⊤ := by
    letI : CompactSpace G := hG.compactSpace
    letI : T2Space G := hG.t2Space
    letI : TotallyDisconnectedSpace G := hG.totallyDisconnectedSpace
    apply
      FiniteTopologicalRank.topologicalClosure_eq_top_of_not_subset_any_index_p_open_normal
        p G hG.2.1 S
    intro H hHnormal hHopen hHindex hSH
    letI : H.Normal := hHnormal
    have hgH : ∀ i : Fin k, g i ∈ H := fun i =>
      indexPCore_le p G H hHnormal hHopen hHindex (hg i)
    have hNH : closedNormalClosureRange g ≤ H := by
      apply Subgroup.topologicalClosure_minimal
      · exact Subgroup.normalClosure_le_normal (by
          rintro x ⟨i, rfl⟩
          exact hgH i)
      · exact Subgroup.isClosed_of_isOpen H hHopen
    have hTHmap : (T : Set Q.Q) ⊆ H.map Q.map := by
      intro t ht
      have hliftS : lift t ∈ S :=
        Finset.mem_image.mpr ⟨t, ht, rfl⟩
      have hliftH : lift t ∈ H := hSH hliftS
      have hmem : Q.map (lift t) ∈ H.map Q.map :=
        Subgroup.mem_map_of_mem Q.map hliftH
      simpa [hlift t] using hmem
    have hHclosed : IsClosed (H : Set G) :=
      Subgroup.isClosed_of_isOpen H hHopen
    have hHmapClosed : IsClosed (H.map Q.map : Set Q.Q) := by
      have hHcompact : IsCompact (H : Set G) := hHclosed.isCompact
      have hImageCompact : IsCompact (H.map Q.map : Set Q.Q) := by
        simpa [Subgroup.coe_map] using hHcompact.image Q.continuous
      exact hImageCompact.isClosed
    have hclosureLe :
        (Subgroup.closure (T : Set Q.Q)).topologicalClosure ≤ H.map Q.map := by
      apply Subgroup.topologicalClosure_minimal
      · exact (Subgroup.closure_le (K := H.map Q.map)).2 hTHmap
      · exact hHmapClosed
    have hHmapTop : H.map Q.map = ⊤ := by
      apply top_unique
      rw [← hTtop]
      exact hclosureLe
    have hHTop : H = ⊤ := by
      have hcomap : Subgroup.comap Q.map (H.map Q.map) = H := by
        change Subgroup.comap
            (QuotientGroup.mk' (closedNormalClosureRange g))
            (H.map (QuotientGroup.mk' (closedNormalClosureRange g))) = H
        rw [QuotientGroup.comap_map_mk']
        exact sup_eq_right.mpr hNH
      rw [← hcomap, hHmapTop, Subgroup.comap_top]
    have hpne : p ≠ 1 := (Fact.out : p.Prime).ne_one
    apply hpne
    simpa [hHTop] using hHindex.symm
  have hSrank : generatorRank G ≤ S.card := by
    apply Nat.sInf_le
    exact ⟨S, rfl, hStop⟩
  calc
    generatorRank G ≤ S.card := hSrank
    _ ≤ T.card := Finset.card_image_le
    _ = generatorRank Q.Q := hTcard

end Submission.Tower
