/-
The quotient-generator argument in this file is adapted from
`logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/ProPGroups/FrattiniQuotient.lean`.

Unlike the source theorem, no killed element is assumed to lie in the
Frattini subgroup.  The resulting (and sufficient) estimate allows the
generator rank to fall by the number of killed normal generators.
-/

import Submission.Tower.NormalClosureQuotient
import Submission.Tower.FiniteTopologicalRank

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace Submission.Tower

open Subgroup

/-- A pro-`p` quotient of a topologically finitely generated pro-`p` group is
again topologically finitely generated. -/
theorem ProPQuotient.isFinitelyGenerated
    {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup p G) (Q : ProPQuotient p G) :
    IsFinitelyGeneratedProPGroup p Q.Q := by
  classical
  rcases hG.1 with ⟨S, hS⟩
  refine ⟨?_, Q.isProP, inferInstance, inferInstance, inferInstance⟩
  refine ⟨S.image Q.map, ?_⟩
  have htop : ((Subgroup.closure (S : Set G)).map Q.map).topologicalClosure =
      (⊤ : Subgroup Q.Q) := by
    simpa using
      (DenseRange.topologicalClosure_map_subgroup
        (f := Q.map) Q.continuous Q.surjective.denseRange hS)
  rw [MonoidHom.map_closure] at htop
  simpa [Finset.coe_image] using htop

/-- The generator rank cannot increase under a pro-`p` quotient. -/
theorem generatorRank_quotient_le
    {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup p G) (Q : ProPQuotient p G) :
    generatorRank Q.Q ≤ generatorRank G := by
  classical
  rcases generatorRank_spec hG with ⟨S, hScard, hStop⟩
  have hTtop :
      (Subgroup.closure ((S.image Q.map : Finset Q.Q) : Set Q.Q)).topologicalClosure = ⊤ := by
    have htop : ((Subgroup.closure (S : Set G)).map Q.map).topologicalClosure =
        (⊤ : Subgroup Q.Q) := by
      simpa using
        (DenseRange.topologicalClosure_map_subgroup
          (f := Q.map) Q.continuous Q.surjective.denseRange hStop)
    rw [MonoidHom.map_closure] at htop
    simpa [Finset.coe_image] using htop
  calc
    generatorRank Q.Q ≤ (S.image Q.map).card := by
      apply Nat.sInf_le
      exact ⟨S.image Q.map, rfl, hTtop⟩
    _ ≤ S.card := Finset.card_image_le
    _ = generatorRank G := hScard

/-- Killing the closed normal closure of `k` elements can decrease the
generator rank of a topologically finitely generated pro-`p` group by at most
`k`.

The pro-`p` hypothesis is essential: a proper closed subgroup is contained in
an open normal subgroup of index `p`, so normal generation by the killed
elements becomes ordinary generation modulo that subgroup. -/
theorem generatorRank_le_quotient_add_k
    (p : ℕ) [Fact p.Prime]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup p G)
    {k : ℕ} (g : Fin k → G) :
    generatorRank G ≤
      generatorRank (G ⧸ closedNormalClosureRange g) + k := by
  classical
  let Q : ProPQuotient p G := proPQuotientOfElements G p hG g
  have hQ : IsFinitelyGeneratedProPGroup p Q.Q := Q.isFinitelyGenerated hG
  rcases generatorRank_spec hQ with ⟨T, hTcard, hTtop⟩
  let lift : Q.Q → G := fun q => Classical.choose (Q.surjective q)
  have hlift : ∀ q : Q.Q, Q.map (lift q) = q := fun q =>
    Classical.choose_spec (Q.surjective q)
  let S : Finset G := T.image lift ∪ Finset.univ.image g
  have hStop : (Subgroup.closure (S : Set G)).topologicalClosure = ⊤ := by
    haveI : CompactSpace G := hG.compactSpace
    haveI : T2Space G := hG.t2Space
    haveI : TotallyDisconnectedSpace G := hG.totallyDisconnectedSpace
    apply FiniteTopologicalRank.topologicalClosure_eq_top_of_not_subset_any_index_p_open_normal
      p G hG.2.1 S
    intro H hHnormal hHopen hHindex hSH
    letI : H.Normal := hHnormal
    have hgH : ∀ i : Fin k, g i ∈ H := by
      intro i
      apply hSH
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hNH : closedNormalClosureRange g ≤ H := by
      apply Subgroup.topologicalClosure_minimal
      · exact Subgroup.normalClosure_le_normal (by
          rintro x ⟨i, rfl⟩
          exact hgH i)
      · exact Subgroup.isClosed_of_isOpen H hHopen
    have hTHmap : (T : Set Q.Q) ⊆ H.map Q.map := by
      intro t ht
      have hliftS : lift t ∈ S := by
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
      have hliftH : lift t ∈ H := hSH hliftS
      have hmem : Q.map (lift t) ∈ H.map Q.map :=
        Subgroup.mem_map_of_mem Q.map hliftH
      simpa [hlift t] using hmem
    have hHclosed : IsClosed (H : Set G) := Subgroup.isClosed_of_isOpen H hHopen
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
      have hcomap :
          Subgroup.comap Q.map (H.map Q.map) = H := by
        change Subgroup.comap (QuotientGroup.mk' (closedNormalClosureRange g))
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
  have hScard : S.card ≤ T.card + k := by
    calc
      S.card ≤ (T.image lift).card + (Finset.univ.image g).card :=
        Finset.card_union_le _ _
      _ ≤ T.card + Finset.univ.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = T.card + k := by simp
  calc
    generatorRank G ≤ S.card := hSrank
    _ ≤ T.card + k := hScard
    _ = generatorRank (G ⧸ closedNormalClosureRange g) + k := by
      change T.card + k = generatorRank Q.Q + k
      exact congrArg (fun n => n + k) hTcard

end Submission.Tower
