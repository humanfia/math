/-
The quotient-topology argument is adapted from
`logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/ProPGroups/FrattiniQuotient.lean`.

The source states it for generators in the Frattini subgroup.  None of the
topological/pro-`p` quotient construction uses that condition, so this module
records the exact general closed-normal-closure version needed here.
-/

import Submission.Tower.ProPGroupsExtras
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Algebra.ClopenNhdofOne

set_option linter.style.haveILetI false

namespace Submission.Tower

open Subgroup

noncomputable def closedNormalClosureRange
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {k : ℕ} (g : Fin k → G) : Subgroup G :=
  (Subgroup.normalClosure (Set.range g)).topologicalClosure

instance closedNormalClosureRange.instNormal
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {k : ℕ} (g : Fin k → G) : (closedNormalClosureRange g).Normal :=
  Subgroup.is_normal_topologicalClosure _

lemma closedNormalClosureRange.isClosed
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {k : ℕ} (g : Fin k → G) :
    IsClosed (closedNormalClosureRange g : Set G) :=
  Subgroup.isClosed_topologicalClosure _

lemma closedNormalClosureRange.mem
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {k : ℕ} (g : Fin k → G) (i : Fin k) :
    g i ∈ closedNormalClosureRange g := by
  apply Subgroup.le_topologicalClosure
  apply Subgroup.subset_normalClosure
  exact ⟨i, rfl⟩

/-- A quotient of a compact Hausdorff totally disconnected topological group
by a closed normal subgroup is totally disconnected. -/
theorem QuotientGroup.totallyDisconnectedSpace
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
    TotallyDisconnectedSpace (G ⧸ N) := by
  haveI : T2Space (G ⧸ N) := by
    haveI : T1Space (G ⧸ N) := QuotientGroup.instT1Space
    infer_instance
  refine ⟨fun S _ hScon => ?_⟩
  by_contra hne
  obtain ⟨x, hxS, y, hyS, hxy⟩ := Set.not_subsingleton_iff.mp hne
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y₀, rfl⟩ := QuotientGroup.mk_surjective y
  set yN : Set G := {z | y₀⁻¹ * z ∈ N} with hyN
  have hyNclosed : IsClosed yN := by
    exact hN.preimage (continuous_const.mul continuous_id)
  have hxnot : x₀ ∉ yN := by
    intro hx
    apply hxy
    show QuotientGroup.mk x₀ = QuotientGroup.mk y₀
    rw [QuotientGroup.eq]
    have hi : (y₀⁻¹ * x₀)⁻¹ ∈ N := N.inv_mem hx
    have heq : (y₀⁻¹ * x₀)⁻¹ = x₀⁻¹ * y₀ := by group
    rwa [heq] at hi
  obtain ⟨W, hWclopen, hxW, hWdisj⟩ :=
    exists_clopen_of_closed_subset_open
      (Z := ({x₀} : Set G)) (U := yNᶜ)
      isClosed_singleton hyNclosed.isOpen_compl
      (by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz
        exact hxnot)
  have hUopen : IsOpen (QuotientGroup.mk '' W : Set (G ⧸ N)) :=
    QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ hWclopen.isOpen
  have hUclosed : IsClosed (QuotientGroup.mk '' W : Set (G ⧸ N)) :=
    (hWclopen.isClosed.isCompact.image continuous_quotient_mk').isClosed
  have hxin : (QuotientGroup.mk x₀ : G ⧸ N) ∈ QuotientGroup.mk '' W :=
    ⟨x₀, hxW rfl, rfl⟩
  have hynot : (QuotientGroup.mk y₀ : G ⧸ N) ∉ QuotientGroup.mk '' W := by
    rintro ⟨w, hw, hwy⟩
    apply hWdisj hw
    rw [QuotientGroup.eq] at hwy
    show y₀⁻¹ * w ∈ N
    have heq : y₀⁻¹ * w = (w⁻¹ * y₀)⁻¹ := by group
    rw [heq]
    exact N.inv_mem hwy
  have hleft : (S ∩ (QuotientGroup.mk '' W)).Nonempty :=
    ⟨_, hxS, hxin⟩
  have hright : (S ∩ (QuotientGroup.mk '' W)ᶜ).Nonempty :=
    ⟨_, hyS, hynot⟩
  have himpossible :
      (S ∩ ((QuotientGroup.mk '' W) ∩ (QuotientGroup.mk '' W)ᶜ)).Nonempty :=
    hScon (QuotientGroup.mk '' W) (QuotientGroup.mk '' W)ᶜ
      hUopen hUclosed.isOpen_compl
      (fun z _ => (em _).imp_right id) hleft hright
  obtain ⟨z, _, hz, hnz⟩ := himpossible
  exact hnz hz

theorem isProP_of_closedNormalClosure_quotient
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) [Fact p.Prime]
    (hG : IsFinitelyGeneratedProPGroup p G)
    {k : ℕ} (g : Fin k → G) :
    ∀ (H : Subgroup (G ⧸ closedNormalClosureRange g)) [H.Normal],
      IsOpen (H : Set (G ⧸ closedNormalClosureRange g)) →
        IsPGroup p ((G ⧸ closedNormalClosureRange g) ⧸ H) := by
  intro H _ hH
  set N : Subgroup G := closedNormalClosureRange g
  set π : G →* G ⧸ N := QuotientGroup.mk' N
  set M : Subgroup G := H.comap π
  haveI : M.Normal := H.normal_comap π
  have hNleM : N ≤ M := by
    intro x hx
    change π x ∈ H
    have hπx : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    simp [hπx]
  have hMopen : IsOpen (M : Set G) := by
    change IsOpen (π ⁻¹' (H : Set _))
    exact QuotientGroup.continuous_mk.isOpen_preimage _ hH
  have hMp : IsPGroup p (G ⧸ M) := hG.isPGroup_quotient M hMopen
  have hmap : M.map (QuotientGroup.mk' N) = H :=
    Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective _) H
  haveI : (M.map (QuotientGroup.mk' N)).Normal := inferInstance
  have e : ((G ⧸ N) ⧸ H) ≃* (G ⧸ M) :=
    (QuotientGroup.quotientMulEquivOfEq hmap.symm).trans
      (QuotientGroup.quotientQuotientEquivQuotient N M hNleM)
  exact IsPGroup.of_equiv hMp e.symm

/-- The profinite pro-`p` quotient obtained by killing the closed normal
closure of an explicit finite family. -/
noncomputable def proPQuotientOfElements
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) [Fact p.Prime]
    (hG : IsFinitelyGeneratedProPGroup p G)
    {k : ℕ} (g : Fin k → G) :
    ProPQuotient p G :=
  let N : Subgroup G := closedNormalClosureRange g
  haveI : N.Normal := closedNormalClosureRange.instNormal g
  haveI : IsClosed (N : Set G) := closedNormalClosureRange.isClosed g
  haveI : CompactSpace G := hG.compactSpace
  haveI : T2Space G := hG.t2Space
  haveI : TotallyDisconnectedSpace G := hG.totallyDisconnectedSpace
  { Q := G ⧸ N
    group := inferInstance
    topSpace := inferInstance
    topGroup := inferInstance
    t2 := by
      haveI : T1Space (G ⧸ N) := QuotientGroup.instT1Space
      infer_instance
    compact := inferInstance
    totallyDisconnected :=
      QuotientGroup.totallyDisconnectedSpace N
        (closedNormalClosureRange.isClosed g)
    map := QuotientGroup.mk' N
    surjective := QuotientGroup.mk'_surjective N
    continuous := continuous_quotient_mk'
    isProP := isProP_of_closedNormalClosure_quotient G p hG g }

@[simp]
theorem proPQuotientOfElements_map_generator
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) [Fact p.Prime]
    (hG : IsFinitelyGeneratedProPGroup p G)
    {k : ℕ} (g : Fin k → G) (i : Fin k) :
    (proPQuotientOfElements G p hG g).map (g i) = 1 := by
  exact (QuotientGroup.eq_one_iff (g i)).2
    (closedNormalClosureRange.mem g i)

end Submission.Tower
