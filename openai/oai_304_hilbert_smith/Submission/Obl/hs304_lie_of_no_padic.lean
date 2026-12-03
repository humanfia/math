import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_lie_of_nss
import Submission.Obl.hs304_newman_no_small_finite
import Submission.Obl.hs304_profinite_abelian_padic
import Submission.Obl.hs304_connected_abelian_padic
import Submission.Obl.hs304_lie_of_no_padic.CompactGroups
set_option linter.unusedVariables false

/-!
# `Submission.hs304_lie_of_no_padic`

The classical Hilbert–Smith reduction (split of o001, session x0008):

* Newman (`Submission.hs304_newman_no_small_finite`): some neighbourhood `U` of `1` contains no
  nontrivial finite subgroup.
* Every compact subgroup inside `U` is trivial: otherwise the closure `A` of a cyclic subgroup is
  a nontrivial compact abelian torsion-free group; according to whether its identity component is
  trivial, `Submission.hs304_profinite_abelian_padic` or
  `Submission.hs304_connected_abelian_padic` gives a nontrivial continuous homomorphism from
  `ℤ_[p]`, which is injective because `A` is torsion-free, contradicting the hypothesis.
* In a locally compact group this gives a neighbourhood with no nontrivial subgroup (NSS);
  Gleason–Montgomery–Zippin (`Submission.hs304_lie_of_nss`) concludes.

The elementary group-theoretic steps are x0004's lemmas in `CompactGroups.lean`.
-/

namespace Submission.Obl.hs304_lie_of_no_padic

/-- A nontrivial compact abelian torsion-free group admits a nontrivial continuous homomorphism
from some `ℤ_[p]`: if its identity component is trivial it is totally disconnected (profinite
child), otherwise its identity component is a nontrivial compact connected one (connected
child). -/
theorem exists_padicHom_of_compact_abelian {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    (hcomm : ∀ a b : K, a * b = b * a) (hnt : Nontrivial K)
    (htf : ∀ x : K, IsOfFinOrder x → x = 1) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (φ : Multiplicative (PadicInt p) →* K),
      Continuous φ ∧ φ ≠ 1 := by
  by_cases h1 : connectedComponent (1 : K) = {1}
  · have : TotallyDisconnectedSpace K :=
      totallyDisconnectedSpace_iff_connectedComponent_one.mpr h1
    exact Submission.hs304_profinite_abelian_padic hcomm hnt htf
  · let S : Subgroup K := Subgroup.connectedComponentOfOne K
    have hS : (S : Set K) = connectedComponent (1 : K) := rfl
    have : CompactSpace S :=
      isCompact_iff_compactSpace.mp (hS ▸ isClosed_connectedComponent.isCompact)
    have : ConnectedSpace S :=
      isConnected_iff_connectedSpace.mp (hS ▸ isConnected_connectedComponent)
    have : SecondCountableTopology S :=
      TopologicalSpace.secondCountableTopology_induced S K Subtype.val
    have hSnt : Nontrivial S := by
      obtain ⟨c, hc, hc1⟩ : ∃ c ∈ connectedComponent (1 : K), c ≠ 1 := by
        by_contra! h
        exact h1 (Set.eq_singleton_iff_unique_mem.mpr ⟨mem_connectedComponent, h⟩)
      exact ⟨⟨⟨c, hc⟩, 1, fun h => hc1 (congrArg Subtype.val h)⟩⟩
    obtain ⟨p, hp, φ, hφc, hφne⟩ := Submission.hs304_connected_abelian_padic (K := S)
      (fun a b => Subtype.ext (hcomm a b)) hSnt
      (fun x hx => Subtype.ext (htf (x : K)
        ((show Function.Injective S.subtype from Subtype.val_injective).isOfFinOrder_iff.mpr hx)))
    refine ⟨p, hp, S.subtype.comp φ, continuous_subtype_val.comp hφc, fun h => hφne ?_⟩
    refine MonoidHom.ext fun z => Subtype.ext ?_
    simpa using DFunLike.congr_fun h z

open scoped IsMulCommutative in
/-- The structure premise of `no_small_subgroups_of_abelian_padic_hom`, from the two p-adic
children. -/
theorem abelian_padicHom_of_children {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    (H : Subgroup G) (hc : IsCompact (H : Set G)) (hnt : Nontrivial H)
    (hcomm : IsMulCommutative H) (htf : IsMulTorsionFree H) :
    ∃ (q : ℕ) (hq : q.Prime),
      letI : Fact q.Prime := ⟨hq⟩
      ∃ φ : Multiplicative (PadicInt q) →* H, Continuous φ ∧ φ ≠ 1 := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc
  have : SecondCountableTopology H :=
    TopologicalSpace.secondCountableTopology_induced H G Subtype.val
  obtain ⟨p, hp, φ, hφc, hφne⟩ := exists_padicHom_of_compact_abelian (K := H)
    (fun a b => mul_comm a b) hnt (fun a => (isOfFinOrder_iff_eq_one a).mp)
  exact ⟨p, hp.out, φ, hφc, hφne⟩

end Submission.Obl.hs304_lie_of_no_padic

theorem Submission.hs304_lie_of_no_padic : ∀ {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] (n : ℕ) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M], 1 ≤ n → (∀ (p : ℕ) [Fact p.Prime] (φ : Multiplicative (PadicInt p) →* G), Continuous φ → Function.Injective φ → False) → ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) G), LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin k))) ((⊤ : ℕ∞) : WithTop ℕ∞) G := by
  intro G M _ _ _ _ _ _ n _ _ _ _ _ _ _ _ hn hno
  apply Submission.hs304_lie_of_nss
  exact Submission.Obl.hs304_lie_of_no_padic.no_small_subgroups_of_abelian_padic_hom
    (fun H hc hnt hcomm htf =>
      Submission.Obl.hs304_lie_of_no_padic.abelian_padicHom_of_children H hc hnt hcomm htf)
    (Submission.hs304_newman_no_small_finite (G := G) (M := M) n hn) hno
