-- Developed on o086 by x0308; offered to o115 from commit 6411ba8.
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Data.Set.Finite.Lattice

/-!
# Compact subsets of a countable final union

If an increasing exhaustion has T1 stages and detects closed sets, every compact
subset is contained in a stage. Otherwise, points chosen outside successive stages
form an infinite closed discrete subset of a compact space.
-/

open Set Topology
universe u
namespace Submission.Obl.hs304_sequential_colimit_homotopy_stabilization

variable {X : Type u} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- Every finite subset of an increasing union is contained in one stage. -/
lemma finite_subset_stage (U : ℕ → Set X) (hmono : Monotone U)
    (hcover : ∀ x : X, ∃ n : ℕ, x ∈ U n) (F : Set X) (hF : F.Finite) :
    ∃ n : ℕ, F ⊆ U n := by
  classical
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert x F hx hF ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := hcover x
    refine ⟨max n m, ?_⟩
    rintro y (rfl | hy)
    · exact hmono (le_max_right _ _) hm
    · exact hmono (le_max_left _ _) (hn hy)

/-- Compact subsets are bounded in an increasing final union of T1 subspaces. -/
lemma compact_subset_stage (U : ℕ → Set X) [∀ n : ℕ, T1Space (U n)]
    (hmono : Monotone U) (hcover : ∀ x : X, ∃ n : ℕ, x ∈ U n)
    (hfinal : ∀ F : Set X, (∀ n : ℕ, IsClosed (((↑) : U n → X) ⁻¹' F)) → IsClosed F)
    (K : Set X) (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ U n := by
  classical
  by_contra hbounded
  have hbad : ∀ n : ℕ, ∃ x ∈ K, x ∉ U n := fun n =>
    Set.not_subset.mp (fun hn => hbounded ⟨n, hn⟩)
  choose f hfK hfU using hbad
  have hfinite (n : ℕ) : (Set.range f ∩ U n).Finite := by
    apply ((Set.finite_Iio n).image f).subset
    rintro y ⟨⟨j, rfl⟩, hy⟩
    refine ⟨j, ?_, rfl⟩
    by_contra hj
    exact hfU j (hmono (Nat.le_of_not_gt hj) hy)
  have hclosed (F : Set X) (hF : F ⊆ Set.range f) : IsClosed F := by
    apply hfinal
    intro n
    have hfin : (F ∩ U n).Finite := (hfinite n).subset (Set.inter_subset_inter_left _ hF)
    have hfin' : (((↑) : U n → X) ⁻¹' (F ∩ U n)).Finite :=
      hfin.preimage Subtype.val_injective.injOn
    convert hfin'.isClosed using 1
    ext x
    simp
  have hdiscrete : IsDiscrete (Set.range f) := by
    apply isDiscrete_iff_forall_mem_exists_isClosed.mpr
    intro F hF
    exact ⟨F, hclosed F hF, Set.inter_eq_left.mpr hF⟩
  have hfin : (Set.range f).Finite :=
    (hK.of_isClosed_subset (hclosed _ Set.Subset.rfl) (by
      rintro x ⟨n, rfl⟩
      exact hfK n)).finite hdiscrete
  obtain ⟨N, hN⟩ := finite_subset_stage U hmono hcover _ hfin
  exact hfU N (hN (Set.mem_range_self N))

end Submission.Obl.hs304_sequential_colimit_homotopy_stabilization
