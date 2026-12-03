import Submission.Obl.hs304_sset_realization_cw.InteriorCover
import Submission.Obl.hs304_sset_realization_cw.SimplexCells
import Submission.Obl.hs304_sset_realization_cw.Boundary
import Submission.Obl.hs304_sset_realization_cw.Realization

noncomputable section

open CategoryTheory Limits Opposite Convexity Set
open scoped Simplicial

namespace Submission.Obl.hs304_sset_realization_cw

/-- The disjoint union of all positive nondegenerate simplices. -/
def InteriorNormalForm (X : SSet.{0}) :=
  Σ n : ℕ, X.nonDegenerate n ×
    {p : StdSimplex ℝ (Fin (n + 1)) // ∀ j, 0 < p.weights j}

def realizeInteriorNormalForm (X : SSet.{0}) (p : InteriorNormalForm X) : |X| :=
  topologySimplexMap X p.1 p.2.1.1 p.2.2.1

lemma topologySimplexMap_eq_normalForms (X : SSet.{0}) (n : ℕ) (x : X _⦋n⦌) :
    topologySimplexMap X n x = NormalForms.simplexMap X x := by
  apply ContinuousMap.ext
  intro p
  rw [topologySimplexMap_eq]
  rfl

/-- The normal-form construction of x0320 makes the interior evaluation injective. -/
lemma realizeInteriorNormalForm_injective (X : SSet.{0}) :
    Function.Injective (realizeInteriorNormalForm X) := by
  let forget : InteriorNormalForm X → (Σ n, X _⦋n⦌ × StdSimplex ℝ (Fin (n + 1))) :=
    Sigma.map id (fun _ ↦ Prod.map Subtype.val Subtype.val)
  have hf : Function.Injective forget :=
    Function.injective_id.sigma_map
      (fun _ ↦ Subtype.val_injective.prodMap Subtype.val_injective)
  intro a b h
  apply hf
  change topologySimplexMap X a.1 a.2.1.1 a.2.2.1 =
    topologySimplexMap X b.1 b.2.1.1 b.2.2.1 at h
  rw [topologySimplexMap_eq_normalForms, topologySimplexMap_eq_normalForms] at h
  exact NormalForms.eq_of_simplexMap_eq a.2.1.2 b.2.1.2 a.2.2.2 b.2.2.2 h

lemma injOn_of_interiorNormalForm_injective (X : SSet.{0})
    (h : Function.Injective (realizeInteriorNormalForm X)) (n : ℕ) (x : X.nonDegenerate n) :
    InjOn (topologySimplexMap X n x.1) {p | ∀ j, 0 < p.weights j} := by
  intro p hp q hq hpq
  have heq : (⟨n, x, ⟨p, hp⟩⟩ : InteriorNormalForm X) = ⟨n, x, ⟨q, hq⟩⟩ := h hpq
  simpa only [InteriorNormalForm, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq,
    Subtype.mk.injEq, true_and] using heq

lemma disjoint_of_interiorNormalForm_injective (X : SSet.{0})
    (h : Function.Injective (realizeInteriorNormalForm X)) :
    (univ : Set (Σ n, X.nonDegenerate n)).PairwiseDisjoint
      (fun ni ↦ topologySimplexMap X ni.1 ni.2.1 '' {p | ∀ j, 0 < p.weights j}) := by
  intro a _ b _ hab
  apply Set.disjoint_left.mpr
  intro z hza hzb
  obtain ⟨p, hp, rfl⟩ := hza
  obtain ⟨q, hq, heq⟩ := hzb
  have hforms : (⟨a.1, a.2, ⟨p, hp⟩⟩ : InteriorNormalForm X) =
      ⟨b.1, b.2, ⟨q, hq⟩⟩ := h heq.symm
  exact hab (congrArg (fun t : InteriorNormalForm X ↦ (⟨t.1, t.2.1⟩ : Σ n, X.nonDegenerate n))
    hforms)

lemma saturated_of_interiorNormalForm_injective (X : SSet.{0})
    (h : Function.Injective (realizeInteriorNormalForm X)) (n : ℕ) (x : X.nonDegenerate n) :
    topologySimplexMap X n x.1 ⁻¹'
      (topologySimplexMap X n x.1 '' {p | ∀ j, 0 < p.weights j}) =
        {p | ∀ j, 0 < p.weights j} := by
  classical
  ext p
  constructor
  · rintro ⟨q, hq, heq⟩
    by_contra hp
    cases n with
    | zero =>
      letI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      apply hp
      intro i
      rw [p.weights_apply_eq_one i]
      exact zero_lt_one
    | succ n =>
      obtain ⟨i, hi⟩ : ∃ i, p.weights i = 0 := by
        obtain ⟨i, hi⟩ := not_forall.mp hp
        exact ⟨i, le_antisymm (not_lt.mp hi) (p.weights_nonneg i)⟩
      have hp_range : p ∈ Set.range (StdSimplex.map i.succAbove) := by
        apply (StdSimplex.mem_range_map_iff i.succAbove p).mpr
        intro j hj
        have hji : j = i := by simpa only [Fin.range_succAbove, mem_compl_iff,
          mem_singleton_iff, not_not] using hj
        simpa only [hji] using hi
      obtain ⟨r, rfl⟩ := hp_range
      obtain ⟨m, y, s, hm, hs, hnorm⟩ :=
        topologySimplexMap_nondegenerate_interior_le X n (X.δ i x.1) r
      have hvalue : realizeInteriorNormalForm X ⟨m, y, ⟨s, hs⟩⟩ =
          realizeInteriorNormalForm X ⟨n + 1, x, ⟨q, hq⟩⟩ := by
        exact hnorm.symm.trans
          ((topologySimplexMap_map X (SimplexCategory.δ i) x.1 r).trans heq.symm)
      have hdim : m = n + 1 := congrArg Sigma.fst (h hvalue)
      rw [hdim] at hm
      exact Nat.not_succ_le_self n hm
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- Uniqueness of positive nondegenerate representatives supplies all remaining cell axioms. -/
theorem cwComplex_of_interiorNormalForm_injective (X : SSet.{0}) [T2Space |X|]
    (h : Function.Injective (realizeInteriorNormalForm X)) :
    ∃ c : Topology.CWComplex (univ : Set |X|),
      ∀ n : ℕ, Nonempty (@Topology.CWComplex.cell _ _ _ c n ≃ X.nonDegenerate n) := by
  let f := fun (n : ℕ) (x : X.nonDegenerate n) ↦ topologySimplexMap X n x.1
  let D := diskCellPresentationOfSimplexMaps f
    (injOn_of_interiorNormalForm_injective X h)
    (saturated_of_interiorNormalForm_injective X h)
    (disjoint_of_interiorNormalForm_injective X h)
    (fun n x ↦ boundary_finite_topologySimplexMaps X n x.1)
    (fun S ↦ (isClosed_iff_nondegenerate_topologySimplexMaps X S).mpr)
    (iUnion_nondegenerate_interior_eq_univ X)
  exact ⟨D.cwComplex, fun _ ↦ ⟨Equiv.refl _⟩⟩

/-- Once Hausdorffness is supplied, the actual realization has the required indexed CW structure. -/
theorem exists_realization_cwComplex (X : SSet.{0}) [T2Space |X|] :
    ∃ c : Topology.CWComplex (univ : Set |X|),
      ∀ n : ℕ, Nonempty (@Topology.CWComplex.cell _ _ _ c n ≃ X.nonDegenerate n) :=
  cwComplex_of_interiorNormalForm_injective X (realizeInteriorNormalForm_injective X)

end Submission.Obl.hs304_sset_realization_cw
