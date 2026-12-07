import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.CompatibleFamilyProducts
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.CompatibleCoefficientModels

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- Restricting one ambient product chart to a family of represented
subcomplexes gives the simultaneous family product on their actual union. -/
def compatibleFamilyProduct_of_ambient_product
    {B E I : Type} [TopologicalSpace B] [TopologicalSpace E]
    {m : ℕ} (K : PreAbstractSimplicialComplex (Fin m))
    (W : TopologicalSpace.Opens B) (T : Set (W × E))
    (S : I → Set (B × E))
    (hST : ∀ i (z : W × E), (z.1.val, z.2) ∈ S i → z ∈ T)
    (D : I → PreAbstractSimplicialComplex (Fin m)) (hD : ∀ i, (D i).faces ⊆ K.faces)
    (e : T ≃ₜ (W × realization K)) (he : ∀ z, (e z).1 = z.val.1)
    (hmem : ∀ i (z : T), (z.val.1.val, z.val.2) ∈ S i ↔
      (e z).2.val ∈ realization (D i)) : CompatibleFamilyProduct S W := by
  let L := CompatibleCoefficientModels.unionComplex D
  have hLK : L.faces ⊆ K.faces := by
    rintro s ⟨i, hi⟩
    exact hD i hi
  have hsource (z : relativeFamilyUnion S W) : z.val ∈ T := by
    obtain ⟨i, hi⟩ := z.property
    exact hST i z.val hi
  let inc : C(relativeFamilyUnion S W, T) :=
    ⟨fun z => ⟨z.val, hsource z⟩, continuous_subtype_val.subtype_mk hsource⟩
  have hto (z : relativeFamilyUnion S W) : (e (inc z)).2.val ∈ realization L := by
    obtain ⟨i, hi⟩ := z.property
    exact ⟨i, (hmem i (inc z)).mp hi⟩
  let q : C(W × realization L, W × realization K) :=
    ⟨fun y => (y.1, ⟨y.2.val, hLK y.2.property⟩), by fun_prop⟩
  have hfrom (y : W × realization L) : (e.symm (q y)).val ∈ relativeFamilyUnion S W := by
    have hy : ∃ i, y.2.val ∈ realization (D i) := y.2.property
    obtain ⟨i, hi⟩ := hy
    refine ⟨i, (hmem i (e.symm (q y))).mpr ?_⟩
    rw [e.apply_symm_apply]
    exact hi
  let e' : relativeFamilyUnion S W ≃ₜ (W × realization L) :=
    { toFun := fun z => ((e (inc z)).1, ⟨(e (inc z)).2.val, hto z⟩)
      invFun := fun y => ⟨(e.symm (q y)).val, hfrom y⟩
      left_inv := by
        intro z
        apply Subtype.ext
        change (e.symm (e (inc z))).val = z.val
        rw [e.symm_apply_apply]
        rfl
      right_inv := by
        intro y
        apply Prod.ext
        · change (e (e.symm (q y))).1 = y.1
          rw [e.apply_symm_apply]
          rfl
        · apply Subtype.ext
          change (e (e.symm (q y))).2.val = y.2.val
          rw [e.apply_symm_apply]
          rfl
      continuous_toFun :=
        (continuous_fst.comp (e.continuous.comp inc.continuous)).prodMk
          ((continuous_subtype_val.comp
            (continuous_snd.comp (e.continuous.comp inc.continuous))).subtype_mk hto)
      continuous_invFun :=
        (continuous_subtype_val.comp (e.symm.continuous.comp q.continuous)).subtype_mk hfrom }
  refine {
    vertices := m
    complex := L
    subcomplex := D
    faces_subset := fun i s hs => ⟨i, hs⟩
    homeomorph := e'
    base_preserved := fun z => he (inc z)
    member_iff := fun i z => hmem i (inc z) }

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
