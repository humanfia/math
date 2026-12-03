import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.CoefficientModels
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.ClosedUnionModels

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace CompatibleCoefficientModels

def unionComplex {I V : Type} (L : I → PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex V where
  faces := {s | ∃ i, s ∈ (L i).faces}
  isRelLowerSet_faces := by
    rintro s ⟨i, hi⟩
    refine ⟨((L i).isRelLowerSet_faces hi).1, ?_⟩
    intro t hts ht
    exact ⟨i, ((L i).isRelLowerSet_faces hi).2 hts ht⟩

theorem realization_union {I V : Type} (L : I → PreAbstractSimplicialComplex V) :
    realization (unionComplex L) = ⋃ i, realization (L i) := by
  ext w
  simp only [Set.mem_iUnion]
  rfl

/-- Finite coefficient models with common vertex labels glue when equality
of their image points is exactly equality of their coefficient points. This
constructs the global complex; no global model is assumed. -/
def homeomorph {I V X : Type} [Finite I] [Finite V]
    [TopologicalSpace X] [T2Space X]
    (L : I → PreAbstractSimplicialComplex V) (f : ∀ i, C(realization (L i), X))
    (hcover : ∀ x : X, ∃ i z, f i z = x)
    (hcompat : ∀ i j (x : realization (L i)) (y : realization (L j)),
      f i x = f j y ↔ x.val = y.val) :
    realization (unionComplex L) ≃ₜ X := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI (i : I) : CompactSpace (realization (L i)) :=
    compactSpace_coefficient_realization _ (Set.toFinite _)
  let A : I → Set (StdSimplex ℝ V) := fun i => realization (L i)
  let B : I → Set X := fun i => Set.range (f i)
  have hA (i : I) : IsClosed (A i) := isClosed_realization (L i)
  have hB (i : I) : IsClosed (B i) := (isCompact_range (f i).continuous).isClosed
  let c (i : I) : C(realization (L i), B i) :=
    ⟨fun z => ⟨f i z, ⟨z, rfl⟩⟩, (f i).continuous.subtype_mk _⟩
  have hc (i : I) : Function.Bijective (c i) := by
    constructor
    · intro x y h
      exact Subtype.ext ((hcompat i i x y).mp (congrArg Subtype.val h))
    · rintro ⟨x, z, hz⟩
      exact ⟨z, Subtype.ext hz⟩
  let e (i : I) : A i ≃ₜ B i :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (c i) (hc i)) (c i).continuous
  have he (i j : I) (x : A i) (y : A j) :
      x.val = y.val ↔ (e i x).val = (e j y).val := (hcompat i j x y).symm
  let h := finiteClosedUnionHomeomorph A B hA hB e he
  have hcoverB (x : X) : x ∈ ⋃ i, B i := by
    obtain ⟨i, z, hz⟩ := hcover x
    exact Set.mem_iUnion.mpr ⟨i, z, hz⟩
  let eX : (⋃ i, B i) ≃ₜ X :=
    { toFun z := z.val
      invFun x := ⟨x, hcoverB x⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk hcoverB }
  exact (Homeomorph.setCongr (realization_union L)).trans (h.trans eX)

theorem homeomorph_apply_piece {I V X : Type} [Finite I] [Finite V]
    [TopologicalSpace X] [T2Space X]
    (L : I → PreAbstractSimplicialComplex V) (f : ∀ i, C(realization (L i), X))
    (hcover : ∀ x : X, ∃ i z, f i z = x)
    (hcompat : ∀ i j (x : realization (L i)) (y : realization (L j)),
      f i x = f j y ↔ x.val = y.val)
    (i : I) (x : realization (L i)) :
    homeomorph L f hcover hcompat ⟨x.val, ⟨i, x.property⟩⟩ = f i x := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let (j : I) : CompactSpace (realization (L j)) :=
    compactSpace_coefficient_realization _ (Set.toFinite _)
  dsimp only [homeomorph]
  exact finiteClosedUnionHomeomorph_apply_piece
    (fun j => realization (L j)) (fun j => Set.range (f j))
    (fun j => isClosed_realization (L j))
    (fun j => (isCompact_range (f j).continuous).isClosed) _
    (fun j k u v => (hcompat j k u v).symm) i x

theorem exists_coefficient_model {I V X : Type} [Finite I] [Finite V]
    [TopologicalSpace X] [T2Space X]
    (L : I → PreAbstractSimplicialComplex V) (f : ∀ i, C(realization (L i), X))
    (hcover : ∀ x : X, ∃ i z, f i z = x)
    (hcompat : ∀ i j (x : realization (L i)) (y : realization (L j)),
      f i x = f j y ↔ x.val = y.val) :
    ∃ (m : ℕ) (K : PreAbstractSimplicialComplex (Fin m)),
      Nonempty (X ≃ₜ realization K) := by
  obtain ⟨m, K, ⟨e⟩⟩ := exists_finite_coefficient_model (unionComplex L) (Set.toFinite _)
  exact ⟨m, K, ⟨(homeomorph L f hcover hcompat).symm.trans e⟩⟩

end CompatibleCoefficientModels

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
