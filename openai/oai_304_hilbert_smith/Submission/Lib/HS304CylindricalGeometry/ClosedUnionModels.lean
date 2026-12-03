-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.QuotientModels

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Set Topology

noncomputable section

/-- The presentation of a union by its individual pieces. -/
def finiteUnionPresentation {ι X : Type*} [TopologicalSpace X] (A : ι → Set X) :
    C((Σ i, A i), (⋃ i, A i)) where
  toFun z := ⟨z.2.val, mem_iUnion.mpr ⟨z.1, z.2.property⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_sigma (fun _ => continuous_subtype_val)

theorem finiteUnionPresentation_surjective {ι X : Type*} [TopologicalSpace X]
    (A : ι → Set X) : Function.Surjective (finiteUnionPresentation A) := by
  rintro ⟨x, hx⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩

/-- A finite closed union is the actual quotient of its disjoint pieces. -/
theorem finiteUnionPresentation_isQuotientMap {ι X : Type*} [Finite ι]
    [TopologicalSpace X] (A : ι → Set X) (hA : ∀ i, IsClosed (A i)) :
    IsQuotientMap (finiteUnionPresentation A) := by
  apply IsClosedMap.isQuotientMap _ (finiteUnionPresentation A).continuous
    (finiteUnionPresentation_surjective A)
  intro S hS
  let q : (Σ i, A i) → X := fun z => z.2.val
  have hq : IsClosed (q '' S) := by
    have heq : q '' S = ⋃ i, (Subtype.val : A i → X) '' ((@Sigma.mk ι (fun j => ↥(A j)) i) ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨⟨i, z⟩, hz, rfl⟩
        exact mem_iUnion.mpr ⟨i, z, hz, rfl⟩
      · intro hx
        obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
        exact ⟨⟨i, z⟩, hz, rfl⟩
    rw [heq]
    apply isClosed_iUnion_of_finite
    intro i
    exact (hA i).isClosedMap_subtype_val _ (hS.preimage continuous_sigmaMk)
  have heq : (finiteUnionPresentation A) '' S =
      (Subtype.val : (⋃ i, A i) → X) ⁻¹' (q '' S) := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, hax⟩
      exact ⟨a, ha, Subtype.ext hax⟩
  rw [heq]
  exact hq.preimage continuous_subtype_val

/-- Homeomorphisms of finitely many closed pieces glue if they make exactly
the same identifications on overlaps. Neither ambient space must be compact. -/
def finiteClosedUnionHomeomorph {ι X Y : Type*} [Finite ι]
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : ι → Set X) (B : ι → Set Y)
    (hA : ∀ i, IsClosed (A i)) (hB : ∀ i, IsClosed (B i))
    (e : ∀ i, A i ≃ₜ B i)
    (hcompat : ∀ i j (x : A i) (y : A j),
      x.val = y.val ↔ (e i x).val = (e j y).val) : (⋃ i, A i) ≃ₜ (⋃ i, B i) := by
  let s : (Σ i, A i) ≃ₜ (Σ i, B i) :=
    { toEquiv := Equiv.sigmaCongrRight (fun i => (e i).toEquiv)
      continuous_toFun := continuous_sigma (fun i => continuous_sigmaMk.comp (e i).continuous)
      continuous_invFun := continuous_sigma (fun i => continuous_sigmaMk.comp (e i).symm.continuous) }
  let r : C((Σ i, A i), (⋃ i, B i)) := (finiteUnionPresentation B).comp ⟨s, s.continuous⟩
  exact quotientPresentationHomeomorph (finiteUnionPresentation A) r
    (finiteUnionPresentation_isQuotientMap A hA)
    ((finiteUnionPresentation_isQuotientMap B hB).comp s.isQuotientMap)
    (by
      rintro ⟨i, x⟩ ⟨j, y⟩
      change (⟨x.val, _⟩ : (⋃ i, A i)) = ⟨y.val, _⟩ ↔
        (⟨(e i x).val, _⟩ : (⋃ i, B i)) = ⟨(e j y).val, _⟩
      simpa only [Subtype.ext_iff] using hcompat i j x y)

/-- The glued homeomorphism agrees with every map on the closed cover. -/
@[simp]
theorem finiteClosedUnionHomeomorph_apply_piece {ι X Y : Type*} [Finite ι]
    [TopologicalSpace X] [TopologicalSpace Y]
    (A : ι → Set X) (B : ι → Set Y)
    (hA : ∀ i, IsClosed (A i)) (hB : ∀ i, IsClosed (B i))
    (e : ∀ i, A i ≃ₜ B i)
    (hcompat : ∀ i j (x : A i) (y : A j),
      x.val = y.val ↔ (e i x).val = (e j y).val) (i : ι) (x : A i) :
    (finiteClosedUnionHomeomorph A B hA hB e hcompat
      ⟨x.val, mem_iUnion.mpr ⟨i, x.property⟩⟩).val = (e i x).val := by
  unfold finiteClosedUnionHomeomorph
  exact congrArg Subtype.val (quotientPresentationHomeomorph_apply
    (finiteUnionPresentation A) _ _ _ _ ⟨i, x⟩)

end

end Submission.Lib.HS304CylindricalGeometry
