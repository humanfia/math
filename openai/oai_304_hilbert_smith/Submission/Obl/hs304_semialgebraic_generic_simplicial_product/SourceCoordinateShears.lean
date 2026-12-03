import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativeSourceGeometry
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.CompatibleFamilyProducts

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

/-- The pure source-coordinate form of the shared polynomial shear. -/
def sourceCoordinateShear {n : ℕ} (r : Fin (n + 1) → ℕ) (c : ℝ)
    (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  SourceShear.transform r c x

theorem continuous_sourceCoordinateShear {n : ℕ} (r : Fin (n + 1) → ℕ) (c : ℝ) :
    Continuous (sourceCoordinateShear r c) := SourceShear.continuous_transform r c

theorem sourceCoordinateShear_neg_inverse {n : ℕ} (r : Fin (n + 1) → ℕ) (c : ℝ)
    (x : Fin (n + 1) → ℝ) :
    sourceCoordinateShear r (-c) (sourceCoordinateShear r c x) = x :=
  SourceShear.transform_neg_inverse r c x

def sourceCoordinateShearHomeomorph {n : ℕ} (r : Fin (n + 1) → ℕ) (c : ℝ) :
    (Fin (n + 1) → ℝ) ≃ₜ (Fin (n + 1) → ℝ) := SourceShear.homeomorph r c

def sourceNormalizationHomeomorph {R : Type} [CommRing R] {n : ℕ}
    (q : MvPolynomial (Fin (n + 1)) R) : (Fin (n + 1) → ℝ) ≃ₜ (Fin (n + 1) → ℝ) :=
  sourceCoordinateShearHomeomorph (fun i => (2 + q.totalDegree) ^ i.val) 1

theorem sourceNormalization_eval {R : Type} [CommRing R] [IsDomain R] {n : ℕ}
    (q p : MvPolynomial (Fin (n + 1)) R) (spec : R →+* ℝ) (x : Fin (n + 1) → ℝ) :
    MvPolynomial.eval₂ spec x (NoetherShears.equivalence q p) =
      MvPolynomial.eval₂ spec (sourceNormalizationHomeomorph q x) p := by
  change MvPolynomial.eval₂ spec x (NoetherShears.equivalence q p) =
    MvPolynomial.eval₂ spec
      (fun i => if i = 0 then x 0 else x i + 1 * x 0 ^ ((2 + q.totalDegree) ^ i.val)) p
  simpa only [one_mul] using NoetherShears.eval₂_equivalence q spec p x

/-- A fixed change of source coordinates transports the entire simultaneous
model, including all family subcomplexes and the literal base projection. -/
def CompatibleFamilyProduct.transportSource {B E F I : Type}
    [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace F]
    (S : I → Set (B × E)) (W : TopologicalSpace.Opens B) (e : F ≃ₜ E)
    (M : CompatibleFamilyProduct
      (fun i => (fun z : B × F => (z.1, e z.2)) ⁻¹' S i) W) :
    CompatibleFamilyProduct S W := by
  let T : I → Set (B × F) := fun i => (fun z => (z.1, e z.2)) ⁻¹' S i
  let H : relativeFamilyUnion S W ≃ₜ relativeFamilyUnion T W :=
    { toFun := fun z => ⟨(z.val.1, e.symm z.val.2), by
        obtain ⟨i, hi⟩ := z.property
        refine ⟨i, ?_⟩
        change (z.val.1.val, e (e.symm z.val.2)) ∈ S i
        simpa only [Homeomorph.apply_symm_apply] using hi⟩
      invFun := fun z => ⟨(z.val.1, e z.val.2), z.property⟩
      left_inv := by intro z; apply Subtype.ext; exact Prod.ext rfl (e.apply_symm_apply _)
      right_inv := by intro z; apply Subtype.ext; exact Prod.ext rfl (e.symm_apply_apply _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine {
    vertices := M.vertices
    complex := M.complex
    subcomplex := M.subcomplex
    faces_subset := M.faces_subset
    homeomorph := H.trans M.homeomorph
    base_preserved := fun z => M.base_preserved (H z)
    member_iff := ?_ }
  intro i z
  have h := M.member_iff i (H z)
  change (z.val.1.val, e (e.symm z.val.2)) ∈ S i ↔ _ at h
  simpa only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply] using h

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
