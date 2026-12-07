import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.SmoothJetChart
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
open IsLocalRing AlgebraicGeometry CategoryTheory MonObj GrpObj
open Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Infinitesimal
open TangentCoordinates
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
variable {R : Type u} [CommRing R] [IsLocalRing R]
variable (G : Over (Spec (.of R))) [GrpObj G] [IsCommMonObj G]
variable {M N P : Type u} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
  [AddCommGroup P] [Module R P] [Module Rᵐᵒᵖ P] [IsCentralScalar R P]
local notation "sR" => 𝟙 (Spec (CommRingCat.of R))
omit [IsLocalRing R] [IsCommMonObj G] in
theorem changeJets_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) (x : jets G M) :
    changeJets G g (changeJets G f x) = changeJets G (g.comp f) x :=
  Subtype.ext (change_comp_assoc sR g f x.val)
omit [IsLocalRing R] [IsCommMonObj G] in
theorem changeJets_id (x : jets G M) : changeJets G LinearMap.id x = x := by
  apply Subtype.ext
  change change sR LinearMap.id ≫ x.val = x.val
  rw [change_id, Category.id_comp]
omit [IsLocalRing R] [IsCommMonObj G] in
theorem changeJets_zero (x : jets G M) : changeJets G (0 : M →ₗ[R] N) x = 1 := by
  apply Subtype.ext
  change change sR (0 : M →ₗ[R] N) ≫ x.val = 1
  rw [change_zero, Category.assoc, show zeroSection sR ≫ x.val = 1 from x.prop, comp_one]
variable (M) in
/-- The relative tangent module expressed by the group law on first-order points. -/
abbrev LieModule := Additive (jets G M)
private abbrev scalar (r : R) := r • (LinearMap.id : M →ₗ[R] M)
/-- Scalar multiplication acts only on the square-zero coefficients. -/
scoped instance lieModuleScalars : Module R (LieModule G M) where
  smul r x := Additive.ofMul (changeJets G (scalar r) x.toMul)
  smul_zero r := (changeJets G (scalar r)).map_one
  smul_add r x y := (changeJets G (scalar r)).map_mul x.toMul y.toMul
  one_smul x := by change changeJets G (scalar 1) x.toMul = x.toMul; rw [scalar, one_smul, changeJets_id]
  mul_smul r s x := by
    change changeJets G (scalar (r*s)) x.toMul = changeJets G (scalar r) (changeJets G (scalar s) x.toMul)
    rw [changeJets_comp]
    exact congrArg (fun v : M →ₗ[R] M ↦ changeJets G v x.toMul)
      (LinearMap.ext fun m ↦ mul_smul r s m)
  zero_smul x := by change changeJets G (scalar 0) x.toMul = 1; rw [scalar, zero_smul, changeJets_zero]
  add_smul r s x := by
    apply Subtype.ext
    change change sR (scalar (r+s)) ≫ x.toMul.val =
      (change sR (scalar r) ≫ x.toMul.val) * (change sR (scalar s) ≫ x.toMul.val)
    rw [scalar, add_smul]
    exact change_add sR x.toMul.val x.toMul.prop _ _
variable {G} {H : Over (Spec (.of R))} [GrpObj H] [IsCommMonObj H]
/-- The derivative of any group homomorphism acts linearly on mixed jets. -/
def lieMap (f : G ⟶ H) [IsMonHom f] : LieModule G M →ₗ[R] LieModule H M :=
  { (mapJets M f).toAdditive with
    map_smul' := fun r x ↦ (change_mapJets (scalar r) f x.toMul).symm }
variable (C : SectionChart (1 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ G))
  [Nontrivial C.ring] (d : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension d R C.ring]
private def coords : jets G M ≃ (Fin d → M) :=
  (liftsEquivPoints (M := M) C).symm.trans (liftsEquivCoordinates C.aug d)
private theorem coords_natural (v : M →ₗ[R] N) (x : jets G M) (i : Fin d) :
    coords C d (changeJets G v x) i = v (coords C d x i) := by
  let b := (liftsEquivPoints (M := M) C).symm x
  have eq : (liftsEquivPoints (M := N) C).symm (changeJets G v x) = mapLift C.aug v b := by
    apply (liftsEquivPoints C).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [liftsEquivPoints_map]
    simp [b, changeJets]
  change liftsEquivCoordinates C.aug d _ i = v (liftsEquivCoordinates C.aug d b i)
  rw [eq, coordinates_natural]
private theorem coords_mul (x y : jets G M) (i : Fin d) :
    coords C d (x*y) i = coords C d x i + coords C d y i := by
  let z := changeJets G (LinearMap.inl R M M) x * changeJets G (LinearMap.inr R M M) y
  let v := (LinearMap.id : M →ₗ[R] M).coprod LinearMap.id
  have fst : changeJets G (LinearMap.fst R M M) z = x := by
    simp only [z, map_mul, changeJets_comp, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
      changeJets_zero, changeJets_id, _root_.mul_one]
  have snd : changeJets G (LinearMap.snd R M M) z = y := by
    simp only [z, map_mul, changeJets_comp, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr,
      changeJets_zero, changeJets_id, _root_.one_mul]
  have add : changeJets G v z = x*y := by
    have hl : v.comp (LinearMap.inl R M M) = LinearMap.id := LinearMap.ext fun m ↦ add_zero m
    have hr : v.comp (LinearMap.inr R M M) = LinearMap.id := LinearMap.ext fun m ↦ zero_add m
    simp only [z, map_mul, changeJets_comp, hl, hr, changeJets_id]
  rw [← add, coords_natural C d v, ← fst, ← snd, coords_natural, coords_natural]
  rfl
/-- The tangent group law in a pointed smooth chart adds its d first-order coordinates. -/
def lieEquivCoordinates : LieModule G M ≃ₗ[R] (Fin d → M) :=
  { Additive.toMul.trans (coords C d) with
    map_add' := fun x y ↦ funext (coords_mul C d x.toMul y.toMul)
    map_smul' := fun r x ↦ funext (coords_natural C d (scalar r) x.toMul) }
variable (G) in
/-- Integral first-order points of a smooth group form a free lattice of the relative dimension. -/
theorem exists_lie_basis (d : ℕ) [SmoothOfRelativeDimension d G.hom] :
    Nonempty (LieModule G R ≃ₗ[R] (Fin d → R)) := by
  obtain ⟨C, hC⟩ := standard_chart_of_smooth (1 : Over.mk sR ⟶ G) d
  have := C.aug.toRingHom.domain_nontrivial
  exact ⟨lieEquivCoordinates C d⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
