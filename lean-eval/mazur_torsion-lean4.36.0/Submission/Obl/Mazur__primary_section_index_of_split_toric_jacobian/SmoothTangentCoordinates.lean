import Mathlib
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.TangentCoordinates
open KaehlerDifferential
noncomputable section
variable {R C M : Type*} [CommRing R] [CommRing C] [Algebra R C]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (a : C →ₐ[R] R)
/-- A lift of an augmented affine chart with coefficients in a square-zero module. -/
abbrev Lifts (M : Type*) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :=
  { b : C →ₐ[R] TrivSqZeroExt R M // (TrivSqZeroExt.fstHom R R M).comp b = a }
variable [Module C M] (action : ∀ (c : C) (m : M), c • m = a c • m)
private def toDerivation (b : Lifts a M) : Derivation R C M :=
  Derivation.mk' ((TrivSqZeroExt.sndHom R M).comp b.val.toLinearMap) fun x y ↦ by
    change (b.val (x*y)).snd = x • (b.val y).snd + y • (b.val x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul,
      show (b.val x).fst = a x from DFunLike.congr_fun b.prop x,
      show (b.val y).fst = a y from DFunLike.congr_fun b.prop y, action, action]
private def ofDerivation (d : Derivation R C M) : Lifts a M :=
  ⟨{ toFun x := ⟨a x, d x⟩
     map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero d)
     map_one' := TrivSqZeroExt.ext (map_one _) d.map_one_eq_zero
     map_add' x y := TrivSqZeroExt.ext (map_add _ _ _) (map_add d x y)
     map_mul' x y := TrivSqZeroExt.ext (map_mul _ _ _) (by
       change d (x*y) = a x • d y + MulOpposite.op (a y) • d x
       rw [d.leibniz, action, action, op_smul_eq_smul])
     commutes' r := TrivSqZeroExt.ext (a.commutes r) (d.map_algebraMap r) }, rfl⟩
/-- Taking the second coordinate identifies lifts with relative derivations. -/
def liftsEquivDerivation : Lifts a M ≃ Derivation R C M where
  toFun := toDerivation a action
  invFun := ofDerivation a action
  left_inv b := Subtype.ext (AlgHom.ext fun x ↦
    TrivSqZeroExt.ext (DFunLike.congr_fun b.prop x).symm rfl)
  right_inv _ := Derivation.ext fun _ ↦ rfl
variable (R C) in
private def chartBasis [Nontrivial C] (d : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension d R C] :
    Module.Basis (Fin d) C Ω[C⁄R] := by
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d (R := R) (S := C)
  have hd : Module.finrank C Ω[C⁄R] = d := by
    apply Nat.cast_injective (R := Cardinal)
    rw [Module.finrank_eq_rank, Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential d]
  exact (Module.finBasis C Ω[C⁄R]).reindex (finCongr hd)
private theorem sectionTower (M : Type*) [AddCommGroup M] [Module R M] :
    letI : Module C M := Module.compHom M a.toRingHom
    IsScalarTower R C M := by
  let : Module C M := Module.compHom M a.toRingHom
  exact ⟨fun r c m ↦ by
    change a (r • c) • m = r • (a c • m)
    rw [show a (r • c) = r • a c from a.toLinearMap.map_smul r c, smul_assoc]⟩
omit [Module C M] in
/-- On a standard smooth chart of dimension d at a section, any module of
first-order coefficients supplies one freely chosen coefficient per coordinate. -/
def liftsEquivCoordinates [Nontrivial C] (d : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension d R C] :
    Lifts a M ≃ (Fin d → M) := by
  let : Module C M := Module.compHom M a.toRingHom
  have := sectionTower a M
  exact ((liftsEquivDerivation a (M := M) (fun _ _ ↦ rfl)).trans
    (linearMapEquivDerivation R C).toEquiv.symm).trans ((chartBasis R C d).constr C).toEquiv.symm
variable {N : Type*} [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
/-- Apply a linear change of infinitesimal coefficients to a lift. -/
def mapLift (u : M →ₗ[R] N) (b : Lifts a M) : Lifts a N :=
  ⟨(TrivSqZeroExt.map u).comp b.val, by
    rw [← AlgHom.comp_assoc, TrivSqZeroExt.fstHom_comp_map, b.prop]⟩
omit [Module C M] in
/-- The same choice of smooth parameters works for every coefficient module. -/
theorem coordinates_natural [Nontrivial C] (d : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension d R C]
    (u : M →ₗ[R] N) (b : Lifts a M) (i : Fin d) :
    liftsEquivCoordinates a d (mapLift a u b) i = u (liftsEquivCoordinates a d b i) := by
  let : Module C M := Module.compHom M a.toRingHom
  let : Module C N := Module.compHom N a.toRingHom
  have := sectionTower a M
  have := sectionTower a N
  let v : M →ₗ[C] N := { u.toAddHom with map_smul' := fun c m ↦ u.map_smul (a c) m }
  let dm := toDerivation a (M := M) (fun _ _ ↦ rfl) b
  let dn := toDerivation a (M := N) (fun _ _ ↦ rfl) (mapLift a u b)
  have H : dn.liftKaehlerDifferential = v.comp dm.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro c
    change dn.liftKaehlerDifferential (D R C c) = v (dm.liftKaehlerDifferential (D R C c))
    rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
    exact TrivSqZeroExt.snd_map u (b.val c)
  exact DFunLike.congr_fun H (chartBasis R C d i)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.TangentCoordinates
