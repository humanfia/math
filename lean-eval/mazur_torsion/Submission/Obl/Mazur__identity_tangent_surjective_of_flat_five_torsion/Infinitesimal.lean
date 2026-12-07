import Mathlib
namespace Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
open AlgebraicGeometry CategoryTheory IsLocalRing MonObj
universe u
noncomputable section
namespace Infinitesimal
variable {S : Scheme.{u}} {R : Type u} [CommRing R] (s : Spec (.of R) ⟶ S)
variable (M : Type u) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
/-- The split square-zero thickening of an affine test scheme by a module. -/
abbrev thickening : Over S :=
  Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R M)) ≫ s)
variable {M} {N : Type u} [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
/-- Change the infinitesimal coefficients by a linear map. -/
def change (f : M →ₗ[R] N) : thickening s N ⟶ thickening s M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ ≫ s = Spec.map _ ≫ s
    rw [← Spec.map_comp_assoc]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun r => TrivSqZeroExt.map_inl _ _))
@[simp] theorem change_id : change s (LinearMap.id (R := R) (M := M)) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map _ = 𝟙 _
  rw [← Spec.map_id, Spec.map_inj]
  exact CommRingCat.hom_ext (RingHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp))
variable {P : Type u} [AddCommGroup P] [Module R P] [Module Rᵐᵒᵖ P] [IsCentralScalar R P]
@[reassoc] theorem change_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    change s g ≫ change s f = change s (g.comp f) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, Spec.map_inj]
  exact CommRingCat.hom_ext (RingHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp))
/-- The zero section of the thickening. -/
def zeroSection : Over.mk s ⟶ thickening s M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R M).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ ≫ s = s
    rw [← Spec.map_comp_assoc, show (CommRingCat.ofHom (TrivSqZeroExt.inlHom R M) ≫
      CommRingCat.ofHom (TrivSqZeroExt.fstHom R R M).toRingHom) = 𝟙 _ from rfl, Spec.map_id,
      Category.id_comp])
def projection : thickening s M ⟶ Over.mk s :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R M))) rfl
theorem change_zero : change s (0 : M →ₗ[R] N) = projection s ≫ zeroSection s := by
  apply Over.OverMorphism.ext
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, Spec.map_inj]
  exact CommRingCat.hom_ext (RingHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp))
local instance localThickening [IsLocalRing R] : IsLocalRing (TrivSqZeroExt R M) where
  isUnit_or_isUnit_of_add_one {_ _} h :=
    (IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg TrivSqZeroExt.fst h)).imp
      TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
theorem maps_ext {C D : CommRingCat.{u}} [IsLocalRing C] [IsLocalRing D]
    (u v : C ⟶ D) [IsLocalHom u.hom] (huv : ∀ x y : C, u x = u y → v x = v y → x = y)
    {X : Scheme.{u}} {a b : Spec C ⟶ X} (h₁ : Spec.map u ≫ a = Spec.map u ≫ b)
    (h₂ : Spec.map v ≫ a = Spec.map v ≫ b) : a = b := by
  have h : a (closedPoint C) = b (closedPoint C) := by
    rw [← Spec_closedPoint (f := u)]
    exact congrArg (fun f : Spec D ⟶ X => f (closedPoint D)) h₁
  let x := a (closedPoint C)
  obtain ⟨af, ha⟩ : ∃ af : X.presheaf.stalk x ⟶ C,
      Spec.map af ≫ X.fromSpecStalk x = a := ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk a⟩
  obtain ⟨bf, hb⟩ : ∃ bf : X.presheaf.stalk x ⟶ C,
      Spec.map bf ≫ X.fromSpecStalk x = b := by
    dsimp [x]
    rw [h]
    exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk b⟩
  have eq_comp (w : C ⟶ D) (hw : Spec.map w ≫ a = Spec.map w ≫ b) : af ≫ w = bf ≫ w := by
    rw [← ha, ← hb, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
      cancel_mono, Spec.map_inj] at hw
    exact hw
  have eq : af = bf := by
    ext r
    exact huv _ _ (congr($(eq_comp u h₁) r)) (congr($(eq_comp v h₂) r))
  exact ha.symm.trans (eq ▸ hb)
/-- A point with two independent first-order parameters is determined by its
restrictions to the two coordinate axes. -/
theorem axes_ext [IsLocalRing R] {G : Over S} {a b : thickening s (M × M) ⟶ G}
    (h₁ : change s (LinearMap.fst R M M) ≫ a = change s (LinearMap.fst R M M) ≫ b)
    (h₂ : change s (LinearMap.snd R M M) ≫ a = change s (LinearMap.snd R M M) ≫ b) :
    a = b := by
  let f := CommRingCat.ofHom (TrivSqZeroExt.map (LinearMap.fst R M M)).toRingHom
  let g := CommRingCat.ofHom (TrivSqZeroExt.map (LinearMap.snd R M M)).toRingHom
  have : IsLocalHom f.hom := ⟨fun x hx => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    (by simpa [f] using TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hx)⟩
  apply Over.OverMorphism.ext
  refine maps_ext f g ?_ (congrArg (·.left) h₁) (congrArg (·.left) h₂)
  intro x y h₁ h₂
  exact TrivSqZeroExt.ext (by simpa [f] using congrArg TrivSqZeroExt.fst h₁)
    (Prod.ext (by simpa [f] using congrArg TrivSqZeroExt.snd h₁)
      (by simpa [g] using congrArg TrivSqZeroExt.snd h₂))
/-- Group multiplication adds the infinitesimal coefficients at the identity. -/
theorem change_add [IsLocalRing R] {G : Over S} [MonObj G]
    (z : thickening s M ⟶ G) (hz : zeroSection s ≫ z = 1) (f g : M →ₗ[R] M) :
    change s (f + g) ≫ z = (change s f ≫ z) * (change s g ≫ z) := by
  let i := LinearMap.inl R M M
  let j := LinearMap.inr R M M
  have zero_comp : change s (0 : M →ₗ[R] M) ≫ z = 1 := by
    rw [change_zero, Category.assoc, hz, comp_one]
  have h : change s (i + j) ≫ z = (change s i ≫ z) * (change s j ≫ z) := by
    apply axes_ext s
    · simp only [comp_mul, change_comp_assoc, LinearMap.comp_add, i, j,
        LinearMap.fst_comp_inl, LinearMap.fst_comp_inr, add_zero, zero_comp, _root_.mul_one]
    · simp only [comp_mul, change_comp_assoc, LinearMap.comp_add, i, j,
        LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, zero_add, zero_comp, _root_.one_mul]
  let v := f.coprod g
  have h' := congrArg (change s v ≫ ·) h
  simpa only [comp_mul, change_comp_assoc, LinearMap.comp_add, v, i, j,
    LinearMap.coprod_inl, LinearMap.coprod_inr] using h'
/-- On infinitesimal points at the identity, taking the n-th power is
multiplication by n on the square-zero coefficients. -/
theorem pow_eq_change [IsLocalRing R] {G : Over S} [MonObj G]
    (z : thickening s M ⟶ G) (hz : zeroSection s ≫ z = 1) (n : ℕ) :
    z ^ n = change s (n • (LinearMap.id : M →ₗ[R] M)) ≫ z := by
  induction n with
  | zero => simp [change_zero, hz]
  | succ n ih =>
    rw [pow_succ, succ_nsmul, change_add s z hz, change_id, Category.id_comp, ih]
end Infinitesimal
end
end Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
