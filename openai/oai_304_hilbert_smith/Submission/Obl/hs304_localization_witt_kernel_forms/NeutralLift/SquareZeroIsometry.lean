-- Adapted from this LOT tree, obligation o237, session x0850,
-- commit be8f73a5c5bfd73435b5b07da65fce22f4a45079, file Submission/Obl/hs304_localization_neutral_form_lift/SquareZeroIsometry.lean.
-- Original provenance comments are retained below.
-- Adapted from this LOT tree, o185, session x0669, commit 2cb23d3.
-- Source: Submission/Obl/hs304_open_support_witt_exactness/SquareZeroIsometry.lean.
-- This helper was unaccepted when adapted; imports are accepted libraries and local helpers.
import Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift.FormsBridge

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [Linear ℚ C]

/-- A square-zero perturbation of the identity has an explicit inverse. -/
def squareZeroIso (X : C) (n : X ⟶ X) (hn : n ≫ n = 0) (r : ℚ) : X ≅ X where
  hom := 𝟙 X + r • n
  inv := 𝟙 X - r • n
  hom_inv_id := by
    simp only [Preadditive.add_comp, Preadditive.comp_sub,
      Category.id_comp, Category.comp_id, Linear.smul_comp, Linear.comp_smul, hn,
      smul_zero]
    abel_nf
  inv_hom_id := by
    simp only [Preadditive.sub_comp, Preadditive.comp_add,
      Category.id_comp, Category.comp_id, Linear.smul_comp, Linear.comp_smul, hn,
      smul_zero]
    abel_nf

variable {D : Duality C}

theorem duality_map_rat_smul {X Y : C} (r : ℚ) (f : X ⟶ Y) :
    D.map (r • f) = r • D.map f := by
  letI := D.additive
  let μ : (X ⟶ Y) →+ (D.obj Y ⟶ D.obj X) := {
    toFun := D.map
    map_zero' := D.functor.map_zero _ _
    map_add' := by intro f g; exact D.functor.map_add }
  exact μ.toRatLinearMap.map_smul r f

/-- The square root 1+r*n transforms a pairing by 1+2*r*n when n is
self-adjoint and square-zero. -/
theorem squareZero_pairing (A : D.Form) (n : A.obj ⟶ A.obj)
    (hn : n ≫ n = 0) (hadj : n ≫ A.pairing.hom = A.pairing.hom ≫ D.map n) (r : ℚ) :
    (squareZeroIso A.obj n hn r).hom ≫ A.pairing.hom ≫
      D.map (squareZeroIso A.obj n hn r).hom =
        A.pairing.hom + (2 * r) • (n ≫ A.pairing.hom) := by
  letI := D.additive
  have hzero : n ≫ A.pairing.hom ≫ D.map n = 0 := by
    rw [← hadj, ← Category.assoc, hn, zero_comp]
  change (𝟙 _ + r • n) ≫ A.pairing.hom ≫ D.map (𝟙 _ + r • n) = _
  rw [show D.map (𝟙 A.obj + r • n) = D.map (𝟙 A.obj) + D.map (r • n) from
    D.functor.map_add, D.map_id, duality_map_rat_smul]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.id_comp,
    Category.comp_id, Linear.smul_comp, Linear.comp_smul]
  simp only [hzero, smul_zero, add_zero]
  rw [← hadj]
  module

/-- A square-zero self-adjoint change of a form is removed integrally by
its explicit half-perturbation isometry. -/
noncomputable def squareZeroTwistIsometry (A B : D.Form) (e : A.obj = B.obj)
    (n : A.obj ⟶ A.obj) (hn : n ≫ n = 0)
    (hadj : n ≫ A.pairing.hom = A.pairing.hom ≫ D.map n)
    (hB : (eqToHom e) ≫ B.pairing.hom ≫ D.map (eqToHom e) =
      A.pairing.hom + n ≫ A.pairing.hom) : B.Isometry A := by
  let k : A.obj ≅ B.obj := eqToIso e
  let u := squareZeroIso A.obj n hn (1 / 2 : ℚ)
  have hu : u.hom ≫ A.pairing.hom ≫ D.map u.hom =
      k.hom ≫ B.pairing.hom ≫ D.map k.hom := by
    rw [squareZero_pairing A n hn hadj]
    norm_num
    exact hB.symm
  refine {
    iso := k.symm ≪≫ u
    preserves := ?_ }
  change (k.inv ≫ u.hom) ≫ A.pairing.hom ≫ D.map (k.inv ≫ u.hom) = B.pairing.hom
  calc
    _ = k.inv ≫ (u.hom ≫ A.pairing.hom ≫ D.map u.hom) ≫ D.map k.inv := by
      simp only [D.map_comp, Category.assoc]
    _ = k.inv ≫ (k.hom ≫ B.pairing.hom ≫ D.map k.hom) ≫ D.map k.inv := by rw [hu]
    _ = _ := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← D.map_comp,
        Iso.inv_hom_id, D.map_id, Category.comp_id]

section Triangles

variable [HasZeroObject C] [∀ m : ℤ, (shiftFunctor C m).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]

/-- Symmetric completions of one lagrangian diagram are isometric. The
difference of the pairings gives a square-zero self-adjoint correction. -/
theorem lagrangian_completion_isometric (A : D.Form) (L : A.Lagrangian)
    (β : A.obj ≅ D.obj A.obj)
    (hβ : β.hom = (D.eta A.obj).hom ≫ D.map β.hom)
    (hv : β.hom ≫ D.map L.inclusion = A.pairing.hom ≫ D.map L.inclusion) :
    Nonempty ((⟨A.obj, β, hβ⟩ : D.Form).Isometry A) := by
  letI := D.additive
  let d : A.obj ⟶ D.obj A.obj := β.hom - A.pairing.hom
  have dmap_sub {X Y : C} (f g : X ⟶ Y) : D.map (f - g) = D.map f - D.map g :=
    D.functor.map_sub
  have hd : d = (D.eta A.obj).hom ≫ D.map d := by
    dsimp only [d]
    rw [dmap_sub, Preadditive.comp_sub, ← hβ, ← A.symmetric]
  have hdi : d ≫ D.map L.inclusion = 0 := by
    simp only [d, Preadditive.sub_comp, hv, sub_self]
  have hid : L.inclusion ≫ d = 0 := by
    calc
      _ = L.inclusion ≫ (D.eta A.obj).hom ≫ D.map d := by rw [← hd]
      _ = (D.eta L.obj).hom ≫ D.map (D.map L.inclusion) ≫ D.map d := by
        rw [← Category.assoc, show L.inclusion ≫ (D.eta A.obj).hom =
          (D.eta L.obj).hom ≫ D.map (D.map L.inclusion) from
            D.bidual.hom.naturality L.inclusion]
        simp only [Category.assoc]
      _ = (D.eta L.obj).hom ≫ D.map (d ≫ D.map L.inclusion) := by rw [D.map_comp]
      _ = 0 := by rw [hdi]; simp only [Duality.map, op_zero, Functor.map_zero, comp_zero]
  obtain ⟨z, hz⟩ := (A.lagrangianTriangle L.obj L.inclusion L.connecting).yoneda_exact₂
    L.distinguished d hid
  change d = (A.pairing.hom ≫ D.map L.inclusion) ≫ z at hz
  let n : A.obj ⟶ A.obj := d ≫ A.pairing.inv
  have hn : n ≫ n = 0 := by
    change (d ≫ A.pairing.inv) ≫ (d ≫ A.pairing.inv) = 0
    calc
      _ = d ≫ A.pairing.inv ≫
          ((A.pairing.hom ≫ D.map L.inclusion) ≫ z) ≫ A.pairing.inv := by
        simpa only [Category.assoc] using
          congrArg (fun q => d ≫ A.pairing.inv ≫ q ≫ A.pairing.inv) hz
      _ = (d ≫ D.map L.inclusion) ≫ z ≫ A.pairing.inv := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = 0 := by rw [hdi, zero_comp]
  have hpair : A.pairing.hom ≫ D.map A.pairing.inv = (D.eta A.obj).hom := by
    calc
      _ = (D.eta A.obj).hom ≫ D.map A.pairing.hom ≫ D.map A.pairing.inv := by
        rw [← Category.assoc, ← A.symmetric]
      _ = _ := by
        rw [← D.map_comp, A.pairing.inv_hom_id, D.map_id, Category.comp_id]
  have hadj : n ≫ A.pairing.hom = A.pairing.hom ≫ D.map n := by
    change (d ≫ A.pairing.inv) ≫ A.pairing.hom =
      A.pairing.hom ≫ D.map (d ≫ A.pairing.inv)
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, D.map_comp]
    rw [← Category.assoc, hpair]
    exact hd
  refine ⟨squareZeroTwistIsometry A ⟨A.obj, β, hβ⟩ rfl n hn hadj ?_⟩
  simp only [eqToHom_refl, D.map_id, Category.id_comp, Category.comp_id,
    n, Category.assoc, Iso.inv_hom_id, d]
  abel

end Triangles

end Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift
