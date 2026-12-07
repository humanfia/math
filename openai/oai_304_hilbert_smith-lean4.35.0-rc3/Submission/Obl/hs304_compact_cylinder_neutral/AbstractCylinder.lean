-- Adapted from this LOT tree, obligation o170, session x0628, commit 142fd95,
-- Submission/Lib/HS304NeutralCylinder/Cylinder.lean.
-- The form bridge is imported from ACCEPTED HS304WittBridge.
-- Adapted from: here:o170 (session x0628, Submission/Obl/hs304_compact_witt_homotopy/AbstractCylinder.lean).
import Submission.Obl.hs304_compact_cylinder_neutral.WeakLagrangian
import Submission.Obl.hs304_compact_cylinder_neutral.EndpointAlgebra

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

/-!
# The neutral cylinder for arbitrary exact dualities

Let `F₀ F₁ : 𝒦 → 𝒴` be exact duality functors (the pushes along the two end
slices of a cylinder) and `Fp : 𝒴 → 𝒦` an exact duality functor (the push along
the cylinder projection) whose composites with `F₀`, `F₁` are compatibly
isomorphic to the identity. The dualities are ARBITRARY: they are only related
to the actual sheaf operations through these functors.

The geometric input is concrete and duality-free (`CylinderData`): a left
adjoint `P` of `Fp` with invertible unit (constant cylinder), a right adjoint
`R` of `Fp` (relative duality of the interval), restriction maps
`r_t : P ⟶ F_t` adjoint to the inverse of the actual composition identification,
boundary maps `b_t : F_t ⟶ R` with opposite traces at the two ends, and the
distinguished boundary triangle `P A ⟶ F₀ A ⊞ F₁ A ⟶ R A ⟶ P A⟦1⟧`.

Representability (`Hom(C, E (P A)) ≅ Hom(Fp C, D A)`, from the duality
comparison of `Fp` and the adjunction) identifies `R A` with `E (P A)` and the
boundary map with the pairing of the endpoint form; the projection splits the
restriction, which makes the defect of the connecting map square-zero, and
`WeakLagrangian.isNeutral_of_weakLagrangian` produces an actual lagrangian.
-/

namespace Submission.Obl.hs304_compact_cylinder_neutral

open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite

namespace AbstractCylinder

open Submission.Lib.HS304SheafWitt

universe v₁ v₂ u₁ u₂

section Transpose

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ] (D : Duality C)

theorem bidual_nat {X Y : C} (f : X ⟶ Y) :
    f ≫ (D.eta Y).hom = (D.eta X).hom ≫ D.map (D.map f) :=
  D.bidual.hom.naturality f

/-- Transposition of a possibly degenerate pairing. -/
def tr {X Y : C} (f : X ⟶ D.obj Y) : Y ⟶ D.obj X := (D.eta Y).hom ≫ D.map f

theorem tr_tr {X Y : C} (f : X ⟶ D.obj Y) : tr D (tr D f) = f := by
  unfold tr
  rw [D.map_comp, ← Category.assoc, ← bidual_nat D f, Category.assoc]
  have hc : (D.eta (D.obj Y)).hom ≫ D.map (D.eta Y).hom = 𝟙 _ := D.coherence Y
  rw [hc, Category.comp_id]

theorem tr_comp_left {X X' Y : C} (g : X' ⟶ X) (f : X ⟶ D.obj Y) :
    tr D (g ≫ f) = tr D f ≫ D.map g := by
  simp [tr]

theorem tr_comp_right {X Y Y' : C} (f : X ⟶ D.obj Y) (h : Y' ⟶ Y) :
    tr D (f ≫ D.map h) = h ≫ tr D f := by
  unfold tr
  rw [D.map_comp, ← Category.assoc, ← bidual_nat D h, Category.assoc]

theorem tr_injective {X Y : C} {f g : X ⟶ D.obj Y} (h : tr D f = tr D g) : f = g := by
  rw [← tr_tr D f, h, tr_tr]

theorem tr_neg [D.functor.Additive] {X Y : C} (f : X ⟶ D.obj Y) : tr D (-f) = -tr D f := by
  simp [tr, Duality.map]

theorem form_tr (A : D.Form) : tr D A.pairing.hom = A.pairing.hom := A.symmetric.symm

end Transpose

section Represent

variable {𝒦 : Type u₁} [Category.{v₁} 𝒦] [Preadditive 𝒦] [HasShift 𝒦 ℤ]
  {𝒴 : Type u₂} [Category.{v₂} 𝒴] [Preadditive 𝒴] [HasShift 𝒴 ℤ]
  {D : Duality 𝒦} {E : Duality 𝒴}
  (Fp : DualityFunctor E D) {P : 𝒦 ⥤ 𝒴} (adj : P ⊣ Fp.functor) (a : 𝒦)

/-- Maps into the dual of the constant cylinder are maps out of their
projection: `Hom(C, E (P a)) ≃ Hom(Fp C, D a)`. -/
def rho {C : 𝒴} (f : C ⟶ E.obj (P.obj a)) : Fp.functor.obj C ⟶ D.obj a :=
  tr D (adj.homEquiv a (E.obj C) (tr E f) ≫ (Fp.compare C).hom)

/-- The inverse of `rho`. -/
def rhoInv {C : 𝒴} (k : Fp.functor.obj C ⟶ D.obj a) : C ⟶ E.obj (P.obj a) :=
  tr E ((adj.homEquiv a (E.obj C)).symm (tr D k ≫ (Fp.compare C).inv))

theorem rho_rhoInv {C : 𝒴} (k : Fp.functor.obj C ⟶ D.obj a) :
    rho Fp adj a (rhoInv Fp adj a k) = k := by
  simp [rho, rhoInv, tr_tr]

theorem rho_injective {C : 𝒴} {f g : C ⟶ E.obj (P.obj a)}
    (h : rho Fp adj a f = rho Fp adj a g) : f = g := by
  unfold rho at h
  have h1 := tr_injective D h
  have h2 : adj.homEquiv a (E.obj C) (tr E f) = adj.homEquiv a (E.obj C) (tr E g) := by
    simpa using congrArg (fun z => z ≫ (Fp.compare C).inv) h1
  exact tr_injective E ((adj.homEquiv a (E.obj C)).injective h2)

theorem rho_naturality {C C' : 𝒴} (g : C ⟶ C') (f : C' ⟶ E.obj (P.obj a)) :
    rho Fp adj a (g ≫ f) = Fp.functor.map g ≫ rho Fp adj a f := by
  unfold rho
  rw [tr_comp_left E g f, Adjunction.homEquiv_naturality_right, Category.assoc,
    Fp.naturality g, ← Category.assoc, tr_comp_right]

theorem rho_neg [D.functor.Additive] [E.functor.Additive] [Fp.functor.Additive] {C : 𝒴}
    (f : C ⟶ E.obj (P.obj a)) : rho Fp adj a (-f) = -rho Fp adj a f := by
  unfold rho
  rw [tr_neg, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Fp.functor.map_neg,
    Preadditive.comp_neg, Preadditive.neg_comp, tr_neg]

/-- The pairing of a pushed form, with its object written as the image object. -/
def pushedPairing (F : DualityFunctor D E) (A : D.Form) :
    F.functor.obj A.obj ⟶ E.obj (F.functor.obj A.obj) :=
  F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom

theorem pushedPairing_eq (F : DualityFunctor D E) (A : D.Form) :
    (F.mapForm A).pairing.hom = pushedPairing F A := rfl

theorem tr_pushedPairing (F : DualityFunctor D E) (A : D.Form) :
    tr E (pushedPairing F A) = pushedPairing F A :=
  form_tr E (F.mapForm A)

/-- The pushed form at an end slice, seen through the projection, is the
original form transported by the specified identity comparison. -/
theorem rho_endpoint (F : DualityFunctor D E) (ψ : (F.comp Fp).IdentityComparison)
    (A : D.Form) (r : P.obj A.obj ⟶ F.functor.obj A.obj)
    (hr : adj.homEquiv _ _ r = ψ.iso.inv.app A.obj) :
    rho Fp adj A.obj (pushedPairing F A ≫ E.map r) =
      ψ.iso.hom.app A.obj ≫ A.pairing.hom := by
  let ψh : Fp.functor.obj (F.functor.obj A.obj) ⟶ A.obj := ψ.iso.hom.app A.obj
  let ψhD : Fp.functor.obj (F.functor.obj (D.obj A.obj)) ⟶ D.obj A.obj := ψ.iso.hom.app (D.obj A.obj)
  let ψi : A.obj ⟶ Fp.functor.obj (F.functor.obj A.obj) := ψ.iso.inv.app A.obj
  have hψ : ψi ≫ ψh = 𝟙 A.obj := ψ.iso.inv_hom_id_app A.obj
  have hcoh : Fp.functor.map (F.compare A.obj).hom ≫ (Fp.compare (F.functor.obj A.obj)).hom =
      ψhD ≫ D.map ψh := (ψ.coherent A.obj).symm
  have hnat : Fp.functor.map (F.functor.map A.pairing.hom) ≫ ψhD = ψh ≫ A.pairing.hom :=
    ψ.iso.hom.naturality A.pairing.hom
  have hr' : adj.homEquiv _ _ r = ψi := hr
  have hinner : adj.homEquiv A.obj (E.obj (F.functor.obj A.obj))
      (tr E (pushedPairing F A ≫ E.map r)) ≫ (Fp.compare (F.functor.obj A.obj)).hom =
      A.pairing.hom ≫ D.map ψh := by
    calc _ = (ψi ≫ Fp.functor.map (pushedPairing F A)) ≫ (Fp.compare (F.functor.obj A.obj)).hom := by
          rw [tr_comp_right, tr_pushedPairing, Adjunction.homEquiv_naturality_right, hr']
      _ = ψi ≫ Fp.functor.map (F.functor.map A.pairing.hom) ≫
          (Fp.functor.map (F.compare A.obj).hom ≫ (Fp.compare (F.functor.obj A.obj)).hom) := by
          simp only [pushedPairing, Functor.map_comp, Category.assoc]
      _ = ψi ≫ (Fp.functor.map (F.functor.map A.pairing.hom) ≫ ψhD) ≫ D.map ψh := by
          rw [hcoh]; simp only [Category.assoc]
      _ = A.pairing.hom ≫ D.map ψh := by
          rw [hnat, ← Category.assoc, ← Category.assoc, hψ, Category.id_comp]
  unfold rho
  rw [hinner, tr_comp_right, form_tr]
  rfl

end Represent

end AbstractCylinder
end Submission.Obl.hs304_compact_cylinder_neutral

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite

namespace AbstractCylinder

open Submission.Lib.HS304SheafWitt

universe v₁ v₂ u₁ u₂

open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

section Cylinder

variable {𝒦 : Type u₁} [Category.{v₁} 𝒦] [Preadditive 𝒦] [HasShift 𝒦 ℤ]
  [HasZeroObject 𝒦] [∀ n : ℤ, (shiftFunctor 𝒦 n).Additive] [Pretriangulated 𝒦]
  {𝒴 : Type u₂} [Category.{v₂} 𝒴] [Preadditive 𝒴] [HasShift 𝒴 ℤ]
  [HasZeroObject 𝒴] [∀ n : ℤ, (shiftFunctor 𝒴 n).Additive] [Pretriangulated 𝒴]
  [HasBinaryBiproducts 𝒴]
  {D : Duality 𝒦} {E : Duality 𝒴}

/-- The concrete, duality-free cylinder input: constant cylinder `P ⊣ Fp` with
invertible unit, a right adjoint `R` of the projection (relative duality of the
interval), the end restrictions and boundary maps, and the boundary triangle. -/
structure CylinderData (F₀ F₁ : 𝒦 ⥤ 𝒴) (Fp : 𝒴 ⥤ 𝒦) where
  P : 𝒦 ⥤ 𝒴
  adjP : P ⊣ Fp
  unit_isIso : ∀ A : 𝒦, IsIso (adjP.unit.app A)
  R : 𝒦 ⥤ 𝒴
  adjR : Fp ⊣ R
  κ₀ : F₀ ⋙ Fp ≅ 𝟭 𝒦
  κ₁ : F₁ ⋙ Fp ≅ 𝟭 𝒦
  r₀ : ∀ A : 𝒦, P.obj A ⟶ F₀.obj A
  r₁ : ∀ A : 𝒦, P.obj A ⟶ F₁.obj A
  unit_r₀ : ∀ A : 𝒦, adjP.unit.app A ≫ Fp.map (r₀ A) = κ₀.inv.app A
  unit_r₁ : ∀ A : 𝒦, adjP.unit.app A ≫ Fp.map (r₁ A) = κ₁.inv.app A
  b₀ : ∀ A : 𝒦, F₀.obj A ⟶ R.obj A
  b₁ : ∀ A : 𝒦, F₁.obj A ⟶ R.obj A
  b₀_counit : ∀ A : 𝒦, Fp.map (b₀ A) ≫ adjR.counit.app A = κ₀.hom.app A
  b₁_counit : ∀ A : 𝒦, Fp.map (b₁ A) ≫ adjR.counit.app A = -κ₁.hom.app A
  w : ∀ A : 𝒦, R.obj A ⟶ (P.obj A)⟦(1 : ℤ)⟧
  distinguished : ∀ A : 𝒦,
    Triangle.mk (biprod.lift (r₀ A) (r₁ A)) (biprod.desc (b₀ A) (b₁ A)) (w A) ∈ distTriang 𝒴

/-- The endpoint form: the push of `A` to the `0` end, orthogonal to the
negative of its push to the `1` end. -/
noncomputable def cylinderForm (F₀ F₁ : DualityFunctor D E) (A : D.Form) : E.Form :=
  letI := E.additive
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.sharedForm E ((Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentForm E (F₀.mapForm A)).orthogonalSum
    (Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentForm E (F₁.mapForm A)).neg)

theorem cylinderForm_pairing (F₀ F₁ : DualityFunctor D E) (A : D.Form) :
    (cylinderForm F₀ F₁ A).pairing.hom =
      (biprod.fst ≫ pushedPairing F₀ A ≫ E.map biprod.fst) +
        (biprod.snd ≫ (-pushedPairing F₁ A) ≫ E.map biprod.snd) := rfl


/-- **The neutral cylinder.** For arbitrary exact dualities, exact pushes along
the two end slices and the projection, compatible with the identity, and the
concrete cylinder data, the endpoint form `F₀ A ⊥ -(F₁ A)` is neutral. -/
theorem cylinderForm_isNeutral [Linear ℝ 𝒴] (hE : E.IsExact)
    (F₀ F₁ : ExactDualityFunctor D E) (Fp : ExactDualityFunctor E D)
    (cd : CylinderData F₀.functor F₁.functor Fp.functor)
    (ψ₀ : (F₀.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (ψ₁ : (F₁.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (A : D.Form) : (cylinderForm F₀.toDualityFunctor F₁.toDualityFunctor A).IsNeutral := by
  letI := E.additive
  letI := D.additive
  letI := Fp.additive
  letI := F₀.additive
  letI := F₁.additive
  letI := E.commShift
  letI := Fp.commShift
  -- correction automorphisms between the actual and the specified identifications
  let θ₀ : A.obj ≅ A.obj := (cd.κ₀.app A.obj).symm ≪≫ ψ₀.iso.app A.obj
  let θ₁ : A.obj ≅ A.obj := (cd.κ₁.app A.obj).symm ≪≫ ψ₁.iso.app A.obj
  let r₀' : cd.P.obj A.obj ⟶ F₀.functor.obj A.obj := cd.r₀ A.obj ≫ F₀.functor.map θ₀.inv
  let r₁' : cd.P.obj A.obj ⟶ F₁.functor.obj A.obj := cd.r₁ A.obj ≫ F₁.functor.map θ₁.inv
  let b₀' : F₀.functor.obj A.obj ⟶ cd.R.obj A.obj := F₀.functor.map θ₀.hom ≫ cd.b₀ A.obj
  let b₁' : F₁.functor.obj A.obj ⟶ cd.R.obj A.obj := F₁.functor.map θ₁.hom ≫ cd.b₁ A.obj
  have hr₀ : cd.adjP.homEquiv _ _ r₀' = ψ₀.iso.inv.app A.obj := by
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, cd.unit_r₀]
    have hn : cd.κ₀.inv.app A.obj ≫ Fp.functor.map (F₀.functor.map θ₀.inv) =
        θ₀.inv ≫ cd.κ₀.inv.app A.obj := (cd.κ₀.inv.naturality θ₀.inv).symm
    rw [hn]
    have hθ : θ₀.inv = ψ₀.iso.inv.app A.obj ≫ cd.κ₀.hom.app A.obj := rfl
    rw [hθ]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun z => ψ₀.iso.inv.app A.obj ≫ z) (Iso.hom_inv_id_app cd.κ₀ A.obj)).trans
        (Category.comp_id _))
  have hr₁ : cd.adjP.homEquiv _ _ r₁' = ψ₁.iso.inv.app A.obj := by
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, cd.unit_r₁]
    have hn : cd.κ₁.inv.app A.obj ≫ Fp.functor.map (F₁.functor.map θ₁.inv) =
        θ₁.inv ≫ cd.κ₁.inv.app A.obj := (cd.κ₁.inv.naturality θ₁.inv).symm
    rw [hn]
    have hθ : θ₁.inv = ψ₁.iso.inv.app A.obj ≫ cd.κ₁.hom.app A.obj := rfl
    rw [hθ]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun z => ψ₁.iso.inv.app A.obj ≫ z) (Iso.hom_inv_id_app cd.κ₁ A.obj)).trans
        (Category.comp_id _))
  have hb₀ : Fp.functor.map b₀' ≫ cd.adjR.counit.app A.obj = ψ₀.iso.hom.app A.obj := by
    rw [Fp.functor.map_comp, Category.assoc, cd.b₀_counit]
    have hn : Fp.functor.map (F₀.functor.map θ₀.hom) ≫ cd.κ₀.hom.app A.obj =
        cd.κ₀.hom.app A.obj ≫ θ₀.hom := cd.κ₀.hom.naturality θ₀.hom
    rw [hn]
    exact Iso.hom_inv_id_app_assoc cd.κ₀ A.obj (ψ₀.iso.hom.app A.obj)
  have hb₁ : Fp.functor.map b₁' ≫ cd.adjR.counit.app A.obj = -ψ₁.iso.hom.app A.obj := by
    rw [Fp.functor.map_comp, Category.assoc, cd.b₁_counit, Preadditive.comp_neg]
    have hn : Fp.functor.map (F₁.functor.map θ₁.hom) ≫ cd.κ₁.hom.app A.obj =
        cd.κ₁.hom.app A.obj ≫ θ₁.hom := cd.κ₁.hom.naturality θ₁.hom
    rw [hn]
    exact congrArg Neg.neg (Iso.hom_inv_id_app_assoc cd.κ₁ A.obj (ψ₁.iso.hom.app A.obj))
  -- the representability isomorphism `R A ≅ E (P A)`
  let Ψ : cd.R.obj A.obj ⟶ E.obj (cd.P.obj A.obj) :=
    rhoInv Fp.toDualityFunctor cd.adjP A.obj (cd.adjR.counit.app A.obj ≫ A.pairing.hom)
  let Ψ' : E.obj (cd.P.obj A.obj) ⟶ cd.R.obj A.obj :=
    cd.adjR.homEquiv _ _ (rho Fp.toDualityFunctor cd.adjP A.obj (𝟙 _) ≫ A.pairing.inv)
  have hΨ'c : Fp.functor.map Ψ' ≫ cd.adjR.counit.app A.obj =
      rho Fp.toDualityFunctor cd.adjP A.obj (𝟙 _) ≫ A.pairing.inv := by
    exact (cd.adjR.homEquiv_counit (g := Ψ')).symm.trans (Equiv.symm_apply_apply _ _)
  have hρΨ : rho Fp.toDualityFunctor cd.adjP A.obj Ψ = cd.adjR.counit.app A.obj ≫ A.pairing.hom :=
    rho_rhoInv _ _ _ _
  have hΨΨ' : Ψ ≫ Ψ' = 𝟙 _ := by
    apply (cd.adjR.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Fp.functor.map_comp,
      Category.assoc, hΨ'c, ← Category.assoc, ← rho_naturality, Category.comp_id, hρΨ,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Fp.functor.map_id, Category.id_comp]
  have hΨ'Ψ : Ψ' ≫ Ψ = 𝟙 _ := by
    apply rho_injective Fp.toDualityFunctor cd.adjP A.obj
    rw [rho_naturality, hρΨ, ← Category.assoc, hΨ'c, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  let ℓ' : cd.P.obj A.obj ⟶ F₀.functor.obj A.obj ⊞ F₁.functor.obj A.obj := biprod.lift r₀' r₁'
  have hv : (cylinderForm F₀.toDualityFunctor F₁.toDualityFunctor A).pairing.hom ≫ E.map ℓ' =
      biprod.desc b₀' b₁' ≫ Ψ := by
    rw [cylinderForm_pairing]
    change ((biprod.fst ≫ pushedPairing F₀.toDualityFunctor A ≫ E.map biprod.fst) +
        (biprod.snd ≫ (-pushedPairing F₁.toDualityFunctor A) ≫ E.map biprod.snd) :
          F₀.functor.obj A.obj ⊞ F₁.functor.obj A.obj ⟶
            E.obj (F₀.functor.obj A.obj ⊞ F₁.functor.obj A.obj)) ≫ E.map ℓ' =
      biprod.desc b₀' b₁' ≫ Ψ
    apply biprod.hom_ext'
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        biprod.inl_fst_assoc, biprod.inl_snd_assoc, zero_comp, add_zero, biprod.inl_desc_assoc]
      rw [← Duality.map_comp, biprod.lift_fst]
      apply rho_injective Fp.toDualityFunctor cd.adjP A.obj
      rw [rho_endpoint Fp.toDualityFunctor cd.adjP F₀.toDualityFunctor ψ₀ A r₀' hr₀,
        rho_naturality, hρΨ, ← Category.assoc, hb₀]
      rfl
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        biprod.inr_fst_assoc, biprod.inr_snd_assoc, zero_comp, zero_add, biprod.inr_desc_assoc]
      rw [← Duality.map_comp, biprod.lift_snd, Preadditive.neg_comp]
      apply rho_injective Fp.toDualityFunctor cd.adjP A.obj
      rw [rho_neg, rho_endpoint Fp.toDualityFunctor cd.adjP F₁.toDualityFunctor ψ₁ A r₁' hr₁,
        rho_naturality, hρΨ, ← Category.assoc, hb₁]
      exact (Preadditive.neg_comp _ _).symm
  let δ₀ : E.obj (cd.P.obj A.obj) ⟶ (cd.P.obj A.obj)⟦(1 : ℤ)⟧ := Ψ' ≫ cd.w A.obj
  have hdist : (cylinderForm F₀.toDualityFunctor F₁.toDualityFunctor A).lagrangianTriangle
      (cd.P.obj A.obj) ℓ' δ₀ ∈ distTriang 𝒴 := by
    let M : F₀.functor.obj A.obj ⊞ F₁.functor.obj A.obj ≅
        F₀.functor.obj A.obj ⊞ F₁.functor.obj A.obj :=
      biprod.mapIso (F₀.functor.mapIso θ₀) (F₁.functor.mapIso θ₁)
    let e₃ : E.obj (cd.P.obj A.obj) ≅ cd.R.obj A.obj := ⟨Ψ', Ψ, hΨ'Ψ, hΨΨ'⟩
    refine isomorphic_distinguished _ (cd.distinguished A.obj) _
      (Triangle.isoMk _ _ (Iso.refl _) M e₃ ?_ ?_ ?_)
    · change biprod.lift r₀' r₁' ≫
          biprod.map (F₀.functor.map θ₀.hom) (F₁.functor.map θ₁.hom) =
        𝟙 _ ≫ biprod.lift (cd.r₀ A.obj) (cd.r₁ A.obj)
      apply biprod.hom_ext
      · simp [r₀', ← Functor.map_comp]
      · simp [r₁', ← Functor.map_comp]
    · change ((cylinderForm F₀.toDualityFunctor F₁.toDualityFunctor A).pairing.hom ≫
          E.map ℓ') ≫ Ψ' =
        biprod.map (F₀.functor.map θ₀.hom) (F₁.functor.map θ₁.hom) ≫
          biprod.desc (cd.b₀ A.obj) (cd.b₁ A.obj)
      have hd : biprod.desc b₀' b₁' =
          biprod.map (F₀.functor.map θ₀.hom) (F₁.functor.map θ₁.hom) ≫
            biprod.desc (cd.b₀ A.obj) (cd.b₁ A.obj) := by
        apply biprod.hom_ext'
        · simp [b₀']
        · simp [b₁']
      exact (congrArg (fun z => z ≫ Ψ') hv).trans ((Category.assoc _ _ _).trans
        ((congrArg (fun z => biprod.desc b₀' b₁' ≫ z) hΨΨ').trans ((Category.comp_id _).trans hd)))
    · change δ₀ ≫ (shiftFunctor 𝒴 (1 : ℤ)).map (𝟙 _) = Ψ' ≫ cd.w A.obj
      simp [δ₀]
  have hsq : ∀ m : (cd.P.obj A.obj)⟦(1 : ℤ)⟧ ⟶ E.obj (cd.P.obj A.obj), m ≫ δ₀ = 0 := by
    -- the projection splits the end restriction, so it kills the connecting map
    have hr₀iso : IsIso (Fp.functor.map r₀') := by
      have hu := cd.unit_isIso A.obj
      have h1 : cd.adjP.unit.app A.obj ≫ Fp.functor.map r₀' = ψ₀.iso.inv.app A.obj :=
        (cd.adjP.homEquiv_unit (f := r₀')).symm.trans hr₀
      have h2 : Fp.functor.map r₀' =
          ((asIso (cd.adjP.unit.app A.obj)).symm ≪≫ (ψ₀.iso.app A.obj).symm).hom :=
        (IsIso.eq_inv_comp _).mpr h1
      rw [h2]
      exact Iso.isIso_hom _
    have hmono : Mono (Fp.functor.map ℓ') := by
      have hfac : Fp.functor.map ℓ' ≫ Fp.functor.map biprod.fst = Fp.functor.map r₀' := by
        rw [← Functor.map_comp, biprod.lift_fst]
      exact mono_of_mono_fac hfac
    have hT := Fp.distinguished _ hdist
    have h3 := Triangle.mor₃_eq_zero_of_mono₁ _ hT hmono
    have hFδ : Fp.functor.map δ₀ = 0 := by
      have h4 : Fp.functor.map δ₀ ≫
          (Fp.functor.commShiftIso (1 : ℤ)).hom.app (cd.P.obj A.obj) = 0 := h3
      rw [← cancel_mono ((Fp.functor.commShiftIso (1 : ℤ)).hom.app (cd.P.obj A.obj)),
        zero_comp]
      exact h4
    intro m
    obtain ⟨h', hh'⟩ : ∃ h' : cd.P.obj A.obj ⟶ cd.P.obj A.obj,
        (shiftFunctor 𝒴 (1 : ℤ)).map h' = m ≫ δ₀ :=
      ⟨(shiftFunctor 𝒴 (1 : ℤ)).preimage (m ≫ δ₀), Functor.map_preimage _ _⟩
    have hFh : Fp.functor.map ((shiftFunctor 𝒴 (1 : ℤ)).map h') = 0 := by
      rw [hh', Functor.map_comp, hFδ, comp_zero]
    have hFh' : Fp.functor.map h' = 0 := by
      have hn := Fp.functor.commShiftIso_hom_naturality h' (1 : ℤ)
      rw [hFh, zero_comp] at hn
      have h5 : (shiftFunctor 𝒦 (1 : ℤ)).map (Fp.functor.map h') = 0 := by
        rw [← cancel_epi ((Fp.functor.commShiftIso (1 : ℤ)).hom.app (cd.P.obj A.obj)),
          comp_zero]
        exact hn.symm
      apply (shiftFunctor 𝒦 (1 : ℤ)).map_injective
      rw [h5, Functor.map_zero]
    have hh'0 : h' = 0 := by
      apply (cd.adjP.homEquiv _ _).injective
      rw [Adjunction.homEquiv_unit, hFh', comp_zero, Adjunction.homEquiv_unit,
        Functor.map_zero, comp_zero]
    rw [← hh', hh'0, Functor.map_zero]
  exact WeakLagrangian.isNeutral_of_weakLagrangian hE _ ℓ' δ₀ hdist hsq


/-- Transport cylinder data along natural isomorphisms of the three functors,
e.g. from the actual compact-source direct images to specified exact pushes. -/
noncomputable def CylinderData.transport {F₀ F₁ G₀ G₁ : 𝒦 ⥤ 𝒴} {Fp Gp : 𝒴 ⥤ 𝒦}
    (cd : CylinderData G₀ G₁ Gp) (e₀ : F₀ ≅ G₀) (e₁ : F₁ ≅ G₁) (ep : Fp ≅ Gp) :
    CylinderData F₀ F₁ Fp where
  P := cd.P
  adjP := cd.adjP.ofNatIsoRight ep.symm
  unit_isIso A := by
    have hu := cd.unit_isIso A
    simp only [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
      Iso.symm_hom]
    infer_instance
  R := cd.R
  adjR := cd.adjR.ofNatIsoLeft ep.symm
  κ₀ := Functor.isoWhiskerRight e₀ Fp ≪≫ Functor.isoWhiskerLeft G₀ ep ≪≫ cd.κ₀
  κ₁ := Functor.isoWhiskerRight e₁ Fp ≪≫ Functor.isoWhiskerLeft G₁ ep ≪≫ cd.κ₁
  r₀ A := cd.r₀ A ≫ e₀.inv.app A
  r₁ A := cd.r₁ A ≫ e₁.inv.app A
  unit_r₀ A := by
    simp only [Adjunction.ofNatIsoRight_unit, Iso.symm_hom, Functor.map_comp,
      Category.assoc, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
      Functor.isoWhiskerLeft_inv, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [← ep.inv.naturality_assoc, ← Category.assoc, cd.unit_r₀]
  unit_r₁ A := by
    simp only [Adjunction.ofNatIsoRight_unit, Iso.symm_hom, Functor.map_comp,
      Category.assoc, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
      Functor.isoWhiskerLeft_inv, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [← ep.inv.naturality_assoc, ← Category.assoc, cd.unit_r₁]
  b₀ A := e₀.hom.app A ≫ cd.b₀ A
  b₁ A := e₁.hom.app A ≫ cd.b₁ A
  b₀_counit A := by
    simp only [Adjunction.ofNatIsoLeft_counit, Iso.symm_inv, Functor.map_comp,
      Category.assoc, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [ep.hom.naturality_assoc, cd.b₀_counit]
  b₁_counit A := by
    simp only [Adjunction.ofNatIsoLeft_counit, Iso.symm_inv, Functor.map_comp,
      Category.assoc, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [ep.hom.naturality_assoc, cd.b₁_counit, Preadditive.comp_neg, Preadditive.comp_neg]
  w := cd.w
  distinguished A := by
    refine isomorphic_distinguished _ (cd.distinguished A) _
      (Triangle.isoMk _ _ (Iso.refl _) (biprod.mapIso (e₀.app A) (e₁.app A)) (Iso.refl _)
        ?_ ?_ ?_)
    · apply biprod.hom_ext <;> simp
    · apply biprod.hom_ext' <;> simp
    · simp

/-- The conclusion in the shape of the cylinder obligation: the push of `A` to
the `1` end is opposite to a form whose orthogonal sum with the push to the `0`
end is neutral. -/
theorem endpoint_neutral_data [Linear ℝ 𝒴] (hE : E.IsExact)
    (F₀ F₁ : ExactDualityFunctor D E) (Fp : ExactDualityFunctor E D)
    (cd : CylinderData F₀.functor F₁.functor Fp.functor)
    (ψ₀ : (F₀.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (ψ₁ : (F₁.toDualityFunctor.comp Fp.toDualityFunctor).IdentityComparison)
    (A : D.Form) :
    ∃ B E' : E.Form, (F₁.toDualityFunctor.mapForm A).IsOpposite B ∧
      (F₀.toDualityFunctor.mapForm A).IsOrthogonalSum B E' ∧ E'.IsNeutral := by
  letI := E.additive
  refine ⟨Submission.Lib.HS304WittBridge.Witt.SharedBridge.sharedForm E (Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentForm E (F₁.toDualityFunctor.mapForm A)).neg,
    cylinderForm F₀.toDualityFunctor F₁.toDualityFunctor A, ⟨Iso.refl _, ?_⟩,
    ⟨Iso.refl _, ?_⟩, cylinderForm_isNeutral hE F₀ F₁ Fp cd ψ₀ ψ₁ A⟩
  · change 𝟙 _ ≫ (-(F₁.toDualityFunctor.mapForm A).pairing.hom) ≫ E.map (𝟙 _) =
      -(F₁.toDualityFunctor.mapForm A).pairing.hom
    simp
  · refine (Category.id_comp _).trans ?_
    refine (congrArg (fun z => _ ≫ z) (Duality.map_id E _)).trans ?_
    exact Category.comp_id _

end Cylinder

end AbstractCylinder
end Submission.Obl.hs304_compact_cylinder_neutral
