import Submission.Lib.HS304SheafWitt

/-!
# Scalar calculus of symmetric forms under a duality-preserving functor

Abstract lemmas, for an `ℝ`-linear category with a real-linear duality `D` and
real-linear duality-preserving endofunctors: a pairing transported by such a
functor is a scalar multiple of the conjugated pairing when the object has only
scalar endomorphisms; the scalar of a composite is a square; and the scalar does
not depend on the chosen presentation of the object.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_local_orientation_underlying_normalization

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt

section FormCalculus

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [HasShift C ℤ]
  {D : Duality C}

/-- The pairing of `π` conjugated by an isomorphism onto its object. -/
def formConj (π : D.Form) {Z : C} (t : Z ≅ π.obj) : Z ⟶ D.obj Z :=
  t.hom ≫ π.pairing.hom ≫ D.map t.hom

/-- Every endomorphism of `A` is a real multiple of the identity. -/
def IsScalarObject (A : C) : Prop := ∀ e : A ⟶ A, ∃ a : ℝ, e = a • 𝟙 A

/-- Real linearity of a duality. -/
def DualityLinear (D : Duality C) : Prop :=
  ∀ (A B : C) (r : ℝ) (f : A ⟶ B), D.map (r • f) = r • D.map f

/-- Real linearity of a duality-preserving endofunctor. -/
def FunctorLinear (P : DualityFunctor D D) : Prop :=
  ∀ (A B : C) (r : ℝ) (f : A ⟶ B), P.functor.map (r • f) = r • P.functor.map f

@[reassoc]
theorem dualityMap_inv_hom {A B : C} (t : A ≅ B) : D.map t.inv ≫ D.map t.hom = 𝟙 _ := by
  rw [← Duality.map_comp, Iso.hom_inv_id, Duality.map_id]

@[reassoc]
theorem dualityMap_hom_inv {A B : C} (t : A ≅ B) : D.map t.hom ≫ D.map t.inv = 𝟙 _ := by
  rw [← Duality.map_comp, Iso.inv_hom_id, Duality.map_id]

theorem IsScalarObject.of_iso {A B : C} (hA : IsScalarObject A) (e : A ≅ B) :
    IsScalarObject B := by
  intro f
  obtain ⟨a, ha⟩ := hA (e.hom ≫ f ≫ e.inv)
  refine ⟨a, ?_⟩
  calc f = e.inv ≫ (e.hom ≫ f ≫ e.inv) ≫ e.hom := by simp
    _ = a • 𝟙 B := by rw [ha]; simp

theorem formConj_smul (hD : DualityLinear D) (π : D.Form) {Z : C} (t : Z ≅ π.obj) (a : ℝ)
    (t' : Z ≅ π.obj) (ht : t'.hom = a • t.hom) :
    formConj π t' = (a * a) • formConj π t := by
  unfold formConj
  rw [ht, hD, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp, smul_smul]

theorem formConj_comp (π : D.Form) {Y Z : C} (s : Y ≅ Z) (t : Z ≅ π.obj) :
    formConj π (s ≪≫ t) = s.hom ≫ formConj π t ≫ D.map s.hom := by
  simp [formConj, Duality.map_comp]

/-- The pairing of the transported form, with its object written as `P.functor.obj π.obj`. -/
def mapPairing (P : DualityFunctor D D) (π : D.Form) :
    P.functor.obj π.obj ⟶ D.obj (P.functor.obj π.obj) :=
  P.functor.map π.pairing.hom ≫ (P.compare π.obj).hom

theorem mapForm_pairing_hom (P : DualityFunctor D D) (π : D.Form) :
    (P.mapForm π).pairing.hom = mapPairing P π := rfl

/-- A transported pairing is a scalar multiple of the conjugated pairing. -/
theorem exists_mapPairing_eq_smul (P : DualityFunctor D D) (π : D.Form)
    (t : P.functor.obj π.obj ≅ π.obj) (hA : IsScalarObject π.obj) :
    ∃ μ : ℝ, mapPairing P π = μ • formConj π t := by
  obtain ⟨μ, hμ⟩ := hA (t.inv ≫ mapPairing P π ≫ D.map t.inv ≫ π.pairing.inv)
  refine ⟨μ, ?_⟩
  have h1 : mapPairing P π =
      t.hom ≫ (t.inv ≫ mapPairing P π ≫ D.map t.inv ≫ π.pairing.inv) ≫
          π.pairing.hom ≫ D.map t.hom := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      dualityMap_inv_hom, Category.comp_id]
  rw [h1, hμ, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  rfl

/-- The transported pairing of a transported form, through a real-linear functor. -/
theorem mapPairing_mapForm (P : DualityFunctor D D) (hP : FunctorLinear P) (π : D.Form)
    (t : P.functor.obj π.obj ≅ π.obj) (μ : ℝ) (hμ : mapPairing P π = μ • formConj π t) :
    P.functor.map (mapPairing P π) ≫ (P.compare (P.functor.obj π.obj)).hom =
      (μ * μ) • formConj π (P.functor.mapIso t ≪≫ t) := by
  have hnat := P.naturality t.hom
  rw [formConj_comp]
  calc P.functor.map (mapPairing P π) ≫ (P.compare (P.functor.obj π.obj)).hom
      = μ • (P.functor.map t.hom ≫ P.functor.map π.pairing.hom ≫
          (P.functor.map (D.map t.hom) ≫ (P.compare (P.functor.obj π.obj)).hom)) := by
        rw [hμ, hP, Linear.smul_comp]
        simp only [formConj, Functor.map_comp, Category.assoc]
    _ = μ • (P.functor.map t.hom ≫ mapPairing P π ≫ D.map (P.functor.map t.hom)) := by
        rw [hnat]
        simp only [mapPairing, Category.assoc]
    _ = (μ * μ) • ((P.functor.mapIso t).hom ≫ formConj π t ≫
          D.map (P.functor.mapIso t).hom) := by
        rw [hμ, Linear.smul_comp, Linear.comp_smul, smul_smul]
        rfl

/-- The component of a compatible identification of `P ∘ P` with `Q`, with its
source written as `P.functor.obj (P.functor.obj A)`. -/
def compIsoApp {P Q : DualityFunctor D D} (ψ : (P.comp P).CompatibleIso Q) (A : C) :
    P.functor.obj (P.functor.obj A) ≅ Q.functor.obj A :=
  ψ.iso.app A

/-- A compatible identification of a composite with another functor transports
pairings by conjugation. -/
theorem mapPairing_of_compatible (P Q : DualityFunctor D D)
    (ψ : (P.comp P).CompatibleIso Q) (π : D.Form) :
    mapPairing Q π = (compIsoApp ψ π.obj).inv ≫
      (P.functor.map (mapPairing P π) ≫ (P.compare (P.functor.obj π.obj)).hom) ≫
        D.map (compIsoApp ψ π.obj).inv := by
  let u : P.functor.obj (P.functor.obj π.obj) ≅ Q.functor.obj π.obj := compIsoApp ψ π.obj
  let v : P.functor.obj (P.functor.obj (D.obj π.obj)) ≅ Q.functor.obj (D.obj π.obj) :=
    ψ.iso.app (D.obj π.obj)
  have hnat : P.functor.map (P.functor.map π.pairing.hom) ≫ v.hom =
      u.hom ≫ Q.functor.map π.pairing.hom := ψ.iso.hom.naturality π.pairing.hom
  have hcoh : v.hom ≫ (Q.compare π.obj).hom ≫ D.map u.hom =
      P.functor.map (P.compare π.obj).hom ≫ (P.compare (P.functor.obj π.obj)).hom :=
    ψ.coherent π.obj
  show mapPairing Q π = u.inv ≫
      (P.functor.map (mapPairing P π) ≫ (P.compare (P.functor.obj π.obj)).hom) ≫ D.map u.inv
  have hQ : Q.functor.map π.pairing.hom =
      u.inv ≫ P.functor.map (P.functor.map π.pairing.hom) ≫ v.hom := by
    rw [hnat, Iso.inv_hom_id_assoc]
  have hc : v.hom ≫ (Q.compare π.obj).hom =
      (P.functor.map (P.compare π.obj).hom ≫ (P.compare (P.functor.obj π.obj)).hom) ≫
        D.map u.inv := by
    rw [← hcoh, Category.assoc, Category.assoc, dualityMap_hom_inv, Category.comp_id]
  unfold mapPairing
  rw [hQ, Category.assoc, Category.assoc, hc, Functor.map_comp]
  simp only [Category.assoc]

/-- Square law: the scalar of a composite `P ∘ P`, compared with any
identification `tQ`, is the square of a real number. -/
theorem exists_square_scalar (hD : DualityLinear D) (P Q : DualityFunctor D D)
    (hP : FunctorLinear P) (ψ : (P.comp P).CompatibleIso Q) (π : D.Form)
    (tP : P.functor.obj π.obj ≅ π.obj) (tQ : Q.functor.obj π.obj ≅ π.obj)
    (hA : IsScalarObject π.obj) :
    ∃ c : ℝ, mapPairing Q π = (c * c) • formConj π tQ := by
  obtain ⟨μ, hμ⟩ := exists_mapPairing_eq_smul P π tP hA
  let S : Q.functor.obj π.obj ≅ π.obj :=
    (compIsoApp ψ π.obj).symm ≪≫ P.functor.mapIso tP ≪≫ tP
  obtain ⟨s, hs⟩ := hA (tQ.inv ≫ S.hom)
  have hS : S.hom = s • tQ.hom := by
    calc S.hom = tQ.hom ≫ (tQ.inv ≫ S.hom) := by simp
      _ = s • tQ.hom := by rw [hs, Linear.comp_smul, Category.comp_id]
  refine ⟨μ * s, ?_⟩
  have h1 : mapPairing Q π = (μ * μ) • formConj π S := by
    rw [mapPairing_of_compatible P Q ψ π, mapPairing_mapForm P hP π tP μ hμ,
      Linear.smul_comp, Linear.comp_smul]
    congr 1
    simp only [formConj, S, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Duality.map_comp, Category.assoc]
  rw [h1, formConj_smul hD π tQ s S hS, smul_smul]
  congr 1
  ring

/-- Independence of the presentation: a scalar relation for one form and one
identification transfers along an isomorphism of objects, when the
identifications are conjugate. -/
theorem mapPairing_transport (P : DualityFunctor D D)
    (hP : FunctorLinear P) (π π' : D.Form) (θ : π.obj ≅ π'.obj)
    (t : P.functor.obj π.obj ≅ π.obj) (t' : P.functor.obj π'.obj ≅ π'.obj)
    (ht : t'.hom = P.functor.map θ.inv ≫ t.hom ≫ θ.hom) (hA : IsScalarObject π.obj)
    (k : ℝ) (hk : mapPairing P π = k • formConj π t) :
    mapPairing P π' = k • formConj π' t' := by
  obtain ⟨κ, hκ⟩ := hA (θ.hom ≫ π'.pairing.hom ≫ D.map θ.hom ≫ π.pairing.inv)
  have hπ' : π'.pairing.hom = κ • (θ.inv ≫ π.pairing.hom ≫ D.map θ.inv) := by
    have : θ.hom ≫ π'.pairing.hom ≫ D.map θ.hom = κ • π.pairing.hom := by
      calc θ.hom ≫ π'.pairing.hom ≫ D.map θ.hom
          = (θ.hom ≫ π'.pairing.hom ≫ D.map θ.hom ≫ π.pairing.inv) ≫ π.pairing.hom := by
            simp
        _ = κ • π.pairing.hom := by rw [hκ, Linear.smul_comp, Category.id_comp]
    calc π'.pairing.hom = θ.inv ≫ (θ.hom ≫ π'.pairing.hom ≫ D.map θ.hom) ≫ D.map θ.inv := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, dualityMap_hom_inv,
            Category.comp_id]
      _ = κ • (θ.inv ≫ π.pairing.hom ≫ D.map θ.inv) := by
          rw [this, Linear.smul_comp, Linear.comp_smul]
  have hnat := P.naturality θ.inv
  have lhs : mapPairing P π' = (κ * k) • (P.functor.map θ.inv ≫ formConj π t ≫
      D.map (P.functor.map θ.inv)) := by
    calc mapPairing P π'
        = κ • (P.functor.map θ.inv ≫ P.functor.map π.pairing.hom ≫
            (P.functor.map (D.map θ.inv) ≫ (P.compare π'.obj).hom)) := by
          unfold mapPairing
          rw [hπ', hP, Linear.smul_comp]
          simp only [Functor.map_comp, Category.assoc]
      _ = κ • (P.functor.map θ.inv ≫ mapPairing P π ≫ D.map (P.functor.map θ.inv)) := by
          rw [hnat]
          simp only [mapPairing, Category.assoc]
      _ = (κ * k) • (P.functor.map θ.inv ≫ formConj π t ≫
            D.map (P.functor.map θ.inv)) := by
          rw [hk, Linear.smul_comp, Linear.comp_smul, smul_smul]
  have rhs : formConj π' t' = κ • (P.functor.map θ.inv ≫ formConj π t ≫
      D.map (P.functor.map θ.inv)) := by
    unfold formConj
    rw [ht, hπ']
    simp only [Duality.map_comp, Linear.smul_comp, Linear.comp_smul, Category.assoc,
      Iso.hom_inv_id_assoc]
    congr 1
    simp only [dualityMap_inv_hom_assoc]
  rw [lhs, rhs, smul_smul, mul_comm]

end FormCalculus

end Submission.Obl.hs304_local_orientation_underlying_normalization
