-- Adapted from: here:o028
-- Reused from same-tree o028, session x0406, commit 88ab4c5, WittAlgebra.lean.
import Submission.Lib.HS304SignatureAlgebra.WittTranslate

/-!
# Elementary Witt-form algebra

Concrete orthogonal sums (`orthSum`, block pairing), negatives (`negForm`), hyperbolic forms
(`hyperbolic` on `y ⊞ D y`), biproducts of distinguished triangles
(`biprodTriangle_distinguished`, via the universal property of products of triangles) and
orthogonal sums of lagrangians (`orthSumLagrangian`), for the carrier
`Submission.Lib.HS304SheafWitt`.
-/

namespace Submission.Lib.HS304SignatureAlgebra

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

universe v u

section Sum

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasBinaryBiproducts C]
variable {D : Duality C}

omit [HasBinaryBiproducts C] in
lemma duality_map_add {X Y : C} (f g : X ⟶ Y) : D.map (f + g) = D.map f + D.map g := by
  let _ := D.additive
  change D.functor.map (f + g).op = _
  rw [show (f + g).op = f.op + g.op from rfl, Functor.map_add]

omit [HasBinaryBiproducts C] in
lemma duality_map_zero {X Y : C} : D.map (0 : X ⟶ Y) = 0 := by
  let _ := D.additive
  change D.functor.map (0 : X ⟶ Y).op = _
  rw [show (0 : X ⟶ Y).op = 0 from rfl, Functor.map_zero]

@[reassoc (attr := simp)]
lemma dual_fst_inl (X Y : C) : D.map (biprod.fst : X ⊞ Y ⟶ X) ≫ D.map biprod.inl = 𝟙 _ := by
  rw [← Duality.map_comp, biprod.inl_fst, Duality.map_id]

@[reassoc (attr := simp)]
lemma dual_snd_inr (X Y : C) : D.map (biprod.snd : X ⊞ Y ⟶ Y) ≫ D.map biprod.inr = 𝟙 _ := by
  rw [← Duality.map_comp, biprod.inr_snd, Duality.map_id]

@[reassoc (attr := simp)]
lemma dual_fst_inr (X Y : C) : D.map (biprod.fst : X ⊞ Y ⟶ X) ≫ D.map biprod.inr = 0 := by
  rw [← Duality.map_comp, biprod.inr_fst, duality_map_zero]

@[reassoc (attr := simp)]
lemma dual_snd_inl (X Y : C) : D.map (biprod.snd : X ⊞ Y ⟶ Y) ≫ D.map biprod.inl = 0 := by
  rw [← Duality.map_comp, biprod.inl_snd, duality_map_zero]

/-- The block-diagonal pairing on a biproduct. -/
noncomputable def blockPairing (A B : D.Form) :
    A.obj ⊞ B.obj ⟶ D.obj (A.obj ⊞ B.obj) :=
  (biprod.fst ≫ A.pairing.hom ≫ D.map biprod.fst) + (biprod.snd ≫ B.pairing.hom ≫ D.map biprod.snd)

/-- Its inverse. -/
noncomputable def blockPairingInv (A B : D.Form) :
    D.obj (A.obj ⊞ B.obj) ⟶ A.obj ⊞ B.obj :=
  biprod.lift (D.map biprod.inl ≫ A.pairing.inv) (D.map biprod.inr ≫ B.pairing.inv)

lemma blockPairing_hom_inv (A B : D.Form) : blockPairing A B ≫ blockPairingInv A B = 𝟙 _ := by
  ext <;> simp [blockPairing, blockPairingInv, Preadditive.add_comp]

lemma blockPairing_inv_hom (A B : D.Form) : blockPairingInv A B ≫ blockPairing A B = 𝟙 _ := by
  simp only [blockPairing, blockPairingInv, Preadditive.comp_add, biprod.lift_fst_assoc,
    biprod.lift_snd_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Duality.map_comp, ← Duality.map_comp, ← duality_map_add, biprod.total, Duality.map_id]

/-- The orthogonal sum of two symmetric forms. -/
noncomputable abbrev orthSum (A B : D.Form) : D.Form where
  obj := A.obj ⊞ B.obj
  pairing := ⟨blockPairing A B, blockPairingInv A B, blockPairing_hom_inv A B,
    blockPairing_inv_hom A B⟩
  symmetric := by
    change blockPairing A B = (D.eta _).hom ≫ D.map (blockPairing A B)
    simp only [blockPairing, duality_map_add, Duality.map_comp, Preadditive.comp_add]
    congr 1
    · simp only [Category.assoc]
      rw [← reassoc_of% (eta_naturality (D := D) (biprod.fst : A.obj ⊞ B.obj ⟶ A.obj)),
        ← reassoc_of% A.symmetric]
    · simp only [Category.assoc]
      rw [← reassoc_of% (eta_naturality (D := D) (biprod.snd : A.obj ⊞ B.obj ⟶ B.obj)),
        ← reassoc_of% B.symmetric]

lemma isOrthogonalSum_orthSum (A B : D.Form) : A.IsOrthogonalSum B (orthSum A B) :=
  ⟨Iso.refl _, by simp [orthSum, blockPairing]⟩

/-- The negative of a symmetric form. -/
abbrev negForm (A : D.Form) : D.Form where
  obj := A.obj
  pairing := ⟨-A.pairing.hom, -A.pairing.inv, by simp, by simp⟩
  symmetric := by
    change -A.pairing.hom = (D.eta _).hom ≫ D.map (-A.pairing.hom)
    rw [duality_map_neg, Preadditive.comp_neg, ← A.symmetric]

omit [HasBinaryBiproducts C] in
lemma isOpposite_negForm (A : D.Form) : A.IsOpposite (negForm A) :=
  ⟨Iso.refl _, by change 𝟙 _ ≫ (-A.pairing.hom) ≫ D.map (𝟙 _) = _; simp⟩

/-- The hyperbolic pairing on `y ⊞ D y`. -/
noncomputable def hyperbolicPairing (y : C) : y ⊞ D.obj y ⟶ D.obj (y ⊞ D.obj y) :=
  (biprod.fst ≫ (D.eta y).hom ≫ D.map biprod.snd) + (biprod.snd ≫ D.map biprod.fst)

noncomputable def hyperbolicPairingInv (y : C) : D.obj (y ⊞ D.obj y) ⟶ y ⊞ D.obj y :=
  biprod.lift (D.map biprod.inr ≫ (D.eta y).inv) (D.map biprod.inl)

lemma hyperbolicPairing_hom_inv (y : C) :
    hyperbolicPairing (D := D) y ≫ hyperbolicPairingInv y = 𝟙 _ := by
  ext <;> simp [hyperbolicPairing, hyperbolicPairingInv, Preadditive.add_comp]

lemma hyperbolicPairing_inv_hom (y : C) :
    hyperbolicPairingInv y ≫ hyperbolicPairing (D := D) y = 𝟙 _ := by
  simp only [hyperbolicPairing, hyperbolicPairingInv, Preadditive.comp_add, biprod.lift_fst_assoc,
    biprod.lift_snd_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Duality.map_comp, ← Duality.map_comp, add_comm, ← duality_map_add, biprod.total,
    Duality.map_id]

/-- The hyperbolic form on `y ⊞ D y`. -/
noncomputable abbrev hyperbolic (y : C) : D.Form where
  obj := y ⊞ D.obj y
  pairing := ⟨hyperbolicPairing y, hyperbolicPairingInv y, hyperbolicPairing_hom_inv y,
    hyperbolicPairing_inv_hom y⟩
  symmetric := by
    change hyperbolicPairing y = (D.eta _).hom ≫ D.map (hyperbolicPairing y)
    simp only [hyperbolicPairing, duality_map_add, Duality.map_comp, Preadditive.comp_add]
    rw [add_comm]
    congr 1
    · simp only [Category.assoc]
      rw [← reassoc_of% (eta_naturality (D := D) (biprod.snd : y ⊞ D.obj y ⟶ D.obj y)),
        reassoc_of% (eta_coherence D y)]
    · rw [← reassoc_of% (eta_naturality (D := D) (biprod.fst : y ⊞ D.obj y ⟶ y))]

lemma hyperbolic_pairing_comp_inl (y : C) :
    (hyperbolic (D := D) y).pairing.hom ≫ D.map biprod.inl = biprod.snd := by
  change hyperbolicPairing y ≫ D.map biprod.inl = _
  simp [hyperbolicPairing, Preadditive.add_comp]

end Sum

section BiprodTriangle

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasBinaryBiproducts C]

/-- The biproduct of two triangles. -/
noncomputable def biprodTriangle (T₁ T₂ : Triangle C) : Triangle C :=
  Triangle.mk (biprod.map T₁.mor₁ T₂.mor₁) (biprod.map T₁.mor₂ T₂.mor₂)
    (biprod.map T₁.mor₃ T₂.mor₃ ≫
      biprod.desc ((biprod.inl : T₁.obj₁ ⟶ T₁.obj₁ ⊞ T₂.obj₁)⟦(1 : ℤ)⟧')
        ((biprod.inr : T₂.obj₁ ⟶ T₁.obj₁ ⊞ T₂.obj₁)⟦(1 : ℤ)⟧'))

/-- The first projection. -/
noncomputable def biprodTriangleFst (T₁ T₂ : Triangle C) : biprodTriangle T₁ T₂ ⟶ T₁ where
  hom₁ := biprod.fst
  hom₂ := biprod.fst
  hom₃ := biprod.fst
  comm₁ := by simp [biprodTriangle]
  comm₂ := by simp [biprodTriangle]
  comm₃ := by
    change (biprod.map T₁.mor₃ T₂.mor₃ ≫ biprod.desc _ _) ≫ (biprod.fst)⟦(1 : ℤ)⟧' =
      biprod.fst ≫ T₁.mor₃
    apply biprod.hom_ext' <;> simp [← Functor.map_comp]

/-- The second projection. -/
noncomputable def biprodTriangleSnd (T₁ T₂ : Triangle C) : biprodTriangle T₁ T₂ ⟶ T₂ where
  hom₁ := biprod.snd
  hom₂ := biprod.snd
  hom₃ := biprod.snd
  comm₁ := by simp [biprodTriangle]
  comm₂ := by simp [biprodTriangle]
  comm₃ := by
    change (biprod.map T₁.mor₃ T₂.mor₃ ≫ biprod.desc _ _) ≫ (biprod.snd)⟦(1 : ℤ)⟧' =
      biprod.snd ≫ T₂.mor₃
    apply biprod.hom_ext' <;> simp [← Functor.map_comp]

/-- Lifting into the biproduct triangle. -/
noncomputable def biprodTriangleLift {T T₁ T₂ : Triangle C} (f₁ : T ⟶ T₁) (f₂ : T ⟶ T₂) :
    T ⟶ biprodTriangle T₁ T₂ where
  hom₁ := biprod.lift f₁.hom₁ f₂.hom₁
  hom₂ := biprod.lift f₁.hom₂ f₂.hom₂
  hom₃ := biprod.lift f₁.hom₃ f₂.hom₃
  comm₁ := by
    change T.mor₁ ≫ biprod.lift f₁.hom₂ f₂.hom₂ =
      biprod.lift f₁.hom₁ f₂.hom₁ ≫ biprod.map T₁.mor₁ T₂.mor₁
    apply biprod.hom_ext <;> simp [f₁.comm₁, f₂.comm₁]
  comm₂ := by
    change T.mor₂ ≫ biprod.lift f₁.hom₃ f₂.hom₃ =
      biprod.lift f₁.hom₂ f₂.hom₂ ≫ biprod.map T₁.mor₂ T₂.mor₂
    apply biprod.hom_ext <;> simp [f₁.comm₂, f₂.comm₂]
  comm₃ := by
    change T.mor₃ ≫ (biprod.lift f₁.hom₁ f₂.hom₁)⟦(1 : ℤ)⟧' =
      biprod.lift f₁.hom₃ f₂.hom₃ ≫ (biprod.map T₁.mor₃ T₂.mor₃ ≫ biprod.desc
        ((biprod.inl : T₁.obj₁ ⟶ T₁.obj₁ ⊞ T₂.obj₁)⟦(1 : ℤ)⟧')
        ((biprod.inr : T₂.obj₁ ⟶ T₁.obj₁ ⊞ T₂.obj₁)⟦(1 : ℤ)⟧'))
    have lm : biprod.lift f₁.hom₃ f₂.hom₃ ≫ biprod.map T₁.mor₃ T₂.mor₃ =
        biprod.lift (f₁.hom₃ ≫ T₁.mor₃) (f₂.hom₃ ≫ T₂.mor₃) := by
      apply biprod.hom_ext <;> simp
    rw [← Category.assoc (biprod.lift _ _), lm, biprod.lift_desc, ← f₁.comm₃, ← f₂.comm₃,
      Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      ← Preadditive.comp_add, ← Functor.map_add, ← biprod.lift_eq]

/-- Two triangles indexed by `WalkingPair`. -/
noncomputable abbrev pairTri (T₁ T₂ : Triangle C) : WalkingPair → Triangle C :=
  fun j => WalkingPair.rec T₁ T₂ j

/-- The biproduct triangle as a fan. -/
noncomputable def biprodTriangleFan (T₁ T₂ : Triangle C) : Fan (pairTri T₁ T₂) :=
  Fan.mk (biprodTriangle T₁ T₂) (fun j => WalkingPair.rec
    (motive := fun j => biprodTriangle T₁ T₂ ⟶ pairTri T₁ T₂ j)
    (biprodTriangleFst T₁ T₂) (biprodTriangleSnd T₁ T₂) j)

/-- The biproduct triangle is a product of triangles. -/
noncomputable def biprodTriangleFanIsLimit (T₁ T₂ : Triangle C) :
    IsLimit (biprodTriangleFan T₁ T₂) :=
  Fan.IsLimit.mk _ (fun s => biprodTriangleLift (s.proj .left) (s.proj .right))
    (fun s j => by
      cases j
      · ext
        · exact biprod.lift_fst _ _
        · exact biprod.lift_fst _ _
        · exact biprod.lift_fst _ _
      · ext
        · exact biprod.lift_snd _ _
        · exact biprod.lift_snd _ _
        · exact biprod.lift_snd _ _)
    (fun s m hm => by
      have h1 := hm .left
      have h2 := hm .right
      ext
      · exact biprod.hom_ext _ _
          ((congrArg TriangleMorphism.hom₁ h1).trans (biprod.lift_fst _ _).symm)
          ((congrArg TriangleMorphism.hom₁ h2).trans (biprod.lift_snd _ _).symm)
      · exact biprod.hom_ext _ _
          ((congrArg TriangleMorphism.hom₂ h1).trans (biprod.lift_fst _ _).symm)
          ((congrArg TriangleMorphism.hom₂ h2).trans (biprod.lift_snd _ _).symm)
      · exact biprod.hom_ext _ _
          ((congrArg TriangleMorphism.hom₃ h1).trans (biprod.lift_fst _ _).symm)
          ((congrArg TriangleMorphism.hom₃ h2).trans (biprod.lift_snd _ _).symm))

/-- The biproduct of two distinguished triangles is distinguished. -/
lemma biprodTriangle_distinguished (T₁ T₂ : Triangle C) (h₁ : T₁ ∈ distTriang C)
    (h₂ : T₂ ∈ distTriang C) : biprodTriangle T₁ T₂ ∈ distTriang C :=
  isomorphic_distinguished _ (productTriangle_distinguished (pairTri T₁ T₂)
    (fun j => by cases j <;> assumption)) _
    (IsLimit.conePointUniqueUpToIso (biprodTriangleFanIsLimit T₁ T₂)
      (productTriangle.isLimitFan (pairTri T₁ T₂)))


end BiprodTriangle

section LagrangianSum

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasBinaryBiproducts C]
variable {D : Duality C}

/-- The dual of a biproduct is the biproduct of the duals. -/
noncomputable def dualBiprodIso (X Y : C) : D.obj (X ⊞ Y) ≅ D.obj X ⊞ D.obj Y where
  hom := biprod.lift (D.map biprod.inl) (D.map biprod.inr)
  inv := biprod.desc (D.map biprod.fst) (D.map biprod.snd)
  hom_inv_id := by
    rw [biprod.lift_desc, ← Duality.map_comp, ← Duality.map_comp, ← duality_map_add,
      biprod.total, Duality.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

/-- The comparison `X⟦1⟧ ⊞ Y⟦1⟧ ⟶ (X ⊞ Y)⟦1⟧`. -/
noncomputable def shiftBiprodDesc (X Y : C) : X⟦(1 : ℤ)⟧ ⊞ Y⟦(1 : ℤ)⟧ ⟶ (X ⊞ Y)⟦(1 : ℤ)⟧ :=
  biprod.desc ((biprod.inl : X ⟶ X ⊞ Y)⟦(1 : ℤ)⟧') ((biprod.inr : Y ⟶ X ⊞ Y)⟦(1 : ℤ)⟧')

variable {A B : D.Form} (ΛA : A.Lagrangian) (ΛB : B.Lagrangian)

/-- The connecting morphism of the sum of two lagrangians. -/
noncomputable def sumConnecting : D.obj (ΛA.obj ⊞ ΛB.obj) ⟶ (ΛA.obj ⊞ ΛB.obj)⟦(1 : ℤ)⟧ :=
  (dualBiprodIso ΛA.obj ΛB.obj).hom ≫ biprod.map ΛA.connecting ΛB.connecting ≫
    shiftBiprodDesc ΛA.obj ΛB.obj

lemma blockPairing_comp_dual_inl :
    blockPairing A B ≫ D.map (biprod.inl : A.obj ⟶ A.obj ⊞ B.obj) =
      biprod.fst ≫ A.pairing.hom := by
  simp [blockPairing, Preadditive.add_comp]

lemma blockPairing_comp_dual_inr :
    blockPairing A B ≫ D.map (biprod.inr : B.obj ⟶ A.obj ⊞ B.obj) =
      biprod.snd ≫ B.pairing.hom := by
  simp [blockPairing, Preadditive.add_comp]

/-- The lagrangian triangle of the sum is the biproduct of the lagrangian triangles. -/
noncomputable def sumLagrangianTriangleIso :
    (orthSum A B).lagrangianTriangle (ΛA.obj ⊞ ΛB.obj)
        (biprod.map ΛA.inclusion ΛB.inclusion) (sumConnecting ΛA ΛB) ≅
      biprodTriangle (A.lagrangianTriangle ΛA.obj ΛA.inclusion ΛA.connecting)
        (B.lagrangianTriangle ΛB.obj ΛB.inclusion ΛB.connecting) := by
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (dualBiprodIso ΛA.obj ΛB.obj) ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (blockPairing A B ≫ D.map (biprod.map ΛA.inclusion ΛB.inclusion)) ≫
      biprod.lift (D.map biprod.inl) (D.map biprod.inr) =
      𝟙 _ ≫ biprod.map (A.pairing.hom ≫ D.map ΛA.inclusion) (B.pairing.hom ≫ D.map ΛB.inclusion)
    rw [Category.id_comp]
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, ← Duality.map_comp, biprod.inl_map,
        Duality.map_comp, ← Category.assoc, blockPairing_comp_dual_inl, biprod.map_fst,
        Category.assoc]
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, ← Duality.map_comp, biprod.inr_map,
        Duality.map_comp, ← Category.assoc, blockPairing_comp_dual_inr, biprod.map_snd,
        Category.assoc]
  · change sumConnecting ΛA ΛB ≫ (𝟙 _)⟦(1 : ℤ)⟧' = (dualBiprodIso ΛA.obj ΛB.obj).hom ≫
      (biprod.map ΛA.connecting ΛB.connecting ≫ shiftBiprodDesc ΛA.obj ΛB.obj)
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl

lemma dual_fst_lift (X Y : C) :
    D.map (biprod.fst : X ⊞ Y ⟶ X) ≫ biprod.lift (D.map biprod.inl) (D.map biprod.inr) =
      biprod.inl := by
  apply biprod.hom_ext <;> simp

lemma dual_snd_lift (X Y : C) :
    D.map (biprod.snd : X ⊞ Y ⟶ Y) ≫ biprod.lift (D.map biprod.inl) (D.map biprod.inr) =
      biprod.inr := by
  apply biprod.hom_ext <;> simp

omit [HasZeroObject C] [Pretriangulated C] in
lemma shiftBiprodDesc_fst (X Y : C) :
    shiftBiprodDesc X Y ≫ (biprod.fst : X ⊞ Y ⟶ X)⟦(1 : ℤ)⟧' = biprod.fst := by
  apply biprod.hom_ext' <;> simp [shiftBiprodDesc, ← Functor.map_comp]

omit [HasZeroObject C] [Pretriangulated C] in
lemma shiftBiprodDesc_snd (X Y : C) :
    shiftBiprodDesc X Y ≫ (biprod.snd : X ⊞ Y ⟶ Y)⟦(1 : ℤ)⟧' = biprod.snd := by
  apply biprod.hom_ext' <;> simp [shiftBiprodDesc, ← Functor.map_comp]

lemma dual_fst_sumConnecting :
    D.map biprod.fst ≫ sumConnecting ΛA ΛB = ΛA.connecting ≫ (biprod.inl)⟦(1 : ℤ)⟧' := by
  change D.map biprod.fst ≫ biprod.lift (D.map biprod.inl) (D.map biprod.inr) ≫
    biprod.map ΛA.connecting ΛB.connecting ≫ shiftBiprodDesc ΛA.obj ΛB.obj = _
  rw [reassoc_of% (dual_fst_lift (D := D) ΛA.obj ΛB.obj), biprod.inl_map_assoc,
    shiftBiprodDesc, biprod.inl_desc]

lemma dual_snd_sumConnecting :
    D.map biprod.snd ≫ sumConnecting ΛA ΛB = ΛB.connecting ≫ (biprod.inr)⟦(1 : ℤ)⟧' := by
  change D.map biprod.snd ≫ biprod.lift (D.map biprod.inl) (D.map biprod.inr) ≫
    biprod.map ΛA.connecting ΛB.connecting ≫ shiftBiprodDesc ΛA.obj ΛB.obj = _
  rw [reassoc_of% (dual_snd_lift (D := D) ΛA.obj ΛB.obj), biprod.inr_map_assoc,
    shiftBiprodDesc, biprod.inr_desc]

lemma sumConnecting_shift_fst :
    sumConnecting ΛA ΛB ≫ (biprod.fst)⟦(1 : ℤ)⟧' = D.map biprod.inl ≫ ΛA.connecting := by
  change (biprod.lift (D.map biprod.inl) (D.map biprod.inr) ≫
    biprod.map ΛA.connecting ΛB.connecting ≫ shiftBiprodDesc ΛA.obj ΛB.obj) ≫ _ = _
  rw [Category.assoc, Category.assoc, shiftBiprodDesc_fst, biprod.map_fst,
    biprod.lift_fst_assoc]

lemma sumConnecting_shift_snd :
    sumConnecting ΛA ΛB ≫ (biprod.snd)⟦(1 : ℤ)⟧' = D.map biprod.inr ≫ ΛB.connecting := by
  change (biprod.lift (D.map biprod.inl) (D.map biprod.inr) ≫
    biprod.map ΛA.connecting ΛB.connecting ≫ shiftBiprodDesc ΛA.obj ΛB.obj) ≫ _ = _
  rw [Category.assoc, Category.assoc, shiftBiprodDesc_snd, biprod.map_snd,
    biprod.lift_snd_assoc]

lemma selfdual_theta (Λ : A.Lagrangian) :
    Λ.connecting ≫ ((D.eta Λ.obj).hom)⟦(1 : ℤ)⟧' =
      (theta D Λ.obj).hom ≫ (D.map Λ.connecting)⟦(1 : ℤ)⟧' := by
  have h := Λ.selfdual
  rw [dualTriangle_mor₃] at h
  exact h

/-- The orthogonal sum of two lagrangians is a lagrangian of the orthogonal sum. -/
noncomputable def orthSumLagrangian : (orthSum A B).Lagrangian where
  obj := ΛA.obj ⊞ ΛB.obj
  inclusion := biprod.map ΛA.inclusion ΛB.inclusion
  connecting := sumConnecting ΛA ΛB
  distinguished := isomorphic_distinguished _
    (biprodTriangle_distinguished _ _ ΛA.distinguished ΛB.distinguished) _
    (sumLagrangianTriangleIso ΛA ΛB)
  selfdual := by
    rw [dualTriangle_mor₃]
    change sumConnecting ΛA ΛB ≫ ((D.eta (ΛA.obj ⊞ ΛB.obj)).hom)⟦(1 : ℤ)⟧' =
      (theta D (ΛA.obj ⊞ ΛB.obj)).hom ≫ (D.map (sumConnecting ΛA ΛB))⟦(1 : ℤ)⟧'
    rw [← cancel_epi (dualBiprodIso (D := D) ΛA.obj ΛB.obj).inv]
    apply biprod.hom_ext'
    · simp only [dualBiprodIso, biprod.inl_desc_assoc]
      have L : D.map biprod.fst ≫ sumConnecting ΛA ΛB ≫
          ((D.eta (ΛA.obj ⊞ ΛB.obj)).hom)⟦(1 : ℤ)⟧' = (theta D ΛA.obj).hom ≫
            (D.map ΛA.connecting)⟦(1 : ℤ)⟧' ≫ (D.map (D.map biprod.inl))⟦(1 : ℤ)⟧' := by
        rw [reassoc_of% (dual_fst_sumConnecting ΛA ΛB), ← Functor.map_comp, eta_naturality,
          Functor.map_comp, reassoc_of% (selfdual_theta ΛA)]
      have R : D.map biprod.fst ≫ (theta D (ΛA.obj ⊞ ΛB.obj)).hom ≫
          (D.map (sumConnecting ΛA ΛB))⟦(1 : ℤ)⟧' = (theta D ΛA.obj).hom ≫
            (D.map ΛA.connecting)⟦(1 : ℤ)⟧' ≫ (D.map (D.map biprod.inl))⟦(1 : ℤ)⟧' := by
        rw [reassoc_of% (theta_naturality D (biprod.fst : ΛA.obj ⊞ ΛB.obj ⟶ ΛA.obj)),
          ← Functor.map_comp, ← Duality.map_comp, sumConnecting_shift_fst, Duality.map_comp,
          Functor.map_comp]
      exact L.trans R.symm
    · simp only [dualBiprodIso, biprod.inr_desc_assoc]
      have L : D.map biprod.snd ≫ sumConnecting ΛA ΛB ≫
          ((D.eta (ΛA.obj ⊞ ΛB.obj)).hom)⟦(1 : ℤ)⟧' = (theta D ΛB.obj).hom ≫
            (D.map ΛB.connecting)⟦(1 : ℤ)⟧' ≫ (D.map (D.map biprod.inr))⟦(1 : ℤ)⟧' := by
        rw [reassoc_of% (dual_snd_sumConnecting ΛA ΛB), ← Functor.map_comp, eta_naturality,
          Functor.map_comp, reassoc_of% (selfdual_theta ΛB)]
      have R : D.map biprod.snd ≫ (theta D (ΛA.obj ⊞ ΛB.obj)).hom ≫
          (D.map (sumConnecting ΛA ΛB))⟦(1 : ℤ)⟧' = (theta D ΛB.obj).hom ≫
            (D.map ΛB.connecting)⟦(1 : ℤ)⟧' ≫ (D.map (D.map biprod.inr))⟦(1 : ℤ)⟧' := by
        rw [reassoc_of% (theta_naturality D (biprod.snd : ΛA.obj ⊞ ΛB.obj ⟶ ΛB.obj)),
          ← Functor.map_comp, ← Duality.map_comp, sumConnecting_shift_snd, Duality.map_comp,
          Functor.map_comp]
      exact L.trans R.symm

end LagrangianSum

end Submission.Lib.HS304SignatureAlgebra
