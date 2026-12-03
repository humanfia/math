-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/ConeRepair.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Obl.hs304_test_witt_localization.Surjectivity.DoubledGluing
import Submission.Obl.hs304_test_witt_localization.Surjectivity.ConeDuality
import Submission.Obl.hs304_test_witt_localization.Surjectivity.SymmetricFractions

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Obl.hs304_shift_dense_double_relation_reflection

universe u v u' v'

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ m : ℤ, (shiftFunctor A m).Additive]
  [Pretriangulated A] [IsTriangulated A] [HasBinaryBiproducts A] [Linear ℚ A]
  {C : Type u'} [Category.{v'} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ m : ℤ, (shiftFunctor C m).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]
  {D : Duality A} {E : Duality C}

omit [HasBinaryBiproducts C] in
/-- A symmetric localization pairing lifts to an actual nonsingular form
when its cone can be matched by a symmetric pairing on a killed object. -/
theorem form_lift_of_common_killed_cone (hD : D.IsExact)
    (F : ExactDualityFunctor D E) {N A₁ A₂ : A}
    (n₁ : N ⟶ A₁) (p₁ : A₁ ⟶ D.obj A₁) (v₁ : D.obj A₁ ⟶ N⟦(1 : ℤ)⟧)
    (n₂ : N ⟶ A₂) (p₂ : A₂ ⟶ D.obj A₂) (v₂ : D.obj A₂ ⟶ N⟦(1 : ℤ)⟧)
    (hp₁ : p₁ = (D.eta A₁).hom ≫ D.map p₁)
    (hp₂ : p₂ = (D.eta A₂).hom ≫ D.map p₂)
    (h₁ : Triangle.mk n₁ p₁ v₁ ∈ distTriang A)
    (h₂ : Triangle.mk n₂ p₂ v₂ ∈ distTriang A)
    (χ : N⟦(1 : ℤ)⟧ ≅ D.obj N)
    (hv₁ : v₁ ≫ χ.hom = D.map n₁)
    (hv₂ : v₂ ≫ χ.hom = D.map n₂)
    (hχ : -(shiftFunctor A (1 : ℤ)).map n₁ ≫
        (shiftFunctor A (1 : ℤ)).map (D.eta A₁).hom =
      χ.hom ≫ (D.dualTriangle (Triangle.mk n₁ p₁ v₁)).mor₃)
    (hN : IsZero (F.functor.obj N)) (hA₂ : IsZero (F.functor.obj A₂))
    (B : E.Form) (s : F.functor.obj A₁ ≅ B.obj)
    (hp : F.functor.map p₁ ≫ (F.compare A₁).hom =
      s.hom ≫ B.pairing.hom ≫ E.map s.hom) :
    ∃ Q : D.Form, Nonempty (B.Isometry (F.toDualityFunctor.mapForm Q)) := by
  letI := F.additive
  letI := F.commShift
  obtain ⟨Y, u, e, b, hT, hb, hpair⟩ :=
    exists_doubled_gluing D hD n₁ p₁ v₁ n₂ p₂ v₂ hp₁ hp₂ h₁ h₂ χ hv₁ hv₂ hχ
  let Q : D.Form := ⟨Y, b, hb⟩
  let T := Triangle.mk (biprod.lift n₁ n₂) u e
  have hFT : F.functor.mapTriangle.obj T ∈ distTriang C := F.distinguished T hT
  haveI : IsIso (F.functor.map u) :=
    ((F.functor.mapTriangle.obj T).isZero₁_iff_isIso₂ hFT).mp hN
  let S := binaryBiproductTriangle A₁ A₂
  have hFS : F.functor.mapTriangle.obj S ∈ distTriang C :=
    F.distinguished S (binaryBiproductTriangle_distinguished A₁ A₂)
  haveI : IsIso (F.functor.map (biprod.inl : A₁ ⟶ A₁ ⊞ A₂)) :=
    ((F.functor.mapTriangle.obj S).isZero₃_iff_isIso₁ hFS).mp hA₂
  let f : A₁ ⟶ Y := biprod.inl ≫ u
  haveI : IsIso (F.functor.map f) := by
    dsimp only [f]
    rw [Functor.map_comp]
    infer_instance
  have hf : f ≫ b.hom ≫ D.map f = p₁ := by
    calc
      _ = biprod.inl ≫ (u ≫ b.hom ≫ D.map u) ≫ D.map biprod.inl := by
        simp only [f, D.map_comp, Category.assoc]
      _ = biprod.inl ≫ blockPairing p₁ (-p₂) ≫ D.map biprod.inl := by rw [hpair]
      _ = p₁ := by rw [blockPairing_map_inl, biprod.inl_fst_assoc]
  have hFf : F.functor.map f ≫ (F.toDualityFunctor.mapForm Q).pairing.hom ≫
      E.map (F.functor.map f) = F.functor.map p₁ ≫ (F.compare A₁).hom := by
    change F.functor.map f ≫ (F.functor.map b.hom ≫ (F.compare Y).hom) ≫
      E.map (F.functor.map f) = _
    calc
      _ = F.functor.map (f ≫ b.hom ≫ D.map f) ≫ (F.compare A₁).hom := by
        simp only [Functor.map_comp, Category.assoc, F.naturality f]
      _ = _ := by rw [hf]
  refine ⟨Q, ⟨{ iso := s.symm ≪≫ asIso (F.functor.map f), preserves := ?_ }⟩⟩
  change (s.inv ≫ F.functor.map f) ≫ (F.toDualityFunctor.mapForm Q).pairing.hom ≫
    E.map (s.inv ≫ F.functor.map f) = B.pairing.hom
  calc
    _ = s.inv ≫ (F.functor.map f ≫ (F.toDualityFunctor.mapForm Q).pairing.hom ≫
        E.map (F.functor.map f)) ≫ E.map s.inv := by simp only [E.map_comp, Category.assoc]
    _ = s.inv ≫ (s.hom ≫ B.pairing.hom ≫ E.map s.hom) ≫ E.map s.inv := by rw [hFf, hp]
    _ = _ := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← E.map_comp,
        Iso.inv_hom_id, E.map_id, Category.comp_id]


/-- The concrete remaining repair problem: a self-dual cone killed by F
can be realized as the cone of a symmetric pairing on an object killed by F. -/
def HasKilledConeRepairs (F : ExactDualityFunctor D E) : Prop :=
  ∀ (N X : A) (n : N ⟶ X) (p : X ⟶ D.obj X) (v : D.obj X ⟶ N⟦(1 : ℤ)⟧),
    p = (D.eta X).hom ≫ D.map p →
    Triangle.mk n p v ∈ distTriang A →
    ∀ χ : N⟦(1 : ℤ)⟧ ≅ D.obj N,
      v ≫ χ.hom = D.map n →
      -(shiftFunctor A (1 : ℤ)).map n ≫ (shiftFunctor A (1 : ℤ)).map (D.eta X).hom =
        χ.hom ≫ (D.dualTriangle (Triangle.mk n p v)).mor₃ →
      IsZero (F.functor.obj N) →
      ∃ (X' : A) (n' : N ⟶ X') (p' : X' ⟶ D.obj X')
        (v' : D.obj X' ⟶ N⟦(1 : ℤ)⟧),
        p' = (D.eta X').hom ≫ D.map p' ∧
        Triangle.mk n' p' v' ∈ distTriang A ∧
        v' ≫ χ.hom = D.map n' ∧ IsZero (F.functor.obj X')

omit [HasBinaryBiproducts C] in
/-- Common killed-cone repair supplies actual form lifts through a
right-fraction localization. -/
theorem exists_form_lift_of_killed_cone_repairs (hD : D.IsExact)
    (F : ExactDualityFunctor D E) (W : MorphismProperty A)
    [W.HasRightCalculusOfFractions] [F.functor.IsLocalization W]
    (hrepair : HasKilledConeRepairs F) (B : E.Form) :
    ∃ Q : D.Form, Nonempty (B.Isometry (F.toDualityFunctor.mapForm Q)) := by
  letI := F.additive
  letI := F.commShift
  obtain ⟨X, p, hpsym, s, hp⟩ := exists_symmetric_pairing F.toDualityFunctor W B
  haveI := mapped_pairing_isIso F.toDualityFunctor p B s hp
  obtain ⟨N, n, v, hT⟩ := distinguished_cocone_triangle₁ p
  let T := Triangle.mk n p v
  have hFT : F.functor.mapTriangle.obj T ∈ distTriang C := F.distinguished T hT
  have hN : IsZero (F.functor.obj N) :=
    (F.functor.mapTriangle.obj T).isZero₁_of_isIso₂ hFT (by
      change IsIso (F.functor.map p)
      infer_instance)
  obtain ⟨χ, hv, hχ⟩ := exists_cone_duality_iso D hD n p v hpsym hT
  obtain ⟨X', n', p', v', hp', hT', hv', hX'⟩ :=
    hrepair N X n p v hpsym hT χ hv hχ hN
  exact form_lift_of_common_killed_cone hD F n p v n' p' v'
    hpsym hp' hT hT' χ hv hv' hχ hN hX' B s hp

/-- Actual form lifts imply surjectivity of every homomorphism specified
on the native form generators. -/
theorem surjective_of_killed_cone_repairs (hD : D.IsExact)
    (F : ExactDualityFunctor D E) (W : MorphismProperty A)
    [W.HasRightCalculusOfFractions] [F.functor.IsLocalization W]
    (hrepair : HasKilledConeRepairs F)
    (q : WittGroup D →+ WittGroup E)
    (hq : ∀ Q : D.Form, q (wittClass D Q) = wittClass E (F.toDualityFunctor.mapForm Q)) :
    Function.Surjective q := by
  have hform : ∀ B : E.Form, ∃ x, q x = wittClass E B := by
    intro B
    obtain ⟨Q, ⟨f⟩⟩ := exists_form_lift_of_killed_cone_repairs hD F W hrepair B
    exact ⟨wittClass D Q, (hq Q).trans (shared_class_isometry E f).symm⟩
  intro y
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (wittRelations E) y
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of B => exact hform B
  | neg z ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨-x, by simpa only [map_neg] using congrArg Neg.neg hx⟩
  | add z w ihz ihw =>
      obtain ⟨x, hx⟩ := ihz
      obtain ⟨y, hy⟩ := ihw
      exact ⟨x + y, by simp only [map_add, hx, hy]⟩

end Submission.Obl.hs304_test_witt_localization.Surjectivity
