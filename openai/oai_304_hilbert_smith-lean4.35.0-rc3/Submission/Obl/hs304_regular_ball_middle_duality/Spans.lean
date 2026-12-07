import Submission.Lib.HS304MiddleDuality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
Perfect middle duality extends from a core collection along functorial
spans `A ← A' → C` whose two arrows induce isomorphisms on middle
cohomology and on middle cohomology of the duals. No splitting is used:
naturality comes from functoriality of the spans, and the bidual coherence
reduces to the core by naturality.
-/

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304MiddleDuality

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- Functorial middle spans from objects of `P` to a core collection `Q`. -/
structure MiddleSpan (D : Duality C) (H : C ⥤ ModuleCat.{0} ℝ) (Q P : ObjectProperty C) where
  left : P.FullSubcategory ⥤ C
  core : P.FullSubcategory ⥤ C
  toObj : left ⟶ P.ι
  toCore : left ⟶ core
  left_mem : ∀ A : P.FullSubcategory, P (left.obj A)
  core_mem : ∀ A : P.FullSubcategory, Q (core.obj A)
  left_core : ∀ A : P.FullSubcategory, Q A.obj → Q (left.obj A)
  toObj_iso : ∀ A : P.FullSubcategory, IsIso (H.map (toObj.app A))
  toCore_iso : ∀ A : P.FullSubcategory, IsIso (H.map (toCore.app A))
  dual_toObj_iso : ∀ A : P.FullSubcategory, IsIso (H.map (D.map (toObj.app A)))
  dual_toCore_iso : ∀ A : P.FullSubcategory, IsIso (H.map (D.map (toCore.app A)))

namespace MiddleSpan

variable {D : Duality C} {H : C ⥤ ModuleCat.{0} ℝ} {Q P : ObjectProperty C}
  (S : MiddleSpan D H Q P) (MQ : MiddleDualityData D H Q)

/-- The linear isomorphism induced by an arrow that is an isomorphism on `H`. -/
def hEquiv {X Y : C} (g : X ⟶ Y) (hg : IsIso (H.map g)) : H.obj X ≃ₗ[ℝ] H.obj Y :=
  (@asIso _ _ _ _ (H.map g) hg).toLinearEquiv

@[simp] theorem hEquiv_apply {X Y : C} (g : X ⟶ Y) (hg : IsIso (H.map g)) (x : H.obj X) :
    hEquiv g hg x = H.map g x := rfl

theorem map_hEquiv_symm {X Y : C} (g : X ⟶ Y) (hg : IsIso (H.map g)) (y : H.obj Y) :
    H.map g ((hEquiv g hg).symm y) = y :=
  (hEquiv g hg).apply_symm_apply y

/-- The comparison on an object of `P`, through its span. -/
def compare (A : C) (hA : P A) : H.obj (D.obj A) ≃ₗ[ℝ] Module.Dual ℝ (H.obj A) :=
  let Ah : P.FullSubcategory := ⟨A, hA⟩
  (hEquiv (D.map (S.toObj.app Ah)) (S.dual_toObj_iso Ah)).trans
    ((hEquiv (D.map (S.toCore.app Ah)) (S.dual_toCore_iso Ah)).symm.trans
      ((MQ.compare (S.core.obj Ah) (S.core_mem Ah)).trans
        ((hEquiv (S.toObj.app Ah) (S.toObj_iso Ah)).symm.trans
          (hEquiv (S.toCore.app Ah) (S.toCore_iso Ah))).dualMap))

theorem compare_apply (A : C) (hA : P A) (w : H.obj (D.obj A)) (x : H.obj A) :
    S.compare MQ A hA w x =
      MQ.compare (S.core.obj ⟨A, hA⟩) (S.core_mem ⟨A, hA⟩)
        ((hEquiv (D.map (S.toCore.app ⟨A, hA⟩)) (S.dual_toCore_iso ⟨A, hA⟩)).symm
          (H.map (D.map (S.toObj.app ⟨A, hA⟩)) w))
        (H.map (S.toCore.app ⟨A, hA⟩)
          ((hEquiv (S.toObj.app ⟨A, hA⟩) (S.toObj_iso ⟨A, hA⟩)).symm x)) := rfl

private theorem HD_comp_apply {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z) (w : H.obj (D.obj Z)) :
    H.map (D.map a) (H.map (D.map b) w) = H.map (D.map (a ≫ b)) w := by
  rw [D.map_comp, H.map_comp, ModuleCat.comp_apply]

omit [Preadditive C] [HasShift C ℤ] in
private theorem H_comp_apply {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z) (x : H.obj X) :
    H.map b (H.map a x) = H.map (a ≫ b) x := by
  rw [H.map_comp, ModuleCat.comp_apply]

theorem compare_natural (A B : C) (hA : P A) (hB : P B) (f : A ⟶ B)
    (w : H.obj (D.obj B)) (x : H.obj A) :
    S.compare MQ A hA (H.map (D.map f) w) x = S.compare MQ B hB w (H.map f x) := by
  let Ah : P.FullSubcategory := ⟨A, hA⟩
  let Bh : P.FullSubcategory := ⟨B, hB⟩
  let fh : Ah ⟶ Bh := ObjectProperty.homMk f
  have n1 : S.left.map fh ≫ S.toObj.app Bh = S.toObj.app Ah ≫ f := S.toObj.naturality fh
  have n2 : S.left.map fh ≫ S.toCore.app Bh = S.toCore.app Ah ≫ S.core.map fh :=
    S.toCore.naturality fh
  rw [compare_apply, compare_apply]
  have hw : (hEquiv (D.map (S.toCore.app Ah)) (S.dual_toCore_iso Ah)).symm
        (H.map (D.map (S.toObj.app Ah)) (H.map (D.map f) w)) =
      H.map (D.map (S.core.map fh)) ((hEquiv (D.map (S.toCore.app Bh))
        (S.dual_toCore_iso Bh)).symm (H.map (D.map (S.toObj.app Bh)) w)) := by
    apply (hEquiv (D.map (S.toCore.app Ah)) (S.dual_toCore_iso Ah)).injective
    rw [LinearEquiv.apply_symm_apply, hEquiv_apply]
    calc H.map (D.map (S.toObj.app Ah)) (H.map (D.map f) w)
        = H.map (D.map (S.toObj.app Ah ≫ f)) w := HD_comp_apply _ _ _
      _ = H.map (D.map (S.left.map fh ≫ S.toObj.app Bh)) w := by rw [n1]
      _ = H.map (D.map (S.left.map fh)) (H.map (D.map (S.toObj.app Bh)) w) :=
          (HD_comp_apply _ _ _).symm
      _ = H.map (D.map (S.left.map fh)) (H.map (D.map (S.toCore.app Bh))
            ((hEquiv (D.map (S.toCore.app Bh)) (S.dual_toCore_iso Bh)).symm
              (H.map (D.map (S.toObj.app Bh)) w))) := by rw [map_hEquiv_symm]
      _ = H.map (D.map (S.left.map fh ≫ S.toCore.app Bh))
            ((hEquiv (D.map (S.toCore.app Bh)) (S.dual_toCore_iso Bh)).symm
              (H.map (D.map (S.toObj.app Bh)) w)) := HD_comp_apply _ _ _
      _ = H.map (D.map (S.toCore.app Ah ≫ S.core.map fh))
            ((hEquiv (D.map (S.toCore.app Bh)) (S.dual_toCore_iso Bh)).symm
              (H.map (D.map (S.toObj.app Bh)) w)) := by rw [n2]
      _ = _ := (HD_comp_apply _ _ _).symm
  have hx : H.map (S.core.map fh) (H.map (S.toCore.app Ah)
        ((hEquiv (S.toObj.app Ah) (S.toObj_iso Ah)).symm x)) =
      H.map (S.toCore.app Bh) ((hEquiv (S.toObj.app Bh) (S.toObj_iso Bh)).symm (H.map f x)) := by
    have hl : H.map (S.left.map fh) ((hEquiv (S.toObj.app Ah) (S.toObj_iso Ah)).symm x) =
        (hEquiv (S.toObj.app Bh) (S.toObj_iso Bh)).symm (H.map f x) := by
      apply (hEquiv (S.toObj.app Bh) (S.toObj_iso Bh)).injective
      rw [LinearEquiv.apply_symm_apply, hEquiv_apply, H_comp_apply, n1, ← H_comp_apply,
        map_hEquiv_symm]
    rw [H_comp_apply, ← n2, ← H_comp_apply, hl]
  rw [hw, MQ.natural _ _ _ _ (S.core.map fh), hx]

/-- On core objects the span comparison is the core comparison. -/
theorem compare_eq_core (A : C) (hA : P A) (hQ : Q A) (w : H.obj (D.obj A)) (x : H.obj A) :
    S.compare MQ A hA w x = MQ.compare A hQ w x := by
  let Ah : P.FullSubcategory := ⟨A, hA⟩
  have hL : Q (S.left.obj Ah) := S.left_core Ah hQ
  rw [compare_apply, ← MQ.natural (S.left.obj Ah) (S.core.obj Ah) hL (S.core_mem Ah)
    (S.toCore.app Ah), map_hEquiv_symm, MQ.natural (S.left.obj Ah) A hL hQ (S.toObj.app Ah),
    map_hEquiv_symm]

private theorem eta_nat {X Y : C} (f : X ⟶ Y) :
    f ≫ (D.eta Y).hom = (D.eta X).hom ≫ D.map (D.map f) :=
  D.bidual.hom.naturality f

/-- The span comparison is coherent with the actual biduality. -/
theorem compare_coherent (hQP : Q ≤ P) (hPD : ∀ A : C, P A → P (D.obj A)) (A : C) (hA : P A)
    (x : H.obj A) (w : H.obj (D.obj A)) :
    S.compare MQ (D.obj A) (hPD A hA) (H.map (D.eta A).hom x) w = S.compare MQ A hA w x := by
  let Ah : P.FullSubcategory := ⟨A, hA⟩
  let A' := S.left.obj Ah
  have hA' : P A' := S.left_mem Ah
  let ι : A' ⟶ A := S.toObj.app Ah
  let Cc := S.core.obj Ah
  have hC : Q Cc := S.core_mem Ah
  let π : A' ⟶ Cc := S.toCore.app Ah
  let x' := (hEquiv ι (S.toObj_iso Ah)).symm x
  have hx : x = H.map ι x' := (map_hEquiv_symm _ _ x).symm
  let w' := H.map (D.map ι) w
  let v := (hEquiv (D.map π) (S.dual_toCore_iso Ah)).symm w'
  have hv : w' = H.map (D.map π) v := (map_hEquiv_symm _ _ w').symm
  have s1 : H.map (D.eta A).hom x = H.map (D.map (D.map ι)) (H.map (D.eta A').hom x') := by
    rw [hx, H_comp_apply, H_comp_apply, eta_nat]
  have s4 : H.map (D.map (D.map π)) (H.map (D.eta A').hom x') =
      H.map (D.eta Cc).hom (H.map π x') := by
    rw [H_comp_apply, H_comp_apply, eta_nat]
  calc S.compare MQ (D.obj A) (hPD A hA) (H.map (D.eta A).hom x) w
      = S.compare MQ (D.obj A) (hPD A hA) (H.map (D.map (D.map ι))
          (H.map (D.eta A').hom x')) w := by rw [s1]
    _ = S.compare MQ (D.obj A') (hPD A' hA') (H.map (D.eta A').hom x') w' :=
        S.compare_natural MQ (D.obj A) (D.obj A') (hPD A hA) (hPD A' hA') (D.map ι) _ _
    _ = S.compare MQ (D.obj A') (hPD A' hA') (H.map (D.eta A').hom x') (H.map (D.map π) v) := by
        rw [← hv]
    _ = S.compare MQ (D.obj Cc) (hPD Cc (hQP _ hC)) (H.map (D.map (D.map π))
          (H.map (D.eta A').hom x')) v :=
        (S.compare_natural MQ (D.obj Cc) (D.obj A') (hPD Cc (hQP _ hC)) (hPD A' hA')
          (D.map π) _ _).symm
    _ = S.compare MQ (D.obj Cc) (hPD Cc (hQP _ hC)) (H.map (D.eta Cc).hom (H.map π x')) v := by
        rw [s4]
    _ = MQ.compare (D.obj Cc) (MQ.dual_stable Cc hC) (H.map (D.eta Cc).hom (H.map π x')) v :=
        S.compare_eq_core MQ _ _ _ _ _
    _ = MQ.compare Cc hC v (H.map π x') := MQ.coherent Cc hC _ _
    _ = S.compare MQ Cc (hQP _ hC) v (H.map π x') := (S.compare_eq_core MQ _ _ _ _ _).symm
    _ = S.compare MQ A' hA' (H.map (D.map π) v) x' :=
        (S.compare_natural MQ A' Cc hA' (hQP _ hC) π _ _).symm
    _ = S.compare MQ A' hA' (H.map (D.map ι) w) x' := by rw [← hv]
    _ = S.compare MQ A hA w (H.map ι x') := S.compare_natural MQ A' A hA' hA ι _ _
    _ = S.compare MQ A hA w x := by rw [← hx]

include S MQ in
/-- Finiteness transported along the span. -/
theorem finite (A : C) (hA : P A) : Module.Finite ℝ (H.obj A) := by
  have := MQ.finite _ (S.core_mem ⟨A, hA⟩)
  exact Module.Finite.equiv ((hEquiv (S.toObj.app ⟨A, hA⟩) (S.toObj_iso ⟨A, hA⟩)).symm.trans
    (hEquiv (S.toCore.app ⟨A, hA⟩) (S.toCore_iso ⟨A, hA⟩))).symm

/-- Perfect middle duality extended from the core along the spans. -/
def middleDualityData (hQP : Q ≤ P) (hPD : ∀ A : C, P A → P (D.obj A)) :
    MiddleDualityData D H P where
  finite := finite S MQ
  dual_stable := hPD
  compare := S.compare MQ
  natural := S.compare_natural MQ
  coherent := S.compare_coherent MQ hQP hPD

end MiddleSpan

end

end Submission.Obl.hs304_regular_ball_middle_duality
