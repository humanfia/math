-- Adapted from: here:o165
-- Actual point coefficient development by x0723 in this LOT tree.
import Submission.Lib.HS304PointWitt.PointFinite
import Submission.Lib.HS304MiddleDuality.Basic

/-!
# Coefficient duality normalized by an actual scalar-line form
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304MiddleDuality

universe v u
noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [CategoryTheory.Linear ℝ C]

/-- Actual coefficient coordinates on a full pure-degree collection. -/
structure ScalarLineModel (H : C ⥤ ModuleCat.{0} ℝ) (Q : ObjectProperty C) (L : C) where
  line_mem : Q L
  coefficient : H.obj L ≅ ModuleCat.of ℝ ℝ
  hom_bijective : ∀ (A B : C), Q A → Q B → Function.Bijective
    (H.map : (A ⟶ B) → (H.obj A ⟶ H.obj B))

namespace ScalarLineModel

variable {H : C ⥤ ModuleCat.{0} ℝ} [H.Linear ℝ] [H.Additive]
  {Q : ObjectProperty C} {L : C} (M : ScalarLineModel H Q L)

/-- The coordinate map is the actual coefficient-functor map on hom spaces. -/
def homEquiv (A B : C) (hA : Q A) (hB : Q B) :
    (A ⟶ B) ≃ₗ[ℝ] (H.obj A ⟶ H.obj B) :=
  LinearEquiv.ofBijective (H.mapLinearMap ℝ) (M.hom_bijective A B hA hB)

def vectors (A : C) (hA : Q A) : (L ⟶ A) ≃ₗ[ℝ] H.obj A :=
  (M.homEquiv L A M.line_mem hA).trans
    ((Linear.homCongr ℝ M.coefficient (Iso.refl _)).trans
      (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℝ ℝ _)))

def covectors (A : C) (hA : Q A) : (A ⟶ L) ≃ₗ[ℝ] Module.Dual ℝ (H.obj A) :=
  (M.homEquiv A L hA M.line_mem).trans
    ((Linear.homCongr ℝ (Iso.refl _) M.coefficient).trans ModuleCat.homLinearEquiv)

theorem vectors_apply (A : C) (hA : Q A) (f : L ⟶ A) :
    M.vectors A hA f = (H.map f) (M.coefficient.inv 1) := rfl

theorem covectors_apply (A : C) (hA : Q A) (f : A ⟶ L) (x : H.obj A) :
    M.covectors A hA f x = M.coefficient.hom ((H.map f) x) := rfl

theorem vectors_comp (A B : C) (hA : Q A) (hB : Q B) (v : L ⟶ A) (f : A ⟶ B) :
    M.vectors B hB (v ≫ f) = (H.map f) (M.vectors A hA v) := by
  simp only [M.vectors_apply, H.map_comp, ModuleCat.comp_apply]

include M in
/-- Every endomorphism of the represented scalar line is an actual scalar. -/
theorem line_endomorphism_scalar (f : L ⟶ L) : ∃ r : ℝ, f = r • 𝟙 L := by
  let g := M.coefficient.inv ≫ H.map f ≫ M.coefficient.hom
  let r : ℝ := g 1
  have hg : g = r • 𝟙 (ModuleCat.of ℝ ℝ) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change g.hom x = r * x
    have h := g.hom.map_smul x (1 : ℝ)
    simpa only [smul_eq_mul, mul_one, r, mul_comm] using h
  refine ⟨r, (M.hom_bijective L L M.line_mem M.line_mem).1 ?_⟩
  rw [H.map_smul, H.map_id]
  apply (cancel_epi M.coefficient.inv).mp
  apply (cancel_mono M.coefficient.hom).mp
  change g = M.coefficient.inv ≫ (r • 𝟙 (H.obj L)) ≫ M.coefficient.hom
  rw [hg]
  simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

end ScalarLineModel

section LineForm

variable (D : Duality C)
  (hlinear : ∀ {A B : C} (r : ℝ) (f : A ⟶ B), D.map (r • f) = r • D.map f)
  (q : D.Form)

include hlinear in
/-- Scalar endomorphisms are self-adjoint for the given actual line form. -/
theorem line_endomorphism_selfAdjoint
    (hscalar : ∀ f : q.obj ⟶ q.obj, ∃ r : ℝ, f = r • 𝟙 q.obj) (f : q.obj ⟶ q.obj) :
    f ≫ q.pairing.hom = q.pairing.hom ≫ D.map f := by
  obtain ⟨r, rfl⟩ := hscalar f
  simp only [hlinear, D.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

/-- Transposition on an actual scalar-line form has the ordinary evaluation
biduality sign. The symmetry of that line is used explicitly. -/
theorem line_form_cross_evaluation
    (hself : ∀ f : q.obj ⟶ q.obj, f ≫ q.pairing.hom = q.pairing.hom ≫ D.map f)
    (A : C) (u : q.obj ⟶ D.obj A) (v : q.obj ⟶ A) :
    u ≫ D.map v ≫ q.pairing.inv =
      v ≫ (D.eta A).hom ≫ D.map u ≫ q.pairing.inv := by
  let t := v ≫ (D.eta A).hom ≫ D.map u ≫ q.pairing.inv
  have hq : q.pairing.hom ≫ D.map q.pairing.inv = (D.eta q.obj).hom := by
    calc
      _ = ((D.eta q.obj).hom ≫ D.map q.pairing.hom) ≫ D.map q.pairing.inv := by
        rw [← q.symmetric]
      _ = _ := by rw [Category.assoc, ← D.map_comp, Iso.inv_hom_id, D.map_id, Category.comp_id]
  have hu := D.bidual.hom.naturality u
  change u ≫ (D.eta (D.obj A)).hom = (D.eta q.obj).hom ≫ D.map (D.map u) at hu
  have hcoh : (D.eta (D.obj A)).hom ≫ D.map (D.eta A).hom = 𝟙 _ := D.coherence A
  have ht : q.pairing.hom ≫ D.map t = u ≫ D.map v := by
    calc
      _ = (q.pairing.hom ≫ D.map q.pairing.inv) ≫ D.map (D.map u) ≫
          D.map (D.eta A).hom ≫ D.map v := by simp only [t, D.map_comp, Category.assoc]
      _ = (u ≫ (D.eta (D.obj A)).hom) ≫ D.map (D.eta A).hom ≫ D.map v := by
        rw [hq, hu]
        simp only [Category.assoc]
      _ = u ≫ ((D.eta (D.obj A)).hom ≫ D.map (D.eta A).hom) ≫ D.map v := by
        simp only [Category.assoc]
      _ = _ := by rw [hcoh]; simp
  calc
    _ = (t ≫ q.pairing.hom) ≫ q.pairing.inv := by
      rw [hself, ht]
      simp only [Category.assoc]
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, t]

end LineForm

section MiddleData

variable {H : C ⥤ ModuleCat.{0} ℝ} [H.Linear ℝ] [H.Additive]
  {Q : ObjectProperty C} (D : Duality C)
  (hlinear : ∀ {A B : C} (r : ℝ) (f : A ⟶ B), D.map (r • f) = r • D.map f)
  (q : D.Form) (M : ScalarLineModel H Q q.obj)
  (hdual : ∀ A : C, Q A → Q (D.obj A))

/-- Perfect coefficient duality, normalized by the specified actual line form. -/
def lineMiddleCompare (A : C) (hA : Q A) :
    H.obj (D.obj A) ≃ₗ[ℝ] Module.Dual ℝ (H.obj A) :=
  (M.vectors (D.obj A) (hdual A hA)).symm.trans
    ((dualityHomLinearEquiv D hlinear q.obj A).trans
      ((Linear.homCongr ℝ (Iso.refl A) q.pairing.symm).trans (M.covectors A hA)))

theorem lineMiddleCompare_eval (A : C) (hA : Q A)
    (u : q.obj ⟶ D.obj A) (v : q.obj ⟶ A) :
    lineMiddleCompare D hlinear q M hdual A hA
      (M.vectors (D.obj A) (hdual A hA) u) (M.vectors A hA v) =
      M.coefficient.hom ((H.map (v ≫ (D.eta A).hom ≫ D.map u ≫ q.pairing.inv))
        (M.coefficient.inv 1)) := by
  change M.covectors A hA
    ((𝟙 A ≫ ((D.eta A).hom ≫ D.map
      ((M.vectors (D.obj A) (hdual A hA)).symm
        (M.vectors (D.obj A) (hdual A hA) u)))) ≫ q.pairing.inv)
      (M.vectors A hA v) = _
  rw [Category.id_comp, LinearEquiv.symm_apply_apply, M.covectors_apply, M.vectors_apply]
  simp only [H.map_comp, ModuleCat.comp_apply]

theorem lineMiddleCompare_natural (A B : C) (hA : Q A) (hB : Q B) (f : A ⟶ B)
    (w : H.obj (D.obj B)) (x : H.obj A) :
    lineMiddleCompare D hlinear q M hdual A hA ((H.map (D.map f)) w) x =
      lineMiddleCompare D hlinear q M hdual B hB w ((H.map f) x) := by
  obtain ⟨u, rfl⟩ := (M.vectors (D.obj B) (hdual B hB)).surjective w
  obtain ⟨v, rfl⟩ := (M.vectors A hA).surjective x
  rw [← M.vectors_comp (D.obj B) (D.obj A) (hdual B hB) (hdual A hA) u (D.map f),
    ← M.vectors_comp A B hA hB v f, lineMiddleCompare_eval, lineMiddleCompare_eval]
  have hn := D.bidual.hom.naturality f
  change f ≫ (D.eta B).hom = (D.eta A).hom ≫ D.map (D.map f) at hn
  have hm : v ≫ (D.eta A).hom ≫ D.map (u ≫ D.map f) ≫ q.pairing.inv =
      (v ≫ f) ≫ (D.eta B).hom ≫ D.map u ≫ q.pairing.inv := by
    simpa only [D.map_comp, Category.assoc] using
      congrArg (fun g => v ≫ g ≫ D.map u ≫ q.pairing.inv) hn.symm
  rw [hm]

theorem lineMiddleCompare_coherent (A : C) (hA : Q A)
    (x : H.obj A) (w : H.obj (D.obj A)) :
    lineMiddleCompare D hlinear q M hdual (D.obj A) (hdual A hA)
      ((H.map (D.eta A).hom) x) w = lineMiddleCompare D hlinear q M hdual A hA w x := by
  obtain ⟨v, rfl⟩ := (M.vectors A hA).surjective x
  obtain ⟨u, rfl⟩ := (M.vectors (D.obj A) (hdual A hA)).surjective w
  rw [← M.vectors_comp A (D.obj (D.obj A)) hA (hdual _ (hdual A hA)) v (D.eta A).hom,
    lineMiddleCompare_eval, lineMiddleCompare_eval]
  have hc : (D.eta (D.obj A)).hom ≫ D.map (D.eta A).hom = 𝟙 _ := D.coherence A
  have hm : u ≫ (D.eta (D.obj A)).hom ≫ D.map (v ≫ (D.eta A).hom) ≫ q.pairing.inv =
      v ≫ (D.eta A).hom ≫ D.map u ≫ q.pairing.inv := by
    calc
      _ = u ≫ ((D.eta (D.obj A)).hom ≫ D.map (D.eta A).hom) ≫
          D.map v ≫ q.pairing.inv := by simp only [D.map_comp, Category.assoc]
      _ = u ≫ D.map v ≫ q.pairing.inv := by rw [hc]; simp
      _ = _ := line_form_cross_evaluation D q
        (line_endomorphism_selfAdjoint D hlinear q M.line_endomorphism_scalar) A u v
  rw [hm]

/-- A full coefficient model with an actual scalar-line form gives precisely
canonical-evaluation middle duality, with no free biduality sign. -/
def scalarLineMiddleDualityData
    (hfinite : ∀ A : C, Q A → Module.Finite ℝ (H.obj A)) : MiddleDualityData D H Q where
  finite := hfinite
  dual_stable := hdual
  compare := lineMiddleCompare D hlinear q M hdual
  natural := lineMiddleCompare_natural D hlinear q M hdual
  coherent := lineMiddleCompare_coherent D hlinear q M hdual

end MiddleData

end
end Submission.Lib.HS304PointWitt
