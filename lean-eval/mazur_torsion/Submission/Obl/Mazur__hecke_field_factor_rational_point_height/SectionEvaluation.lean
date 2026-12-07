import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SectionExpansion
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.LinearSystems
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SectionEvaluation
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open Submission.Lib.FiniteProjectiveLineFiber
open Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open LinearSystems SectionExpansion
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable {X Y : Scheme.{u}} {e : Frames X} {k K L : Type u} [Field k] [Field K] [Field L]
abbrev evalAdd (P : Spec (.of k) ⟶ X) : Global e →+ k :=
  ((Scheme.stalkClosedPointTo P).hom.toAddMonoidHom.comp
    (Pi.evalAddMonoidHom (fun x : (⊤ : X.Opens) ↦ X.presheaf.stalk x.val) ⟨P (closedPoint k),trivial⟩)).comp (sections e ⊤).subtype.toAddMonoidHom
theorem eval_pull (s : Global e) (P : Spec (.of k) ⟶ Y) (f : Y ⟶ X) :
    evalPoint (globalPull f s) P = evalPoint s (P ≫ f) :=
  congrArg (fun z => (z : _ ⟶ CommRingCat.of k).hom (atStalk s _))
    (Scheme.stalkClosedPointTo_comp P f).symm
theorem eval_from (s : Global e) (x : X) (φ : X.presheaf.stalk x ⟶ .of k) [IsLocalHom φ.hom] :
    evalPoint s (Spec.map φ ≫ X.fromSpecStalk x) = φ (atStalk s x) := by
  let F := fun w : Σ x, {g : X.presheaf.stalk x ⟶ CommRingCat.of k // IsLocalHom g.hom} ↦
    w.2.val (atStalk s w.1)
  let E := SpecToEquivOfLocalRing X (.of k)
  let w : Σ x, {g : X.presheaf.stalk x ⟶ CommRingCat.of k // IsLocalHom g.hom} := ⟨x,φ,inferInstance⟩
  exact congrArg F (E.apply_symm_apply w)
theorem eval_pre (s : Global e) (P : Spec (.of k) ⟶ X) (φ : CommRingCat.of k ⟶ .of K) :
    evalPoint s (Spec.map φ ≫ P) = φ (evalPoint s P) := by
  let ψ := Scheme.stalkClosedPointTo P
  let x := P (closedPoint k)
  have he : Spec.map (ψ ≫ φ) ≫ X.fromSpecStalk x = Spec.map φ ≫ P := by
    rw [Spec.map_comp, Category.assoc,Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have : IsLocalHom (ψ ≫ φ).hom := RingHom.isLocalHom_comp φ.hom (Scheme.stalkClosedPointTo P).hom
  rw [← he]
  exact eval_from s _ _
theorem eval_generic [IsIntegral X] (s : Global e) :
    evalPoint s (X.fromSpecStalk (genericPoint X)) = genericValue s := by
  have h := eval_from (k := X.functionField) s (genericPoint X) (𝟙 _)
  have eq : Spec.map (𝟙 (X.presheaf.stalk (genericPoint X))) ≫ X.fromSpecStalk (genericPoint X) =
      X.fromSpecStalk (genericPoint X) := by simp
  rw [eq] at h
  refine h.trans ?_
  change _ = X.presheaf.stalkSpecializes _ _
  simp only [TopCat.Presheaf.stalkSpecializes_refl,ConcreteCategory.id_apply]
theorem factor_generic [IsIntegral X] (P : Spec (.of k) ⟶ X)
    (h : P (closedPoint k) = genericPoint X) :
    ∃ φ : X.functionField ⟶ .of k, Spec.map φ ≫ X.fromSpecStalk (genericPoint X) = P := by
  apply (congrArg (fun x : X ↦ ∃ φ : X.presheaf.stalk x ⟶ CommRingCat.of k,
    Spec.map φ ≫ X.fromSpecStalk x = P) h).mp
  exact ⟨Scheme.stalkClosedPointTo P,Scheme.Spec_stalkClosedPointTo_fromSpecStalk P⟩
theorem eval_generic_ne [IsIntegral X] {s : Global e} (hs : genericValue s ≠ 0)
    (P : Spec (.of k) ⟶ X) (hP : P (closedPoint k) = genericPoint X) : evalPoint s P ≠ 0 := by
  obtain ⟨φ,rfl⟩ := factor_generic P hP
  rw [eval_pre (k := X.functionField) s _ φ,eval_generic]
  exact (map_ne_zero φ.hom).mpr hs
theorem eval_smul (q : X ⟶ Spec (.of K)) (s : Global e) (P : Spec (.of k) ⟶ X) (a : K) :
    letI := sectionScalars q e ⊤
    evalPoint (a • s) P = Spec.preimage (P ≫ q) a * evalPoint s P := by
  let := sectionScalars q e ⊤
  let x := P (closedPoint k)
  have h : (Scheme.ΓSpecIso (.of K)).inv ≫ q.appTop ≫ X.presheaf.germ ⊤ x trivial ≫
      Scheme.stalkClosedPointTo P = Spec.preimage (P ≫ q) := by
    rw [Scheme.germ_stalkClosedPointTo]
    change (Scheme.ΓSpecIso _).inv ≫ q.appTop ≫ P.appTop ≫ (Scheme.ΓSpecIso _).hom = _
    rw [← Scheme.Hom.comp_appTop_assoc,← Spec.map_preimage (P ≫ q),Scheme.ΓSpecIso_naturality]
    simp
  change (Scheme.stalkClosedPointTo P).hom (_ * _) = _
  rw [map_mul]
  congr 1
  have hm : X.presheaf.map ((homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op) = 𝟙 _ := X.presheaf.map_id _
  change (Scheme.stalkClosedPointTo P) (X.presheaf.germ ⊤ x trivial
    (X.presheaf.map _ (q.appTop ((Scheme.ΓSpecIso _).inv a)))) = _
  rw [hm,ConcreteCategory.id_apply]
  exact congrArg (fun t : CommRingCat.of K ⟶ .of k ↦ t a) h
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SectionEvaluation
