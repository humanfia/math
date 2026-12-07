-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/ProtectedLongitude.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.ChosenLongitude
import Submission.Obl.Piccirillo__matchProductTubesLocally.NormalizedLift
import Submission.Obl.Piccirillo__matchProductTubesLocally.LongitudeCollar

/-! Recenter the meridional lift at a longitude whose image avoids the
negative normal ray. The resulting lift and the identity give a pair of
endpoints in the same angular chart along the entire longitude. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set Function Topology
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
  (homotopic_of_log exists_log_of_nullhomotopic lift_sub_eq_const)

/-- A torus comparison that is normalized on one height has a global
logarithm for its meridional displacement. -/
private theorem log_from_level (G : TubeCylinder ≃ₜ TubeCylinder) (u : C(TubeCylinder,ℝ))
    (h : ∀ q : TubeTorus, (G (0,q)).2.2 = q.2 * Circle.exp (u (0,q))) :
    ∃ v : C(TubeCylinder,ℝ), ∀ p : TubeCylinder, (G p).2.2 = p.2.2 * Circle.exp (v p) := by
  let m : C(TubeCylinder,Circle) := ⟨fun p => (G p).2.2 / p.2.2,by fun_prop⟩
  let i : C(TubeCylinder,TubeCylinder) := (ContinuousMap.const _ 0).prodMk ContinuousMap.snd
  have hm : (ContinuousMap.const _ 1).Homotopic (m.comp i) := by
    apply homotopic_of_log _ _ (u.comp i)
    intro p
    change (G (0,p.2)).2.2 / p.2.2 = 1 * Circle.exp (u (0,p.2))
    rw [h]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm]
  have hom : (m.comp i).Homotopic m := by
    refine ⟨{ toFun := fun p => m ((p.1:ℝ) * p.2.1,p.2.2)
              continuous_toFun := by fun_prop
              map_zero_left := fun p => ?_
              map_one_left := fun p => ?_ }⟩
    · simp [i]
    · simp
  obtain ⟨v,hv⟩ := exists_log_of_nullhomotopic m (hm.trans hom)
  refine ⟨v,fun p => ?_⟩
  rw [hv]
  change _ = p.2.2*((G p).2.2 / p.2.2)
  simp [div_eq_mul_inv,mul_comm]

private theorem center_log (G : TubeCylinder ≃ₜ TubeCylinder) (u : C(TubeCylinder,ℝ))
    (act : ∀ p : TubeCylinder, (G p).2.2 = p.2.2 * Circle.exp (u p))
    (short : ∀ a : Circle, ∃ t : ℝ, |t| < Real.pi ∧ (G (1,a,1)).2.2 = Circle.exp t) :
    ∃ v : C(TubeCylinder,ℝ), (∀ p : TubeCylinder, (G p).2.2 = p.2.2 * Circle.exp (v p)) ∧
      ∀ a : Circle, |v (1,a,1)| < Real.pi := by
  let j : C(Circle,TubeCylinder) := ⟨fun a => (1,a,1),by fun_prop⟩
  let z : C(Circle,Circle) := ⟨fun a => (G (j a)).2.2,by fun_prop⟩
  have bound (a : Circle) : |Complex.arg (z a)| < Real.pi := by
    apply (Circle.mem_centeredArc le_rfl).mp
    obtain ⟨t,ht,he⟩ := short a
    exact ⟨t,ht,he.symm⟩
  have cz : Continuous (fun a => (z a : ℂ)) := continuous_subtype_val.comp z.continuous
  let arg : C(Circle,ℝ) := {
    toFun := fun a => Complex.arg (z a)
    continuous_toFun := continuous_iff_continuousAt.mpr fun a =>
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.mpr
        ⟨(lt_of_abs_lt (bound a)).ne,(z a).coe_ne_zero⟩)).comp
          (f := fun a => (z a : ℂ)) cz.continuousAt }
  have eu (a : Circle) : Circle.exp ((u.comp j) a) = Circle.exp (arg a) := by
    rw [show Circle.exp (arg a) = z a from Circle.exp_arg _]
    simpa [j,z] using (act (1,a,1)).symm
  obtain ⟨k,hk⟩ := lift_sub_eq_const (S := univ) isPreconnected_univ
    (u.comp j).continuous.continuousOn arg.continuous.continuousOn (fun a _ => eu a)
  let P := (k:ℝ) * (2*Real.pi)
  let v := u - ContinuousMap.const _ P
  have expv (p : TubeCylinder) : Circle.exp (v p) = Circle.exp (u p) := by
    apply Circle.exp_eq_exp.mpr
    refine ⟨-k,?_⟩
    change u p - (k:ℝ)*(2*Real.pi) = _
    push_cast
    ring
  refine ⟨v,fun p => (act p).trans (congrArg (p.2.2 * ·) (expv p).symm),fun a => ?_⟩
  have hka := hk a (mem_univ _)
  change u (1,a,1) - Complex.arg (z a) = (k:ℝ)*(2*Real.pi) at hka
  change |u (1,a,1) - (k:ℝ)*(2*Real.pi)| < Real.pi
  rw [← hka,sub_sub_cancel]
  exact bound a

/-- An embedded lifted longitude with essential first coordinate can be
straightened on its flat source torus by a map homotopic to the identity. -/
abbrev LongitudeStraightening : Prop :=
  ∀ γ : C(Circle,AngularAnnulus), Injective (meridianProjection.comp γ) →
    ¬(ContinuousMap.fst.comp γ).Nullhomotopic →
    ∃ b : TubeTorus ≃ₜ TubeTorus,
      (ContinuousMap.id _).Homotopic (b : C(TubeTorus,TubeTorus)) ∧
      b '' (univ ×ˢ ({1} : Set Circle)) = range (meridianProjection.comp γ)

private theorem short_longitude (straighten : LongitudeStraightening)
    (G : TubeCylinder ≃ₜ TubeCylinder) (u : C(TubeCylinder,ℝ))
    (act : ∀ p : TubeCylinder, (G p).2.2 = p.2.2 * Circle.exp (u p)) :
    ∃ b : TubeTorus ≃ₜ TubeTorus, (ContinuousMap.id _).Homotopic (b : C(TubeTorus,TubeTorus)) ∧
      ∀ a : Circle, ∃ t : ℝ, |t| < Real.pi ∧ (G (1,b (a,1))).2.2 = Circle.exp t := by
  obtain ⟨γ,inj,noLog,fit⟩ := selected_torus_longitude G u act 1 Real.pi_pos le_rfl
  have ess : ¬(ContinuousMap.fst.comp γ).Nullhomotopic := by
    rintro ⟨y,hy⟩
    obtain ⟨s,hs⟩ := Circle.exp_surjective y
    have cy := homotopic_of_log (ContinuousMap.const Circle y) (.const _ 1) (.const _ s)
      (fun _ => (hs ▸ (one_mul (Circle.exp s)).symm))
    exact noLog (exists_log_of_nullhomotopic _ (cy.trans hy.symm))
  obtain ⟨b,hom,mark⟩ := straighten γ inj ess
  refine ⟨b,hom,fun a => ?_⟩
  have mem : b (a,1) ∈ range (meridianProjection.comp γ) :=
    mark ▸ mem_image_of_mem b (show (a,(1:Circle)) ∈ univ ×ˢ ({1} : Set Circle) from ⟨trivial,rfl⟩)
  obtain ⟨z,hz⟩ := mem
  rw [← hz]
  exact fit z

/-- A compact source correction allows a marked tube comparison with
normalized meridian to lift with both endpoints in the principal angle chart
over the reference longitude. -/
theorem protected_lift (straighten : LongitudeStraightening)
    (g : Circle × ℂ ≃ₜ Circle × ℂ) (axis : ∀ a, g (a,0) = (a,0)) (u : C(TubeCylinder,ℝ))
    (act : ∀ p : TubeCylinder, (cylinderOfMarked g axis p).2.2 = p.2.2 * Circle.exp (u p)) :
    ∃ (c : Circle × ℂ ≃ₜ Circle × ℂ) (S : Set (Circle × ℂ)) (F : LogSpace Circle ≃ₜ LogSpace Circle)
      (H : unitInterval → LogSpace Circle ≃ₜ LogSpace Circle),
      IsCompact S ∧ EqOn c id Sᶜ ∧ (∀ p, normalExp (F p) = g (c (normalExp p))) ∧
      (∀ a : Circle, |(F (a,1,0)).2.2| < Real.pi) ∧
      Continuous (fun p : unitInterval × LogSpace Circle => H p.1 p.2) ∧
      Continuous (fun p : unitInterval × LogSpace Circle => (H p.1).symm p.2) ∧
      H 0 = Homeomorph.refl _ ∧ H 1 = F := by
  let G := cylinderOfMarked g axis
  obtain ⟨b,hom,short⟩ := short_longitude straighten G u act
  obtain ⟨c,S,hS,fix,ax,low,atOne⟩ := compact_longitude_collar b hom
  let h := c.trans g
  have hx (a : Circle) : h (a,0) = (a,0) := (congrArg g (ax a)).trans (axis a)
  let J := cylinderOfMarked h hx
  have agrees {x y : TubeCylinder} (e : c (polarTube x).val = (polarTube y).val) : J x = G y := by
    apply polarTube.injective
    apply Subtype.ext
    exact (cylinderOfMarked_val h hx x).trans ((congrArg g e).trans (cylinderOfMarked_val g axis y).symm)
  obtain ⟨v,hv⟩ := log_from_level J u (fun q => (congrArg (fun p : TubeCylinder => p.2.2)
    (agrees (low q))).trans (act (0,q)))
  obtain ⟨w,hw,fit⟩ := center_log J v hv (fun a => by
    rw [agrees (atOne (a,1))]
    exact short a)
  obtain ⟨F,proj,angle,deck⟩ := cylinder_lift J w hw
  have lift (p : LogSpace Circle) : normalExp (F p) = h (normalExp p) := by
    rw [← meridianCover_val,proj,cylinderOfMarked_val,meridianCover_val]
  obtain ⟨H,hH⟩ := isotopy_of_marked_lift h hx F lift (by positivity : 0 < 2*Real.pi) deck
  refine ⟨c,S,F,H,hS,fix,lift,fun a => ?_,hH⟩
  rw [angle]
  simpa [meridianCover] using fit a

end Submission.Obl.Piccirillo__matchProductTubesLocally
