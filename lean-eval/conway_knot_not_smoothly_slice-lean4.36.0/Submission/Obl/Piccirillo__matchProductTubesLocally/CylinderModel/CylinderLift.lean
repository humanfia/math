-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/CylinderModel/CylinderLift.lean.
-- Adapted from this LOT tree, o014/x0025 at 8c24416, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CylinderLift.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderIsotopy
import Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderSupport

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization

open Set Function Metric
open scoped Topology

private theorem continuous_project : Continuous (project (F := Plane)) :=
  ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst).prodMk continuous_snd

/-- Uniqueness of a longitudinal lift from a connected space. -/
private theorem unique_project {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → Cover Plane} (cf : Continuous f) (cg : Continuous g)
    (eq : ∀ x, project (f x) = project (g x)) (a : X) (at_a : f a = g a) : f = g := by
  have first : Prod.fst ∘ f = Prod.fst ∘ g := (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq
    (continuous_fst.comp cf) (continuous_fst.comp cg) (funext fun t => congrArg Prod.fst (eq t))
    a (congrArg Prod.fst at_a)
  exact funext fun x => Prod.ext (congrFun first x) (congrArg (Prod.snd (α := AddCircle (1:ℝ)) (β := Plane)) (eq x))

private theorem lift_family (f : ℝ × Cover Plane → Cylinder Plane) (cf : Continuous f)
    (start : ∀ x, f (0,x) = project x) :
    ∃ F : ℝ × Cover Plane → Cover Plane, Continuous F ∧ (∀ p, project (F p) = f p) ∧ ∀ x, F (0,x) = x := by
  let q : C(ℝ × Cover Plane,AddCircle (1:ℝ)) := ⟨Prod.fst ∘ f,continuous_fst.comp cf⟩
  obtain ⟨u,⟨u0,ul⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    q (0,0) 0 (by change _ = (f (0,0)).1; rw [start]; rfl)
  let F (p : ℝ × Cover Plane) : Cover Plane := (u p,(f p).2)
  have fc : Continuous F := u.continuous.prodMk (continuous_snd.comp cf)
  have fl (p : ℝ × Cover Plane) : project (F p) = f p := Prod.ext (congrFun ul p) rfl
  refine ⟨F,fc,fl,fun x => congrFun (unique_project (f := fun x => F (0,x)) (g := id)
    (fc.comp (continuous_const.prodMk continuous_id)) continuous_id (fun x => (fl _).trans (start x)) 0 ?_) x⟩
  exact Prod.ext u0 (congrArg (Prod.snd (α := AddCircle (1:ℝ)) (β := Plane)) (start 0))

/-- Lift a based family of cylinder homeomorphisms and their inverses
jointly in time, normalizing the lift to the identity at time zero. -/
theorem lift_cylinder_motion (h : ℝ → Cylinder Plane ≃ₜ Cylinder Plane)
    (hc : Continuous (fun p : ℝ × Cylinder Plane => h p.1 p.2))
    (hi : Continuous (fun p : ℝ × Cylinder Plane => (h p.1).symm p.2))
    (start : ∀ y, h 0 y = y) :
    ∃ H : CoverMotion, (∀ x, H.map 0 x = x) ∧ ∀ t x, project (H.map t x) = h t (project x) := by
  let q (p : ℝ × Cover Plane) := (p.1,project p.2)
  have qc : Continuous q := continuous_fst.prodMk (continuous_project.comp continuous_snd)
  obtain ⟨f,cf,fl,f0⟩ := lift_family _ (hc.comp qc) (fun x => start (project x))
  obtain ⟨g,cg,gl,g0⟩ := lift_family _ (hi.comp qc) (fun x => (h 0).symm_apply_eq.mpr (start _).symm)
  have forward (t : ℝ) (x : Cover Plane) : project (f (t,x)) = h t (project x) := fl _
  have back (t : ℝ) (x : Cover Plane) : project (g (t,x)) = (h t).symm (project x) := gl _
  have left (t : ℝ) (x : Cover Plane) : g (t,f (t,x)) = x := by
    apply congrFun (unique_project (f := fun p : ℝ × Cover Plane => g (p.1,f p)) (g := Prod.snd)
      (cg.comp (continuous_fst.prodMk cf)) continuous_snd _ (0,0) _) (t,x)
    · rintro ⟨s,y⟩
      rw [back,forward,(h s).symm_apply_apply]
    · rw [f0,g0]
  have right (t : ℝ) (x : Cover Plane) : f (t,g (t,x)) = x := by
    apply congrFun (unique_project (f := fun p : ℝ × Cover Plane => f (p.1,g p)) (g := Prod.snd)
      (cf.comp (continuous_fst.prodMk cg)) continuous_snd _ (0,0) _) (t,x)
    · rintro ⟨s,y⟩
      rw [forward,back,(h s).apply_symm_apply]
    · rw [g0,f0]
  let e (t : ℝ) : Cover Plane ≃ₜ Cover Plane := {
    toFun := fun x => f (t,x)
    invFun := fun x => g (t,x)
    left_inv := left t
    right_inv := right t
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cg.comp (continuous_const.prodMk continuous_id) }
  have deck (t : ℝ) (n : ℤ) (x : Cover Plane) : e t (moveOrigin (n:ℝ) x) = moveOrigin (n:ℝ) (e t x) := by
    apply congrFun (unique_project
      (f := fun p : ℝ × Cover Plane => f (p.1,moveOrigin (n:ℝ) p.2))
      (g := fun p => moveOrigin (n:ℝ) (f p))
      (cf.comp (continuous_fst.prodMk ((moveOrigin _).continuous.comp continuous_snd)))
      ((moveOrigin _).continuous.comp cf) _ (0,0) _) (t,x)
    · rintro ⟨s,y⟩
      rw [forward,project_move_int,project_move_int,forward]
    · rw [f0,f0]
  exact ⟨⟨e,cf,cg,deck⟩,f0,forward⟩

/-- Every ambient cylinder isotopy admits a compactly supported endpoint
model on a prescribed compact mark. -/
theorem compact_cylinder_endpoint (h : ℝ → Cylinder Plane ≃ₜ Cylinder Plane)
    (hc : Continuous (fun p : ℝ × Cylinder Plane => h p.1 p.2))
    (hi : Continuous (fun p : ℝ × Cylinder Plane => (h p.1).symm p.2))
    (h0 : ∀ y, h 0 y = y) {K : Set (Cylinder Plane)} (hk : IsCompact K) (t : ℝ) :
    ∃ (g : Cylinder Plane ≃ₜ Cylinder Plane) (S : Set (Cylinder Plane)), IsCompact S ∧
      EqOn g id Sᶜ ∧ EqOn g (h t) K := by
  obtain ⟨H,hs,act⟩ := lift_cylinder_motion h hc hi h0
  let A := Icc (0:ℝ) 1 ×ˢ (Prod.snd '' K)
  have hA : IsCompact A := isCompact_Icc.prod (hk.image continuous_snd)
  obtain ⟨g,S,hS,fix,ge⟩ := compact_lifted_endpoint H hA 0 t
  refine ⟨g,S,hS,fix,fun x hx => ?_⟩
  let z := AddCircle.equivIco (1:ℝ) 0 x.1
  let y : Cover Plane := ((z:ℝ),x.2)
  have zy : project y = x := Prod.ext AddCircle.coe_equivIco rfl
  have mem : y ∈ A := ⟨by simpa [y] using Ico_subset_Icc_self z.property,mem_image_of_mem Prod.snd hx⟩
  simpa only [hs,act,zy] using ge y mem

end Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization
