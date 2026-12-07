-- Adapted from LOT o069/x0162, 9ead201, Submission/Obl/Surgery__normalizeFramedTorusPeriod/Family.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Coordinates

namespace Submission.Obl.Surgery__localizedTetrahedronTori.Normalization

open Submission.Lib TetrahedronIntegral ClutchingCylinder FramedTorusCharts
open Surgery__cutTorusClutchingPeriod.Panels Configuration__tetrahedronIntegralProduct.Comparison
open Configuration__existsClutchingPropagator (pull_add pull_sub pull_eq_of_value)
open Set Function Filter Topology NormedSpace
open scoped ContDiff

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem pull_sum (f : X → Y) (A B : ThreeForm Y) : pull f (A+B) = pull f A + pull f B :=
  funext (pull_add f A B)
theorem pull_diff (f : X → Y) (A B : ThreeForm Y) : pull f (A-B) = pull f A - pull f B :=
  funext (pull_sub f A B)
abbrev Good (z : Pairs) := z.2.2.1 ≠ z.2.2.2

def seamRight (C : Chart) := sFace 0 ∘ seamMap C
theorem smooth_sFace (b : ℝ) : ContDiff ℝ ∞ (sFace b) := smooth_liftBase (Face.smooth_base _ _)
theorem smooth_seamRight (C : Chart) : ContDiff ℝ ∞ (seamRight C) := (smooth_sFace 0).comp (smooth_seamMap C)

structure Laws (C : Chart) (A : ThreeForm Polars) : Prop where
  periodic : ∀ w, A (tShift w) = A w
  seam : ∀ z : PairChart, z.2.1 ≠ z.2.2 →
    pull (sFace 1) (pairForm A) z = pull (seamRight C) (pairForm A) z
  smooth : PolarFormSmooth A
  regular : ∀ z : Pairs, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → Good z →
    FamilyInterpolation.Regular (pairForm A) z
  symmetric : PairFormSymmetric A

theorem pair_add (A B : ThreeForm Polars) : pairForm (A+B) = pairForm A + pairForm B :=
  funext (pull_add CylinderExchange.coordinates _ _)

theorem Laws.add {C : Chart} {A B : ThreeForm Polars} (hA : Laws C A) (hB : Laws C B) : Laws C (A+B) where
  periodic z := congrArg₂ (· + ·) (hA.periodic z) (hB.periodic z)
  seam z hd := by simp only [pair_add,pull_sum,Pi.add_apply,hA.seam z hd,hB.seam z hd]
  smooth a ha z hq hr hu := (hA.smooth a ha z hq hr hu).add (hB.smooth a ha z hq hr hu)
  regular z ha hq hd := by
    rw [pair_add]
    exact (hA.regular z ha hq hd).sum (hB.regular z ha hq hd)
  symmetric z ha hq hd := by simp only [pair_add,pull_sum,Pi.add_apply,hA.symmetric z ha hq hd,hB.symmetric z ha hq hd]

theorem Laws.ofPolar {C : Chart} {A : ThreeForm Polars}
    (hp : ∀ z, A (tShift z) = A z)
    (hs : ∀ z : PairChart, z.2.1 ≠ z.2.2 → pull (sFace 1) (pairForm A) z = pull (seamRight C) (pairForm A) z)
    (hr : ∀ z : Polars, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → 0 ≤ z.2.2.2.1 → ‖z.2.2.2.2‖ = 1 →
      FamilyInterpolation.Regular A z)
    (he : PairFormSymmetric A) : Laws C A where
  periodic := hp
  seam := hs
  smooth a ha z hq hρ hu := (hr (a,z) ha hq hρ hu).1
  regular z ha hq hd := (hr (CylinderExchange.coordinates z) ha hq (norm_nonneg _)
    (norm_normalize (sub_ne_zero.mpr hd.symm))).pullback (CylinderExchange.smooth_coords hd)
  symmetric := he

def original (C : Chart) : ThreeForm Polars := pull Prod.snd C.form

theorem original_pair (C : Chart) {z : Pairs} (hd : Good z) :
    pairForm (original C) z = pull Prod.snd (interior C.form) z :=
  CylinderExchange.pull_commute _ rfl (CylinderExchange.smooth_coords hd) contDiffAt_snd contDiffAt_snd (LocalPropagator.smooth_polarCoords hd)

theorem original_test {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (C : Chart)
    {f : X → Pairs} {z : X} (hf : DifferentiableAt ℝ f z) (hd : Good (f z)) :
    pull f (pairForm (original C)) z = pull (Prod.snd ∘ f) (interior C.form) z :=
  (pull_eq_of_value f (original_pair C hd)).trans (pull_comp_at _ hf differentiableAt_snd)

theorem original_laws (C : Chart) : Laws C (original C) where
  periodic z := by
    rw [show tShift z = z + (0,CutCap.periodVector) by simp [tShift,CutCap.periodVector,Prod.add_def]]
    apply CutRim.pull_periodic Prod.snd (w := CutCap.periodVector) (v := (0,CutCap.periodVector))
      (fun _ ↦ rfl) C.form (fun w ↦ ?_) z
    simpa [CutCap.periodVector,Prod.add_def] using C.periodic_form w.1.1 w.2.1 w.2.2.1 w.2.2.2 w.1.2
  seam z hd := by
    let j (w : PairChart) := (w.1.2,w.2)
    let l (u : ℝ × E × E) : PairChart := ((1,u.1),u.2)
    let r (u : ℝ × E × E) : PairChart := ((0,u.1),C.clutch u.1 u.2.1,C.clutch u.1 u.2.2)
    have hj : ContDiff ℝ ∞ j := by unfold j; fun_prop
    have hl : ContDiff ℝ ∞ l := by unfold l; fun_prop
    have hR : ContDiff ℝ ∞ r := (contDiff_const.prodMk contDiff_fst).prodMk
      ((C.smooth_clutch.comp (f := fun u : ℝ × E × E ↦ (u.1,u.2.1)) (by fun_prop)).prodMk
        (C.smooth_clutch.comp (f := fun u : ℝ × E × E ↦ (u.1,u.2.2)) (by fun_prop)))
    rw [original_test C ((smooth_sFace 1).differentiable (by simp) _) hd,
      original_test C ((smooth_seamRight C).differentiable (by simp) _) ((C.clutch _).injective.ne hd)]
    change pull (l ∘ j) _ z = pull (r ∘ j) _ z
    rw [← pull_comp_at _ (hj.differentiable (by simp) _) (hl.differentiable (by simp) _),
      ← pull_comp_at _ (hj.differentiable (by simp) _) (hR.differentiable (by simp) _)]
    exact pull_eq_of_value _ (C.seam _ hd)
  smooth a _ z hq hr hu := AngularPullback.contDiffAt_pull contDiffAt_snd (C.smooth z hq hr hu)
  regular z _ hq hd := by
    have he : pairForm (original C) =ᶠ[𝓝 z] pull Prod.snd (interior C.form) := by
      filter_upwards [(isOpen_ne_fun (f := fun v : Pairs ↦ v.2.2.1) (g := fun v ↦ v.2.2.2) (by fun_prop) (by fun_prop)).mem_nhds hd]
        with w hw using original_pair C hw
    have h : FamilyInterpolation.Regular (interior C.form) z.2 := ⟨CutPolar.smooth_interior_of ⟨C.smooth,C.closed⟩ hq hd,C.closed _ hq hd⟩
    have h' := h.pullback (f := @Prod.snd ℝ PairChart) (x := z) contDiffAt_snd
    exact ⟨h'.1.congr_of_eventuallyEq he,he.extDeriv_eq.trans h'.2⟩
  symmetric z _ hq hd := by
    change pull flip _ z = _
    rw [original_test C (CylinderExchange.smooth_exchangePair.differentiable (by simp) _) hd.symm,original_pair C hd]
    change pull (swapPair ∘ Prod.snd) _ z = _
    rw [← pull_comp_at _ differentiableAt_snd (smooth_swapPair.differentiable (by simp) _)]
    exact pull_eq_of_value _ (C.symmetric _ hq hd)

theorem original_start (C : Chart) {z : PairChart} (hd : z.2.1 ≠ z.2.2) :
    pull (endMap 0) (pairForm (original C)) z = interior C.form z :=
  (original_test C (f := endMap 0) ((differentiableAt_const _).prodMk differentiableAt_id) hd).trans
    (Configuration__existsClutchingPropagator.pull_id _ _)

theorem original_collision (C : Chart) {z : Pairs} (hq : z.2.1 ∈ square) (hu : z.2.2.2 ≠ 0) :
    pull CylinderExchange.collisionMap (original C) z = ang (applied (C.frame ∘ Prod.snd)) z := by
  let j := FamilyCollision.normalizedCollision
  let v (w : PairChart) := C.frame (w.1,w.2.1) w.2.2
  have hs : ContDiff ℝ ∞ v := (C.smooth_frame.comp (f := fun w : PairChart ↦ (w.1,w.2.1)) (by fun_prop)).clm_apply (by fun_prop)
  have h := CylinderExchange.pull_commute C.form (f := CylinderExchange.collisionMap) (g := Prod.snd)
    (j := Prod.snd) (l := j) rfl (CylinderSector.smoothAt_collisionInsert hu) contDiffAt_snd contDiffAt_snd
    (FamilyCollision.smooth_normalizedCollision hu)
  exact h.trans ((pull_eq_of_value (β := ang v) Prod.snd (C.collision _ hq hu)).trans (test_ang v differentiableAt_snd hs))

end
end Submission.Obl.Surgery__localizedTetrahedronTori.Normalization
