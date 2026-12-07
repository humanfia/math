import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyCollision

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, RayExtension.lean. -/

/-!
# Extending forms on the sphere across polar pairs

A cutoff in the chord length combines the local framed direction with the
exterior direction. It equals one on a neighborhood of every short chord,
including a collision, where the exterior direction can vanish. Both terms
have identical tangential restrictions on each seam.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayExtension

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms
open Submission.Obl.Configuration__existsClutchingPropagator (joinBump)
open scoped ContDiff unitInterval

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

def weight (z : PolarChart) : ℝ := joinBump (FamilyInterpolation.chord z)

def pairWeight (z : PairChart) : ℝ := joinBump (z.2.2-z.2.1)

theorem smooth_weight : ContDiff ℝ ∞ weight :=
  joinBump.contDiff.comp FamilyInterpolation.smooth_chord

theorem weight_coordinates (z : PairChart) : weight (LocalPropagator.polarCoords z) = pairWeight z := by
  simp [weight,pairWeight,FamilyInterpolation.chord,LocalPropagator.polarCoords,norm_smul_normalize]

theorem weight_short {z : PolarChart} (h : ‖FamilyInterpolation.chord z‖ < 5) :
    weight =ᶠ[𝓝 z] 1 :=
  (joinBump.eventuallyEq_one_of_mem_ball (x := FamilyInterpolation.chord z)
    (by simpa [joinBump] using h)).comp_tendsto FamilyInterpolation.smooth_chord.continuous.continuousAt

theorem pairWeight_long {z : PairChart} (h : 6 ≤ ExteriorModel.length z) : pairWeight z = 0 :=
  joinBump.zero_of_le_dist (by simpa [ExteriorModel.length,joinBump] using h)

def outer (p : SmoothLoop) := exteriorDifference p ∘ FamilyDirections.realize

theorem smooth_outer (p : SmoothLoop) : ContDiff ℝ ∞ (outer p) :=
  (ExteriorModel.smooth_exteriorDifference p).comp FamilyDirections.smooth_realize

theorem ne_outer (p : SmoothLoop) {z : PolarChart} (hq : z.1 ∈ square)
    (h : 4 < ‖FamilyInterpolation.chord z‖) : outer p z ≠ 0 :=
  ExteriorModel.exterior_ne p hq (by simpa [FamilyDirections.realize,ExteriorModel.length,FamilyInterpolation.chord] using h)

def lift (p : SmoothLoop) (b : Prism.Form E k) : Prism.Form PolarChart k := fun z ↦
  weight z • ray b (LocalPropagator.polarVector p) z + (1-weight z) • ray b (outer p) z

theorem regular (p : SmoothLoop) {b : Prism.Form E k} (hb : ∀ x ≠ 0, ContDiffAt ℝ ∞ b x)
    {z : PolarChart} (hq : z.1 ∈ square) (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ (lift p b) z := by
  have hi := regular_ray hb (LocalPropagator.smooth_polarVector p (z := z) hq.2)
    (LocalPropagator.polarVector_ne_zero p hq hu)
  by_cases h : ‖FamilyInterpolation.chord z‖ < 5
  · apply hi.congr_of_eventuallyEq
    filter_upwards [weight_short h] with w hw
    simp [lift,show weight w = 1 from hw]
  · have he := regular_ray hb (smooth_outer p).contDiffAt (ne_outer p (z := z) hq (by linarith))
    exact (smooth_weight.contDiffAt.smul hi).add ((contDiffAt_const.sub smooth_weight.contDiffAt).smul he)

theorem pull_lift (p : SmoothLoop) (b : Prism.Form E k) {j : X → PolarChart} {x : X}
    (hj : ContDiffAt ℝ ∞ j x) (ht : (j x).1.2 ∈ Icc 0 1) :
    Prism.pull j (lift p b) x = weight (j x) • ray b (LocalPropagator.polarVector p ∘ j) x +
      (1-weight (j x)) • ray b (outer p ∘ j) x := by
  change Prism.pull j ((fun z ↦ weight z • ray b (LocalPropagator.polarVector p) z) +
    (fun z ↦ (1-weight z) • ray b (outer p) z)) x = _
  rw [RayForms.pull_add,Pi.add_apply,pull_weight,pull_weight,ray_comp b (hj.differentiableAt (by simp))
    ((LocalPropagator.smooth_polarVector p ht).differentiableAt (by simp)),
    ray_comp b (hj.differentiableAt (by simp)) ((smooth_outer p).differentiable (by simp) _)]

def onPair (A : Prism.Form PolarChart k) : Prism.Form PairChart k := Prism.pull LocalPropagator.polarCoords A

theorem smooth_onPair (p : SmoothLoop) {b : Prism.Form E k} (hb : ∀ x ≠ 0, ContDiffAt ℝ ∞ b x)
    {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    ContDiffAt ℝ ∞ (onPair (lift p b)) z :=
  Prism.smooth_pull (LocalPropagator.smooth_polarCoords hd) (regular p hb hq
    ((normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)))

theorem pair_test (p : SmoothLoop) (b : Prism.Form E k) {j : X → PairChart} {x : X}
    (hj : ContDiffAt ℝ ∞ j x) (ht : (j x).1.2 ∈ Icc 0 1) (hd : (j x).2.1 ≠ (j x).2.2) :
    Prism.pull j (onPair (lift p b)) x =
      pairWeight (j x) • ray b (LocalPropagator.pairVector p ∘ j) x +
      (1-pairWeight (j x)) • ray b (exteriorDifference p ∘ j) x := by
  unfold onPair
  rw [Prism.pull_comp _ (hj.differentiableAt (by simp)) ((LocalPropagator.smooth_polarCoords hd).differentiableAt (by simp)),
    pull_lift p b ((LocalPropagator.smooth_polarCoords hd).comp x hj) ht]
  rw [show outer p ∘ (LocalPropagator.polarCoords ∘ j) = exteriorDifference p ∘ j from
    funext fun y ↦ congrArg (exteriorDifference p) (FamilyDirections.realize_coords (j y))]
  change weight (LocalPropagator.polarCoords (j x)) • _ + (1-weight (LocalPropagator.polarCoords (j x))) • _ = _
  rw [weight_coordinates]
  rfl

theorem pair_formula (p : SmoothLoop) (b : Prism.Form E k) {z : PairChart} (ht : z.1.2 ∈ Icc 0 1)
    (hd : z.2.1 ≠ z.2.2) : onPair (lift p b) z =
    pairWeight z • ray b (LocalPropagator.pairVector p) z + (1-pairWeight z) • ray b (exteriorDifference p) z := by
  simpa only [pull_identity,id_eq,Function.comp_id] using pair_test p b (j := id) (x := z) contDiffAt_id ht hd

theorem symmetric (p : SmoothLoop) (b : Prism.Form E k) {z : PairChart} (hq : z.1 ∈ square)
    (hd : z.2.1 ≠ z.2.2) : Prism.pull ExteriorModel.swap (onPair (lift p b)) z = onPair (lift p b) z := by
  rw [pair_test p b (x := z) ExteriorModel.smooth_swap.contDiffAt hq.2 hd.symm,pair_formula p b hq.2 hd]
  have hw : pairWeight (ExteriorModel.swap z) = pairWeight z := by
    change joinBump (z.2.1-z.2.2) = joinBump (z.2.2-z.2.1)
    rw [← neg_sub z.2.2 z.2.1,joinBump.neg]
  rw [hw,show LocalPropagator.pairVector p ∘ ExteriorModel.swap = fun w ↦ -LocalPropagator.pairVector p w from
    funext (LocalPropagator.pairVector_swap p),ray_neg b ((LocalPropagator.smooth_pairVector p hq.2 hd).differentiableAt (by simp))
      (LocalPropagator.pairVector_ne_zero p hq hd)]
  by_cases h : 4 < ExteriorModel.length z
  · rw [show exteriorDifference p ∘ ExteriorModel.swap = fun w ↦ -exteriorDifference p w by
      funext w; simp [exteriorDifference,ExteriorModel.swap],ray_neg b ((ExteriorModel.smooth_exteriorDifference p).differentiable (by simp) _)
        (ExteriorModel.exterior_ne p hq h)]
  · have hw' : pairWeight z = 1 := joinBump.one_of_mem_closedBall (by
      change ¬ 4 < ‖z.2.2-z.2.1‖ at h
      simpa [joinBump] using (show ‖z.2.2-z.2.1‖ ≤ 5 by linarith))
    simp [hw']

theorem agree_on_test (p : SmoothLoop) (b : Prism.Form E k) {j : X → PairChart} {x : X} {S : Set X}
    (hj : ContDiffAt ℝ ∞ j x) (hq : (j x).1 ∈ square) (hd : (j x).2.1 ≠ (j x).2.2)
    (hs : UniqueDiffWithinAt ℝ S x) (hx : x ∈ S)
    (he : ∀ y ∈ S, normalize (LocalPropagator.pairVector p (j y)) = normalize (exteriorDifference p (j y))) :
    Prism.pull j (onPair (lift p b)) x = ray b (exteriorDifference p ∘ j) x := by
  have hn := LocalPropagator.pairVector_ne_zero p hq hd
  have hm : exteriorDifference p (j x) ≠ 0 := fun h ↦ hn
    ((normalize_eq_zero_iff _).mp ((he x hx).trans ((normalize_eq_zero_iff _).mpr h)))
  have h := ray_eqOn b (((LocalPropagator.smooth_pairVector p hq.2 hd).comp x hj).differentiableAt (by simp))
    (((ExteriorModel.smooth_exteriorDifference p).contDiffAt.comp x hj).differentiableAt (by simp)) hn hm hs hx he
  rw [pair_test p b hj hq.2 hd,h,← add_smul,add_sub_cancel,one_smul]

def seam (p : SmoothLoop) (i : Fin 4) := exteriorDifference p ∘ PairFormRegion.side i

theorem smooth_seam (p : SmoothLoop) (i : Fin 4) : ContDiff ℝ ∞ (seam p i) :=
  (ExteriorModel.smooth_exteriorDifference p).comp (PairPrimitives.smooth_side i)

theorem ne_seam (p : SmoothLoop) (i : Fin 4) {z : ℝ × E × E} (ht : z.1 ∈ Icc 0 1)
    (hd : z.2.1 ≠ z.2.2) : seam p i z ≠ 0 := by
  have he := FamilyDirections.side_direction p i ⟨z.1,ht⟩ z.2.1 z.2.2
  have hi := LocalPropagator.pairVector_ne_zero p (z := PairFormRegion.side i z) (CanonicalPolar.side_mem i ht) hd
  exact fun h ↦ hi ((normalize_eq_zero_iff _).mp (he.trans ((normalize_eq_zero_iff _).mpr h)))

theorem side (p : SmoothLoop) (b : Prism.Form E k) (i : Fin 4) {z : ℝ × E × E}
    (ht : z.1 ∈ Icc 0 1) (hd : z.2.1 ≠ z.2.2) :
    Prism.pull (PairFormRegion.side i) (onPair (lift p b)) z = ray b (seam p i) z := by
  apply agree_on_test p b (S := Icc 0 1 ×ˢ univ) (PairPrimitives.smooth_side i).contDiffAt
    (CanonicalPolar.side_mem i ht) hd ((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ) z ⟨ht,trivial⟩) ⟨ht,trivial⟩
  exact fun w hw ↦ FamilyDirections.side_direction p i ⟨w.1,hw.1⟩ w.2.1 w.2.2

theorem near_or_long {z : PairChart} (h : 14 < ExteriorModel.extent z) :
    z.2 ∈ ExteriorModel.far ∨ 6 ≤ ExteriorModel.length z := by
  by_cases hl : 6 ≤ ExteriorModel.length z
  · exact Or.inr hl
  left
  change 1 + 2*‖z.2.2-z.2.1‖ < max ‖z.2.1‖ ‖z.2.2‖
  change ¬ 6 ≤ ‖z.2.2-z.2.1‖ at hl
  change 14 < max ‖z.2.1‖ ‖z.2.2‖ at h
  linarith

theorem ne_exterior (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2)
    (hf : 14 < ExteriorModel.extent z) : exteriorDifference p z ≠ 0 := by
  rcases near_or_long hf with h | h
  · rw [(ExteriorModel.far_values p hq h).2]
    exact sub_ne_zero.mpr hd.symm
  · exact ExteriorModel.exterior_ne p hq (by linarith)

theorem exterior (p : SmoothLoop) (b : Prism.Form E k) {z : PairChart} (hq : z.1 ∈ square)
    (hd : z.2.1 ≠ z.2.2) (hf : 14 < ExteriorModel.extent z) :
    onPair (lift p b) z = ray b (exteriorDifference p) z := by
  rcases near_or_long hf with h | h
  · have he := agree_on_test p b (j := id) (x := z) (S := square ×ˢ ExteriorModel.far)
      contDiffAt_id hq hd (((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one).prod
        ExteriorModel.open_far.uniqueDiffOn) z ⟨hq,h⟩) ⟨hq,h⟩ (by
      intro w hw
      obtain ⟨hi,ho⟩ := ExteriorModel.far_values p (z := w) hw.1 hw.2
      simp only [id_eq,hi,ho,normalize_normalize])
    simpa only [pull_identity,Function.comp_id] using he
  · simp [pair_formula p b hq.2 hd,pairWeight_long h]

def framed (p : SmoothLoop) (z : PairChart) := p.frame (z.1,z.2.1) z.2.2

theorem smooth_framed (p : SmoothLoop) : ContDiff ℝ ∞ (framed p) :=
  (p.smooth_frame.comp (by fun_prop : ContDiff ℝ ∞ (fun w : PairChart ↦ (w.1,w.2.1)))).clm_apply (by fun_prop)

theorem ne_framed (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    framed p z ≠ 0 := fun h ↦ hu ((SmoothDirections.frame_bijective p hq z.2.1).1 (h.trans (p.frame (z.1,z.2.1)).map_zero.symm))

theorem collision (p : SmoothLoop) (b : Prism.Form E k) {z : PairChart} (hq : z.1 ∈ square)
    (hu : z.2.2 ≠ 0) :
    Prism.pull FamilyCollision.normalizedCollision (lift p b) z = ray b (framed p) z := by
  let j := FamilyCollision.normalizedCollision
  have hj := FamilyCollision.smooth_normalizedCollision (z := z) hu
  have hw : weight (j z) = 1 := joinBump.one_of_mem_closedBall (by
    simp [j,FamilyCollision.normalizedCollision,FamilyInterpolation.chord,joinBump])
  rw [pull_lift p b hj hq.2,hw,sub_self,zero_smul,add_zero,one_smul]
  apply ray_eqOn b (S := square ×ˢ univ)
    (((LocalPropagator.smooth_polarVector p (z := j z) hq.2).comp z hj).differentiableAt (by simp))
    ((smooth_framed p).differentiable (by simp) _) (LocalPropagator.polarVector_ne_zero p hq ((normalize_eq_zero_iff _).not.mpr hu))
    (ne_framed p hq hu) (((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one).prod uniqueDiffOn_univ) z ⟨hq,trivial⟩) ⟨hq,trivial⟩
  intro w hw
  change normalize (SmoothDirections.directionVector p w.1.1 w.1.2 (w.2.1 + ((0:ℝ)/2) • normalize w.2.2)
    0 (normalize w.2.2)) = normalize (p.frame (w.1,w.2.1) w.2.2)
  rw [zero_div,zero_smul,add_zero,SmoothDirections.directionVector_collision p hw.1,LocalPropagator.normalize_apply_normalize]

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayExtension
