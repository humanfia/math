import Submission.Obl.Configuration__poweredAngularComparison.Physical
import Submission.Lib.AngularPairBoundary

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open NormedSpace Set Filter Topology
open scoped ContDiff unitInterval

noncomputable section

abbrev MovingPair := ℝ × PairChart
abbrev MovingSide := ℝ × ℝ × E × E

def collisionLift (y : MovingPair) : ℝ × PolarChart := (y.1,y.2.1,y.2.2.1,0,normalize y.2.2.2)
def collisionCoords (y : MovingPair) : FaceCylinder Collision := ((y.1,y.2.1,normalize y.2.2.2),y.2.2.1)
def frameDirection (p : SmoothLoop) (y : MovingPair) := p.frame (y.2.1,y.2.2.1) y.2.2.2

def movingSide (b : ℝ → Base) (y : MovingSide) : MovingPair := (y.1,b y.2.1,y.2.2)
def seamCoords (y : MovingSide) : FaceCylinder Seam := ((y.1,y.2.1,‖y.2.2.2-y.2.2.1‖,normalize (y.2.2.2-y.2.2.1)),y.2.2.1)
def seamDirection (g : ℝ × E → E) (y : MovingSide) := g (y.2.1,y.2.2.2) - g (y.2.1,y.2.2.1)

variable {p : SmoothLoop} (G : DirectionMap p) (w : Propagator p)

theorem physicalForm_collision {z : MovingPair} (hb : z.2.1 ∈ square) (hn : z.2.2.2 ≠ 0) :
    pull collisionLift (physicalForm G w) z = directionForm G.degree Prod.fst (frameDirection p) z := by
  have hproj : ContDiff ℝ ∞ (fun y : MovingPair ↦ y.2.2.2) := by fun_prop
  have hv := (smooth_normalize hn).comp z hproj.contDiffAt
  have hc : ContDiffAt ℝ ∞ collisionCoords z := by unfold collisionCoords; fun_prop
  have hi : ContDiffAt ℝ ∞ collisionLift z := by unfold collisionLift; fun_prop
  have hn' : (collisionCoords z).1.2.2 ≠ 0 := (normalize_eq_zero_iff _).not.mpr hn
  have he := (collisionFace G w).regular (dropClock (collisionCoords z)) ⟨hb,hn'⟩
  change ContDiffAt ℝ ∞ (framedVector p) _ ∧ framedVector p _ ≠ 0 at he
  rw [physicalForm,pull_compose _ (hi.differentiableAt (by simp)) (smooth_chartCylinder.differentiable (by simp) _),
    show chartCylinder ∘ collisionLift = liftCylinder zeroShape ∘ collisionCoords from rfl,
    ← pull_compose _ (hc.differentiableAt (by simp)) ((smooth_liftCylinder smooth_zeroShape).differentiable (by simp) _),
    pull_eq_of_value collisionCoords (symmetricForm_collision G w hb hn'),
    pull_directionForm G.degree (v := framedVector p ∘ dropClock) (hc.differentiableAt (by simp)) smooth_faceClock.contDiffAt
      (he.1.comp (collisionCoords z) smooth_dropClock.contDiffAt) he.2]
  have hF : ContDiff ℝ ∞ (frameDirection p) :=
    (p.smooth_frame.comp (by fun_prop : ContDiff ℝ ∞ (fun y : MovingPair ↦ (y.2.1,y.2.2.1)))).clm_apply hproj
  have hu : frameDirection p z ≠ 0 := fun h ↦ hn (frame_injective p hb _ (h.trans (map_zero _).symm))
  apply directionForm_congr G.degree (Set.mem_univ z) (uniqueDiffOn_univ z trivial) _ contDiffAt_fst
    ((he.1.comp (collisionCoords z) smooth_dropClock.contDiffAt).comp z hc) hF.contDiffAt he.2 hu Filter.EventuallyEq.rfl
  · apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hproj.continuous.continuousAt.eventually_ne hn] with y hy
    change normalize (p.frame (y.2.1,y.2.2.1) (‖y.2.2.2‖⁻¹ • y.2.2.2)) = _
    rw [map_smul,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy))]
    rfl
  · exact contDiffAt_fst

theorem physicalForm_side {b : ℝ → Base} {g : ℝ × E → E} (S : SideGeometry p b g)
    (hG : SideValue G.degree G.toFun b g) (hw : SideTrace w.form b g)
    {z : MovingSide} (ht : z.2.1 ∈ Icc 0 1) (hn : z.2.2.1 ≠ z.2.2.2) :
    pull (movingSide b) (ClutchingCylinder.pairForm (physicalForm G w)) z =
      directionForm G.degree Prod.fst (seamDirection g) z := by
  have hb : ContDiff ℝ ∞ (movingSide b) := by have := S.smooth_base; unfold movingSide; fun_prop
  have hd : ContDiff ℝ ∞ (fun y : MovingSide ↦ y.2.2.2 - y.2.2.1) := by fun_prop
  have hne := sub_ne_zero.mpr hn.symm
  have hnorm := hd.contDiffAt.norm ℝ hne
  have hunit := (smooth_normalize hne).comp z hd.contDiffAt
  have hsc : ContDiffAt ℝ ∞ seamCoords z := by unfold seamCoords; fun_prop
  have hg := (smooth_liftCylinder (smooth_seamShape S.smooth_base)).differentiable (by simp)
  have hr : 0 < (seamCoords z).1.2.2.1 := norm_pos_iff.mpr hne
  have hu : (seamCoords z).1.2.2.2 ≠ 0 := (normalize_eq_zero_iff _).not.mpr hne
  have he := (seamFace G w S hG hw).regular (dropClock (seamCoords z)) ⟨ht,hr,hu⟩
  change ContDiffAt ℝ ∞ (sideDiff g ∘ seamPair) _ ∧ (sideDiff g ∘ seamPair) _ ≠ 0 at he
  have hd' : ((sideDiff g ∘ seamPair) ∘ dropClock) ∘ seamCoords = seamDirection g := by
    funext y
    simp [seamDirection,sideDiff,seamPair,dropClock,seamCoords,normalize_normalize,norm_smul_normalize]
  rw [pull_eq_of_value (movingSide b) (physicalForm_pair G w (z := movingSide b z) hn),
    pull_compose _ (hb.differentiable (by simp) _) ((smooth_pairCylinder (y := movingSide b z) hn).differentiableAt (by simp)),
    show pairCylinder ∘ movingSide b = liftCylinder (seamShape b) ∘ seamCoords from rfl,
    ← pull_compose _ (hsc.differentiableAt (by simp)) (hg _),pull_eq_of_value seamCoords (symmetricForm_side G w S hG hw ht hr hu),
    pull_directionForm G.degree (v := (sideDiff g ∘ seamPair) ∘ dropClock) (hsc.differentiableAt (by simp)) smooth_faceClock.contDiffAt
      (he.1.comp (seamCoords z) smooth_dropClock.contDiffAt) he.2,hd']
  rfl

theorem physicalForm_exterior : ∃ R > (20 : ℝ), ∀ z : MovingPair, z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    R < max ‖z.2.2.1‖ ‖z.2.2.2‖ → ClutchingCylinder.pairForm (physicalForm G w) z =
      directionForm G.degree Prod.fst (exteriorDifference p ∘ Prod.snd) z := by
  obtain ⟨R,hR,H⟩ := symmetricForm_exterior G w
  refine ⟨R,hR,?_⟩
  intro z hb hn hmax
  have ha := pairModel_valid hb hn
  have hr : 0 < (pairModel z.2).1.2.1 := norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
  have hm : R < pairBound (pairModel z.2) := by
    change R < max ‖((modelPair ∘ pairModel) z.2).2.1‖ ‖((modelPair ∘ pairModel) z.2).2.2‖
    rwa [modelPair_pairModel]
  have he : (exteriorVector p ∘ forgetTime) ∘ pairCylinder = exteriorDifference p ∘ Prod.snd := by
    funext y
    exact congrArg (exteriorDifference p) (congrFun modelPair_pairModel y.2)
  rw [physicalForm_pair G w hn,pull_eq_of_value pairCylinder (H _ ha hr hm),pull_directionForm G.degree (v := exteriorVector p ∘ forgetTime)
    ((smooth_pairCylinder hn).differentiableAt (by simp)) smooth_modelClock.contDiffAt
    ((exteriorVector_smooth p ha.2.2).comp (pairCylinder z) smooth_forgetTime.contDiffAt)
    (exteriorVector_ne p ha hr (hR.trans hm)),he]
  rfl

def ambientAngle (d : ℕ) : ThreeForm (ℝ × E) := directionForm d Prod.fst Prod.snd

theorem ambientAngle_pull {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ) {a : X → ℝ} {v : X → E} {x : X}
    (ha : ContDiffAt ℝ ∞ a x) (hv : ContDiffAt ℝ ∞ v x) (hn : v x ≠ 0) :
    pull (fun y ↦ (a y,v y)) (ambientAngle d) x = directionForm d a v x :=
  pull_directionForm d ((ha.prodMk hv).differentiableAt (by simp)) contDiffAt_fst contDiffAt_snd hn


/-- All the pair boundary conditions for the ordered-sector comparison. -/
theorem physicalForm_traces :
    AngularPairBoundary.Traces p (physicalForm G w) (angularCylinder G.degree) := by
  have nonzero {u : E} (h : ‖u‖ = 1) : u ≠ 0 := by
    rintro rfl
    simp at h
  have side {b : ℝ → Base} {g : ℝ × E → E} (S : SideGeometry p b g)
      (hG : SideValue G.degree G.toFun b g) (hw : SideTrace w.form b g) :
      AngularPairBoundary.Side (physicalForm G w) (angularCylinder G.degree) b g :=
    fun z _ ht hn ↦ physicalForm_side G w S hG hw (z := z) ht hn
  refine {
    smooth := fun a _ z hb hr hu ↦ physicalForm_smooth G w (z := (a,z)) hb hr (nonzero hu)
    smooth_angular := fun a _ u hu ↦ (angularCylinder_regular G.degree (z := (a,u)) (nonzero hu)).1
    exterior := ?_
    symmetric := fun z _ hb hn ↦ physicalForm_symmetric G w (z := z) hb hn
    collision := fun z _ hb hn ↦ physicalForm_collision G w (z := z) hb hn
    bottom := side (bottomGeometry p) G.bottom w.bottom
    top := side (topGeometry p) G.top w.top
    left := side (basedGeometry p 0 p.path.source) G.left w.left
    right := side (basedGeometry p 1 p.path.target) G.right w.right }
  obtain ⟨R,hR,hfar⟩ := physicalForm_exterior G w
  exact ⟨R, by linarith, fun z _ hb hn h ↦ hfar z hb hn h⟩

end
end Submission.Obl.Configuration__poweredAngularComparison
