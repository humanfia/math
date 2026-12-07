import Submission.Obl.Configuration__poweredAngularComparison.Exchange

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open NormedSpace Set
open scoped ContDiff

noncomputable section

variable {p : SmoothLoop} {G : DirectionMap p} {w : Propagator p}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem symmetricForm_face (F : AngularFace P G w) (σ : FaceCylinder P → FaceCylinder P)
    (hσ : ∀ z : FaceCylinder P, z.1.2 ∈ F.domain → ContDiffAt ℝ ∞ σ z ∧ (σ z).1.2 ∈ F.domain)
    (ht : faceClock ∘ σ = faceClock)
    (hc : cylinderSwap ∘ liftCylinder F.shape = liftCylinder F.shape ∘ σ)
    (hd : (F.dir ∘ dropClock) ∘ σ = (fun y ↦ -(F.dir ∘ dropClock) y))
    {z : FaceCylinder P} (hz : z.1.2 ∈ F.domain) :
    pull (liftCylinder F.shape) (symmetricForm G w) z = directionForm G.degree faceClock (F.dir ∘ dropClock) z := by
  obtain ⟨hs,hm⟩ := hσ z hz
  have hF := (smooth_liftCylinder F.smooth).differentiable (by simp)
  have hr := F.regular (dropClock (σ z)) hm
  rw [pull_symmetricForm G w (hF z) (F.admissible _ hz).2.2,cylinderForm_face F hz,hc,
    ← pull_compose _ (hs.differentiableAt (by simp)) (hF _),
    pull_eq_of_value σ (cylinderForm_face F hm),
    pull_directionForm G.degree (hs.differentiableAt (by simp)) smooth_faceClock.contDiffAt
      (hr.1.comp (σ z) smooth_dropClock.contDiffAt) hr.2,ht,hd,directionForm_neg,
    ← two_smul ℝ,smul_smul]
  norm_num

def flipCollision (z : FaceCylinder Collision) : FaceCylinder Collision := ((z.1.1,z.1.2.1,-z.1.2.2),z.2)

theorem symmetricForm_collision (G : DirectionMap p) (w : Propagator p) {z : FaceCylinder Collision}
    (hq : z.1.2.1 ∈ square) (hn : z.1.2.2 ≠ 0) :
    pull (liftCylinder zeroShape) (symmetricForm G w) z =
      directionForm G.degree faceClock (framedVector p ∘ dropClock) z := by
  apply symmetricForm_face (collisionFace G w) flipCollision
  · intro y hy
    exact ⟨(by unfold flipCollision; fun_prop),hy.1,neg_ne_zero.mpr hy.2⟩
  · rfl
  · funext y
    simp [flipCollision,cylinderSwap,modelClock,withClock,forgetTime,modelSwap,modelPair,liftCylinder,collisionFace,zeroShape]
  · funext y
    exact map_neg _ _
  · exact ⟨hq,hn⟩

def flipSeam (z : FaceCylinder Seam) : FaceCylinder Seam :=
  ((z.1.1,z.1.2.1,z.1.2.2.1,-z.1.2.2.2),(seamPair (dropClock z)).2.2)

theorem smooth_flipSeam {z : FaceCylinder Seam} (hn : z.1.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ flipSeam z := by
  have h : ContDiff ℝ ∞ (fun z : FaceCylinder Seam ↦ (z.1.1,z.1.2.1,z.1.2.2.1,-z.1.2.2.2)) := by fun_prop
  exact h.contDiffAt.prodMk (((smooth_seamPair (m := dropClock z) hn).comp z smooth_dropClock.contDiffAt).snd.snd)

theorem symmetricForm_side (G : DirectionMap p) (w : Propagator p) {b : ℝ → Base} {g : ℝ × E → E}
    (S : SideGeometry p b g) (hG : SideValue G.degree G.toFun b g) (hw : SideTrace w.form b g)
    {z : FaceCylinder Seam} (ht : z.1.2.1 ∈ Icc 0 1) (hr : 0 < z.1.2.2.1) (hn : z.1.2.2.2 ≠ 0) :
    pull (liftCylinder (seamShape b)) (symmetricForm G w) z =
      directionForm G.degree faceClock ((sideDiff g ∘ seamPair) ∘ dropClock) z := by
  apply symmetricForm_face (seamFace G w S hG hw) flipSeam
  · intro y hy
    exact ⟨smooth_flipSeam hy.2.2,hy.1,hy.2.1,neg_ne_zero.mpr hy.2.2⟩
  · rfl
  · rfl
  · funext y
    change sideDiff g (seamPair (dropClock (flipSeam y))) = -sideDiff g (seamPair (dropClock y))
    simp [sideDiff,seamPair,dropClock,flipSeam,normalize_neg]
  · exact ⟨ht,hr,hn⟩

end
end Submission.Obl.Configuration__poweredAngularComparison
