import Submission.Obl.Configuration__poweredAngularComparison.Collision

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Filter Topology NormedSpace
open scoped ContDiff unitInterval

noncomputable section

abbrev Seam := ℝ × ℝ × E

def seamShape (b : ℝ → Base) (s : Seam) : Shape := (b s.1,s.2)
def seamPair (m : Seam × E) : ℝ × E × E := (m.1.1,m.2,m.2 + m.1.2.1 • normalize m.1.2.2)
def sideInsert (b : ℝ → Base) (y : ℝ × E × E) : PairChart := (b y.1,y.2)
def sideDiff (g : ℝ × E → E) (y : ℝ × E × E) := g (y.1,y.2.2) - g (y.1,y.2.1)

theorem smooth_seamShape {b : ℝ → Base} (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (seamShape b) :=
  (hb.comp contDiff_fst).prodMk contDiff_snd

theorem smooth_seamPair {m : Seam × E} (hn : m.1.2.2 ≠ 0) : ContDiffAt ℝ ∞ seamPair m := by
  have hd : ContDiff ℝ ∞ (fun m : Seam × E ↦ m.1.2.2) := by fun_prop
  have hr : ContDiff ℝ ∞ (fun m : Seam × E ↦ m.1.2.1) := by fun_prop
  exact (contDiff_fst.comp contDiff_fst).contDiffAt.prodMk (contDiffAt_snd.prodMk
    (contDiffAt_snd.add (hr.contDiffAt.smul ((smooth_normalize hn).comp
      (f := fun m : Seam × E ↦ m.1.2.2) m hd.contDiffAt))))

theorem smooth_sideDiff {g : ℝ × E → E} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (sideDiff g) := by
  unfold sideDiff
  fun_prop

private theorem seam_trace {b : ℝ → Base} {g : ℝ × E → E} (hb : ContDiff ℝ ∞ b) (hg : ContDiff ℝ ∞ g)
    (η : ThreeForm PolarChart) (β : ThreeForm E) {m : Seam × E} (hn : m.1.2.2 ≠ 0) (hr : 0 < m.1.2.1)
    (h : pull (sideInsert b) (interior η) (seamPair m) = pull (sideDiff g) β (seamPair m)) :
    pull (liftShape (seamShape b)) (pull modelPolar η) m = pull (sideDiff g ∘ seamPair) β m := by
  let f := liftShape (seamShape b)
  have hf := (smooth_liftShape (smooth_seamShape hb)).differentiable (by simp) m
  have hy := (smooth_seamPair hn).differentiableAt (by simp)
  have hi : ContDiff ℝ ∞ (sideInsert b) := (hb.comp contDiff_fst).prodMk contDiff_snd
  calc
    _ = pull f (pull modelPair (interior η)) m := congrArg
      (fun a : Model [⋀^Fin 3]→L[ℝ] ℝ ↦ a.compContinuousLinearMap (fderiv ℝ f m))
      (modelPolar_interior η (z := f m) hn hr)
    _ = pull (modelPair ∘ f) (interior η) m := pull_compose _ hf
      ((smooth_modelPair (z := f m) hn).differentiableAt (by simp))
    _ = pull seamPair (pull (sideInsert b) (interior η)) m :=
      (pull_compose _ hy (hi.differentiable (by simp) _)).symm
    _ = pull seamPair (pull (sideDiff g) β) m := congrArg
      (fun a : (ℝ × E × E) [⋀^Fin 3]→L[ℝ] ℝ ↦ a.compContinuousLinearMap (fderiv ℝ seamPair m)) h
    _ = _ := pull_compose _ hy ((smooth_sideDiff hg).differentiable (by simp) _)

/-- Chord identities that identify the two angular directions all along a square side. -/
structure SideGeometry (p : SmoothLoop) (b : ℝ → Base) (g : ℝ × E → E) where
  smooth_base : ContDiff ℝ ∞ b
  smooth_map : ContDiff ℝ ∞ g
  base_mem : ∀ t : I, b t ∈ square
  chord : ∀ (t : I) (x y : E), ‖y-x‖ • pairVector p (b t,x,y) = g (t,y) - g (t,x)
  exterior : ∀ (t : I) (x y : E), exteriorDifference p (b t,x,y) = g (t,y) - g (t,x)

theorem SideGeometry.injective {p : SmoothLoop} {b : ℝ → Base} {g : ℝ × E → E}
    (S : SideGeometry p b g) (t : I) : Function.Injective (fun x ↦ g (t,x)) := by
  intro x y h
  by_contra hxy
  have hnon := smul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy)))
    (pairVector_ne_zero p (z := (b t,x,y)) (S.base_mem t) hxy)
  exact hnon ((S.chord t x y).trans (sub_eq_zero.mpr h.symm))

def seamFace {p : SmoothLoop} (G : DirectionMap p) (w : Propagator p) {b : ℝ → Base} {g : ℝ × E → E}
    (S : SideGeometry p b g) (hG : SideValue G.degree G.toFun b g) (hw : SideTrace w.form b g) :
    AngularFace Seam G w where
  domain := Icc 0 1 ×ˢ (Ioi 0 ×ˢ {u : E | u ≠ 0})
  unique := (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_Ioi.uniqueDiffOn.prod isOpen_ne.uniqueDiffOn)
  shape := seamShape b
  smooth := smooth_seamShape S.smooth_base
  admissible := fun y h ↦ ⟨S.base_mem ⟨y.1,h.1⟩,le_of_lt h.2.1,h.2.2⟩
  dir := sideDiff g ∘ seamPair
  regular m h := ⟨(smooth_sideDiff S.smooth_map).contDiffAt.comp m (smooth_seamPair h.2.2),
    sub_ne_zero.mpr ((S.injective ⟨m.1.1,h.1⟩).ne
      (modelPair_distinct (z := liftShape (seamShape b) m) h.2.2 h.2.1).symm)⟩
  angular m h := seam_trace S.smooth_base S.smooth_map _ _ h.2.2 h.2.1
    (side_angularPullback G S.smooth_base S.smooth_map (fun t ht ↦ S.base_mem ⟨t,ht⟩)
      (fun t ht ↦ S.injective ⟨t,ht⟩) hG (z := seamPair m) h.1
      (modelPair_distinct (z := liftShape (seamShape b) m) h.2.2 h.2.1))
  propagator m h := seam_trace S.smooth_base S.smooth_map _ _ h.2.2 h.2.1
    (hw (seamPair m) h.1 (modelPair_distinct (z := liftShape (seamShape b) m) h.2.2 h.2.1))
  local_values m h := by
    let z := liftShape (seamShape b) m
    have he := (polar_after_pair (z := z) h.2.2 h.2.1).self_of_nhds
    have hv : localVector p z = pairVector p (modelPair z) := congrArg (polarVector p) he.symm
    have hl := S.chord ⟨m.1.1,h.1⟩ (modelPair z).2.1 (modelPair z).2.2
    change NormedSpace.normalize (localVector p z) = NormedSpace.normalize (sideDiff g (seamPair m))
    rw [hv, show sideDiff g (seamPair m) = _ from hl.symm,
      normalize_smul_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (modelPair_distinct (z := z) h.2.2 h.2.1).symm))]
    rfl
  exterior_values := Or.inr fun m h ↦ congrArg NormedSpace.normalize
    (S.exterior ⟨m.1.1,h.1⟩ (seamPair m).2.1 (seamPair m).2.2)

theorem bottomGeometry (p : SmoothLoop) : SideGeometry p (fun t ↦ (0,t)) Prod.snd where
  smooth_base := by fun_prop
  smooth_map := contDiff_snd
  base_mem t := ⟨⟨le_rfl,zero_le_one⟩,t.property⟩
  chord t x y := by rw [pairVector_eq,framedSecant_bottom,norm_smul_normalize]
  exterior t x y := by simp [exteriorDifference]

theorem basedGeometry (p : SmoothLoop) (t : I) (ht : p.path t = FramedDisk.basepoint 4) :
    SideGeometry p (fun s ↦ (s,t)) Prod.snd where
  smooth_base := by fun_prop
  smooth_map := contDiff_snd
  base_mem s := ⟨s.property,t.property⟩
  chord s x y := by rw [pairVector_eq,framedSecant_based_time p ht,norm_smul_normalize]
  exterior s x y := by
    have H (a : E) : p.motion (t,a) = a := congrFun (motion_at_based_time p ht) a
    simp [exteriorDifference,H]

theorem topGeometry (p : SmoothLoop) : SideGeometry p (fun t ↦ (1,t)) p.motion where
  smooth_base := by fun_prop
  smooth_map := p.smooth_motion
  base_mem t := ⟨⟨zero_le_one,le_rfl⟩,t.property⟩
  chord t x y := by
    rw [pairVector_eq,framedSecant_top,motionAt_eq]
    have h := smul_secant (p.path t).val.1.val (center x y) (‖y-x‖/2) (normalize (y-x))
    rw [show (2 : ℝ) * (‖y-x‖/2) = ‖y-x‖ by ring,half_smul_normalize] at h
    have hplus : center x y + (1/2 : ℝ) • (y-x) = y := by unfold Configuration__existsClutchingPropagator.center; module
    have hminus : center x y - (1/2 : ℝ) • (y-x) = x := by simp [Configuration__existsClutchingPropagator.center]
    simpa only [hplus,hminus,← p.motion_eq] using h
  exterior t x y := by simp [exteriorDifference]

end
end Submission.Obl.Configuration__poweredAngularComparison
