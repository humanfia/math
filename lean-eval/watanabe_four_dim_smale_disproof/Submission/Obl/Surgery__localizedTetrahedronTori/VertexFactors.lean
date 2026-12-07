-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/VertexFactors.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.MovingVertices
import Submission.Obl.Surgery__localizedTetrahedronTori.VertexFlags
import Submission.Obl.Surgery__localizedTetrahedronTori.StaticLeafTrace

/-! The four meridian maps in Cartesian coordinates, in the incidence
order of the six factors. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.VertexFactors

open Submission.Lib.SurgeryVertex
open MovingVertices Set Filter Function
open scoped ContDiff Topology unitInterval

noncomputable section

def staticMap (S : Stationary) (F : S.Flags) (a : Bool) : TypeI :=
  let v := fun c x ↦ S.position F a (pagePoint x) c
  ⟨fun x ↦ circle ((v .tunnel x).fst - (-1)), fun x ↦ circle ((v .peg x).fst - 1),
    fun x ↦ sphere (v .mark x)⟩

def movingMap (M : Moving) (F : M.Flags) : TypeII :=
  let v := fun c (x : Local 5) ↦ M.position F (x 0) (pagePoint (Fin.tail x)) c
  ⟨fun x ↦ circle (v .tunnel x).fst, fun x ↦ sphere (v .peg x - MovingCenter.peg),
    fun x ↦ sphere (v .mark x - MovingCenter.mark)⟩

theorem static_density (S : Stationary) (F : S.Flags) (a : Bool) (x) :
    (staticMap S F a).localDensity x = S.density F a x := rfl

theorem moving_density (M : Moving) (F : M.Flags) (x) :
    (movingMap M F).localDensity x = M.density F x := rfl

def switchCircles (A : TypeI) : TypeI := ⟨A.circle₂,A.circle₁,A.sphere⟩
def switchSpheres (A : TypeII) : TypeII := ⟨A.circle,A.sphere₂,A.sphere₁⟩

private def perm4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
private def perm5 : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0,3,4,1,2] (by decide)

theorem switchCircles_density (A : TypeI) (x) :
    (switchCircles A).localDensity x = - A.localDensity x := by
  have rows : VertexRows.rowMatrix ((switchCircles A).rows x) =
      (VertexRows.rowMatrix (A.rows x)).submatrix perm4 id := by
    ext i j
    fin_cases i <;> rfl
  simp only [TypeI.localDensity,rows,Matrix.det_permute,show Equiv.Perm.sign perm4 = -1 by decide]
  simp

theorem switchSpheres_density (A : TypeII) (x) :
    (switchSpheres A).localDensity x = A.localDensity x := by
  have rows : VertexRows.rowMatrix ((switchSpheres A).rows x) =
      (VertexRows.rowMatrix (A.rows x)).submatrix perm5 id := by
    ext i j
    fin_cases i <;> rfl
  simp [TypeII.localDensity,rows,Matrix.det_permute,show Equiv.Perm.sign perm5 = 1 by decide]

def four (S : Stationary) (M : Moving) (F : Fin 2 → S.Flags) (G : Fin 2 → M.Flags)
    (a b : Bool) : Four :=
  ⟨switchCircles (staticMap S (F 0) a),staticMap S (F 1) b,
    switchSpheres (movingMap M (G 0)),switchSpheres (movingMap M (G 1))⟩

theorem smooth_pagePoint : ContDiff ℝ ∞ pagePoint :=
  PhysicalPageCoordinates.coordinates.symm.contDiff.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.contDiff

theorem smooth_controls {b r R} (F : Flags b r R) (c : Leaf) :
    ContDiff ℝ ∞ (fun p ↦ F.controls p c) :=
  (contDiff_const.sub ((contDiff_const.sub F.smooth_mark).mul contDiff_const)).prodMk
    (contDiff_const.sub ((contDiff_const.sub F.smooth_peg).mul contDiff_const))

private theorem protects {b r R} (F : Flags b r R) (p : Page) (c : Leaf) :
    (VertexFlags.color c).protects (F.controls p c).1 (F.controls p c).2 := by
  have h := StaticLeafTrace.protects (VertexFlags.color c) (F.mark p,F.peg p) (F.separated p)
  simpa only [VertexFlags.bits, StaticLeafTrace.combine, Flags.controls] using h

theorem smooth_static (S : Stationary) (F : S.Flags) (a : Bool) (c : Leaf) :
    ContDiff ℝ ∞ (fun p ↦ S.position F a p c) := by
  cases a
  · exact contDiff_snd
  · have hw := smooth_controls F c
    exact S.smooth_inv.comp (((Real.smoothTransition.contDiff.comp hw.fst).prodMk
      ((Real.smoothTransition.contDiff.comp hw.snd).prodMk
        (Submission.Lib.StaticSurgeryCoordinates.smooth_level.comp contDiff_fst))).prodMk contDiff_snd)

theorem smooth_moving (M : Moving) (F : M.Flags) (c : Leaf) :
    ContDiff ℝ ∞ (fun z : ℝ × Page ↦ M.position F z.1 z.2 c) := by
  have hw := (smooth_controls F c).comp (contDiff_snd (E := ℝ))
  exact ((VertexSystem.moving M).smooth_path.comp
    ((hw.fst.prodMk (hw.snd.prodMk contDiff_fst)).prodMk contDiff_snd)).snd

-- The fixed-core argument for the inverse map is adapted from x0157's
-- o050 StaticVertexFields.trajectory_clear, commit 229812d.
theorem static_clear (S : Stationary) (F : S.Flags) (a : Bool) (c : Leaf) {p : Page}
    (hp : p ∈ body false S.push.r S.push.R) : 0 < clearance false c (S.position F a p c) := by
  have hpos := (show 0 < radius S.push.r c by cases c <;> simp [radius,S.push.positive]).trans_le (hp.2 c)
  cases a
  · exact hpos
  · let w := F.controls p c
    let t : I := ⟨Submission.Lib.StaticSurgeryCoordinates.level p.1,
      Submission.Lib.StaticSurgeryCoordinates.level_mem _⟩
    let e := S.perm (Real.smoothTransition w.1,Real.smoothTransition w.2,(t:ℝ))
    change 0 < clearance false c (e.symm p.2)
    by_contra! hz
    have hc : StaticLeafTrace.wallCollar (VertexSystem.push S.push) (VertexFlags.color c) (e.symm p.2) := by
      cases c <;> dsimp [VertexFlags.color,clearance,StaticLeafTrace.wallCollar,VertexSystem.push] at hz ⊢ <;>
        linarith [S.push.positive]
    have hfix : e (e.symm p.2) = e.symm p.2 :=
      StaticLeafTrace.protected_fix (VertexSystem.stationary S) (VertexFlags.color c) _ _ (protects F p c) t hc
    rw [e.apply_symm_apply] at hfix
    exact hz.not_gt (hfix ▸ hpos)

theorem moving_clear (M : Moving) (F : M.Flags) (t : ℝ) (c : Leaf) {p : Page}
    (hp : p ∈ body true M.r M.R) : 0 < clearance true c (M.position F t p c) := by
  let w := F.controls p c
  let K := VertexSystem.moving M
  let e := K.path (w.1,w.2,t)
  have hr : 0 < radius M.r c := by cases c <;> simp [radius,M.positive]
  have hpos := hr.trans_le (hp.2 c)
  change 0 < clearance true c (e p).2
  by_contra! hz
  have hc : CoherentDeletions.Motion.clearance (VertexFlags.color c) (e p) ≤ K.radius (VertexFlags.color c) := by
    cases c <;> exact hz.trans hr.le
  have hfix : e (e p) = e p := K.fix_color (VertexFlags.color c) _ (protects F p c) hc
  rw [e.injective hfix] at hz
  exact hz.not_gt hpos

private theorem normDir {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ NormedSpace.normalize v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

theorem smooth_circle {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ circle z := by
  let v (w : ℂ) : Plane := WithLp.toLp 2 ![w.re,w.im]
  have hs : ContDiff ℝ ∞ v := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i
    · exact Complex.reCLM.contDiff
    · exact Complex.imCLM.contDiff
  have hv : v z ≠ 0 := fun h ↦ hz (Complex.ext
    (congrArg (fun u : Plane ↦ u 0) h) (congrArg (fun u : Plane ↦ u 1) h))
  exact (normDir hv).comp z hs.contDiffAt

theorem smooth_sphere {z : V} (hz : z ≠ 0) : ContDiffAt ℝ ∞ sphere z := by
  let v (w : V) : Space := WithLp.toLp 2 ![w.fst.re,w.fst.im,w.snd]
  have hs : ContDiff ℝ ∞ v := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i
    · exact Complex.reCLM.contDiff.comp (WithLp.fstL 2 ℝ ℂ ℝ).contDiff
    · exact Complex.imCLM.contDiff.comp (WithLp.fstL 2 ℝ ℂ ℝ).contDiff
    · exact (WithLp.sndL 2 ℝ ℂ ℝ).contDiff
  have hv : v z ≠ 0 := by
    intro h
    apply hz
    apply (WithLp.equiv 2 (ℂ × ℝ)).injective
    exact Prod.ext (Complex.ext (congrArg (fun u : Space ↦ u 0) h)
      (congrArg (fun u : Space ↦ u 1) h)) (congrArg (fun u : Space ↦ u 2) h)
  exact (normDir hv).comp z hs.contDiffAt

theorem static_regular (S : Stationary) (F : S.Flags) (a : Bool) {x : Local 4}
    (hx : pagePoint x ∈ body false S.push.r S.push.R) : (staticMap S F a).Regular x := by
  let v := fun c (u : Local 4) ↦ S.position F a (pagePoint u) c
  have h (c) : ContDiff ℝ ∞ (v c) := (smooth_static S F a c).comp smooth_pagePoint
  have k := static_clear S F a (p := pagePoint x)
  constructor
  · exact ((smooth_circle (norm_pos_iff.mp (k .tunnel hx))).comp x
      (((WithLp.fstL 2 ℝ ℂ ℝ).contDiff.comp (h .tunnel)).sub contDiff_const).contDiffAt).differentiableAt (by simp)
  constructor
  · exact ((smooth_circle (norm_pos_iff.mp (k .peg hx))).comp x
      (((WithLp.fstL 2 ℝ ℂ ℝ).contDiff.comp (h .peg)).sub contDiff_const).contDiffAt).differentiableAt (by simp)
  · exact ((smooth_sphere (norm_pos_iff.mp (k .mark hx))).comp x (h .mark).contDiffAt).differentiableAt (by simp)

def movingPage (x : Local 5) : ℝ × Page := (x 0,pagePoint (Fin.tail x))

theorem smooth_movingPage : ContDiff ℝ ∞ movingPage :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 0).contDiff).prodMk <| smooth_pagePoint.comp
    (contDiff_pi.mpr fun j : Fin 4 ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) j.succ).contDiff)

theorem moving_regular (M : Moving) (F : M.Flags) {x : Local 5}
    (hx : pagePoint (Fin.tail x) ∈ body true M.r M.R) : (movingMap M F).Regular x := by
  let v := fun c (u : Local 5) ↦ M.position F (movingPage u).1 (movingPage u).2 c
  have h (c) : ContDiff ℝ ∞ (v c) := (smooth_moving M F c).comp smooth_movingPage
  have k := moving_clear M F (x 0) (p := pagePoint (Fin.tail x))
  constructor
  · exact ((smooth_circle (norm_pos_iff.mp (k .tunnel hx))).comp x
      ((WithLp.fstL 2 ℝ ℂ ℝ).contDiff.comp (h .tunnel)).contDiffAt).differentiableAt (by simp)
  constructor
  · exact ((smooth_sphere (norm_pos_iff.mp (k .peg hx))).comp x
      ((h .peg).sub contDiff_const).contDiffAt).differentiableAt (by simp)
  · exact ((smooth_sphere (norm_pos_iff.mp (k .mark hx))).comp x
      ((h .mark).sub contDiff_const).contDiffAt).differentiableAt (by simp)

def staticDomain (S : Stationary) := pagePoint ⁻¹' body false S.push.r S.push.R
def movingDomain (M : Moving) := {x : Local 5 | x 0 ∈ Icc 0 1 ∧ (movingPage x).2 ∈ body true M.r M.R}

theorem measurable_body (b : Bool) (r R : ℝ) : MeasurableSet (body b r R) := by
  suffices IsClosed (body b r R) from this.measurableSet
  change IsClosed ((Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : V) R) ∩ {p : Page | ∀ c, radius r c ≤ clearance b c p.2})
  apply IsClosed.inter (isClosed_Icc.prod Metric.isClosed_closedBall)
  have h (c : Leaf) : Continuous (fun p : Page ↦ clearance b c p.2) := by
    have f : Continuous (fun p : Page ↦ p.2.fst) := (WithLp.fstL 2 ℝ ℂ ℝ).continuous.comp continuous_snd
    cases b <;> cases c <;> dsimp only [clearance] <;> fun_prop
  change IsClosed {p : Page | ∀ c, radius r c ≤ clearance b c p.2}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun c ↦ isClosed_le continuous_const (h c)

theorem measurable_staticDomain (S : Stationary) : MeasurableSet (staticDomain S) :=
  (measurable_body ..).preimage smooth_pagePoint.continuous.measurable

theorem measurable_movingDomain (M : Moving) : MeasurableSet (movingDomain M) :=
  (measurableSet_Icc.preimage smooth_movingPage.fst.continuous.measurable).inter
    ((measurable_body ..).preimage smooth_movingPage.snd.continuous.measurable)

def domain (S : Stationary) (M : Moving) : Set Submission.Lib.TetrahedronIntegral.Total :=
  vertexChart ⁻¹' ((staticDomain S ×ˢ staticDomain S) ×ˢ (movingDomain M ×ˢ movingDomain M))

theorem regular (S : Stationary) (M : Moving) (F : Fin 2 → S.Flags) (G : Fin 2 → M.Flags)
    (a b : Bool) {z} (hz : z ∈ domain S M) : (four S M F G a b).Regular z := by
  obtain ⟨⟨h₀,h₁⟩,h₂,h₃⟩ := hz
  obtain ⟨p₀,p₁,p₂,p₃⟩ := VertexRows.restrict_vertexChart z
  rw [p₀] at h₀
  rw [p₁] at h₁
  rw [p₂] at h₂
  rw [p₃] at h₃
  obtain ⟨a₀,b₀,c₀⟩ := static_regular S (F 0) a h₀
  obtain ⟨a₂,b₂,c₂⟩ := moving_regular M (G 0) h₂.2
  obtain ⟨a₃,b₃,c₃⟩ := moving_regular M (G 1) h₃.2
  exact ⟨⟨b₀,a₀,c₀⟩,static_regular S (F 1) b h₁,⟨a₂,c₂,b₂⟩,⟨a₃,c₃,b₃⟩⟩

end

end Submission.Obl.Surgery__localizedTetrahedronTori.VertexFactors
