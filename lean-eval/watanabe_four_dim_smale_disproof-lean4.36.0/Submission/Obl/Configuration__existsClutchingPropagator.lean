import Mathlib
import Submission.Lib.TetrahedronIntegral
import Submission.Obl.Configuration__existsClutchingPropagator.Sides

/-!
# A propagator for a smooth framed clutching loop

Pull the compact annular correction back to the pair chart and average it
under endpoint exchange. Its lift to polar coordinates vanishes near
collision, where the finite angular form already has the prescribed trace.
-/

namespace Submission.Obl.Configuration__existsClutchingPropagator

open Submission.Lib TetrahedronIntegral NormedSpace Filter Topology
open scoped ContDiff unitInterval

noncomputable section

def exchange (z : PairChart) : PairChart := (z.1,z.2.swap)
def polarPair (z : PolarChart) : PairChart := (z.1,z.2.1,z.2.1+z.2.2.1 • z.2.2.2)

theorem smooth_exchange : ContDiff ℝ ∞ exchange := by
  change ContDiff ℝ ∞ (fun z : PairChart ↦ (z.1,z.2.2,z.2.1))
  fun_prop

theorem smooth_polarPair : ContDiff ℝ ∞ polarPair := by unfold polarPair; fun_prop

theorem polarPair_pairPolar : polarPair ∘ pairPolar = id := by
  funext z
  simp [polarPair,pairPolar,norm_smul_normalize]

theorem pull_id {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (η : ThreeForm X) (x : X) :
    pull id η x = η x := by
  unfold pull
  rw [fderiv_id]
  rfl

theorem pull_eq_of_value {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) {α β : ThreeForm Y} {x : X}
    (he : α (f x) = β (f x)) : pull f α x = pull f β x := by simp only [pull,he]

def pairCorrection (p : SmoothLoop) := pull toChord (correction p)
def symmetricCorrection (p : SmoothLoop) (z : PairChart) :=
  (1/2 : ℝ) • (pairCorrection p z + pull exchange (pairCorrection p) z)
def polarForm (p : SmoothLoop) (z : PolarChart) :=
  localAngular p z + pull polarPair (symmetricCorrection p) z

theorem pairCorrection_smooth_closed (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) :
    ContDiffAt ℝ ∞ (pairCorrection p) z ∧ extDeriv (pairCorrection p) z = 0 := by
  obtain ⟨hs,hd⟩ := correction_smooth_closed p (z := toChord z) hq
  exact ⟨smoothAt_pull hs smooth_toChord.contDiffAt,closed_pull smooth_toChord.contDiffAt hs hd⟩

theorem symmetricCorrection_smooth_closed (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) :
    ContDiffAt ℝ ∞ (symmetricCorrection p) z ∧ extDeriv (symmetricCorrection p) z = 0 := by
  obtain ⟨ha,hda⟩ := pairCorrection_smooth_closed p hq
  obtain ⟨hs,hd⟩ := pairCorrection_smooth_closed p (z := exchange z) hq
  have hb := smoothAt_pull hs smooth_exchange.contDiffAt
  have hdb := closed_pull smooth_exchange.contDiffAt hs hd
  refine ⟨(contDiffAt_const (c := (1/2:ℝ))).smul (ha.add hb),?_⟩
  refine (extDeriv_fun_smul (x := z) (1/2:ℝ) (fun y ↦ pairCorrection p y + pull exchange (pairCorrection p) y)).trans ?_
  rw [extDeriv_fun_add (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp)),
    hda,hdb,add_zero,smul_zero]

theorem polarForm_interior (p : SmoothLoop) {z : PairChart} (hne : z.2.1 ≠ z.2.2) :
    interior (polarForm p) z = innerForm p z + symmetricCorrection p z := by
  change pull pairPolar (fun w ↦ localAngular p w + pull polarPair (symmetricCorrection p) w) z = _
  rw [pull_add,pull_compose _ ((smoothAt_pairPolar hne).differentiableAt (by simp))
    (smooth_polarPair.differentiable (by simp) _),polarPair_pairPolar,pull_id]
  rfl

theorem polarForm_closed (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hne : z.2.1 ≠ z.2.2) :
    extDeriv (interior (polarForm p)) z = 0 := by
  have he : interior (polarForm p) =ᶠ[𝓝 z] fun w ↦ innerForm p w + symmetricCorrection p w := by
    have h : IsOpen {w : PairChart | w.2.1 ≠ w.2.2} := isOpen_ne_fun
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
    filter_upwards [h.mem_nhds hne] with w hw
    exact polarForm_interior p hw
  obtain ⟨hs,hd⟩ := symmetricCorrection_smooth_closed p hq
  rw [he.extDeriv_eq,extDeriv_fun_add ((smooth_inner p hq hne).differentiableAt (by simp))
    (hs.differentiableAt (by simp)),hd,add_zero]
  exact closed_interior_localAngular p z hq hne

theorem symmetricCorrection_exchange (p : SmoothLoop) (z : PairChart) :
    pull exchange (symmetricCorrection p) z = symmetricCorrection p z := by
  change pull exchange (fun w ↦ (1/2:ℝ) • (pairCorrection p w + pull exchange (pairCorrection p) w)) z = _
  rw [pull_smul,pull_add,pull_compose _ (smooth_exchange.differentiable (by simp) _)
    (smooth_exchange.differentiable (by simp) _),show exchange ∘ exchange = id from rfl,pull_id]
  exact congrArg ((1/2:ℝ) • ·) (add_comm ..)

theorem polarForm_symmetric (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hne : z.2.1 ≠ z.2.2) :
    pull exchange (interior (polarForm p)) z = interior (polarForm p) z := by
  have he := pull_eq_of_value exchange (β := fun w ↦ innerForm p w + symmetricCorrection p w)
    (polarForm_interior p (z := exchange z) hne.symm)
  rw [he,pull_add,symmetricCorrection_exchange,polarForm_interior p hne]
  exact congrArg (· + symmetricCorrection p z) (symmetric_interior_localAngular p z hq hne)

theorem symmetricCorrection_diagonal (p : SmoothLoop) (q : Base) (a : E) :
    symmetricCorrection p (q,a,a) = 0 := by
  have hc := (correction_near_short p (z := toChord (q,a,a)) (by simp [toChord])).self_of_nhds
  have he : pairCorrection p (q,a,a) = 0 := by
    change (correction p (toChord (q,a,a))).compContinuousLinearMap _ = _
    rw [hc]
    ext1; rfl
  have hex : pull exchange (pairCorrection p) (q,a,a) = 0 := by
    change (pairCorrection p (q,a,a)).compContinuousLinearMap _ = _
    rw [he]
    ext1; rfl
  simp [symmetricCorrection,he,hex]

theorem polarForm_collision (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    pull (fun w : PairChart ↦ (w.1,w.2.1,0,normalize w.2.2)) (polarForm p) z =
    pull (fun w : PairChart ↦ p.frame (w.1,w.2.1) w.2.2) DiskAngular.normalizedAngular z := by
  refine (pull_eq_of_value _ (β := localAngular p) ?_).trans (collision_localAngular p z hq hu)
  unfold polarForm
  rw [add_eq_left]
  unfold pull polarPair
  simp only [zero_smul,add_zero,symmetricCorrection_diagonal]
  ext1; rfl

theorem pairCorrection_far (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hn : z.2.1 ≠ z.2.2) (hR : 50 < max ‖z.2.1‖ ‖z.2.2‖) :
    pairCorrection p z = -(differenceForm p z) := by
  have h : pairCorrection p z = -pull toChord (chordDifference p) z := by
    unfold pairCorrection pull
    rw [correction_exterior p hq hn hR]
    ext1; rfl
  rw [chordDifference,pull_compose _ (smooth_toChord.differentiable (by simp) _)
    (smooth_fromChord.differentiable (by simp) _),fromChord_toChord,pull_id] at h
  exact h

theorem farForm_exchange (p : SmoothLoop) (z : PairChart) :
    pull exchange (farForm p) z = farForm p z := by
  have he : exteriorDifference p ∘ exchange = fun w ↦ -exteriorDifference p w :=
    funext fun w ↦ (neg_sub ..).symm
  unfold farForm
  rw [pull_compose _ (smooth_exchange.differentiable (by simp) _)
    ((smooth_exteriorDifference p).differentiable (by simp) _),he]
  by_cases h : exteriorDifference p z = 0
  · ext v
    simp [pull,h,DiskAngular.normalizedAngular,DiskAngular.angular]
  · exact pull_angular_neg ((smooth_exteriorDifference p).differentiable (by simp) _) h

theorem polarForm_far (p : SmoothLoop) {z : PairChart} (hq : z.1 ∈ square)
    (hn : z.2.1 ≠ z.2.2) (hR : 50 < max ‖z.2.1‖ ‖z.2.2‖) :
    interior (polarForm p) z = farForm p z := by
  have hR' : 50 < max ‖(exchange z).2.1‖ ‖(exchange z).2.2‖ := by simpa [exchange,max_comm] using hR
  have he : pull exchange (pairCorrection p) z = -pull exchange (differenceForm p) z := by
    unfold pull
    rw [pairCorrection_far p (z := exchange z) hq hn.symm hR']
    ext1; rfl
  have hD : pull exchange (differenceForm p) z = differenceForm p z := by
    unfold differenceForm
    rw [pull_sub,farForm_exchange]
    rw [show pull exchange (innerForm p) z = innerForm p z from symmetric_interior_localAngular p z hq hn]
  rw [polarForm_interior p hn,symmetricCorrection,pairCorrection_far p hq hn hR,he,hD,differenceForm]
  module

theorem polarForm_seam {p : SmoothLoop} (S : Seam p) : SideTrace (polarForm p) S.side S.chart := by
  intro w ht hn
  let G := insertSide S
  have hg := (smooth_insertSide S).differentiable (by simp) w
  have raw {g : SideChart → PairChart} (h : DifferentiableAt ℝ g w)
      (hb : ∀ y, (g y).1 = S.side y.1) (hne : (g w).2.1 ≠ (g w).2.2) :
      pull g (pairCorrection p) w = 0 := by
    unfold pairCorrection
    rw [pull_compose _ h (smooth_toChord.differentiable (by simp) _)]
    exact pull_correction_on_side S ((smooth_toChord.differentiable (by simp) _).comp w h)
      differentiableAt_fst hb ht (sub_ne_zero.mpr hne.symm)
  have hs : pull G (symmetricCorrection p) w = 0 := by
    unfold symmetricCorrection
    rw [pull_smul,pull_add,pull_compose _ hg (smooth_exchange.differentiable (by simp) _),
      raw hg (fun _ ↦ rfl) hn,
      raw ((smooth_exchange.differentiable (by simp) _).comp w hg) (fun _ ↦ rfl) hn.symm,
      add_zero,smul_zero]
  have he := pull_eq_of_value G (β := fun y ↦ innerForm p y + symmetricCorrection p y)
    (polarForm_interior p (z := G w) hn)
  change pull G _ w = _
  rw [he,pull_add,hs,add_zero]
  exact S.trace w ht hn

theorem exists_propagator (p : SmoothLoop) : Nonempty (Propagator p) := by
  refine ⟨⟨polarForm p,?_,fun _ hq hn ↦ polarForm_closed p hq hn,
    fun _ hq hn ↦ polarForm_symmetric p hq hn,fun _ hq hu ↦ polarForm_collision p hq hu,
    ⟨50,by norm_num,fun _ hq hn hR ↦ polarForm_far p hq hn hR⟩,
    polarForm_seam (bottomSeam p),polarForm_seam (topSeam p),
    polarForm_seam (basedSeam p 0 p.path.source),polarForm_seam (basedSeam p 1 p.path.target)⟩⟩
  intro z hq _ hu
  have hn : z.2.2.2 ≠ 0 := by intro he; simp [he] at hu
  exact (smooth_localAngular p hq hn).add (smoothAt_pull
    (symmetricCorrection_smooth_closed p (z := polarPair z) hq).1 smooth_polarPair.contDiffAt)

end
end Submission.Obl.Configuration__existsClutchingPropagator

theorem Submission.Configuration.existsClutchingPropagator :
    ∀ p : Submission.Lib.TetrahedronIntegral.SmoothLoop,
      Nonempty (Submission.Lib.TetrahedronIntegral.Propagator p) :=
  Submission.Obl.Configuration__existsClutchingPropagator.exists_propagator
