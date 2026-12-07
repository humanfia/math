import Submission.Obl.Piccirillo__traceOfKirbyReductions.CuffCollars

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set hiding center
open Function Filter LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.PantsBlock
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding (RegularAt regularAt_of_leftInverse)
open scoped Topology ContDiff

noncomputable section

private abbrev CuffModel := (Plane × ℝ) × ℝ

private def cuffModelMap (i : Fin 3) (p : Plane × Plane) : CuffModel :=
  (collarPoint i (direction p.1) p.2,1-radius p.1)

private def cuffModelInv (i : Fin 3) (q : CuffModel) : Plane × Plane :=
  ((1-q.2) • direction (q.1.1-center i),(16*fiberSign i * (rimDistance i q.1.1-baseRadius i),16*q.1.2))

private theorem cuffModelMap_smooth (i : Fin 3) {p : Plane × Plane} (hr : 0 < radius p.1) :
    ContDiffAt ℝ ∞ (cuffModelMap i) p := by
  have dir := (direction_smooth hr).comp (f := fun z : Plane × Plane => z.1) p contDiffAt_fst
  have rad := (radius_smooth hr).comp (f := fun z : Plane × Plane => z.1) p contDiffAt_fst
  unfold cuffModelMap
  simp_rw [collarPoint_eq,cuffRadius]
  fun_prop (disch := assumption)

private theorem cuffModelInv_smooth (i : Fin 3) (q : CuffModel) (hr : 0 < rimDistance i q.1.1) :
    ContDiffAt ℝ ∞ (cuffModelInv i) q := by
  have aff : ContDiff ℝ ∞ (fun z : CuffModel => z.1.1-center i) := by fun_prop
  have dir := (direction_smooth hr).comp (f := fun z : CuffModel => z.1.1-center i) q aff.contDiffAt
  have rad := (radius_smooth hr).comp (f := fun z : CuffModel => z.1.1-center i) q aff.contDiffAt
  unfold cuffModelInv rimDistance
  fun_prop (disch := assumption)

private theorem cuffModel_left (i : Fin 3) (p : Plane × Plane) (ha : 0 < radius p.1) (hb : radius p.2 ≤ 2) :
    cuffModelInv i (cuffModelMap i p) = p := by
  have bx := (cuff_coordinate_bounds p.2).1.trans hb
  have cr := cuffRadius_pos i bx
  have rd := distance_collarPoint i (direction_mem ha) bx
  let x := (collarPoint i (direction p.1) p.2).1
  have dr : direction (x-center i) = direction p.1 := by
    change (rimDistance i x)⁻¹ • (x-center i) = _
    change rimDistance i x = _ at rd
    rw [rd]
    simp [x,collarPoint_eq,smul_smul,cr.ne']
  apply Prod.ext
  · change (1-(1-radius p.1)) • direction (x-center i) = p.1
    rw [dr,sub_sub_cancel,smul_direction]
  · apply Prod.ext
    · change 16*fiberSign i * (rimDistance i x-baseRadius i) = p.2.1
      change rimDistance i x = _ at rd
      rw [rd]
      fin_cases i <;> simp [cuffRadius,baseRadius,fiberSign] <;> ring
    · change 16 * (p.2.2 / 16) = p.2.2
      ring

private def cuffLift (P : Chart) (q : CuffModel) : FourSpace := (P.coord q.1,q.2)
private def cuffPull (P : Chart) (y : FourSpace) : CuffModel := (P.coord.symm y.1,y.2)

private theorem cuff_attach_left (P : Chart) (i : Fin 3) {p : Plane × Plane}
    (ha : 0 < radius p.1) (hb : radius p.2 ≤ 2) :
    cuffModelInv i (cuffPull P (attach (P.tube i) p)) = p := by
  have hs := P.definedOn (cuff_point_block i (direction_mem ha) hb)
  have eq : cuffPull P (attach (P.tube i) p) = cuffModelMap i p :=
    Prod.ext (P.coord.left_inv hs) rfl
  rw [eq,cuffModel_left i p ha hb]

private theorem cuff_attach_regular (P : Chart) (i : Fin 3) (p : Plane × Plane)
    (ha : 0 < radius p.1) (hb : radius p.2 < 2) : RegularAt (attach (P.tube i)) p := by
  let M := cuffModelMap i
  let q := M p
  have source : q.1 ∈ P.coord.source := P.definedOn (cuff_point_block i (direction_mem ha) hb.le)
  have eq : cuffPull P (attach (P.tube i) p) = q := Prod.ext (P.coord.left_inv source) rfl
  have lift : ContDiffAt ℝ ∞ (cuffLift P) q := ((P.smooth.contDiffAt (P.coord.open_source.mem_nhds source)).comp
    (f := fun z : CuffModel => z.1) q contDiffAt_fst).prodMk contDiffAt_snd
  have pull : ContDiffAt ℝ ∞ (cuffPull P) (attach (P.tube i) p) :=
    ((P.smooth_inv.contDiffAt (P.coord.open_target.mem_nhds (P.coord.map_source source))).comp
      (f := fun z : FourSpace => z.1) (attach (P.tube i) p) contDiffAt_fst).prodMk contDiffAt_snd
  have radial : 0 < rimDistance i q.1.1 := by
    change 0 < rimDistance i (collarPoint i (direction p.1) p.2).1
    rw [distance_collarPoint i (direction_mem ha) ((cuff_coordinate_bounds p.2).1.trans hb.le)]
    exact cuffRadius_pos i ((cuff_coordinate_bounds p.2).1.trans hb.le)
  have inv := cuffModelInv_smooth i q radial
  rw [← eq] at inv
  have sm : ContDiffAt ℝ ∞ (cuffLift P ∘ cuffModelMap i) p :=
    lift.comp (f := cuffModelMap i) p (cuffModelMap_smooth i ha)
  apply regularAt_of_leftInverse (f := attach (P.tube i)) (g := cuffModelInv i ∘ cuffPull P)
    (x := p) sm ((inv.comp _ pull).differentiableAt (by simp))
  have near₁ : ∀ᶠ y : Plane × Plane in 𝓝 p, 0 < radius y.1 :=
    (radius_cont.comp continuous_fst).continuousAt (Ioi_mem_nhds ha)
  have near₂ : ∀ᶠ y : Plane × Plane in 𝓝 p, radius y.2 < 2 :=
    (radius_cont.comp continuous_snd).continuousAt (Iio_mem_nhds hb)
  filter_upwards [near₁,near₂] with y hy hz
  exact cuff_attach_left P i hy hz.le

/-- The inward surface tube of each cuff is zero-framed when its prescribed
core-minus-parallel difference has a nonvanishing filling. -/
theorem cuff_zero_framing (P : Chart) (i : Fin 3)
    (fill : FillsDifference (fun u => P.tube i (u,0)) (fun v => P.tube i (v,(1/2,0)))) :
    IsZeroFraming (P.knot i) (P.tube i) := by
  refine ⟨fun p hp => (cuff_attach_regular P i p (by linarith [hp.1]) hp.2.2).smooth.contDiffWithinAt,
    ?_,fun p hp => (cuff_attach_regular P i p (by linarith [hp.1]) hp.2.2).inj,P.cuff i,fill⟩
  intro p hp q hq he
  have back (u : Plane × Plane) (h : 1/2 < radius u.1 ∧ radius u.1 < 2 ∧ radius u.2 < 2) :=
    cuff_attach_left P i (by linarith [h.1] : 0 < radius u.1) h.2.2.le
  exact (back p hp).symm.trans ((congrArg (cuffModelInv i ∘ cuffPull P) he).trans (back q hq))

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
