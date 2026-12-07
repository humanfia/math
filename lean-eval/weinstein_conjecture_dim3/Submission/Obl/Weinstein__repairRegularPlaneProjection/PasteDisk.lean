import Submission.Obl.Weinstein__repairRegularPlaneProjection.Projection
import Submission.Lib.RegularPlaneDisk.FrameDisk

/-! # Extending a repaired matrix field from a disk to the surface -/

namespace Submission.Obl.Weinstein__repairRegularPlaneProjection

open Set Function Filter Metric Topology
open scoped Manifold ContDiff Matrix.Norms.Elementwise
open Submission.Lib.RegularPlaneDisk.FrameDisk

noncomputable section
variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold J ∞ X] [T2Space X]

/-- The repaired field agrees with the original off the closed inner disk. On the outer
open disk the tangent coordinates convert it to an injective continuous bundle map. -/
theorem paste_disk_repair (A : Field X 3) (hA : Continuous (evalField A))
    (c : DiskChart X) (V : Set X) {R S : ℝ} (hRS : R < S)
    (ht : closedBall 0 S ⊆ c.target) (hV : MapsTo c.symm (closedBall 0 S) V)
    (hdef : ∀ x ∈ V ∩ defects A, x ∈ c.source ∧ ‖c x‖ < R)
    (Q : ℂ → Matrix (Fin 3) (Fin 2) ℝ) (hQ : ContinuousOn Q (closedBall 0 S))
    (hi : ∀ z ∈ closedBall 0 S, Injective (Q z).mulVec)
    (heq : ∀ z ∈ closedBall 0 S, R ≤ ‖z‖ → Q z = coordMatrix c A z) :
    ∃ b : Field X 3, Continuous (evalField b) ∧ (∀ x ∈ V, Injective (b x)) ∧ ∀ x ∉ V, b x = A x := by
  classical
  let K := c.symm '' closedBall 0 R
  let W := c.source ∩ c ⁻¹' ball 0 S
  have hK : IsClosed K := (isCompact_closedBall (0 : ℂ) R).image_of_continuousOn
    (c.contMDiffOn_invFun.continuousOn.mono ((closedBall_subset_closedBall hRS.le).trans ht)) |>.isClosed
  have hW : IsOpen W := c.toOpenPartialHomeomorph.isOpen_inter_preimage isOpen_ball
  have hKW : K ⊆ W := by
    rintro x ⟨z,hz,rfl⟩
    have ht' := ht ((closedBall_subset_closedBall hRS.le) hz)
    have hc : c (c.symm z) = z := c.right_inv' ht'
    exact ⟨c.map_target' ht', (hc.symm ▸ closedBall_subset_ball hRS hz : c (c.symm z) ∈ ball 0 S)⟩
  have hKV : K ⊆ V := image_subset_iff.mpr fun _ hz => hV ((closedBall_subset_closedBall hRS.le) hz)
  let F (x : X) := complexCoord.symm.toLinearMap.comp (mfderiv J C c x).toLinearMap
  let b : Field X 3 := fun x => if x ∈ W then (matOp (Q (c x))).toLinearMap.comp (F x) else A x
  have outside (x : X) (hx : x ∉ K) : b x = A x := by
    by_cases h : x ∈ W
    · have hr : R ≤ ‖c x‖ := by
        by_contra! hlt
        exact hx ⟨c x, mem_closedBall_zero_iff.mpr hlt.le, c.left_inv' h.1⟩
      apply LinearMap.ext
      intro u
      rw [show b x = _ from ite_eq_left h]
      change (Q (c x)).mulVec (F x u) = A x u
      rw [heq _ (ball_subset_closedBall h.2) hr]
      have hc := coordMatrix_apply c A (readVelocity c (⟨x,u⟩ : TX X))
      rw [write_read c h.1] at hc
      exact hc
    · exact ite_eq_right h
  have base : Continuous (fun p : TX X => p.1) := FiberBundle.continuous_proj _ _
  refine ⟨b, continuous_iff_continuousAt.mpr (fun p => ?_), fun x hx => ?_, fun x hx => outside x (fun h => hx (hKV h))⟩
  · by_cases hp : p.1 ∈ W
    · have hr := (readVelocity_smooth c hp.1).continuousAt
      have hrbase : ContinuousAt (fun q : TX X => c q.1) p := hr.fst
      have hq : ContinuousAt Q (c p.1) := hQ.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hp.2) ball_subset_closedBall)
      have hmat : ContinuousAt (fun y : TX X => Q (c y.1)) p := hq.comp (f := fun q : TX X => c q.1) hrbase
      have hop : ContinuousAt (fun y : TX X => matOp (Q (c y.1))) p := matOp.continuous.continuousAt.comp hmat
      have hf : ContinuousAt (fun q : TX X => (matOp (Q (readVelocity c q).1)) (readVelocity c q).2) p :=
        hop.clm_apply hr.snd
      apply hf.congr_of_eventuallyEq
      filter_upwards [base.continuousAt.preimage_mem_nhds (hW.mem_nhds hp)] with y hy
      change b y.1 y.2 = _
      change y.1 ∈ W at hy
      rw [show b y.1 = _ from ite_eq_left hy]
      rfl
    · have hp' : p.1 ∈ Kᶜ := fun h => hp (hKW h)
      apply hA.continuousAt.congr_of_eventuallyEq
      filter_upwards [base.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hp')] with y hy
      exact LinearMap.congr_fun (outside y.1 hy) y.2
  · by_cases hp : x ∈ W
    · intro u v huv
      rw [show b x = _ from ite_eq_left hp] at huv
      have eq : F x u = F x v := hi _ (ball_subset_closedBall hp.2) huv
      have hread : readVelocity c (⟨x,u⟩ : TX X) = readVelocity c ⟨x,v⟩ := Prod.ext rfl eq
      have hwrite := congrArg (writeVelocity c) hread
      rw [write_read c hp.1, write_read c hp.1] at hwrite
      exact Bundle.TotalSpace.mk_injective x hwrite
    · rw [outside x (fun h => hp (hKW h))]
      by_contra hn
      obtain ⟨hs, hr⟩ := hdef x ⟨hx, hn⟩
      exact hp ⟨hs, mem_ball_zero_iff.mpr (hr.trans hRS)⟩

end
end Submission.Obl.Weinstein__repairRegularPlaneProjection
