-- Adapted from this LOT tree, o064/x0160 at 021555a, FixedMorseCoordinates.lean.
-- Adapted from this LOT tree, o060/x0158 at 4d37e99, FixedMorseCoordinates.lean.
import Submission.Lib.FiniteMorseApproximation.Family
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseBall
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.SliceHessian
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks

/-! # Invariant fixed-point Morse coordinates in the original state space -/

noncomputable section
namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedBorelChart

open Submission.Obl.Weinstein__stoppedBorelMorseFiltration

open Set Topology Function
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
open Submission.Lib.FiniteMorseApproximation
open scoped ContDiff

variable {b c : ℕ}

private def rotation (z : ℂ) (hz : ‖z‖ = 1) : State b c ≃ₗᵢ[ℝ] State b c := by
  have ne : z ≠ 0 := fun h => by simp [h] at hz
  exact {
    toFun := rotate z
    invFun := rotate z⁻¹
    left_inv := fun x => Prod.ext rfl (inv_smul_smul₀ ne x.2)
    right_inv := fun x => Prod.ext rfl (smul_inv_smul₀ ne x.2)
    map_add' := fun x y => Prod.ext rfl (smul_add z x.2 y.2)
    map_smul' := fun s x => Prod.ext rfl (smul_comm z s x.2)
    norm_map' := fun x => by
      change max ‖x.1‖ ‖z • x.2‖ = max ‖x.1‖ ‖x.2‖
      rw [norm_smul,hz,one_mul] }

private theorem hessian_preserved {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (hf : ContDiff ℝ ∞ f) (L : V →L[ℝ] V) (same : ∀ y, f (L y) = f y)
    (x : V) (fixed : L x = x) (u v : V) : Hess f x (L u) (L v) = Hess f x u v := by
  have eq : (fun z => f (0+L z)) = f := funext fun y => (congrArg f (zero_add _)).trans (same y)
  have h := hessian_affine f hf L 0 x
  rw [eq,zero_add,fixed] at h
  exact congrArg (fun B : V →L[ℝ] V →L[ℝ] ℝ => B u v) h.symm

set_option maxHeartbeats 700000 in
/-- At a regular fixed point, one equivariant homeomorphism between invariant
open neighborhoods identifies the critical sublevel with its Hessian sublevel. -/
theorem fixed_coordinates (f : State b c → ℝ) (hf : ContDiff ℝ ∞ f)
    (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x) (u : Fin b → ℝ)
    (crit : critical f (u,0)) (reg : regularOrbit f (u,0)) :
    let g := fun v => Hess f (u,0) v v
    (∀ z : ℂ, ‖z‖ = 1 → ∀ v, g (rotate z v) = g v) ∧
    ∃ S O : Set (State b c), IsOpen S ∧ IsOpen O ∧
      (∀ z : ℂ, ‖z‖ = 1 → MapsTo (rotate z) S S) ∧
      (∀ z : ℂ, ‖z‖ = 1 → MapsTo (rotate z) O O) ∧
      ∃ h : (u,0) ∈ S, ∃ chart : S ≃ₜ O,
        (∀ z : ℂ, ‖z‖ = 1 → ∀ v w : S, w.val = rotate z v.val →
          (chart w).val = rotate z (chart v).val) ∧
        (chart ⟨(u,0),h⟩).val = 0 ∧
        ∀ v : S, f v.val ≤ f (u,0) ↔ g (chart v).val ≤ g (chart ⟨(u,0),h⟩).val := by
  let x : State b c := (u,0)
  let g (v : State b c) := Hess f x v v
  have orbit0 : phase x = 0 := by simp [x,phase]
  have invert : (Hess f x).IsInvertible := by
    apply SliceHessian.invertible_of_ker
    intro v h
    have mem := (reg v).mp h
    change v ∈ Submodule.span ℝ {phase x} at mem
    simpa only [orbit0,Submodule.span_zero_singleton,Submodule.mem_bot] using mem
  obtain ⟨r,hr,O,ho,_,e,hform,hzero,hnat⟩ := MorseCongruence.morse_ball f hf x crit invert
  let S := (fun y => y-x) ⁻¹' Metric.ball (0 : State b c) r
  have so : IsOpen S := Metric.isOpen_ball.preimage (continuous_id.sub continuous_const)
  have hx : x ∈ S := (show x-x ∈ Metric.ball (0 : State b c) r by rw [sub_self]; exact Metric.mem_ball_self hr)
  let xi : S := ⟨x,hx⟩
  let sub : S ≃ₜ Metric.ball (0 : State b c) r :=
    (Homeomorph.subRight x).subtype (fun _ => Iff.rfl)
  let chart := sub.trans e
  have fixed (z : ℂ) (hz : ‖z‖ = 1) : rotation z hz x = x := by change (u,z • (0 : Fin c → ℂ)) = (u,0); rw [smul_zero]
  have same (z : ℂ) (hz : ‖z‖ = 1) : ∀ v, f (rotation z hz v) = f v := inv z hz
  have ds (z : ℂ) (hz : ‖z‖ = 1) : MapsTo (rotate z) S S := by
    intro y hy
    change dist (rotation z hz y-x) 0 < r
    rw [dist_zero_right]
    have hm : rotation z hz y - x = rotation z hz (y-x) := by rw [(rotation z hz).map_sub,fixed]
    rw [hm,(rotation z hz).norm_map]
    simpa only [S,mem_preimage,Metric.mem_ball,dist_zero_right] using hy
  have os (z : ℂ) (hz : ‖z‖ = 1) : MapsTo (rotate z) O O := (hnat _ (fixed z hz) (same z hz)).1
  have eqv (z : ℂ) (hz : ‖z‖ = 1) (v w : S) (he : w.val = rotate z v.val) :
      (chart w).val = rotate z (chart v).val := by
    apply (hnat _ (fixed z hz) (same z hz)).2 (sub v) (sub w)
    change w.val-x = rotation z hz (v.val-x)
    rw [(rotation z hz).map_sub,fixed,he]
    rfl
  have center : (chart xi).val = 0 := (hzero (sub xi)).mpr (sub_self x)
  have ginv (z : ℂ) (hz : ‖z‖ = 1) (v : State b c) : g (rotate z v) = g v :=
    hessian_preserved f hf (rotation z hz).toLinearIsometry.toContinuousLinearMap (same z hz) x (fixed z hz) v v
  have level (v : S) : f v.val ≤ f xi.val ↔ g (chart v).val ≤ g (chart xi).val := by
    have h := hform (sub v)
    change f (x+(v.val-x)) = f x + (1/2:ℝ)*g (chart v).val at h
    rw [add_comm x,sub_add_cancel] at h
    rw [center]
    have g0 : g 0 = 0 := by simp [g]
    rw [g0,h]
    change f x + 1/2*g (chart v).val ≤ f x ↔ _
    constructor <;> intro hle <;> linarith
  exact ⟨ginv,S,O,so,ho,ds,os,xi.property,chart,eqv,center,level⟩

end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedBorelChart
