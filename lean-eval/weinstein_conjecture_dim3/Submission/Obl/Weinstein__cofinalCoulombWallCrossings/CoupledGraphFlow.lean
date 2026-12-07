-- Adapted from this LOT tree, o070/x0183 at fb27250, CoupledGraphFlow.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, CoupledGraphFlow.lean.
-- Adapted from this LOT tree, o060/x0157 at 2e7cb8d, CoupledGraphFlow.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SmoothGraphRegularity
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombForcing

/-! # Time regularity with harmonic observations and an auxiliary differential equation -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SmoothGraphFlow

open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
open scoped ContDiff

variable {X Y W Z V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Observing a bounded linear functional of the measured field in addition to the
interpolated spatial norm preserves the same interpolation exponents. -/
theorem extended_interpolation (J : X →L[ℝ] Y) (L : X →L[ℝ] W) (H : Y →L[ℝ] Z)
    {C : ℝ} (hc : 0 ≤ C) (interp : ∀ x, ‖L x‖^4 ≤ C*‖J x‖*‖x‖^3) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖(L.prod (H.comp J)) x‖^4 ≤ D*‖J x‖*‖x‖^3 := by
  let d := ‖H‖^4 * ‖J‖^3
  refine ⟨max C d,hc.trans (le_max_left ..),fun x => ?_⟩
  have obs : ‖H (J x)‖^4 ≤ d*‖J x‖*‖x‖^3 := calc
    _ ≤ (‖H‖*‖J x‖)^4 := pow_le_pow_left₀ (norm_nonneg _) (H.le_opNorm _) _
    _ = ‖H‖^4 * ‖J x‖ * ‖J x‖^3 := by ring
    _ ≤ ‖H‖^4 * ‖J x‖ * (‖J‖ * ‖x‖)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm _) _) (by positivity)
    _ = _ := by dsimp [d]; ring
  have mono (a : ℝ) (ha : a ≤ max C d) :
      a*‖J x‖*‖x‖^3 ≤ max C d*‖J x‖*‖x‖^3 := by gcongr
  change (max ‖L x‖ ‖H (J x)‖)^4 ≤ _
  rcases le_total ‖L x‖ ‖H (J x)‖ with h|h
  · rw [max_eq_right h]
    exact obs.trans (mono _ (le_max_right ..))
  · rw [max_eq_left h]
    exact (interp x).trans (mono _ (le_max_left ..))

/-- Append an auxiliary ODE variable to the elliptic cylinder. Its norm is
already controlled in the measured space at the center of every slab. -/
theorem auxiliary_cylinder {J T : X →L[ℝ] Y} (op : LocalCylinder J T) :
    LocalCylinder (J.prodMap (.id ℝ V)) (T.prodMap (0 : V →L[ℝ] V)) := by
  refine ⟨fun x y h => Prod.ext (op.injective (congrArg Prod.fst h)) (congrArg (fun q : Y × V => q.2) h),?_⟩
  intro x f cf flow t h U M B hh hU hM hB val fm modulus
  have row : Solves J T (fun s => (x s).1) (fun s => (f s).1) := by
    intro s
    exact (flow s).fst
  have field := op.estimate _ _ (continuous_fst.comp cf) row hh hU hM hB
    (fun s hs => (le_max_left ..).trans (val s hs)) ((le_max_left ..).trans fm)
    (fun s hs => (le_max_left ..).trans (modulus s hs))
  have aux : ‖(x t).2‖ ≤ U := (le_max_right ..).trans (val t (by simpa only [sub_self,abs_zero] using hh.le))
  have b : U ≤ (1+2*h⁻¹)*U+4*M+8*B*h^(1/4:ℝ) := by
    have e : 0 ≤ 2*h⁻¹*U := by positivity
    have d : 0 ≤ 8*B*h^(1/4:ℝ) := by positivity
    linarith
  exact max_le field (aux.trans b)

/-- The coupled observation includes the auxiliary variable with its usual
Banach norm as well as a spatially interpolated field observation. -/
theorem auxiliary_interpolation (J : X →L[ℝ] Y) (L : X →L[ℝ] W)
    {C : ℝ} (_hc : 0 ≤ C) (interp : ∀ x, ‖L x‖^4 ≤ C*‖J x‖*‖x‖^3) (p : X × V) :
    ‖L.prodMap (.id ℝ V) p‖^4 ≤ max C 1*‖J.prodMap (.id ℝ V) p‖*‖p‖^3 := by
  have hj : ‖J p.1‖ ≤ ‖J.prodMap (.id ℝ V) p‖ := le_max_left ..
  have hv : ‖p.2‖ ≤ ‖J.prodMap (.id ℝ V) p‖ := le_max_right ..
  have hx : ‖p.1‖ ≤ ‖p‖ := le_max_left ..
  have hz : ‖p.2‖ ≤ ‖p‖ := le_max_right ..
  have hc' : C ≤ max C 1 := le_max_left ..
  have one : (1:ℝ) ≤ max C 1 := le_max_right ..
  change (max ‖L p.1‖ ‖p.2‖)^4 ≤ _
  rcases le_total ‖L p.1‖ ‖p.2‖ with h|h
  · rw [max_eq_right h,show ‖p.2‖^4 = 1*‖p.2‖*‖p.2‖^3 by ring]
    gcongr
  · rw [max_eq_left h]
    apply (interp _).trans
    gcongr

/-- Joint smoothness of the spatial field and the auxiliary coordinate for a
smooth coupled cylinder, including a harmonic observation of the field. -/
theorem coupled_smooth_time [CompleteSpace X] [CompleteSpace Y] [CompleteSpace V]
    {J T : X →L[ℝ] Y} (op : LocalCylinder J T) (L : X →L[ℝ] W) (H : Y →L[ℝ] Z)
    {C : ℝ} (hc : 0 ≤ C) (interp : ∀ x, ‖L x‖^4 ≤ C*‖J x‖*‖x‖^3)
    {N : ((W × Z) × V) × ℝ → Y × V} (hN : ContDiff ℝ ∞ N) {x : ℝ → X} {v : ℝ → V}
    (cx : Continuous x) (cv : Continuous v)
    (flow : ∀ t, HasDerivAt (fun s => (J (x s),v s))
      (-((T (x t),0)+N (((L (x t),H (J (x t))),v t),t))) t) :
    ContDiff ℝ ∞ (fun t => (x t,v t)) := by
  obtain ⟨D,hD,d⟩ := extended_interpolation J L H hc interp
  exact smooth_time (auxiliary_cylinder op) ((L.prod (H.comp J)).prodMap (.id ℝ V))
    hN (zero_le_one.trans (le_max_right ..)) (auxiliary_interpolation J (L.prod (H.comp J)) hD d)
    (cx.prodMk cv) flow

section Coulomb

variable {A S : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

/-- Smoothness of the corrected Coulomb source on the full observation space,
including the adjoint phase term in the discarded component. -/
theorem coulomb_lower_smooth (C E : S →L[ℝ] S) {σ : A → S →L[ℝ] S} (sσ : ContDiff ℝ ∞ σ)
    {b : A → S} (sb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun a => CoulombForcing.lower C E (σ a) (b a)) := by
  have adj : ContDiff ℝ ∞ (fun a => (σ a).adjoint) :=
    (ContinuousLinearMap.adjoint : (S →L[ℝ] S) ≃ₗᵢ[ℝ] (S →L[ℝ] S)).contDiff.comp sσ
  exact C.contDiff.comp (sb.sub (sσ.clm_apply (E.contDiff.comp
    (sb.add (adj.clm_apply (sb.sub (C.contDiff.comp sb)))))))

end Coulomb
end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SmoothGraphFlow
