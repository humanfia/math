import Submission.Obl.Clifford__roundProjection.Calculus

/-! # Square system and its singular directions -/

open CliffordGaussianReturn MeasureTheory Set Filter
open Submission.Lib.CliffordProfile Submission.Lib.CliffordRound
open Submission.Lib.CliffordSobolev Submission.Lib.CliffordRotations
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__roundProjection

variable {k n : ℕ}

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {Q : Operator k} {a b : ℝ} {x y : D}

namespace Scheme

variable (S : Scheme k n D)

def field : D →ₗ[ℝ] Fn k := (realize k n).comp S.read.toLinearMap

def residual (Q : Operator k) (a : ℝ) (z : ℝ × D) : Fn k :=
  applyOp Q (a*z.1) (a • S.field z.2)

def system (Q : Operator k) (a : ℝ) (z : ℝ × D) : D :=
  S.pack (moments n (S.residual Q a z))

theorem system_zero (hQ : Regular Q) (a : ℝ) : S.system Q a (0,0) = 0 := by
  have hm : moments n (applyOp Q 0 0) = 0 := by
    funext i
    have h : mean ((fun p => tensor n p i) * applyOp Q 0 0) = mean (0 : Fn k) :=
      mean_congr fun p hp => by rw [Pi.mul_apply, hQ.zero p hp, mul_zero, Pi.zero_apply]
    simpa [moments, avg, mean] using h
  simp only [system, residual, mul_zero, map_zero, smul_zero, hm]

theorem residual_joint (P : Patch Q) (ha : 0 < a) (ha' : a ≤ P.radius)
    (hb : |b| ≤ a) (hx : ‖x‖ ≤ 1) : Joint (S.residual Q a) (b,x) := by
  let v : ℝ × D → Fn k := fun z => a • S.field z.2
  have hv : Joint v (b,x) := by
    intro p _
    change ContDiffAt ℝ ∞ (fun z : (ℝ × D) × Pt k =>
      a * dot (tensor n z.2) (S.read z.1.2)) ((b,x),p)
    apply contDiffAt_const.mul
    unfold dot
    apply ContDiffAt.sum
    intro i _
    have hread : ContDiffAt ℝ ∞ (fun z : (ℝ × D) × Pt k => S.read z.1.2 i) ((b,x),p) :=
      (contDiffAt_apply ℝ (fun _ => ℝ) i _).comp _
        (S.read.contDiff.contDiffAt.comp _ contDiffAt_fst.snd)
    exact ((tensor_diff i).contDiffAt.comp _ contDiffAt_snd).mul hread
  have ht : Data P (fun _ : Unit => a) (fun _ => b) (fun _ => S.field x) :=
    ⟨fun _ => ha, fun _ => ha', fun _ => hb, fun _ => S.ball x hx⟩
  unfold residual
  refine Joint.operator (f := fun z : ℝ × D => a • S.field z.2) P hv
    (r := fun z => a * z.1) (contDiffAt_const.mul contDiffAt_fst) ?_
  intro p hp
  have h := ht.increment.end_mem () p hp
  rw [input_eq] at h
  exact h

theorem system_diff (h : Joint (S.residual Q a) (b,x)) :
    ContDiffAt ℝ 1 (S.system Q a) (b,x) :=
  S.pack.contDiff.contDiffAt.comp _ (h.moments_diff n)

/-- In the interior we can differentiate the identity between all moments
and the coordinates of the system. Scaling the line direction by 1/a
makes the derivative match the definition of the linearized operator. -/
theorem kernel (ha : 0 < a) (hx : ‖x‖ < 1)
    (h : Joint (S.residual Q a) (b,x))
    (he : ∀ z : D, ‖z‖ ≤ 1 → S.read (S.system Q a (b,z)) = moments n (S.residual Q a (b,z)))
    (hy : fderiv ℝ (S.system Q a) (b,x) (0,y) = 0) :
    Orthogonal n (linear Q (a*b) (a • S.field x) (S.field y)) := by
  let c : ℝ → ℝ × D := fun t => (b, x + t • a⁻¹ • y)
  let g : ℝ → Fn k := fun t => applyOp Q (a*b) (a • S.field x + t • S.field y)
  have hc : c 0 = (b,x) := by simp [c]
  have hgc : g = S.residual Q a ∘ c := by
    funext t
    simp only [g, Function.comp_apply, c, residual, map_add, map_smul, smul_add]
    rw [smul_comm a t, smul_inv_smul₀ ha.ne']
  have hg : Joint g 0 := by
    rw [hgc]
    intro p hp
    have h' : ContDiffAt ℝ ∞ (Function.uncurry (S.residual Q a)) (c 0,p) := by
      rw [hc]
      exact h p hp
    exact h'.comp (f := fun z : ℝ × Pt k => (c z.1,z.2)) (0,p) (by unfold c; fun_prop)
  have dc : HasDerivAt c (a⁻¹ • ((0,y) : ℝ × D)) 0 := by
    simpa only [c, Prod.smul_mk, smul_zero, one_smul] using
      (hasDerivAt_const (0:ℝ) b).prodMk (((hasDerivAt_id' (0:ℝ)).smul_const (a⁻¹ • y)).const_add x)
  have dF : HasFDerivAt (S.system Q a) (fderiv ℝ (S.system Q a) (b,x)) (c 0) := by
    rw [hc]
    exact ((S.system_diff h).differentiableAt (by simp)).hasFDerivAt
  have dFc := dF.comp_hasDerivAt 0 dc
  rw [map_smul, hy, smul_zero] at dFc
  have dR := S.read.hasFDerivAt.comp_hasDerivAt 0 dFc
  rw [map_zero] at dR
  have heq : (fun t => moments n (g t)) =ᶠ[𝓝 0] S.read ∘ (S.system Q a ∘ c) := by
    have hl : ‖(c 0).2‖ < 1 := by rwa [hc]
    filter_upwards [dc.continuousAt.snd.norm.eventually_lt continuousAt_const hl] with t ht
    rw [hgc]
    exact (he (c t).2 ht.le).symm
  exact orthogonal_of_moments hg.derivative
    ((hg.moments_deriv n).unique (dR.congr_of_eventuallyEq heq))

end Scheme

end Submission.Obl.Clifford__roundProjection
