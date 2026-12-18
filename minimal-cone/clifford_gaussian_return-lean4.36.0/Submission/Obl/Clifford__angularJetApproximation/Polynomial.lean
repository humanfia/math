import Mathlib
import Submission.Lib.CliffordAngularCenter

/-!
# Tensor polynomials and primitives on the plane

Sums of products of univariate polynomials give a separating subalgebra.
Taking primitives in one of the two variables stays in this class and lets
us prescribe the trace on the other axis.
-/

open Set Submission.Lib.CliffordAngular Submission.Lib.CliffordAngular.Angular
  Submission.Lib.CliffordAngularCenter
open scoped ContDiff

noncomputable section
namespace Submission.Obl.Clifford__angularJetApproximation

abbrev rectangle := Icc ((0, -2) : ℝ × ℝ) (4, 2)

inductive Poly : Function2 → Prop where
  | tensor (p q : Polynomial ℝ) : Poly (fun z => p.eval z.1 * q.eval z.2)
  | add {P Q : Function2} (hp : Poly P) (hq : Poly Q) : Poly (P + Q)

variable {P Q F : Function2}

theorem Poly.smooth (hp : Poly P) : ContDiff ℝ ∞ P := by
  induction hp with
  | tensor p q =>
    exact ((Spectral.smooth_eval p).comp contDiff_fst).mul
      ((Spectral.smooth_eval q).comp contDiff_snd)
  | add _ _ ia ib => exact ia.add ib

theorem Poly.const (c : ℝ) : Poly (fun _ => c) := by
  simpa using tensor (Polynomial.C c) 1

theorem Poly.mul (hp : Poly P) (hq : Poly Q) : Poly (P * Q) := by
  induction hp with
  | add _ _ ia ib => rw [add_mul]; exact ia.add ib
  | tensor p q =>
    induction hq with
    | add _ _ ia ib => rw [mul_add]; exact ia.add ib
    | tensor u v =>
      convert tensor (p * u) (q * v) using 1
      funext z
      simp only [Pi.mul_apply, Polynomial.eval_mul]
      ring

def polyAlgebra : Subalgebra ℝ C(ℝ × ℝ, ℝ) where
  carrier := {g | Poly g}
  zero_mem' := Poly.const 0
  one_mem' := Poly.const 1
  add_mem' := fun hp hq => Poly.add hp hq
  mul_mem' := fun hp hq => Poly.mul hp hq
  algebraMap_mem' := fun c => Poly.const c

theorem separates : polyAlgebra.SeparatesPoints := by
  intro x y h
  by_cases h₁ : x.1 = y.1
  · refine ⟨Prod.snd, ⟨⟨_, continuous_snd⟩, ?_, rfl⟩, fun h₂ => h (Prod.ext h₁ h₂)⟩
    change Poly Prod.snd
    simpa using Poly.tensor 1 Polynomial.X
  · refine ⟨Prod.fst, ⟨⟨_, continuous_fst⟩, ?_, rfl⟩, h₁⟩
    change Poly Prod.fst
    simpa using Poly.tensor Polynomial.X 1

theorem uniform (hf : Continuous F) {ε : ℝ} (he : 0 < ε) :
    ∃ P, Poly P ∧ ∀ z ∈ rectangle, ‖(P - F) z‖ ≤ ε := by
  obtain ⟨g, hg, h⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      separates ⟨F, hf⟩ (K := rectangle) isCompact_Icc he
  exact ⟨g, hg, fun z hz => (h z hz).le⟩

theorem Poly.swap (hp : Poly P) : Poly (P ∘ Prod.swap) := by
  induction hp with
  | tensor p q =>
    convert tensor q p using 1
    funext z
    exact mul_comm _ _
  | add _ _ ia ib => exact ia.add ib

theorem Poly.comp (hp : Poly P) (p q : Polynomial ℝ) :
    Poly (fun z => P (p.eval z.1, q.eval z.2)) := by
  induction hp with
  | tensor u v => simpa only [Polynomial.eval_comp] using tensor (u.comp p) (v.comp q)
  | add _ _ ia ib => exact ia.add ib

theorem primitive (p : Polynomial ℝ) :
    ∃ q : Polynomial ℝ, Polynomial.derivative q = p ∧ q.eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | monomial k a =>
    refine ⟨Polynomial.monomial (k+1) (a / (k+1 : ℝ)), ?_, ?_⟩
    · rw [Polynomial.derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]
    · simp [Polynomial.eval_monomial]
  | add _ _ ia ib =>
    obtain ⟨u, hu, hu₀⟩ := ia
    obtain ⟨v, hv, hv₀⟩ := ib
    exact ⟨u + v, by rw [Polynomial.derivative_add, hu, hv],
      by rw [Polynomial.eval_add, hu₀, hv₀, zero_add]⟩

theorem Poly.intR (hp : Poly P) :
    ∃ A, Poly A ∧ (∀ t, A (0,t) = 0) ∧
      ∀ r t, HasDerivAt (fun s => A (s,t)) (P (r,t)) r := by
  induction hp with
  | tensor p q =>
    obtain ⟨u, hu, hu₀⟩ := primitive p
    refine ⟨_, tensor u q, fun t => by simp [hu₀], fun r t => ?_⟩
    simpa only [hu] using (u.hasDerivAt r).mul_const (q.eval t)
  | add _ _ ia ib =>
    obtain ⟨u, hu, hu₀, hu'⟩ := ia
    obtain ⟨v, hv, hv₀, hv'⟩ := ib
    exact ⟨_, hu.add hv, fun t => by simp [hu₀, hv₀],
      fun r t => (hu' r t).fun_add (hv' r t)⟩

theorem axis_dr (hf : ContDiff ℝ ∞ F) (r t : ℝ) :
    HasDerivAt (fun s => F (s,t)) (dr F (r,t)) r :=
  (hf.differentiable (by simp) (r,t)).hasFDerivAt.comp_hasDerivAt r
    (show HasDerivAt (fun s : ℝ => (s,t)) (1,0) r from
      (hasDerivAt_id' r).prodMk (hasDerivAt_const r t))

theorem Poly.liftR (hp : Poly P) (hq : Poly Q) :
    ∃ A, Poly A ∧ (∀ t, A (0,t) = Q (0,t)) ∧ dr A = P := by
  obtain ⟨u, hu, hu₀, hu'⟩ := hp.intR
  have hv : Poly (fun z => Q (0,z.2)) := by simpa using hq.comp 0 Polynomial.X
  refine ⟨_, hu.add hv, fun t => by simp [hu₀], ?_⟩
  funext ⟨r,t⟩
  exact (axis_dr (hu.add hv).smooth r t).unique ((hu' r t).add_const (Q (0,t)))

theorem Poly.liftT (hp : Poly P) (hq : Poly Q) :
    ∃ A, Poly A ∧ (∀ r, A (r,0) = Q (r,0)) ∧ dt A = P := by
  obtain ⟨u, hu, hu₀, hu'⟩ := hp.swap.liftR hq.swap
  refine ⟨_, hu.swap, hu₀, ?_⟩
  funext ⟨r,t⟩
  have hd := axis_dr hu.smooth t r
  rw [hu'] at hd
  exact (axis_dt hu.swap.smooth r t).unique hd

end Submission.Obl.Clifford__angularJetApproximation
