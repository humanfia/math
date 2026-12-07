import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.RFBase
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.RFLocal
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.RFEnergy
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.RegFamilyODE

/-!
# Regularized family: tools for the ODE on `C(M, ℝ)` and on `Fin N → C(M, ℝ)` (dimension `d`)

The generic tools of o071's `An/RegFamilyODE.lean` are reused directly (imported, not copied):

* `Submission.Obl.SphereFlow__SurfaceParabolic__short_time.RF.exists_sol_of_lipschitz`
  (global solutions for a globally Lipschitz bounded field on a Banach space; it applies to
  `E = Fin N → C(M, ℝ)`);
* `Submission.Obl.SphereFlow__SurfaceParabolic__short_time.RF.barrier_le` (barrier lemma);
* `Submission.Obl.SphereFlow__SurfaceParabolic__short_time.RF.clampC`, `clampC_norm_le`,
  `clampC_lipschitz`, `clampC_eq`, `Ode.abs_clamp_sub_le` (the clamp on `C(M, ℝ)`).

This file adds:

* `hasDerivAt_integral_sq`: the derivative of `t ↦ ∫ (u t - v t)²` for the reference integral of
  an atlas `Atlas d M` (port of the o071 lemma);
* for `N`-tuples (the Banach space `Fin N → C(M, ℝ)` with the sup norm): the componentwise
  clamp `vclampC` and its lemmas, the norm bounds `vnorm_le`, `abs_apply_le_vnorm`, the
  componentwise mollifier `vJclm` as a continuous linear map, the derivative
  `hasDerivAt_vintegral_sq` of `t ↦ ∑ α, ∫ (u t α - v t α)²`;
* generic packaging of the clamped ODE: `lipschitz_comp_vclampC` (a field Lipschitz on balls
  becomes globally Lipschitz and bounded after the clamp) and `exists_sol_clm` (solution of
  `α' = J (Q α)` with the integral representations `α t - α 0 = ∫₀ᵗ J (Q (α s)) ds` and
  `α t = α 0 + J (∫₀ᵗ Q (α s) ds)`);
* `exists_vsol`: the vector analogue of o071's `exists_sol_raw` for an arbitrary nonlinearity
  `Phi` on `Fin N → C(M, ℝ)` which is Lipschitz on a ball: the solution of the clamped
  regularized system `u' = J ε (Phi (vclampC R u))`, `u 0 = φ`, smooth in space, with the
  derivative of the energies `venergy n`, the pointwise integral equation and the joint
  continuity of the chart derivatives. With `Phi v = (α ↦ P.op (β ↦ J ε (v β)) α)` the field is
  `Gr P ε (vclampC R u)`; only the Lipschitz bound of `Phi` (and the continuity of
  `P.op (J ε v) α`) is operator-specific.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

namespace RF

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.RF
  (clampC clampC_norm_le clampC_lipschitz clampC_eq exists_sol_of_lipschitz)

section L2

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

/-- The derivative of the squared `L²` distance of two differentiable curves in `C(M, ℝ)`. -/
theorem hasDerivAt_integral_sq (u v : ℝ → C(M, ℝ)) (u' v' : C(M, ℝ)) (t : ℝ)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => A.integral ((⇑(u s) - ⇑(v s)) ^ 2))
      (2 * A.integral ((⇑(u t) - ⇑(v t)) * (⇑u' - ⇑v'))) t := by
  -- product rule in the normed algebra `C(M, ℝ)`, then the continuous linear functional `Iclm A`
  have hw : HasDerivAt (fun s => u s - v s) (u' - v') t := hu.sub hv
  have hww := hw.fun_mul hw
  have hI := (Iclm A).hasFDerivAt.comp_hasDerivAt t hww
  have hfun : (fun s => A.integral ((⇑(u s) - ⇑(v s)) ^ 2)) =
      (⇑(Iclm A) ∘ fun s => (u s - v s) * (u s - v s)) := by
    funext s
    simp only [Function.comp_apply, Iclm_apply, ContinuousMap.coe_mul, ContinuousMap.coe_sub, sq]
  rw [hfun]
  convert hI using 1
  have hcomm : (u' - v') * (u t - v t) + (u t - v t) * (u' - v') =
      (2 : ℝ) • ((u t - v t) * (u' - v')) := by
    rw [mul_comm (u' - v') (u t - v t), two_smul]
  rw [hcomm, map_smul, Iclm_apply, smul_eq_mul]
  simp only [ContinuousMap.coe_mul, ContinuousMap.coe_sub]

/-- The derivative of the squared `L²` distance of two differentiable curves of `N`-tuples
(in `Fin N → C(M, ℝ)`), summed over the components. -/
theorem hasDerivAt_vintegral_sq {N : ℕ} (u v : ℝ → Fin N → C(M, ℝ)) (u' v' : Fin N → C(M, ℝ))
    (t : ℝ) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => ∑ α, A.integral ((⇑(u s α) - ⇑(v s α)) ^ 2))
      (2 * ∑ α, A.integral ((⇑(u t α) - ⇑(v t α)) * (⇑(u' α) - ⇑(v' α)))) t := by
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum fun α _ => hasDerivAt_integral_sq A (fun s => u s α) (fun s => v s α)
    (u' α) (v' α) t (hasDerivAt_pi.1 hu α) (hasDerivAt_pi.1 hv α)

end L2

section Vec

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {N : ℕ}

/-- The componentwise clamp of an `N`-tuple of continuous functions to `[-R, R]`. -/
noncomputable def vclampC (R : ℝ) (u : Fin N → C(M, ℝ)) : Fin N → C(M, ℝ) :=
  fun α => clampC R (u α)

omit [CompactSpace M] in
theorem vclampC_apply (R : ℝ) (u : Fin N → C(M, ℝ)) (α : Fin N) :
    vclampC R u α = clampC R (u α) := rfl

theorem vclampC_norm_le {R : ℝ} (hR : 0 ≤ R) (u : Fin N → C(M, ℝ)) : ‖vclampC R u‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg hR).2 fun α => clampC_norm_le hR (u α)

theorem vclampC_lipschitz (R : ℝ) (u v : Fin N → C(M, ℝ)) :
    ‖vclampC R u - vclampC R v‖ ≤ ‖u - v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun α =>
    (clampC_lipschitz R (u α) (v α)).trans (norm_le_pi_norm (u - v) α)

theorem vclampC_lipschitzWith (R : ℝ) : LipschitzWith 1 (vclampC (M := M) (N := N) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  exact vclampC_lipschitz R u v

theorem vclampC_eq {R : ℝ} (u : Fin N → C(M, ℝ)) (h : ‖u‖ ≤ R) : vclampC R u = u := by
  funext α
  exact clampC_eq (u α) ((norm_le_pi_norm u α).trans h)

/-- A sup bound on the components bounds the norm of a tuple in `Fin N → C(M, ℝ)`. -/
theorem vnorm_le {R : ℝ} (hR : 0 ≤ R) (u : Fin N → C(M, ℝ)) (h : ∀ α x, |u α x| ≤ R) :
    ‖u‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg hR).2 fun α => (ContinuousMap.norm_le _ hR).2 fun x => by
    rw [Real.norm_eq_abs]
    exact h α x

/-- The values of the components are bounded by the norm of a tuple in `Fin N → C(M, ℝ)`. -/
theorem abs_apply_le_vnorm (u : Fin N → C(M, ℝ)) (α : Fin N) (x : M) : |u α x| ≤ ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact ((u α).norm_coe_le_norm x).trans (norm_le_pi_norm u α)

/-- A map which is Lipschitz on the ball of radius `R` becomes globally Lipschitz and bounded
after the componentwise clamp. -/
theorem lipschitz_comp_vclampC {E : Type*} [NormedAddCommGroup E] {R L : ℝ} (hR : 0 ≤ R)
    (hL : 0 ≤ L) (Phi : (Fin N → C(M, ℝ)) → E)
    (hPhi : ∀ u v : Fin N → C(M, ℝ), ‖u‖ ≤ R → ‖v‖ ≤ R → ‖Phi u - Phi v‖ ≤ L * ‖u - v‖) :
    LipschitzWith ⟨L, hL⟩ (fun u => Phi (vclampC R u)) ∧
      ∀ u, ‖Phi (vclampC R u)‖ ≤ ‖Phi 0‖ + L * R := by
  refine ⟨?_, fun u => ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    simp only [dist_eq_norm]
    calc ‖Phi (vclampC R u) - Phi (vclampC R v)‖
        ≤ L * ‖vclampC R u - vclampC R v‖ :=
          hPhi _ _ (vclampC_norm_le hR u) (vclampC_norm_le hR v)
      _ ≤ L * ‖u - v‖ := mul_le_mul_of_nonneg_left (vclampC_lipschitz R u v) hL
  · have h0 : ‖(0 : Fin N → C(M, ℝ))‖ ≤ R := by simpa using hR
    have h1 := hPhi (vclampC R u) 0 (vclampC_norm_le hR u) h0
    rw [sub_zero] at h1
    calc ‖Phi (vclampC R u)‖ = ‖Phi 0 + (Phi (vclampC R u) - Phi 0)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖Phi 0‖ + ‖Phi (vclampC R u) - Phi 0‖ := norm_add_le _ _
      _ ≤ ‖Phi 0‖ + L * ‖vclampC R u‖ := by gcongr
      _ ≤ ‖Phi 0‖ + L * R := by gcongr; exact vclampC_norm_le hR u

end Vec

section VJ

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)
  {N : ℕ}

/-- The componentwise mollifier `J ε` as a continuous linear map on `Fin N → C(M, ℝ)`. -/
noncomputable def vJclm (ε : ℝ) (hε : 0 < ε) : (Fin N → C(M, ℝ)) →L[ℝ] (Fin N → C(M, ℝ)) :=
  ContinuousLinearMap.piMap fun _ => Jclm A ε hε

theorem vJclm_apply (ε : ℝ) (hε : 0 < ε) (u : Fin N → C(M, ℝ)) (α : Fin N) :
    vJclm A ε hε u α = Jclm A ε hε (u α) := rfl

theorem vJclm_coe (ε : ℝ) (hε : 0 < ε) (u : Fin N → C(M, ℝ)) (α : Fin N) :
    ⇑(vJclm A ε hε u α) = A.J ε ⇑(u α) := rfl

end VJ

section Sol

/-- The solution of `α' = J (Q α)` for a continuous linear map `J` and a globally Lipschitz
bounded `Q` on a Banach space, on `(-1, T + 1)`, with the integral representation
`α t = α 0 + J (H t)`, `H t = ∫₀ᵗ Q (α s) ds`, and the bounds `‖H t‖ ≤ Bq (T + 1)`. -/
theorem exists_sol_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (J : E →L[ℝ] E) (Q : E → E) (L : NNReal) (hQ : LipschitzWith L Q) (Bq : ℝ)
    (hBq : ∀ x, ‖Q x‖ ≤ Bq) (x₀ : E) (T : ℝ) (hT : 0 ≤ T) :
    ∃ α : ℝ → E, Continuous α ∧ α 0 = x₀ ∧ Continuous (fun s => Q (α s)) ∧
      (∀ t ∈ Ioo (-1 : ℝ) (T + 1), HasDerivAt α (J (Q (α t))) t) ∧
      (∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, Q (α s)) (Q (α t)) t) ∧
      (∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∫ s in (0 : ℝ)..t, J (Q (α s)) = α t - x₀) ∧
      (∀ t ∈ Ioo (-1 : ℝ) (T + 1), α t = x₀ + J (∫ s in (0 : ℝ)..t, Q (α s))) ∧
      (∀ t ∈ Ioo (-1 : ℝ) (T + 1), ‖∫ s in (0 : ℝ)..t, Q (α s)‖ ≤ Bq * (T + 1)) := by
  have hBq0 : 0 ≤ Bq := (norm_nonneg _).trans (hBq x₀)
  let G : E → E := fun x => J (Q x)
  have hGL : LipschitzWith (‖J‖₊ * L) G := J.lipschitzWith.comp hQ
  have hGB : ∀ x, ‖G x‖ ≤ ‖J‖ * Bq := fun x =>
    (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hBq x) (norm_nonneg _))
  obtain ⟨α, hαc, hα0, hα'⟩ := exists_sol_of_lipschitz G _ hGL _ hGB x₀ T hT
  have hint : Continuous (fun s => Q (α s)) := hQ.continuous.comp hαc
  have hGint : Continuous (fun s => G (α s)) := J.continuous.comp hint
  have hH' : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, Q (α s)) (Q (α t)) t := fun t =>
    (hint.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h0mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  -- the fundamental theorem of calculus
  have hftc : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∫ s in (0 : ℝ)..t, J (Q (α s)) = α t - x₀ := by
    intro t ht
    have hsub : uIcc 0 t ⊆ Ioo (-1 : ℝ) (T + 1) := ordConnected_Ioo.uIcc_subset h0mem ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hα' s (hsub hs))
      (hGint.intervalIntegrable 0 t), hα0]
  refine ⟨α, hαc, hα0, hint, hα', hH', hftc, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := hftc t ht
    have h2 : ∫ s in (0 : ℝ)..t, J (Q (α s)) = J (∫ s in (0 : ℝ)..t, Q (α s)) :=
      J.intervalIntegral_comp_comm (hint.intervalIntegrable 0 t)
    rw [h2] at h1
    rw [h1]
    abel
  · have habs : |t - 0| ≤ T + 1 := by
      rw [sub_zero, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    calc ‖∫ s in (0 : ℝ)..t, Q (α s)‖ ≤ Bq * |t - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hBq (α s))
      _ ≤ Bq * (T + 1) := mul_le_mul_of_nonneg_left habs hBq0

end Sol

section VSol

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)
  {N : ℕ}

/-- For a fixed scale `ε > 0`: the solution of the clamped regularized system
`u' = J ε (Phi (vclampC R u))`, `u 0 = φ`, on `(-1, T + 1)`, for a nonlinearity `Phi` on
`Fin N → C(M, ℝ)` which is Lipschitz on the ball of radius `R` (vector analogue of o071's
`exists_sol_raw`). -/
theorem exists_vsol {ε : ℝ} (hε : 0 < ε) (Phi : (Fin N → C(M, ℝ)) → (Fin N → C(M, ℝ)))
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hPhi : ∀ u v : Fin N → C(M, ℝ), ‖u‖ ≤ R → ‖v‖ ≤ R → ‖Phi u - Phi v‖ ≤ L * ‖u - v‖)
    (φ : Fin N → M → ℝ) (hφ : ∀ α, A.Smooth (φ α)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u : ℝ → Fin N → C(M, ℝ), Continuous u ∧ (∀ α, ⇑(u 0 α) = φ α) ∧
      (∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∀ α, A.Smooth ⇑(u t α)) ∧
      (∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∀ n : ℕ,
        HasDerivAt (fun s => A.venergy n (fun α => ⇑(u s α)))
          (A.vdenergy n (fun α => ⇑(u t α)) (fun α => A.J ε ⇑(Phi (vclampC R (u t)) α))) t) ∧
      (∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∃ v : Fin N → C(M, ℝ), HasDerivAt u v t ∧
        ∀ α, ⇑(v α) = A.J ε ⇑(Phi (vclampC R (u t)) α)) ∧
      (∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∀ α x, u t α x = φ α x +
        ∫ s in (0 : ℝ)..t, A.J ε ⇑(Phi (vclampC R (u s)) α) x) ∧
      (∀ i m α, ContinuousOn
        (fun p : ℝ × Rn d => iteratedFDeriv ℝ m (A.hat i ⇑(u p.1 α)) p.2)
        (Icc 0 T ×ˢ (A.ch i).target)) := by
  obtain ⟨hQL, hQB⟩ := lipschitz_comp_vclampC hR hL Phi hPhi
  set Bq : ℝ := ‖Phi 0‖ + L * R with hBq
  have hBq0 : 0 ≤ Bq := by positivity
  let φc : Fin N → C(M, ℝ) := fun α => ⟨φ α, continuous_of_smooth A (hφ α)⟩
  obtain ⟨u, huc, hu0, hQc, hu', hH', hftc, hrep, hHb⟩ :=
    exists_sol_clm (vJclm A ε hε) (fun v => Phi (vclampC R v)) _ hQL _ hQB φc T hT
  set H : ℝ → Fin N → C(M, ℝ) := fun t => ∫ s in (0 : ℝ)..t, Phi (vclampC R (u s)) with hHdef
  have hcoe : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∀ α, ⇑(u t α) = φ α + A.J ε ⇑(H t α) := by
    intro t ht α
    rw [hrep t ht]
    rfl
  have hsm : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∀ α, A.Smooth ⇑(u t α) := by
    intro t ht α
    rw [hcoe t ht α]
    exact smooth_add A (hφ α) (J_smooth A hε _ (H t α).continuous)
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun t => (hH' t).continuousAt
  refine ⟨u, huc, fun α => by rw [hu0]; rfl, hsm, ?_, ?_, ?_, ?_⟩
  · -- the derivative of the energies
    intro t₀ ht₀ n
    have hU : Ioo (-1 : ℝ) (T + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds ht₀.1 ht₀.2
    have hb : ∀ t ∈ Ioo (-1 : ℝ) (T + 1),
        ‖H t‖ ≤ Bq * (T + 1) + Bq ∧ ‖Phi (vclampC R (u t))‖ ≤ Bq * (T + 1) + Bq := by
      intro t ht
      have hT1 : 0 ≤ Bq * (T + 1) := mul_nonneg hBq0 (by linarith)
      exact ⟨by linarith [hHb t ht], by linarith [hQB (u t)]⟩
    have h := hasDerivAt_venergy_J A hε φ hφ n H (fun t => Phi (vclampC R (u t))) t₀ _ hU
      (fun t _ => hH' t) _ hb
    have e1 : (fun α => φ α + A.J ε ⇑(H t₀ α)) = fun α => ⇑(u t₀ α) := by
      funext α
      rw [hcoe t₀ ht₀ α]
    rw [e1] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hU] with s hs
    show A.venergy n (fun α => ⇑(u s α)) = _
    congr 1
    funext α
    exact hcoe s hs α
  · -- the derivative of the curve
    intro t ht
    exact ⟨_, hu' t ht, fun α => vJclm_coe A ε hε _ α⟩
  · -- the integral equation, pointwise
    intro t ht α x
    have h1 := congrArg (fun f : Fin N → C(M, ℝ) => f α x) (hftc t ht)
    have h2 : (∫ s in (0 : ℝ)..t, vJclm A ε hε (Phi (vclampC R (u s)))) α x =
        ∫ s in (0 : ℝ)..t, A.J ε ⇑(Phi (vclampC R (u s)) α) x := by
      have hint : IntervalIntegrable (fun s => vJclm A ε hε (Phi (vclampC R (u s)))) volume 0 t :=
        ((vJclm A ε hε).continuous.comp hQc).intervalIntegrable 0 t
      exact (((ContinuousMap.evalCLM ℝ x).comp
        (ContinuousLinearMap.proj α)).intervalIntegral_comp_comm hint).symm
    rw [h2] at h1
    rw [h1]
    simp [φc]
  · -- joint continuity of the chart derivatives
    intro i m α
    refine (continuousOn_iteratedFDeriv_vJ A hε φ hφ H (Icc 0 T) hHc.continuousOn i m α).congr ?_
    intro p hp
    simp only
    rw [hcoe p.1 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ α]

end VSol

end RF

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
