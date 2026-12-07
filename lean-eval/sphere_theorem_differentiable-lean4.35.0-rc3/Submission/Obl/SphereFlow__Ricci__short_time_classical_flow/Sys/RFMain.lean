import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.RFOp

/-!
# Regularized family: construction and uniform estimates (dimension `d`, `N` unknowns)

Vector version of o071's `An/RegFamily.lean`. The two estimates of layer B1 (`energy_ineq`,
`l2_diff`) enter only as hypotheses (`hEI`, `hL2`), so that this file does not depend on their
proofs; `Sys/RegFamily.lean` instantiates them.

* `vsobolev0`: `|u α x| ≤ CS √(venergy (n₀ d) u)` (from `sup_deriv_le_energy` with `j = 0`);
* `vper_eps`: for a fixed scale `ε ∈ (0,1]`, the solution of `∂ₜ u = Gr P ε u`, `u 0 = φ`, on
  `[0, T]` (from `exists_vsol` with the nonlinearity `PhiJ` and the clamp radius `R`), with the
  energy of order `n₀ d` controlled by a barrier, so that the clamp is inactive;
* `venergy_all`: energies of every order bounded uniformly in the scale (induction on the order:
  below `n₀ d` by monotonicity, above by the barrier/Gronwall argument, the energy inequality
  being linear in the top energy);
* `vl2_all`: the `L²` Cauchy estimate (barrier with the `L²` difference inequality);
* `reg_family_of`: the regularized family, for given `hEI`, `hL2`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

namespace RF

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)
  {N : ℕ}

theorem venergy_nonneg' (k : ℕ) (u : Fin N → M → ℝ) : 0 ≤ A.venergy k u :=
  Finset.sum_nonneg fun α _ => energy_nonneg A k (u α)

/-- Sobolev embedding in sup norm for tuples, from `sup_deriv_le_energy` with `j = 0`. -/
theorem vsobolev0 (hd : 0 < d) : ∃ CS : ℝ, 0 ≤ CS ∧ ∀ u : Fin N → M → ℝ,
    (∀ β, A.Smooth (u β)) → ∀ α x, |u α x| ≤ CS * Real.sqrt (A.venergy (n₀ d) u) := by
  obtain ⟨C, hC⟩ := sup_deriv_le_energy A hd 0
  refine ⟨|C|, abs_nonneg _, fun u hu α x => ?_⟩
  obtain ⟨i, hi⟩ := exists_mem_tsupport A x
  have h := hC (u α) (hu α) i x hi
  rw [norm_iteratedFDeriv_zero, hat_ch A (A.σ_supp i hi), Real.norm_eq_abs] at h
  have hdn : 0 + d ≤ n₀ d := by unfold n₀; omega
  have h2 : A.energy (0 + d) (u α) ≤ A.venergy (n₀ d) u :=
    (energy_mono A hdn (u α) (hu α)).trans (B1.energy_le_sum A (n₀ d) u α)
  calc |u α x| ≤ C * Real.sqrt (A.energy (0 + d) (u α)) := h
    _ ≤ |C| * Real.sqrt (A.energy (0 + d) (u α)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
    _ ≤ |C| * Real.sqrt (A.venergy (n₀ d) u) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (abs_nonneg C)

/-- For a fixed scale `ε ∈ (0,1]`: the solution of the regularized system on `[0, T]`, with the
energy of order `n₀ d` controlled by the barrier (so that the clamp is inactive). -/
theorem vper_eps (P : QOp A N) (hP : P.Compatible) (φ : Fin N → M → ℝ)
    (hφ : ∀ α, A.Smooth (φ α)) (C₀ : ℝ → ℝ) (hC₀m : Monotone C₀)
    (hC₀ : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ u : Fin N → M → ℝ, (∀ α, A.Smooth (u α)) →
      A.vdenergy (n₀ d) u (A.Gr P ε u) ≤ C₀ (A.venergy (n₀ d) u) * (1 + A.venergy (n₀ d) u))
    (CS : ℝ) (hCS0 : 0 ≤ CS)
    (hCS : ∀ u : Fin N → M → ℝ, (∀ β, A.Smooth (u β)) → ∀ α x,
      |u α x| ≤ CS * Real.sqrt (A.venergy (n₀ d) u))
    {T c R : ℝ} (hT : 0 ≤ T) (hc0 : 0 < c) (hc : C₀ (2 * A.venergy (n₀ d) φ + 1) < c)
    (hexp : Real.exp (c * T) ≤ 2) (hR : CS * Real.sqrt (2 * A.venergy (n₀ d) φ + 1) < R)
    (ε : ℝ) : ∃ u : ℝ → Fin N → C(M, ℝ), ε ∈ Ioc (0 : ℝ) 1 →
      (Continuous u ∧ (∀ α, ⇑(u 0 α) = φ α) ∧
      (∀ t ∈ Icc 0 T, ∀ α, A.Smooth ⇑(u t α)) ∧
      (∀ t ∈ Icc 0 T, A.venergy (n₀ d) (fun α => ⇑(u t α)) ≤ 2 * A.venergy (n₀ d) φ + 1) ∧
      (∀ t ∈ Icc 0 T, ∀ n : ℕ, HasDerivAt (fun s => A.venergy n (fun α => ⇑(u s α)))
        (A.vdenergy n (fun α => ⇑(u t α)) (A.Gr P ε (fun α => ⇑(u t α)))) t) ∧
      (∀ t ∈ Icc 0 T, ∃ v : Fin N → C(M, ℝ), HasDerivAt u v t ∧
        ∀ α, ⇑(v α) = A.Gr P ε (fun β => ⇑(u t β)) α) ∧
      (∀ t ∈ Icc 0 T, ∀ α x,
        u t α x = φ α x + ∫ s in (0 : ℝ)..t, A.Gr P ε (fun β => ⇑(u s β)) α x) ∧
      (∀ i m α, ContinuousOn
        (fun p : ℝ × Rn d => iteratedFDeriv ℝ m (A.hat i ⇑(u p.1 α)) p.2)
        (Icc 0 T ×ˢ (A.ch i).target))) := by
  by_cases hε : ε ∈ Ioc (0 : ℝ) 1
  swap
  · exact ⟨fun _ => 0, fun h => absurd h hε⟩
  obtain ⟨hε0, hε1⟩ := hε
  have he0 : 0 ≤ A.venergy (n₀ d) φ := venergy_nonneg' A _ φ
  have hB₀0 : 0 ≤ 2 * A.venergy (n₀ d) φ + 1 := by linarith
  have hR0 : 0 ≤ R := le_trans (by positivity) hR.le
  obtain ⟨L, hL0, hL⟩ := PhiJ_lipschitz A P hP hε0 R
  obtain ⟨u, huc, hu0, hsm, hder, hv, hint, hjc⟩ :=
    exists_vsol A hε0 (PhiJ A P hP hε0) hR0 hL0 hL φ hφ hT
  refine ⟨u, fun _ => ?_⟩
  have hIcc : ∀ t ∈ Icc 0 T, t ∈ Ioo (-1 : ℝ) (T + 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the clamp is inactive under the energy bound
  have hclamp : ∀ t ∈ Ioo (-1 : ℝ) (T + 1),
      A.venergy (n₀ d) (fun α => ⇑(u t α)) ≤ 2 * A.venergy (n₀ d) φ + 1 →
      vclampC R (u t) = u t := by
    intro t ht hE
    apply vclampC_eq
    have h1 : CS * Real.sqrt (A.venergy (n₀ d) (fun α => ⇑(u t α))) ≤
        CS * Real.sqrt (2 * A.venergy (n₀ d) φ + 1) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) hCS0
    have h2 : ‖u t‖ ≤ CS * Real.sqrt (2 * A.venergy (n₀ d) φ + 1) :=
      vnorm_le (by positivity) _ fun α x =>
        (hCS (fun α => ⇑(u t α)) (hsm t ht) α x).trans h1
    linarith
  -- the barrier for the energy of order `n₀ d`
  have hbar : ∀ t ∈ Icc 0 T, A.venergy (n₀ d) (fun α => ⇑(u t α)) ≤
      (1 + A.venergy (n₀ d) φ) * Real.exp (c * t) - 1 := by
    refine Submission.Obl.SphereFlow__SurfaceParabolic__short_time.RF.barrier_le
      (f := fun s => A.venergy (n₀ d) (fun α => ⇑(u s α)))
      (f' := fun s => A.vdenergy (n₀ d) (fun α => ⇑(u s α))
        (fun α => A.J ε ⇑(PhiJ A P hP hε0 (vclampC R (u s)) α)))
      (fun t ht => hder t (hIcc t ht) (n₀ d)) (le_of_eq ?_) ?_
    · show A.venergy (n₀ d) (fun α => ⇑(u 0 α)) = A.venergy (n₀ d) φ
      rw [show (fun α => ⇑(u 0 α)) = φ from funext hu0]
    · intro t ht heq
      have htI : t ∈ Ioo (-1 : ℝ) (T + 1) := hIcc t (Ico_subset_Icc_self ht)
      have hct : c * t ≤ c * T := mul_le_mul_of_nonneg_left ht.2.le hc0.le
      have hexpt : Real.exp (c * t) ≤ 2 := (Real.exp_le_exp.2 hct).trans hexp
      have heq' : A.venergy (n₀ d) (fun α => ⇑(u t α)) =
          (1 + A.venergy (n₀ d) φ) * Real.exp (c * t) - 1 := heq
      have hE : A.venergy (n₀ d) (fun α => ⇑(u t α)) ≤ 2 * A.venergy (n₀ d) φ + 1 := by
        rw [heq']
        nlinarith
      show A.vdenergy (n₀ d) (fun α => ⇑(u t α))
          (fun α => A.J ε ⇑(PhiJ A P hP hε0 (vclampC R (u t)) α)) <
        c * (1 + A.venergy (n₀ d) (fun α => ⇑(u t α)))
      rw [hclamp t htI hE]
      have h1 := hC₀ hε0 hε1 _ (hsm t htI)
      have h2 : C₀ (A.venergy (n₀ d) (fun α => ⇑(u t α))) ≤
          C₀ (2 * A.venergy (n₀ d) φ + 1) := hC₀m hE
      have h3 : 0 < 1 + A.venergy (n₀ d) (fun α => ⇑(u t α)) := by
        linarith [venergy_nonneg' A (n₀ d) (fun α => ⇑(u t α))]
      calc A.vdenergy (n₀ d) (fun α => ⇑(u t α)) (A.Gr P ε (fun α => ⇑(u t α)))
          ≤ C₀ (A.venergy (n₀ d) (fun α => ⇑(u t α))) *
              (1 + A.venergy (n₀ d) (fun α => ⇑(u t α))) := h1
        _ ≤ C₀ (2 * A.venergy (n₀ d) φ + 1) * (1 + A.venergy (n₀ d) (fun α => ⇑(u t α))) :=
            mul_le_mul_of_nonneg_right h2 h3.le
        _ < c * (1 + A.venergy (n₀ d) (fun α => ⇑(u t α))) := mul_lt_mul_of_pos_right hc h3
  have hE : ∀ t ∈ Icc 0 T, A.venergy (n₀ d) (fun α => ⇑(u t α)) ≤
      2 * A.venergy (n₀ d) φ + 1 := by
    intro t ht
    have hct : c * t ≤ c * T := mul_le_mul_of_nonneg_left ht.2 hc0.le
    have hexpt : Real.exp (c * t) ≤ 2 := (Real.exp_le_exp.2 hct).trans hexp
    have := hbar t ht
    nlinarith
  have hcl : ∀ t ∈ Icc 0 T, vclampC R (u t) = u t := fun t ht =>
    hclamp t (hIcc t ht) (hE t ht)
  refine ⟨huc, hu0, fun t ht => hsm t (hIcc t ht), hE, ?_, ?_, ?_, hjc⟩
  · intro t ht n
    have h := hder t (hIcc t ht) n
    rw [hcl t ht] at h
    exact h
  · intro t ht
    obtain ⟨v, hv1, hv2⟩ := hv t (hIcc t ht)
    refine ⟨v, hv1, fun α => ?_⟩
    rw [hv2 α, hcl t ht]
    rfl
  · intro t ht α x
    rw [hint t (hIcc t ht) α x]
    have hEq : EqOn (fun s => A.J ε ⇑(PhiJ A P hP hε0 (vclampC R (u s)) α) x)
        (fun s => A.Gr P ε (fun β => ⇑(u s β)) α x) (uIcc 0 t) := by
      intro s hs
      have hs' : s ∈ Icc 0 T := by
        rw [uIcc_of_le ht.1] at hs
        exact ⟨hs.1, hs.2.trans ht.2⟩
      simp only [hcl s hs']
      rfl
    rw [intervalIntegral.integral_congr hEq]

/-- The energies of every order are bounded, uniformly in the scale, by induction on the order. -/
theorem venergy_all (P : QOp A N) (φ : Fin N → M → ℝ) {T : ℝ}
    (hEI : ∀ n, n₀ d ≤ n → ∃ C : ℝ → ℝ, Monotone C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ u : Fin N → M → ℝ, (∀ α, A.Smooth (u α)) →
      A.vdenergy n u (A.Gr P ε u) ≤ C (A.venergy (max (n - 1) (n₀ d)) u) * (1 + A.venergy n u))
    (u : ℝ → ℝ → Fin N → C(M, ℝ)) (B₀ : ℝ)
    (hu0 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ α, ⇑(u ε 0 α) = φ α)
    (hsm : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ α, A.Smooth ⇑(u ε t α))
    (hE0 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, A.venergy (n₀ d) (fun α => ⇑(u ε t α)) ≤ B₀)
    (hder : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ n : ℕ,
      HasDerivAt (fun s => A.venergy n (fun α => ⇑(u ε s α)))
        (A.vdenergy n (fun α => ⇑(u ε t α)) (A.Gr P ε (fun α => ⇑(u ε t α)))) t) :
    ∀ n : ℕ, ∃ B : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      A.venergy n (fun α => ⇑(u ε t α)) ≤ B := by
  intro n
  induction n with
  | zero =>
    exact ⟨B₀, fun ε hε t ht =>
      (B1.venergy_le_of_mono A (Nat.zero_le _) (hsm ε hε t ht)).trans (hE0 ε hε t ht)⟩
  | succ n ih =>
    by_cases hn : n + 1 ≤ n₀ d
    · exact ⟨B₀, fun ε hε t ht =>
        (B1.venergy_le_of_mono A hn (hsm ε hε t ht)).trans (hE0 ε hε t ht)⟩
    · have hn' : n₀ d < n + 1 := not_le.1 hn
      obtain ⟨B', hB'⟩ := ih
      obtain ⟨C₁, hC₁m, hC₁⟩ := hEI (n + 1) hn'.le
      have hmax : max (n + 1 - 1) (n₀ d) = n := by
        rw [Nat.add_sub_cancel]
        exact max_eq_left (by omega)
      rw [hmax] at hC₁
      have hc : 0 < max (C₁ B') 0 + 1 := by positivity
      refine ⟨(1 + A.venergy (n + 1) φ) * Real.exp ((max (C₁ B') 0 + 1) * T),
        fun ε hε t ht => ?_⟩
      have hb := Submission.Obl.SphereFlow__SurfaceParabolic__short_time.RF.barrier_le
        (f := fun s => A.venergy (n + 1) (fun α => ⇑(u ε s α)))
        (f' := fun s => A.vdenergy (n + 1) (fun α => ⇑(u ε s α))
          (A.Gr P ε (fun α => ⇑(u ε s α))))
        (T := T) (a := 1) (b := A.venergy (n + 1) φ) (c := max (C₁ B') 0 + 1)
        (fun s hs => hder ε hε s hs (n + 1)) ?_ ?_ t ht
      · have hct : (max (C₁ B') 0 + 1) * t ≤ (max (C₁ B') 0 + 1) * T :=
          mul_le_mul_of_nonneg_left ht.2 hc.le
        have hexpt := Real.exp_le_exp.2 hct
        have hb0 : 0 ≤ 1 + A.venergy (n + 1) φ := by linarith [venergy_nonneg' A (n + 1) φ]
        have := mul_le_mul_of_nonneg_left hexpt hb0
        have hb' : A.venergy (n + 1) (fun α => ⇑(u ε t α)) ≤
            (1 + A.venergy (n + 1) φ) * Real.exp ((max (C₁ B') 0 + 1) * t) - 1 := hb
        linarith
      · show A.venergy (n + 1) (fun α => ⇑(u ε 0 α)) ≤ A.venergy (n + 1) φ
        rw [show (fun α => ⇑(u ε 0 α)) = φ from funext (hu0 ε hε)]
      · intro s hs _
        have hsI : s ∈ Icc 0 T := Ico_subset_Icc_self hs
        have h1 := hC₁ hε.1 hε.2 _ (hsm ε hε s hsI)
        have h2 : C₁ (A.venergy n (fun α => ⇑(u ε s α))) ≤ C₁ B' := hC₁m (hB' ε hε s hsI)
        have h3 : 0 < 1 + A.venergy (n + 1) (fun α => ⇑(u ε s α)) := by
          linarith [venergy_nonneg' A (n + 1) (fun α => ⇑(u ε s α))]
        show A.vdenergy (n + 1) (fun α => ⇑(u ε s α)) (A.Gr P ε (fun α => ⇑(u ε s α))) <
          (max (C₁ B') 0 + 1) * (1 + A.venergy (n + 1) (fun α => ⇑(u ε s α)))
        calc A.vdenergy (n + 1) (fun α => ⇑(u ε s α)) (A.Gr P ε (fun α => ⇑(u ε s α)))
            ≤ C₁ (A.venergy n (fun α => ⇑(u ε s α))) *
                (1 + A.venergy (n + 1) (fun α => ⇑(u ε s α))) := h1
          _ ≤ max (C₁ B') 0 * (1 + A.venergy (n + 1) (fun α => ⇑(u ε s α))) :=
              mul_le_mul_of_nonneg_right (h2.trans (le_max_left _ _)) h3.le
          _ < (max (C₁ B') 0 + 1) * (1 + A.venergy (n + 1) (fun α => ⇑(u ε s α))) := by
              nlinarith

/-- The `L²` Cauchy estimate. -/
theorem vl2_all (P : QOp A N) (φ : Fin N → M → ℝ) {T : ℝ}
    (hL2 : ∃ C : ℝ → ℝ, Monotone C ∧ ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∀ u v : Fin N → M → ℝ, (∀ α, A.Smooth (u α)) → (∀ α, A.Smooth (v α)) →
      2 * ∑ α, A.integral ((u α - v α) * (A.Gr P ε u α - A.Gr P δ v α)) ≤
        C (max (A.venergy (n₀ d) u) (A.venergy (n₀ d) v)) *
          (∑ α, A.integral ((u α - v α) ^ 2) + ε + δ))
    (u : ℝ → ℝ → Fin N → C(M, ℝ)) (B₀ : ℝ)
    (hu0 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ α, ⇑(u ε 0 α) = φ α)
    (hsm : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ α, A.Smooth ⇑(u ε t α))
    (hE0 : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, A.venergy (n₀ d) (fun α => ⇑(u ε t α)) ≤ B₀)
    (hv : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∃ v : Fin N → C(M, ℝ),
      HasDerivAt (u ε) v t ∧ ∀ α, ⇑(v α) = A.Gr P ε (fun β => ⇑(u ε t β)) α) :
    ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      ∑ α, A.integral ((⇑(u ε t α) - ⇑(u δ t α)) ^ 2) ≤ C * (ε + δ) := by
  obtain ⟨CL, hCLm, hCL⟩ := hL2
  have hc : 0 < max (CL B₀) 0 + 1 := by positivity
  refine ⟨Real.exp ((max (CL B₀) 0 + 1) * T), fun ε hε δ hδ t ht => ?_⟩
  have hD : ∀ s ∈ Icc 0 T,
      HasDerivAt (fun s => ∑ α, A.integral ((⇑(u ε s α) - ⇑(u δ s α)) ^ 2))
        (2 * ∑ α, A.integral ((⇑(u ε s α) - ⇑(u δ s α)) *
          (A.Gr P ε (fun β => ⇑(u ε s β)) α - A.Gr P δ (fun β => ⇑(u δ s β)) α))) s := by
    intro s hs
    obtain ⟨v₁, hv₁, hv₁e⟩ := hv ε hε s hs
    obtain ⟨v₂, hv₂, hv₂e⟩ := hv δ hδ s hs
    have h := hasDerivAt_vintegral_sq A (u ε) (u δ) v₁ v₂ s hv₁ hv₂
    simp only [hv₁e, hv₂e] at h
    exact h
  have hI0 : A.integral (0 : M → ℝ) = 0 := by
    have h := integral_smul A (0 : ℝ) (0 : M → ℝ)
    rwa [zero_smul, zero_mul] at h
  have hDnn : ∀ s, 0 ≤ ∑ α, A.integral ((⇑(u ε s α) - ⇑(u δ s α)) ^ 2) := fun s =>
    Finset.sum_nonneg fun α _ =>
      integral_nonneg A _ (fun x => by simp only [Pi.pow_apply]; positivity)
  have hb := Submission.Obl.SphereFlow__SurfaceParabolic__short_time.RF.barrier_le hD
    (a := ε + δ) (b := 0) (c := max (CL B₀) 0 + 1) ?_ ?_ t ht
  · have hct : (max (CL B₀) 0 + 1) * t ≤ (max (CL B₀) 0 + 1) * T :=
      mul_le_mul_of_nonneg_left ht.2 hc.le
    have hexpt := Real.exp_le_exp.2 hct
    have hεδ : 0 < ε + δ := add_pos hε.1 hδ.1
    have := mul_le_mul_of_nonneg_left hexpt hεδ.le
    have hb' : ∑ α, A.integral ((⇑(u ε t α) - ⇑(u δ t α)) ^ 2) ≤
        (ε + δ + 0) * Real.exp ((max (CL B₀) 0 + 1) * t) - (ε + δ) := hb
    nlinarith
  · -- the initial value
    show ∑ α, A.integral ((⇑(u ε 0 α) - ⇑(u δ 0 α)) ^ 2) ≤ 0
    have h0 : ∀ α, (⇑(u ε 0 α) - ⇑(u δ 0 α)) ^ 2 = (0 : M → ℝ) := by
      intro α
      rw [hu0 ε hε α, hu0 δ hδ α, sub_self]
      funext x
      simp
    simp only [h0, hI0, Finset.sum_const_zero, le_refl]
  · intro s hs _
    have hsI : s ∈ Icc 0 T := Ico_subset_Icc_self hs
    have h1 := hCL hε.1 hε.2 hδ.1 hδ.2 (fun α => ⇑(u ε s α)) (fun α => ⇑(u δ s α))
      (hsm ε hε s hsI) (hsm δ hδ s hsI)
    have h2 : CL (max (A.venergy (n₀ d) (fun α => ⇑(u ε s α)))
        (A.venergy (n₀ d) (fun α => ⇑(u δ s α)))) ≤ CL B₀ :=
      hCLm (max_le (hE0 ε hε s hsI) (hE0 δ hδ s hsI))
    have h3 : 0 < ∑ α, A.integral ((⇑(u ε s α) - ⇑(u δ s α)) ^ 2) + ε + δ := by
      linarith [hDnn s, hε.1, hδ.1]
    show 2 * ∑ α, A.integral ((⇑(u ε s α) - ⇑(u δ s α)) *
          (A.Gr P ε (fun β => ⇑(u ε s β)) α - A.Gr P δ (fun β => ⇑(u δ s β)) α)) <
        (max (CL B₀) 0 + 1) * (ε + δ + ∑ α, A.integral ((⇑(u ε s α) - ⇑(u δ s α)) ^ 2))
    calc 2 * ∑ α, A.integral ((⇑(u ε s α) - ⇑(u δ s α)) *
          (A.Gr P ε (fun β => ⇑(u ε s β)) α - A.Gr P δ (fun β => ⇑(u δ s β)) α))
        ≤ CL (max (A.venergy (n₀ d) (fun α => ⇑(u ε s α)))
            (A.venergy (n₀ d) (fun α => ⇑(u δ s α)))) *
          (∑ α, A.integral ((⇑(u ε s α) - ⇑(u δ s α)) ^ 2) + ε + δ) := h1
      _ ≤ max (CL B₀) 0 * (∑ α, A.integral ((⇑(u ε s α) - ⇑(u δ s α)) ^ 2) + ε + δ) :=
          mul_le_mul_of_nonneg_right (h2.trans (le_max_left _ _)) h3.le
      _ < (max (CL B₀) 0 + 1) *
          (ε + δ + ∑ α, A.integral ((⇑(u ε s α) - ⇑(u δ s α)) ^ 2)) := by
          nlinarith

/-- **The regularized family**, for given energy and `L²` difference inequalities (`hEI`, `hL2`:
the statements of `energy_ineq` and `l2_diff`). -/
theorem reg_family_of (hd : 0 < d) (P : QOp A N) (hP : P.Compatible) (φ : Fin N → M → ℝ)
    (hφ : ∀ α, A.Smooth (φ α))
    (hEI : ∀ n, n₀ d ≤ n → ∃ C : ℝ → ℝ, Monotone C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ u : Fin N → M → ℝ, (∀ α, A.Smooth (u α)) →
      A.vdenergy n u (A.Gr P ε u) ≤ C (A.venergy (max (n - 1) (n₀ d)) u) * (1 + A.venergy n u))
    (hL2 : ∃ C : ℝ → ℝ, Monotone C ∧ ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∀ u v : Fin N → M → ℝ, (∀ α, A.Smooth (u α)) → (∀ α, A.Smooth (v α)) →
      2 * ∑ α, A.integral ((u α - v α) * (A.Gr P ε u α - A.Gr P δ v α)) ≤
        C (max (A.venergy (n₀ d) u) (A.venergy (n₀ d) v)) *
          (∑ α, A.integral ((u α - v α) ^ 2) + ε + δ)) :
    ∃ T₀ > (0 : ℝ), ∃ W : ℝ → ℝ → Fin N → M → ℝ,
      (∀ ε, W ε 0 = φ) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, ∀ α, A.Smooth (W ε t α) ∧ Continuous (W ε t α)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, ∀ α x,
        W ε t α x = φ α x + ∫ s in (0 : ℝ)..t, A.Gr P ε (W ε s) α x) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, ∀ α,
        TendstoUniformly (fun s => W ε s α) (W ε t α) (𝓝[Icc 0 T₀] t)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ i α, ∀ m : ℕ, ContinuousOn
        (fun p : ℝ × Rn d => iteratedFDeriv ℝ m (A.hat i (W ε p.1 α)) p.2)
        (Icc 0 T₀ ×ˢ (A.ch i).target)) ∧
      (∀ n : ℕ, ∃ B : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, A.venergy n (W ε t) ≤ B) ∧
      (∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀,
        ∑ α, A.integral ((W ε t α - W δ t α) ^ 2) ≤ C * (ε + δ)) := by
  classical
  -- constants, independent of the scale
  obtain ⟨C₀, hC₀m, hC₀'⟩ := hEI (n₀ d) le_rfl
  have hmax : max (n₀ d - 1) (n₀ d) = n₀ d := max_eq_right (Nat.sub_le _ _)
  rw [hmax] at hC₀'
  obtain ⟨CS, hCS0, hCS⟩ := vsobolev0 A (N := N) hd
  have he₀ : 0 ≤ A.venergy (n₀ d) φ := venergy_nonneg' A _ φ
  have hc₀ : 0 < max (C₀ (2 * A.venergy (n₀ d) φ + 1)) 0 + 1 := by positivity
  have hc₀lt : C₀ (2 * A.venergy (n₀ d) φ + 1) <
      max (C₀ (2 * A.venergy (n₀ d) φ + 1)) 0 + 1 := by
    linarith [le_max_left (C₀ (2 * A.venergy (n₀ d) φ + 1)) 0]
  obtain ⟨T₀, hT₀def⟩ : ∃ T₀ : ℝ,
      T₀ = Real.log 2 / (max (C₀ (2 * A.venergy (n₀ d) φ + 1)) 0 + 1) := ⟨_, rfl⟩
  have hT₀ : 0 < T₀ := by
    rw [hT₀def]
    exact div_pos (Real.log_pos one_lt_two) hc₀
  have hexp : Real.exp ((max (C₀ (2 * A.venergy (n₀ d) φ + 1)) 0 + 1) * T₀) ≤ 2 := by
    rw [hT₀def, mul_div_cancel₀ _ hc₀.ne', Real.exp_log two_pos]
  have hR : CS * Real.sqrt (2 * A.venergy (n₀ d) φ + 1) <
      CS * Real.sqrt (2 * A.venergy (n₀ d) φ + 1) + 1 := by linarith
  -- the solutions, for every scale
  choose u hu using vper_eps A P hP φ hφ C₀ hC₀m hC₀' CS hCS0 hCS hT₀.le hc₀ hc₀lt hexp hR
  have hW : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t,
      (if ε ∈ Ioc (0 : ℝ) 1 then (fun α => ⇑(u ε t α)) else φ) = fun α => ⇑(u ε t α) :=
    fun ε hε t => ite_eq_left hε
  refine ⟨T₀, hT₀, fun ε t => if ε ∈ Ioc (0 : ℝ) 1 then (fun α => ⇑(u ε t α)) else φ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- initial value
    intro ε
    show (if ε ∈ Ioc (0 : ℝ) 1 then (fun α => ⇑(u ε 0 α)) else φ) = φ
    by_cases hε : ε ∈ Ioc (0 : ℝ) 1
    · rw [ite_eq_left hε]
      exact funext (hu ε hε).2.1
    · rw [ite_eq_right hε]
  · -- smoothness and continuity
    intro ε hε t ht α
    simp only [hW ε hε]
    exact ⟨(hu ε hε).2.2.1 t ht α, (u ε t α).continuous⟩
  · -- the integral equation
    intro ε hε t ht α x
    simp only [hW ε hε]
    exact (hu ε hε).2.2.2.2.2.2.1 t ht α x
  · -- uniform continuity in time
    intro ε hε t _ α
    simp only [hW ε hε]
    have hc : Continuous fun s => u ε s α := (continuous_apply α).comp (hu ε hε).1
    exact ContinuousMap.tendsto_iff_tendstoUniformly.1
      ((hc.tendsto t).mono_left nhdsWithin_le_nhds)
  · -- joint continuity of the chart derivatives
    intro ε hε i α m
    simp only [hW ε hε]
    exact (hu ε hε).2.2.2.2.2.2.2 i m α
  · -- the energies
    intro n
    obtain ⟨B, hB⟩ := venergy_all A P φ hEI u (2 * A.venergy (n₀ d) φ + 1)
      (fun ε hε => (hu ε hε).2.1) (fun ε hε => (hu ε hε).2.2.1)
      (fun ε hε => (hu ε hε).2.2.2.1) (fun ε hε => (hu ε hε).2.2.2.2.1) n
    refine ⟨B, fun ε hε t ht => ?_⟩
    simp only [hW ε hε]
    exact hB ε hε t ht
  · -- the `L²` estimate
    obtain ⟨C, hC⟩ := vl2_all A P φ hL2 u (2 * A.venergy (n₀ d) φ + 1)
      (fun ε hε => (hu ε hε).2.1) (fun ε hε => (hu ε hε).2.2.1)
      (fun ε hε => (hu ε hε).2.2.2.1) (fun ε hε => (hu ε hε).2.2.2.2.2.1)
    refine ⟨C, fun ε hε δ hδ t ht => ?_⟩
    simp only [hW ε hε, hW δ hδ]
    exact hC ε hε δ hδ t ht

end RF

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
