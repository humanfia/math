import Mathlib
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.ParamIntegral

/-!
Adapted from session x0099, root branch x0099, commit 5fb5ede,
Submission/Lib/BR3GramDecay/GramPhase.lean. Developed in this LOT tree.

# The phase difference of two packets in the frozen phase class

For a phase whose `v`-gradient is `ζ (v, x - c v)`, the gradient of the difference of the phases
at two positions `X, X'` is `Δ (v) = ζ (v, X - c v) - ζ (v, X' - c v)`. Writing it as
`∫₀¹ ∂ₚζ (v, X' - c v + s (X - X')) (X - X') ds`, all of its derivatives in the rescaled packet
variable `z` (with `v = V + ρ z`) are `O(ρʲ |X - X'|)`, using only the frozen bounds on the
derivatives of `∂ₚζ`; and the definiteness of `∂ₚζ` gives `σ ⟪Δ, X - X'⟫ ≥ a₀ |X - X'|²`.
-/

open MeasureTheory Set
open scoped ContDiff Nat RealInnerProductSpace

namespace Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.GramPhase

/-- The plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The `p`-derivative of `ζ`, as a function of `(v, p)`. -/
noncomputable def pDeriv (ζ : E2 → E2 → E2) (r : E2 × E2) : E2 →L[ℝ] E2 := fderiv ℝ (ζ r.1) r.2

variable {ζ : E2 → E2 → E2}

theorem hasFDerivAt_slice (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2)) (v p : E2) :
    HasFDerivAt (ζ v) (pDeriv ζ (v, p)) p := by
  have hc : ContDiff ℝ ∞ (ζ v) := by
    have : ζ v = (fun q : E2 × E2 => ζ q.1 q.2) ∘ (fun p => (v, p)) := rfl
    rw [this]
    exact hζ.comp (contDiff_const.prodMk contDiff_id)
  exact ((hc.differentiable (by simp)) p).hasFDerivAt

/-- `pDeriv ζ` is the derivative of the uncurried map in the second variable. -/
theorem pDeriv_eq (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2)) (r : E2 × E2) :
    pDeriv ζ r = (fderiv ℝ (fun q : E2 × E2 => ζ q.1 q.2) r).comp
      (ContinuousLinearMap.inr ℝ E2 E2) := by
  have hin : HasFDerivAt (fun p : E2 => (r.1, p)) (ContinuousLinearMap.inr ℝ E2 E2) r.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) r.1 r.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) r.2)
  have hFd : HasFDerivAt (fun q : E2 × E2 => ζ q.1 q.2)
      (fderiv ℝ (fun q : E2 × E2 => ζ q.1 q.2) r) (r.1, r.2) :=
    ((hζ.differentiable (by simp)) r).hasFDerivAt
  have h : HasFDerivAt (fun p => ζ r.1 p)
      ((fderiv ℝ (fun q : E2 × E2 => ζ q.1 q.2) r).comp (ContinuousLinearMap.inr ℝ E2 E2))
      r.2 := hFd.comp r.2 hin
  exact h.fderiv

theorem contDiff_pDeriv (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2)) :
    ContDiff ℝ ∞ (pDeriv ζ) := by
  have : pDeriv ζ = fun r => (fderiv ℝ (fun q : E2 × E2 => ζ q.1 q.2) r).comp
      (ContinuousLinearMap.inr ℝ E2 E2) := funext (pDeriv_eq hζ)
  rw [this]
  exact (hζ.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

/-- The data of a packet pair: time anchor `c`, velocity center `V`, positions `X, X'` and
velocity scale `ρ`. The rescaled affine map `z ↦ (V + ρ z, X' - c (V + ρ z) + s (X - X'))`. -/
noncomputable def pathPoint (c ρ : ℝ) (V X X' : E2) (z : E2) (s : ℝ) : E2 × E2 :=
  (V + ρ • z, X' - c • (V + ρ • z) + s • (X - X'))

/-- The integrand of the difference representation. -/
noncomputable def diffIntegrand (ζ : E2 → E2 → E2) (c ρ : ℝ) (V X X' : E2) (q : E2 × ℝ) : E2 :=
  pDeriv ζ (pathPoint c ρ V X X' q.1 q.2) (X - X')

/-- The difference of the two phase gradients, in the rescaled variable. -/
noncomputable def gradDiff (ζ : E2 → E2 → E2) (c ρ : ℝ) (V X X' : E2) (z : E2) : E2 :=
  ζ (V + ρ • z) (X - c • (V + ρ • z)) - ζ (V + ρ • z) (X' - c • (V + ρ • z))

theorem contDiff_pathPoint (c ρ : ℝ) (V X X' : E2) :
    ContDiff ℝ ∞ (fun q : E2 × ℝ => pathPoint c ρ V X X' q.1 q.2) := by
  unfold pathPoint
  have h1 : ContDiff ℝ ∞ (fun q : E2 × ℝ => V + ρ • q.1) :=
    contDiff_const.add (contDiff_fst.const_smul ρ)
  refine h1.prodMk ?_
  exact (contDiff_const.sub (h1.const_smul c)).add (contDiff_snd.smul contDiff_const)

theorem contDiff_diffIntegrand (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    (c ρ : ℝ) (V X X' : E2) : ContDiff ℝ ∞ (diffIntegrand ζ c ρ V X X') := by
  unfold diffIntegrand
  exact ((contDiff_pDeriv hζ).comp (contDiff_pathPoint c ρ V X X')).clm_apply contDiff_const

theorem contDiff_gradDiff (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    (c ρ : ℝ) (V X X' : E2) : ContDiff ℝ ∞ (gradDiff ζ c ρ V X X') := by
  unfold gradDiff
  have hv : ContDiff ℝ ∞ (fun z : E2 => V + ρ • z) :=
    contDiff_const.add (contDiff_id.const_smul ρ)
  have h1 : ContDiff ℝ ∞ (fun z : E2 => ζ (V + ρ • z) (X - c • (V + ρ • z))) :=
    hζ.comp (hv.prodMk (contDiff_const.sub (hv.const_smul c)))
  have h2 : ContDiff ℝ ∞ (fun z : E2 => ζ (V + ρ • z) (X' - c • (V + ρ • z))) :=
    hζ.comp (hv.prodMk (contDiff_const.sub (hv.const_smul c)))
  exact h1.sub h2

/-- The difference of gradients as an integral over the segment between the positions. -/
theorem gradDiff_eq_integral (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2))
    (c ρ : ℝ) (V X X' z : E2) :
    gradDiff ζ c ρ V X X' z = ∫ s in (0 : ℝ)..1, diffIntegrand ζ c ρ V X X' (z, s) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => ζ (V + ρ • z) (X' - c • (V + ρ • z) + s • (X - X')))
      (diffIntegrand ζ c ρ V X X' (z, s)) s := by
    intro s _
    have hcurve : HasDerivAt (fun s : ℝ => X' - c • (V + ρ • z) + s • (X - X')) (X - X') s := by
      simpa using ((hasDerivAt_id s).smul_const (X - X')).const_add (X' - c • (V + ρ • z))
    exact (hasFDerivAt_slice hζ (V + ρ • z) (X' - c • (V + ρ • z) + s • (X - X'))).comp_hasDerivAt
      s hcurve
  have hcont : Continuous (fun s : ℝ => diffIntegrand ζ c ρ V X X' (z, s)) :=
    (contDiff_diffIntegrand hζ c ρ V X X').continuous.comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [gradDiff, one_smul, zero_smul, add_zero]
  congr 2
  abel

/-- Norm of the evaluation map at a vector, on operators of the plane. -/
theorem norm_apply_vec_le (d : E2) : ‖ContinuousLinearMap.apply ℝ E2 d‖ ≤ ‖d‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg d) fun L => by
    simpa [mul_comm] using L.le_opNorm d

/-- The linear part of the path. -/
noncomputable def pathLin (c ρ : ℝ) : E2 →L[ℝ] E2 × E2 :=
  (ρ • ContinuousLinearMap.id ℝ E2).prod (-(c * ρ) • ContinuousLinearMap.id ℝ E2)

theorem norm_pathLin_le {c ρ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hρ : 0 ≤ ρ) :
    ‖pathLin c ρ‖ ≤ ρ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hρ fun h => ?_
  simp only [pathLin, ContinuousLinearMap.prod_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.id_apply]
  rw [Prod.norm_def]
  apply max_le
  · rw [norm_smul, Real.norm_of_nonneg hρ]
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hc.1, abs_of_nonneg hρ]
    have : c * ρ * ‖h‖ ≤ 1 * ρ * ‖h‖ := by
      have := hc.2
      gcongr
    linarith

theorem pathPoint_eq (c ρ : ℝ) (V X X' : E2) (s : ℝ) (z : E2) :
    pathPoint c ρ V X X' z s = pathLin c ρ z + pathPoint c ρ V X X' 0 s := by
  simp only [pathPoint, pathLin, ContinuousLinearMap.prod_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.id_apply, smul_zero, add_zero, Prod.mk_add_mk]
  refine Prod.ext ?_ ?_
  · simp only; abel
  · simp only [smul_add, neg_smul, mul_smul, smul_sub]; abel

/-- Derivatives of the integrand in the rescaled variable. -/
theorem norm_iteratedFDeriv_diffIntegrand_le
    (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2)) {A : ℝ}
    (hA : ∀ (j : ℕ) (q : E2 × E2), ‖iteratedFDeriv ℝ j (pDeriv ζ) q‖ ≤ A ^ (j + 1) * (j ! : ℝ) ^ 3)
    {c ρ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hρ : 0 ≤ ρ) (V X X' : E2) (j : ℕ) (s : ℝ) (z : E2) :
    ‖iteratedFDeriv ℝ j (fun z => diffIntegrand ζ c ρ V X X' (z, s)) z‖ ≤
      ‖X - X'‖ * (A ^ (j + 1) * (j ! : ℝ) ^ 3) * ρ ^ j := by
  set q₀ := pathPoint c ρ V X X' 0 s
  have hfun : (fun z => diffIntegrand ζ c ρ V X X' (z, s)) =
      (ContinuousLinearMap.apply ℝ E2 (X - X')) ∘
        ((fun w => pDeriv ζ (w + q₀)) ∘ pathLin c ρ) := by
    ext z
    simp only [diffIntegrand, Function.comp_apply, ContinuousLinearMap.apply_apply]
    rw [pathPoint_eq c ρ V X X' s z]
  have hT : ContDiff ℝ ∞ (fun w => pDeriv ζ (w + q₀)) :=
    (contDiff_pDeriv hζ).comp (contDiff_id.add contDiff_const)
  have hTL : ContDiff ℝ ∞ ((fun w => pDeriv ζ (w + q₀)) ∘ pathLin c ρ) :=
    hT.comp (pathLin c ρ).contDiff
  rw [hfun]
  refine ((ContinuousLinearMap.apply ℝ E2 (X - X')).norm_iteratedFDeriv_comp_left
    hTL.contDiffAt (by exact_mod_cast le_top)).trans ?_
  rw [(pathLin c ρ).iteratedFDeriv_comp_right hT z (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right']
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j (pDeriv ζ) (pathLin c ρ z + q₀)) (fun _ : Fin j => pathLin c ρ)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ‖pathLin c ρ‖ ^ j ≤ ρ ^ j :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_pathLin_le hc hρ) j
  have hApos : 0 ≤ A ^ (j + 1) * (j ! : ℝ) ^ 3 := (norm_nonneg _).trans (hA j 0)
  calc ‖ContinuousLinearMap.apply ℝ E2 (X - X')‖ *
        ‖(iteratedFDeriv ℝ j (pDeriv ζ) (pathLin c ρ z + q₀)).compContinuousLinearMap
          fun _ => pathLin c ρ‖
      ≤ ‖X - X'‖ * (‖iteratedFDeriv ℝ j (pDeriv ζ) (pathLin c ρ z + q₀)‖ *
          ‖pathLin c ρ‖ ^ j) :=
        mul_le_mul (norm_apply_vec_le _) h1 (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖X - X'‖ * ((A ^ (j + 1) * (j ! : ℝ) ^ 3) * ρ ^ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hA j _) h2 (pow_nonneg (norm_nonneg _) _) hApos)
          (norm_nonneg _)
    _ = ‖X - X'‖ * (A ^ (j + 1) * (j ! : ℝ) ^ 3) * ρ ^ j := by ring

/-- **Derivative bounds for the difference of gradients.** -/
theorem norm_iteratedFDeriv_gradDiff_le
    (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2)) {A : ℝ}
    (hA : ∀ (j : ℕ) (q : E2 × E2), ‖iteratedFDeriv ℝ j (pDeriv ζ) q‖ ≤ A ^ (j + 1) * (j ! : ℝ) ^ 3)
    {c ρ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hρ : 0 ≤ ρ) (V X X' : E2) (j : ℕ) (z : E2) :
    ‖iteratedFDeriv ℝ j (gradDiff ζ c ρ V X X') z‖ ≤
      ‖X - X'‖ * (A ^ (j + 1) * (j ! : ℝ) ^ 3) * ρ ^ j := by
  have hfun : gradDiff ζ c ρ V X X' =
      fun z => ∫ s in (0 : ℝ)..1, diffIntegrand ζ c ρ V X X' (z, s) :=
    funext (gradDiff_eq_integral hζ c ρ V X X')
  rw [hfun]
  exact ParamIntegral.norm_iteratedFDeriv_intervalIntegral_le j (diffIntegrand ζ c ρ V X X')
    (contDiff_diffIntegrand hζ c ρ V X X') _
    (fun y s _ => norm_iteratedFDeriv_diffIntegrand_le hζ hA hc hρ V X X' j s y) z

/-- **Definiteness of the difference of gradients.** -/
theorem inner_gradDiff_ge (hζ : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2)) {a₀ σ : ℝ}
    (hdef : ∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫)
    (c ρ : ℝ) (V X X' z : E2) :
    a₀ * ‖X - X'‖ ^ 2 ≤ σ * ⟪gradDiff ζ c ρ V X X' z, X - X'⟫ := by
  have hcont : Continuous (fun s : ℝ => diffIntegrand ζ c ρ V X X' (z, s)) :=
    (contDiff_diffIntegrand hζ c ρ V X X').continuous.comp (continuous_const.prodMk continuous_id)
  have hint := hcont.intervalIntegrable (μ := volume) 0 1
  rw [gradDiff_eq_integral hζ c ρ V X X' z]
  have hcomm := ((σ • (innerSL ℝ (X - X'))) : E2 →L[ℝ] ℝ).intervalIntegral_comp_comm hint
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    smul_eq_mul] at hcomm
  rw [real_inner_comm, ← hcomm]
  have hint2 : IntervalIntegrable
      (fun s => σ * ⟪X - X', diffIntegrand ζ c ρ V X X' (z, s)⟫) volume 0 1 :=
    (continuous_const.mul (continuous_const.inner hcont)).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (intervalIntegrable_const (c := a₀ * ‖X - X'‖ ^ 2)) hint2 (fun s _ => by
      rw [real_inner_comm]
      exact hdef _ _ _)
  simpa using hmono

end Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.GramPhase
