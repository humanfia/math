import Mathlib
import Submission.Obl.Clifford__stripSelection

/-! # Smooth limits along an ultrafilter

The all-order version of `Clifford__stripSelection.bounded_limit`: if for every
order the derivatives are bounded on the whole space for almost all indices of
an ultrafilter, then the functions converge with all derivatives, locally
uniformly, to a smooth function.
-/

open Filter
open scoped Topology NNReal ContDiff
open Submission.Obl.Clifford__stripSelection (locally_uniform)

set_option autoImplicit false

namespace Submission.Obl.Clifford__stripCompactness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_limit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (u : Ultrafilter ℕ) {P : ℕ → E → F} (hP : ∀ i, ContDiff ℝ ∞ (P i))
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ i in (u : Filter ℕ), ∀ x, ‖iteratedFDeriv ℝ j (P i) x‖ ≤ C) :
    ∃ A : E → F, ContDiff ℝ ∞ A ∧ ∀ j : ℕ,
      TendstoLocallyUniformly (fun i => iteratedFDeriv ℝ j (P i)) (iteratedFDeriv ℝ j A) u := by
  classical
  choose C hC using hb
  let G : E → FormalMultilinearSeries ℝ E F := fun x j =>
    limUnder (u : Filter ℕ) (fun i => iteratedFDeriv ℝ j (P i) x)
  have point (j : ℕ) (x : E) :
      Tendsto (fun i => iteratedFDeriv ℝ j (P i) x) u (𝓝 (G x j)) := by
    let : FiniteDimensional ℝ (E [×j]→L[ℝ] F) :=
      FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
        ContinuousMultilinearMap.toMultilinearMap_injective
    apply tendsto_nhds_limUnder
    let f (i : ℕ) := iteratedFDeriv ℝ j (P i) x
    have hf : Tendsto f u (𝓟 (Metric.closedBall 0 (C j))) := by
      apply tendsto_principal.mpr
      filter_upwards [hC j] with i hi
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hi x
    obtain ⟨y, _, hy⟩ := (isCompact_closedBall 0 (C j)).ultrafilter_le_nhds (u.map f) hf
    exact ⟨y, hy⟩
  have diff (i j : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ j (P i)) :=
    ((hP i).of_le (by exact_mod_cast le_top) : ContDiff ℝ (↑(j+1 : ℕ)) (P i)).differentiable_iteratedFDeriv
      (Nat.cast_lt.mpr (Nat.lt_succ_self j))
  have loc (j : ℕ) :
      TendstoLocallyUniformly (fun i => iteratedFDeriv ℝ j (P i)) (G · j) u := by
    let S : Set ℕ := {i | ∀ x, ‖iteratedFDeriv ℝ (j+1) (P i) x‖ ≤ C (j+1)}
    let Q : ℕ → E → (E [×j]→L[ℝ] F) := fun i =>
      if i ∈ S then iteratedFDeriv ℝ j (P i) else fun _ => 0
    have hQl : ∀ i, LipschitzWith (C (j+1)).toNNReal (Q i) := by
      intro i
      by_cases hi : i ∈ S
      · simp only [Q, hi, ↓reduceIte]
        apply lipschitzWith_of_nnNorm_fderiv_le (diff i j)
        intro x
        rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv]
        exact (hi x).trans (Real.le_coe_toNNReal _)
      · simp only [Q, hi, ↓reduceIte]
        exact (LipschitzWith.const (0 : E [×j]→L[ℝ] F)).weaken bot_le
    have hQp : ∀ x, Tendsto (fun i => Q i x) u (𝓝 (G x j)) := by
      intro x
      refine (point j x).congr' ?_
      filter_upwards [hC (j+1)] with i hi
      have hiS : i ∈ S := hi
      simp only [Q, hiS, ↓reduceIte]
    have h := locally_uniform (K := (C (j+1)).toNNReal) hQl hQp
    refine h.congr_inseparable ?_
    filter_upwards [hC (j+1)] with i hi x
    have hiS : i ∈ S := hi
    simp only [Q, hiS, ↓reduceIte]
    exact Inseparable.refl _
  let A := fun x => (G x 0).curry0
  have hs : HasFTaylorSeriesUpTo ∞ A G := by
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro j _ x
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) F
      have h := e.isometry.uniformContinuous.comp_tendstoUniformlyOnFilter
        (tendstoLocallyUniformly_iff_filter.mp (loc (j+1)) x)
      exact hasFDerivAt_of_tendstoUniformlyOnFilter
        (f := fun i => iteratedFDeriv ℝ j (P i)) h
        (Eventually.of_forall fun p => (diff p.1 j p.2).hasFDerivAt)
        (Eventually.of_forall (point j))
    · intro j _
      exact (loc j).continuous (Eventually.of_forall fun i => (diff i j).continuous).frequently
  refine ⟨A, hs.contDiff, fun j => ?_⟩
  rw [← funext (hs.eq_iteratedFDeriv (by exact_mod_cast le_top))]
  exact loc j

/-- Order zero derivatives are the functions themselves, up to an isometry. -/
theorem dist_iteratedFDeriv_zero (f g : E → F) (x : E) :
    dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 g x) = dist (f x) (g x) := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
  exact LinearIsometryEquiv.dist_map _ _ _

end Submission.Obl.Clifford__stripCompactness
