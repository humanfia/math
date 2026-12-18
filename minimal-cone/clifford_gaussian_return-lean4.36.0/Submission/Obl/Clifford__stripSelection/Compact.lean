import Mathlib

/-! # Global limits under one extra derivative bound

Take a single ultrafilter for all points and all orders. The derivative
bounds make pointwise convergence locally uniform, so differentiation
can be passed to the limit on the whole plane.
-/

open Filter
open scoped Topology NNReal ContDiff

namespace Submission.Obl.Clifford__stripSelection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- On a uniformly Lipschitz family, pointwise convergence also controls
evaluation at a moving point close to any given point. -/
theorem locally_uniform {L : Filter ℕ} [L.NeBot] {P : ℕ → E → F} {A : E → F} {K : ℝ≥0}
    (hl : ∀ i, LipschitzWith K (P i))
    (ht : ∀ x, Tendsto (fun i => P i x) L (𝓝 (A x))) :
    TendstoLocallyUniformly P A L := by
  have hc := (tendsto_pi_nhds.mpr ht).continuous_of_equicontinuous
    (LipschitzWith.uniformEquicontinuous P K hl).equicontinuous
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  have h : Tendsto (fun q : ℕ × E => P q.1 q.2) (L ×ˢ 𝓝 x) (𝓝 (A x)) := by
    apply tendsto_of_tendsto_of_dist ((ht x).comp tendsto_fst)
    refine squeeze_zero (fun _ => dist_nonneg) (fun q => (hl q.1).dist_le_mul x q.2) ?_
    simpa using ((tendsto_const_nhds (x := x)).dist
      (tendsto_snd (f := L) (g := 𝓝 x))).const_mul (K : ℝ)
  exact (((hc.tendsto x).comp tendsto_snd).prodMk_nhds h).mono_right (nhds_le_uniformity _)

/-- For finite global differentiability, uniform bounds through order m+1
give a global Cᵐ limit and convergence of every derivative through order m. -/
theorem bounded_limit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (u : Ultrafilter ℕ) {P : ℕ → E → F} {m : ℕ} {M : ℝ}
    (hP : ∀ i, ContDiff ℝ (↑(m+1 : ℕ)) (P i))
    (hb : ∀ i, ∀ j : ℕ, j ≤ m + 1 → ∀ x, ‖iteratedFDeriv ℝ j (P i) x‖ ≤ M) :
    ∃ A : E → F, ContDiff ℝ (↑m) A ∧ ∀ j : ℕ, j ≤ m →
      TendstoLocallyUniformly (fun i => iteratedFDeriv ℝ j (P i)) (iteratedFDeriv ℝ j A) u := by
  let G : E → FormalMultilinearSeries ℝ E F := fun x j =>
    limUnder (u : Filter ℕ) (fun i => iteratedFDeriv ℝ j (P i) x)
  have point (j : ℕ) (hj : j ≤ m) (x : E) :
      Tendsto (fun i => iteratedFDeriv ℝ j (P i) x) u (𝓝 (G x j)) := by
    let : FiniteDimensional ℝ (E [×j]→L[ℝ] F) :=
      FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
        ContinuousMultilinearMap.toMultilinearMap_injective
    apply tendsto_nhds_limUnder
    let f (i : ℕ) := iteratedFDeriv ℝ j (P i) x
    have hf : Tendsto f u (𝓟 (Metric.closedBall 0 M)) := by
      apply tendsto_principal.mpr
      apply Eventually.of_forall
      intro i
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hb i j (by omega) x
    obtain ⟨y, _, hy⟩ := (isCompact_closedBall 0 M).ultrafilter_le_nhds (u.map f) hf
    exact ⟨y, hy⟩
  have diff (i j : ℕ) (hj : j ≤ m) : Differentiable ℝ (iteratedFDeriv ℝ j (P i)) :=
    (hP i).differentiable_iteratedFDeriv (Nat.cast_lt.mpr (Nat.lt_succ_of_le hj))
  have loc (j : ℕ) (hj : j ≤ m) :
      TendstoLocallyUniformly (fun i => iteratedFDeriv ℝ j (P i)) (G · j) u := by
    refine locally_uniform (K := M.toNNReal) (fun i => ?_) (point j hj)
    apply lipschitzWith_of_nnNorm_fderiv_le (diff i j hj)
    intro x
    rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv]
    exact (hb i (j+1) (by omega) x).trans (Real.le_coe_toNNReal _)
  let A := fun x => (G x 0).curry0
  have hs : HasFTaylorSeriesUpTo (↑m) A G := by
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro j hj x
      have hj' : j < m := Nat.cast_lt.mp hj
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) F
      have h := e.isometry.uniformContinuous.comp_tendstoUniformlyOnFilter
        (tendstoLocallyUniformly_iff_filter.mp (loc (j+1) hj') x)
      exact hasFDerivAt_of_tendstoUniformlyOnFilter
        (f := fun i => iteratedFDeriv ℝ j (P i)) h
        (Eventually.of_forall fun p => (diff p.1 j hj'.le p.2).hasFDerivAt)
        (Eventually.of_forall (point j hj'.le))
    · intro j hj
      have hj' := Nat.cast_le.mp hj
      exact (loc j hj').continuous (Eventually.of_forall fun i => (diff i j hj').continuous).frequently
  refine ⟨A, ?_, fun j hj => ?_⟩
  · rw [← WithTop.coe_natCast] at hs ⊢
    exact hs.contDiff
  · rw [← funext (hs.eq_iteratedFDeriv (Nat.cast_le.mpr hj))]
    exact loc j hj

end Submission.Obl.Clifford__stripSelection
