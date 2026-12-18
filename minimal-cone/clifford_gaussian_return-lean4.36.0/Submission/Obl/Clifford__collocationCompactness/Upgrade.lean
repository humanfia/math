import Mathlib

/-! # Recovering derivative convergence from value convergence

On a full-dimensional compact convex set, a bound one order higher
suffices for compactness at each specified finite order. Any subsequential
limit of these derivatives is determined even on the boundary.
-/

open Filter Set
open scoped BoundedContinuousFunction Topology ContDiff NNReal

namespace Submission.Obl.Clifford__collocationCompactness

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set E}

omit [NormedSpace ℝ E] in
/-- Compactness for just one family of functions, with common Lipschitz
and size bounds. The limit is only used on K. -/
theorem compactLipschitz [FiniteDimensional ℝ G] (hc : IsCompact K)
    {f : ℕ → E → G} {L : ℝ≥0} {B : ℝ}
    (hl : ∀ i, LipschitzOnWith L (f i) K) (hb : ∀ i, ∀ x ∈ K, ‖f i x‖ ≤ B) :
    ∃ (s : ℕ → ℕ) (g : E → G), StrictMono s ∧ TendstoUniformlyOn (f ∘ s) g atTop K := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let a : ℕ → K →ᵇ G := fun i => BoundedContinuousFunction.mkOfCompact
    ⟨K.domRestrict (f i), (hl i).continuousOn.domRestrict⟩
  have compact : IsCompact (closure (range a)) := by
    apply BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall 0 B)
    · rintro _ x ⟨i, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hb i x x.property
    · apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ L
      rintro ⟨_, i, rfl⟩
      exact lipschitzOnWith_iff_restrict.mp (hl i)
  obtain ⟨b, _, s, hs, ht⟩ := compact.tendsto_subseq
    (x := a) (fun i => subset_closure (mem_range_self i))
  refine ⟨s, fun x => if hx : x ∈ K then b ⟨x,hx⟩ else 0, hs, ?_⟩
  intro V hV
  filter_upwards [BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht V hV] with i hi
  intro x hx
  rw [dite_eq_left hx]
  exact hi ⟨x,hx⟩

variable {P : ℕ → E → G} {F : E → G}

/-- Identify a prospective limit at order j+1 by differentiating at
interior points, and using continuity to reach the boundary. -/
theorem identifyNext (hv : Convex ℝ K) (hn : (interior K).Nonempty)
    (j : ℕ) (hP : ∀ i, ContDiff ℝ ∞ (P i)) (hF : ContDiff ℝ ∞ F)
    (ht : ∀ x ∈ K, Tendsto (fun i => iteratedFDeriv ℝ j (P i) x)
      atTop (𝓝 (iteratedFDeriv ℝ j F x)))
    {g : E → E [×(j+1)]→L[ℝ] G}
    (hg : TendstoUniformlyOn (fun i => iteratedFDeriv ℝ (j+1) (P i)) g atTop K) :
    EqOn g (iteratedFDeriv ℝ (j+1) F) K := by
  have gc : ContinuousOn g K := hg.continuousOn
    (Eventually.of_forall fun i => ((hP i).continuous_iteratedFDeriv (by simp)).continuousOn).frequently
  have dense : K ⊆ closure (interior K) := by
    rw [hv.closure_interior_eq_closure_of_nonempty_interior hn]
    exact subset_closure
  refine EqOn.of_subset_closure ?_ gc
    (hF.continuous_iteratedFDeriv (by simp)).continuousOn interior_subset dense
  intro x hx
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) G
  have h := e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hg.mono interior_subset)
  have hd := hasFDerivAt_of_tendstoUniformlyOn
    (f := fun i => iteratedFDeriv ℝ j (P i)) (g := iteratedFDeriv ℝ j F)
    isOpen_interior h
    (fun i y _ => ((hP i).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top j) y).hasFDerivAt)
    (fun y hy => ht y (interior_subset hy)) hx
  exact e.injective hd.fderiv.symm

/-- Uniform convergence in order zero upgrades to uniform convergence
through order m, given eventual bounds through order m+1. -/
theorem uniformJets [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (hc : IsCompact K) (hv : Convex ℝ K) (hn : (interior K).Nonempty)
    (hP : ∀ᶠ i in atTop, ContDiff ℝ ∞ (P i)) (hF : ContDiff ℝ ∞ F)
    (ht : TendstoUniformlyOn P F atTop K) {m : ℕ} {M : ℕ → ℝ}
    (hb : ∀ r : ℕ, r ≤ m + 1 →
      ∀ᶠ i in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ r (P i) x‖ ≤ M r) :
    ∀ j : ℕ, j ≤ m → TendstoUniformlyOn (fun i => iteratedFDeriv ℝ j (P i))
      (iteratedFDeriv ℝ j F) atTop K := by
  intro j hj
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn ht
  | succ j ih =>
    have prev := ih (by omega)
    intro V hV
    by_contra hbad
    -- Choose offending indices on which the estimates already hold.
    obtain ⟨s, hs, hseq⟩ := extraction_of_frequently_atTop
      ((not_eventually.mp hbad).and_eventually
        (hP.and ((hb (j+1) (by omega)).and (hb (j+2) (by omega)))))
    let D i := iteratedFDeriv ℝ (j+1) (P (s i))
    have hL (i : ℕ) : LipschitzOnWith (M (j+2)).toNNReal (D i) K := by
      apply hv.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      · exact fun x _ => (hseq i).2.1.differentiable_iteratedFDeriv
          (mod_cast ENat.natCast_lt_top (j+1)) x
      intro x hx
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      unfold D
      rw [norm_fderiv_iteratedFDeriv]
      exact ((hseq i).2.2.2 x hx).trans (Real.le_coe_toNNReal _)
    let : FiniteDimensional ℝ (E [×(j+1)]→L[ℝ] G) :=
      FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
        ContinuousMultilinearMap.toMultilinearMap_injective
    obtain ⟨u, g, hu, hg⟩ := compactLipschitz hc (B := M (j+1)) hL
      (fun i => (hseq i).2.2.1)
    have he := identifyNext hv hn j (P := P ∘ s ∘ u) (fun i => (hseq (u i)).2.1) hF
      (fun x hx => (prev.tendsto_at hx).comp (hs.comp hu).tendsto_atTop) hg
    obtain ⟨i, hi⟩ := (hg.congr_right he V hV).exists
    exact (hseq (u i)).1 hi

end Submission.Obl.Clifford__collocationCompactness
