-- Adapted from this LOT tree, o058/x0145 at 045cb13, FlowWeakLimit.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, FlowWeakLimit.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowEquation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The weak gradient equation for limits of spectral trajectories -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowEquation

open Set Metric Filter Topology
open scoped RealInnerProductSpace

variable {X Y W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [CompleteSpace X] in
private theorem compact_composition (L : X →L[ℝ] W) (hL : IsCompactOperator L)
    (q : W → ℝ) (hq : Continuous q) {x : ℕ → ℝ → X} {v : ℝ → X} {R : ℝ}
    (hb : ∀ n t, ‖x n t‖ ≤ R) (hv : ∀ t, ‖v t‖ ≤ R) {K : Set ℝ}
    (h : TendstoUniformlyOn (fun n t => L (x n t)) (fun t => L (v t)) atTop K) :
    TendstoUniformlyOn (fun n t => q (L (x n t))) (fun t => q (L (v t))) atTop K := by
  obtain ⟨S,hS,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact (f := L.toLinearMap) hL R
  have huc := hS.uniformContinuousOn_of_continuous hq.continuousOn
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,modulus⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with n hn t ht
  exact modulus _ (hsub ⟨_,mem_closedBall_zero_iff.mpr (hv t),rfl⟩)
    _ (hsub ⟨_,mem_closedBall_zero_iff.mpr (hb n t),rfl⟩) (hn t ht)

/-- For every physical test vector the derivative of the limit is the
pairing with the full, unprojected gradient. The linear term may be
unbounded in the physical space. -/
theorem weak_gradient_limit (J A : X →L[ℝ] Y) (hinj : Function.Injective J)
    (L : X →L[ℝ] W) (hL : IsCompactOperator L) (q : W → Y) (hq : Continuous q) (f : ℝ → Y)
    (P : ℕ → Y →L[ℝ] Y) (symm : ∀ n, (P n).toLinearMap.IsSymmetric)
    (strong : ∀ y, Tendsto (fun n => P n y) atTop (𝓝 y))
    (x : ℕ → ℝ → X) (v : ℝ → X) {R M : ℝ} (bound : ∀ n t, ‖x n t‖ ≤ R)
    (hbv : ∀ t, ‖v t‖ ≤ R) (hM : ∀ n t, ‖A (x n t) + q (L (x n t)) + f t‖ ≤ M)
    (converges : ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n t => J (x n t)) (fun t => J (v t)) atTop K)
    (velocity : ∀ n t, HasDerivAt (fun s => J (x n s))
      (-(P n (A (x n t) + q (L (x n t)) + f t))) t)
    (y : Y) (t : ℝ) : HasDerivAt (fun s => inner ℝ y (J (v s)))
      (-(inner ℝ y (A (v t) + q (L (v t)) + f t))) t := by
  let ℓ := innerSL ℝ y
  let G t w := A w + q (L w) + f t
  let d n t := -ℓ (P n (G t (x n t)))
  let D t := -ℓ (G t (v t))
  have hproj : Tendsto (fun n => ‖P n y-y‖*M) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (strong y)).mul_const M
  have convd (K : Set ℝ) (hK : IsCompact K) : TendstoUniformlyOn d D atTop K := by
    let ℓA := ℓ.comp A
    have lin := observe_uniform J hinj ℓA (isCompactOperator_of_locallyCompactSpace_dom ℓA) bound hbv (converges K hK)
    have low := observe_uniform J hinj L hL bound hbv (converges K hK)
    have nonlin := compact_composition L hL (fun w => ℓ (q w)) (ℓ.continuous.comp hq) bound hbv low
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hthird : 0 < ε/3 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp lin (ε/3) hthird,
      Metric.tendstoUniformlyOn_iff.mp nonlin (ε/3) hthird, hproj.eventually_lt_const hthird] with n hn hq' hp t ht
    let w := x n t
    have hg : dist (ℓ (G t (v t))) (ℓ (G t w)) ≤
        dist (ℓA (v t)) (ℓA w) + dist (ℓ (q (L (v t)))) (ℓ (q (L w))) := by
      simp only [G,Real.dist_eq,map_add,ℓA,ContinuousLinearMap.comp_apply]
      convert abs_add_le (ℓ (A (v t))-ℓ (A w)) (ℓ (q (L (v t)))-ℓ (q (L w))) using 1
      congr 1
      ring
    have proj : dist (ℓ (G t w)) (ℓ (P n (G t w))) ≤ ‖P n y-y‖*M := by
      change dist (inner ℝ y (G t w)) (inner ℝ y (P n (G t w))) ≤ _
      have hsym : inner ℝ (P n y) (G t w) = inner ℝ y (P n (G t w)) := symm n y (G t w)
      rw [← hsym,dist_eq_norm,← inner_sub_left,norm_sub_rev (P n y) y]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM n t) (norm_nonneg _))
    have tri := dist_triangle (ℓ (G t (v t))) (ℓ (G t w)) (ℓ (P n (G t w)))
    change dist (-ℓ (G t (v t))) (-ℓ (P n (G t w))) < ε
    rw [dist_neg_neg]
    linarith only [tri,hg,proj,hn t ht,hq' t ht,hp]
  apply hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun n s => ℓ (J (x n s))) isOpen_univ
    (tendstoLocallyUniformlyOn_univ.mpr (tendstoLocallyUniformly_iff_forall_isCompact.mpr convd))
  · apply Eventually.of_forall
    intro n s _
    simpa only [d,G,map_neg,Function.comp_def] using ℓ.hasFDerivAt.comp_hasDerivAt s (velocity n s)
  · intro s _
    exact ℓ.continuous.continuousAt.tendsto.comp ((converges {s} isCompact_singleton).tendsto_at (mem_singleton s))
  · exact mem_univ _

variable [CompleteSpace Y] [CompleteSpace W]

/-- Entire projected trajectories in a common Hilbert graph ball have a
common subsequence solving the full time-dependent gradient equation weakly
against every physical test vector. -/
theorem projected_gradient_compact (J A : X →L[ℝ] Y) (L : X →L[ℝ] W)
    (hinj : Function.Injective J) (hJ : IsCompactOperator J) (hL : IsCompactOperator L)
    {C : ℝ} (hC : 0 ≤ C) (interpolate : ∀ v, ‖L v‖^4 ≤ C*‖J v‖*‖v‖^3)
    (B : W →L[ℝ] W →L[ℝ] Y) (P : ℕ → Y →L[ℝ] Y) (hP : ∀ n y, ‖P n y‖ ≤ ‖y‖)
    (symm : ∀ n, (P n).toLinearMap.IsSymmetric) (strong : ∀ y, Tendsto (fun n => P n y) atTop (𝓝 y))
    (f : ℝ → Y) {M : ℝ} (hf : ∀ t, ‖f t‖ ≤ M) (x : ℕ → ℝ → X) {R : ℝ} (hR : 0 ≤ R)
    (bound : ∀ n t, ‖x n t‖ ≤ R)
    (velocity : ∀ n t, HasDerivAt (fun s => J (x n s))
      (-(P n (A (x n t) + B (L (x n t)) (L (x n t)) + f t))) t) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → X), StrictMono φ ∧ (∀ t, ‖v t‖ ≤ R) ∧
      Continuous (fun t => (J (v t),L (v t))) ∧
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn
        (fun n t => (J (x (φ n) t),L (x (φ n) t))) (fun t => (J (v t),L (v t))) atTop K) ∧
      ∀ y t, HasDerivAt (fun s => inner ℝ y (J (v s)))
        (-inner ℝ y (A (v t) + B (L (v t)) (L (v t)) + f t)) t := by
  let U := B.bilinearComp L L
  have eqc := LipschitzWith.uniformEquicontinuous _ _ (gradient_lipschitz J A U P hP f hf hR x bound velocity)
  obtain ⟨φ,v,hφ,hv,hc,hl⟩ := graph_limit J L hJ hL hC interpolate x hR bound eqc
  refine ⟨φ,v,hφ,hv,hc,hl,?_⟩
  apply weak_gradient_limit J A hinj L hL (fun z => B z z)
    ((B.continuous.comp continuous_id).clm_apply continuous_id) f (P ∘ φ) (fun n => symm (φ n))
    (fun y => (strong y).comp hφ.tendsto_atTop) (x ∘ φ) v (fun n t => bound (φ n) t) hv
    (fun n t => gradient_bound A U (f t) (hf t) hR (bound (φ n) t))
  · intro K hK
    exact uniformContinuous_fst.comp_tendstoUniformlyOn (hl K hK)
  · exact fun n t => velocity (φ n) t

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowEquation
