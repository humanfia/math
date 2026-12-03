import Submission.Seed.HSPort.hs_localize.Localize

/-!
# Faithful localization at a wandering point

The chart normalization and uniform control of a small p-adic subgroup come from
the seed localization library. We saturate a chart ball under that subgroup.
Control of the inverse orbit makes its center a common point of all translates,
which gives connectedness. The wandering hypothesis then excludes every nonzero
element of the kernel of the localized action.
-/

namespace Submission.Obl.hs304_chart_reduction

open Set Filter Topology

theorem multiple_vadd_eq_of_vadd_eq
    {p : ℕ} [Fact p.Prime]
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [AddAction (PadicInt p) M] [ContinuousVAdd (PadicInt p) M]
    {a : PadicInt p} {x : M} (hx : a +ᵥ x = x) (b : PadicInt p) :
    (a * b) +ᵥ x = x := by
  refine PadicInt.denseRange_natCast.induction_on b
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro n
  simpa [vadd_iterate_apply, nsmul_eq_mul, mul_comm] using
    Function.iterate_fixed hx n

theorem exists_pow_eq_mul_of_ne_zero
    {p : ℕ} [Fact p.Prime] {a : PadicInt p} (ha : a ≠ 0) :
    ∃ (k : ℕ) (b : PadicInt p), (p : PadicInt p) ^ k = a * b := by
  obtain ⟨k, hk⟩ := PadicInt.ideal_eq_span_pow_p
    (s := Ideal.span {a}) (fun h => ha (Ideal.span_singleton_eq_bot.mp h))
  have hmem : (p : PadicInt p) ^ k ∈ Ideal.span {a} := by
    rw [hk]
    exact Ideal.subset_span (mem_singleton _)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨k, b, hb⟩

/-- A nonzero p-adic scalar cannot fix a whole neighborhood of a wandering point. -/
theorem not_fixes_nhds_of_wandering
    {p : ℕ} [Fact p.Prime]
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [AddAction (PadicInt p) M] [ContinuousVAdd (PadicInt p) M]
    {m : M}
    (hm : ∀ k : ℕ, ∀ U ∈ 𝓝 m, ∃ x ∈ U, ∃ b : PadicInt p,
      ((p : PadicInt p) ^ k * b) +ᵥ x ≠ x)
    {a : PadicInt p} (ha : a ≠ 0) {U : Set M} (hU : U ∈ 𝓝 m) :
    ¬ ∀ x ∈ U, a +ᵥ x = x := by
  intro hfix
  obtain ⟨k, b, hb⟩ := exists_pow_eq_mul_of_ne_zero ha
  obtain ⟨x, hx, c, hc⟩ := hm k U hU
  apply hc
  rw [hb, mul_assoc]
  exact multiple_vadd_eq_of_vadd_eq (hfix x hx) (b * c)

/-- Localization preserves faithfulness when no open subgroup fixes a
neighborhood of the chosen point. -/
theorem localize_faithful_action
    {p : ℕ} [Fact p.Prime]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [AddAction (PadicInt p) M] [ContinuousVAdd (PadicInt p) M]
    (m : M)
    (hm : ∀ k : ℕ, ∀ U ∈ 𝓝 m, ∃ x ∈ U, ∃ a : PadicInt p,
      ((p : PadicInt p) ^ k * a) +ᵥ x ≠ x) :
    ∃ (O : Set E) (T : PadicInt p → E → E),
      IsOpen O ∧ IsConnected O ∧
      (∀ a, MapsTo (T a) O O) ∧
      (∀ x ∈ O, T 0 x = x) ∧
      (∀ a b, ∀ x ∈ O, T (a + b) x = T a (T b x)) ∧
      ContinuousOn (fun q : PadicInt p × E => T q.1 q.2) (univ ×ˢ O) ∧
      (∀ a : PadicInt p, a ≠ 0 → ∃ x ∈ O, T a x ≠ x) := by
  obtain ⟨e, hmS, hem, he3⟩ :=
    Submission.Seed.HSPort.hs_localize.exists_normalized_chart (E := E) m
  have he1 : Metric.ball (0 : E) 1 ⊆ e.target :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 3))).trans he3
  obtain ⟨k, hk⟩ := Submission.Seed.HSPort.hs_localize.exists_pow_chart_control
    (p := p) e (isCompact_closedBall (0 : E) 3) he3
    (by norm_num : (0 : ℝ) < 1 / 2)
  let A : PadicInt p → M → M := fun a x => ((p : PadicInt p) ^ k * a) +ᵥ x
  have hA0 (x : M) : A 0 x = x := by simp [A]
  have hAadd (a b : PadicInt p) (x : M) : A (a + b) x = A a (A b x) := by
    simp only [A, mul_add, add_vadd]
  have hAc (a : PadicInt p) : Continuous (A a) := by dsimp [A]; fun_prop
  let B : Set M := e.symm '' Metric.ball 0 1
  have hBo : IsOpen B :=
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball he1
  have hmB : m ∈ B := by
    refine ⟨0, by simp, ?_⟩
    rw [← hem, e.left_inv hmS]
  have hBc : IsConnected B := by
    apply IsConnected.image
      (show IsConnected (Metric.ball (0 : E) 1) from
        ⟨⟨0, by simp⟩, (convex_ball (0 : E) 1).isPreconnected⟩)
      e.symm
    exact e.continuousOn_symm.mono he1
  have hAmB (a : PadicInt p) : A a m ∈ B := by
    have hcontrol := hk a 0 (by simp : (0 : E) ∈ Metric.closedBall 0 3)
    have hmzero : e.symm 0 = m := by rw [← hem, e.left_inv hmS]
    rw [hmzero] at hcontrol
    refine ⟨e (A a m), ?_, e.left_inv hcontrol.1⟩
    exact lt_trans hcontrol.2 (by norm_num : (1 / 2 : ℝ) < 1)
  let W : Set M := ⋃ a : PadicInt p, A a '' B
  have hmtrans (a : PadicInt p) : m ∈ A a '' B := by
    refine ⟨A (-a) m, hAmB (-a), ?_⟩
    rw [← hAadd, add_neg_cancel, hA0]
  have hmW : m ∈ W := mem_iUnion.mpr ⟨0, hmtrans 0⟩
  have hWo : IsOpen W := isOpen_iUnion fun a => isOpenMap_vadd _ _ hBo
  have hWc : IsConnected W := by
    refine ⟨⟨m, hmW⟩, isPreconnected_iUnion ⟨m, mem_iInter.mpr hmtrans⟩ ?_⟩
    intro a
    exact hBc.isPreconnected.image (A a) (hAc a).continuousOn
  have hWS : W ⊆ e.source := by
    intro x hx
    obtain ⟨a, z, ⟨y, hy, rfl⟩, rfl⟩ := mem_iUnion.mp hx
    exact (hk a y ((Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 3))) hy)).1
  have hAW (a : PadicInt p) : MapsTo (A a) W W := by
    intro x hx
    obtain ⟨b, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨a + b, y, hy, hAadd a b y⟩
  let O : Set E := e '' W
  let T : PadicInt p → E → E := fun a x => e (A a (e.symm x))
  have hOT : O ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hWS hx)
  have hOW : ∀ x ∈ O, e.symm x ∈ W := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [e.left_inv (hWS hx)] using hx
  have hTO (a : PadicInt p) : MapsTo (T a) O O := by
    intro x hx
    exact ⟨A a (e.symm x), hAW a (hOW x hx), rfl⟩
  refine ⟨O, T, e.isOpen_image_of_subset_source hWo hWS,
    hWc.image e (e.continuousOn.mono hWS), hTO, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change e (A 0 (e.symm x)) = x
    rw [hA0, e.right_inv (hOT hx)]
  · intro a b x hx
    change e (A (a + b) (e.symm x)) = e (A a (e.symm (e (A b (e.symm x)))))
    rw [e.left_inv (hWS (hAW b (hOW x hx))), hAadd]
  · intro q hq
    have hc : ContinuousAt (fun z : PadicInt p × E => A z.1 (e.symm z.2)) q :=
      (continuousAt_const.mul continuousAt_fst).vadd
        ((e.continuousAt_symm (hOT hq.2)).comp continuousAt_snd)
    exact (ContinuousAt.comp (f := fun z : PadicInt p × E => A z.1 (e.symm z.2))
      (e.continuousAt (hWS (hAW q.1 (hOW q.2 hq.2)))) hc).continuousWithinAt
  · intro a ha
    by_contra hnone
    push Not at hnone
    have hscalar : (p : PadicInt p) ^ k * a ≠ 0 :=
      mul_ne_zero (pow_ne_zero k (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) ha
    apply not_fixes_nhds_of_wandering hm hscalar (hWo.mem_nhds hmW)
    intro x hx
    have heq := hnone (e x) ⟨x, hx, rfl⟩
    change e (A a (e.symm (e x))) = e x at heq
    rw [e.left_inv (hWS hx)] at heq
    exact e.injOn (hWS (hAW a hx)) (hWS hx) heq

end Submission.Obl.hs304_chart_reduction
