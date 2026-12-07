-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o003 `hs_localize` (accepted at 0e58d3c165ba),
-- file Submission/Obl/hs_localize/Localize.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
import Submission.Seed.HSPort.HilbertSmith.Padic

/-!
# Localization of a p-adic action in a Euclidean chart

Adapted from this tree's root-session proof, commit `20de156`,
`Submission/Seed/HSPort/Root/Localize.lean`.

The geometric obstruction to an action comes later. This file establishes the
local model used in the first step of Pardon's argument.
-/

namespace Submission.Seed.HSPort.hs_localize

open Set Filter Topology

/-- A chart may be translated and rescaled to put its center at zero and to contain
    a prescribed compact ball in its target. -/
theorem exists_normalized_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (m : M) :
    ∃ e : OpenPartialHomeomorph M E,
      m ∈ e.source ∧ e m = 0 ∧ Metric.closedBall 0 3 ⊆ e.target := by
  let e := chartAt E m
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp e.open_target (e m) (mem_chart_target E m)
  let q : ℝ := r / 4
  have hq : 0 < q := by dsimp [q]; positivity
  let f : E ≃ₜ E :=
    { toFun := fun x => q⁻¹ • (x - e m)
      invFun := fun y => q • y + e m
      left_inv := by
        intro x
        simp [smul_smul, ne_of_gt hq]
      right_inv := by
        intro y
        simp [smul_smul, ne_of_gt hq]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨e.transHomeomorph f, mem_chart_source E m, ?_, ?_⟩
  · change q⁻¹ • (e m - e m) = 0
    simp
  · intro y hy
    change q • y + e m ∈ e.target
    apply hrsub
    have hy' : ‖y‖ ≤ (3 : ℝ) := by simpa using hy
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hq]
    have : q * ‖y‖ ≤ q * 3 := mul_le_mul_of_nonneg_left hy' hq.le
    dsimp [q] at *
    linarith

/-- A small open subgroup acts within the chart and moves each point of a
compact subset of its target by less than a specified positive amount. -/
theorem exists_pow_chart_control
    {p : ℕ} [Fact p.Prime]
    {E : Type*} [PseudoMetricSpace E]
    {M : Type*} [TopologicalSpace M] [AddAction (PadicInt p) M]
    [ContinuousVAdd (PadicInt p) M]
    (e : OpenPartialHomeomorph M E) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ e.target) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ a : PadicInt p, ∀ y ∈ K,
      ((p : PadicInt p) ^ k * a) +ᵥ e.symm y ∈ e.source ∧
      dist (e (((p : PadicInt p) ^ k * a) +ᵥ e.symm y)) y < ε := by
  apply Submission.Seed.HSPort.HilbertSmith.exists_pow_forall_of_eventually (p := p)
    (Q := fun a => ∀ y ∈ K, a +ᵥ e.symm y ∈ e.source ∧
      dist (e (a +ᵥ e.symm y)) y < ε)
  apply hK.eventually_forall_of_forall_eventually
  intro y hy
  have hyT := hKT hy
  have hA : ContinuousAt (fun z : PadicInt p × E => z.1 +ᵥ e.symm z.2)
      (0, y) := continuousAt_fst.vadd
        ((e.continuousAt_symm hyT).comp continuousAt_snd)
  have hmem : ∀ᶠ z : PadicInt p × E in 𝓝 (0, y),
      z.1 +ᵥ e.symm z.2 ∈ e.source :=
    hA.preimage_mem_nhds (e.open_source.mem_nhds (by
      simpa using e.map_target hyT))
  have hc : ContinuousAt
      (fun z : PadicInt p × E => dist (e (z.1 +ᵥ e.symm z.2)) z.2) (0, y) :=
    ((e.continuousAt (by simpa using e.map_target hyT)).comp hA).dist continuousAt_snd
  have hlt : ∀ᶠ z : PadicInt p × E in 𝓝 (0, y),
      dist (e (z.1 +ᵥ e.symm z.2)) z.2 < ε :=
    hc.eventually_lt continuousAt_const (by simpa [e.right_inv hyT] using hε)
  exact hmem.and hlt

/-- Localize a continuous action at a point where no open p-adic subgroup fixes
an entire neighborhood. The conclusion holds in any proper real normed model
space; the subsequent geometric argument is the dimension-three step. -/
theorem localize_action
    {p : ℕ} [Fact p.Prime]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [AddAction (PadicInt p) M] [ContinuousVAdd (PadicInt p) M]
    (m : M)
    (hm : ∀ k : ℕ, ∀ U ∈ 𝓝 m, ∃ x ∈ U, ∃ a : PadicInt p,
      ((p : PadicInt p) ^ k * a) +ᵥ x ≠ x)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (V : Set E) (T : PadicInt p → E → E),
      IsOpen V ∧ Metric.ball 0 1 ⊆ V ∧ V ⊆ Metric.ball 0 (1 + ε) ∧
      (∀ a, MapsTo (T a) V V) ∧
      (∀ x ∈ V, T 0 x = x) ∧
      (∀ a b, ∀ x ∈ V, T (a + b) x = T a (T b x)) ∧
      ContinuousOn (fun q : PadicInt p × E => T q.1 q.2) (univ ×ˢ V) ∧
      (∀ a, ∀ x ∈ V, dist (T a x) x ≤ ε) ∧
      ∃ x₀ ∈ Metric.ball (0 : E) ε, ∃ a, T a x₀ ≠ x₀ := by
  obtain ⟨e, hmS, hem, he3⟩ := exists_normalized_chart (E := E) m
  have he2 : Metric.closedBall (0 : E) 2 ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 3)).trans he3
  have he1 : Metric.ball (0 : E) 1 ⊆ e.target :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))).trans he2
  have h12 : Metric.ball (0 : E) 1 ⊆ Metric.closedBall 0 2 :=
    Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))
  obtain ⟨k, hk⟩ := exists_pow_chart_control (p := p) e (isCompact_closedBall (0 : E) 2) he2 hε
  let A : PadicInt p → M → M := fun a x => ((p : PadicInt p) ^ k * a) +ᵥ x
  have A0 (x : M) : A 0 x = x := by simp [A]
  have Aadd (a b : PadicInt p) (x : M) : A (a + b) x = A a (A b x) := by
    simp only [A, mul_add, add_vadd]
  let S : Set M := e.symm '' Metric.ball 0 1
  have hS : IsOpen S := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball he1
  let W : Set M := ⋃ a : PadicInt p, A a '' S
  have hW : IsOpen W := isOpen_iUnion fun a => isOpenMap_vadd _ _ hS
  have hWS : W ⊆ e.source := by
    intro x hx
    obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨z, hz, rfl⟩ := hy
    exact (hk a z (h12 hz)).1
  have hAW (a : PadicInt p) : MapsTo (A a) W W := by
    intro x hx
    obtain ⟨b, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨a + b, y, hy, Aadd a b y⟩
  let V : Set E := e '' W
  let T : PadicInt p → E → E := fun a x => e (A a (e.symm x))
  have hVT : V ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hWS hx)
  have hVW : ∀ x ∈ V, e.symm x ∈ W := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [e.left_inv (hWS hx)] using hx
  have hVbound : V ⊆ Metric.ball 0 (1 + ε) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨z, hz, rfl⟩ := hy
    have hd := (hk a z (h12 hz)).2
    have hz' : dist z 0 < (1 : ℝ) := hz
    have htri := dist_triangle (e (A a (e.symm z))) z 0
    change dist (e (A a (e.symm z))) 0 < 1 + ε
    change dist (e (A a (e.symm z))) z < ε at hd
    linarith
  have hV2 : V ⊆ Metric.closedBall 0 2 :=
    hVbound.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)))
  have hTV (a : PadicInt p) : MapsTo (T a) V V := by
    intro x hx
    exact ⟨A a (e.symm x), hAW a (hVW x hx), rfl⟩
  refine ⟨V, T, e.isOpen_image_of_subset_source hW hWS, ?_, hVbound, hTV,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨e.symm x, ?_, e.right_inv (he1 hx)⟩
    exact mem_iUnion.mpr ⟨0, e.symm x, ⟨x, hx, rfl⟩, A0 _⟩
  · intro x hx
    change e (A 0 (e.symm x)) = x
    rw [A0, e.right_inv (hVT hx)]
  · intro a b x hx
    change e (A (a + b) (e.symm x)) = e (A a (e.symm (e (A b (e.symm x)))))
    rw [e.left_inv (hWS (hAW b (hVW x hx))), Aadd]
  · intro q hq
    have hc : ContinuousAt (fun z : PadicInt p × E => A z.1 (e.symm z.2)) q :=
      (continuousAt_const.mul continuousAt_fst).vadd
        ((e.continuousAt_symm (hVT hq.2)).comp continuousAt_snd)
    have hTc : ContinuousAt (fun z : PadicInt p × E => e (A z.1 (e.symm z.2))) q :=
      ContinuousAt.comp (f := fun z : PadicInt p × E => A z.1 (e.symm z.2))
        (e.continuousAt (hWS (hAW q.1 (hVW q.2 hq.2)))) hc
    exact hTc.continuousWithinAt
  · intro a x hx
    exact (hk a x (hV2 hx)).2.le
  · have heε : Metric.ball (0 : E) ε ⊆ e.target :=
      (Metric.ball_subset_ball hε1).trans he1
    have hU : IsOpen (e.symm '' Metric.ball (0 : E) ε) :=
      e.symm.isOpen_image_of_subset_source Metric.isOpen_ball heε
    have hmU : m ∈ e.symm '' Metric.ball (0 : E) ε := by
      refine ⟨0, by simpa using hε, ?_⟩
      rw [← hem, e.left_inv hmS]
    obtain ⟨x, hx, a, ha⟩ := hm k _ (hU.mem_nhds hmU)
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨z, hz, a, ?_⟩
    intro hzfix
    apply ha
    apply e.injOn (hk a z (h12 (Metric.ball_subset_ball hε1 hz))).1
      (e.map_target (heε hz))
    exact hzfix.trans (e.right_inv (heε hz)).symm

end Submission.Seed.HSPort.hs_localize
