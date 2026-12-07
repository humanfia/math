import Mathlib
import ChallengeDeps

open Function Set Filter Metric
open LeanEval.KnotTheory
open scoped Topology Manifold

namespace Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives

noncomputable abbrev PeriodCircle := AddCircle (2 * Real.pi)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The periodic immersion induces a closed embedding of its parameter circle. -/
theorem circle_closedEmbedding (J : Knot) :
    Topology.IsClosedEmbedding (Periodic.lift (show Periodic J.curve (2 * Real.pi) from J.periodic)) := by
  let f := Periodic.lift (show Periodic J.curve (2 * Real.pi) from J.periodic)
  have hf : Continuous f :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr J.smooth.continuous
  apply hf.isClosedEmbedding
  intro x y he
  let e := AddCircle.equivIco (2 * Real.pi) 0
  have hx : ((e x : ℝ) : PeriodCircle) = x := AddCircle.coe_equivIco
  have hy : ((e y : ℝ) : PeriodCircle) = y := AddCircle.coe_equivIco
  rw [← hx, ← hy] at he
  apply e.injective
  apply Subtype.ext
  exact J.injOn (by simpa [e] using (e x).2) (by simpa [e] using (e y).2) he

private theorem circle_range (J : Knot) :
    range (Periodic.lift (show Periodic J.curve (2 * Real.pi) from J.periodic)) = range J.curve := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩

theorem knotImage_compact (J : Knot) : IsCompact (range J.curve) := by
  rw [← circle_range]
  exact isCompact_range (circle_closedEmbedding J).continuous

private theorem map_curve_nhds (J : Knot) (a : ℝ) :
    map J.curve (𝓝 a) = 𝓝[range J.curve] (J.curve a) := by
  let f := Periodic.lift (show Periodic J.curve (2 * Real.pi) from J.periodic)
  change map (f ∘ ((↑) : ℝ → PeriodCircle)) _ = _
  rw [← map_map, QuotientAddGroup.isOpenMap_coe.map_nhds_eq
    (AddCircle.continuous_mk' _).continuousAt, (circle_closedEmbedding J).isEmbedding.map_nhds_eq,
    circle_range]
  rfl

/-- Real-valued local coordinates on the knot can be chosen globally smooth with compact
support. In the chart the parameter is recovered up to the period. -/
theorem local_parameter (J : Knot) (a : ℝ) :
    ∃ (u : R3 → ℝ) (U : Set R3), IsOpen U ∧ J.curve a ∈ U ∧ Bornology.IsBounded U ∧
      ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧
      ∀ s, J.curve s ∈ U → (u (J.curve s) : PeriodCircle) = (s : PeriodCircle) := by
  obtain ⟨L, -, hL⟩ := exists_dual_vector ℝ (deriv J.curve a) (norm_ne_zero_iff.mpr (J.immersion a))
  let g := L ∘ J.curve
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := L.contDiff.comp J.smooth
  have hga : deriv g a ≠ 0 := by
    have h := L.hasFDerivAt.comp_hasDerivAt a
      ((J.smooth.differentiable (by simp) a).hasDerivAt)
    simpa [g, h.deriv, hL] using norm_ne_zero_iff.mpr (J.immersion a)
  have hder := (hg.differentiable (by simp) a).hasDerivAt.hasFDerivAt_equiv hga
  let e := hg.contDiffAt.toOpenPartialHomeomorph g hder (by simp)
  have has : a ∈ e.source := hg.contDiffAt.mem_toOpenPartialHomeomorph_source hder (by simp)
  have hat : g a ∈ e.target := e.map_source has
  let v : R3 → ℝ := e.symm ∘ L
  have to_target : ∀ᶠ x in 𝓝 (J.curve a), L x ∈ e.target :=
    L.continuous.continuousAt (e.open_target.mem_nhds hat)
  have back : Tendsto v (𝓝 (J.curve a)) (𝓝 a) := by
    have ht : ContinuousAt v (J.curve a) :=
      (e.symm.continuousAt (x := L (J.curve a)) hat).comp L.continuous.continuousAt
    have he : e.symm (L (J.curve a)) = a := e.left_inv has
    simpa only [v, comp_apply, he] using ht.tendsto
  have reg : ∀ᶠ x in 𝓝 (J.curve a), ContDiffAt ℝ (⊤ : ℕ∞) v x := by
    filter_upwards [to_target, back.eventually ((hg.continuous_deriv (by simp)).continuousAt.eventually_ne hga)]
      with x hx hd
    exact (e.contDiffAt_symm_deriv hd hx (hg.differentiable (by simp) _).hasDerivAt
      hg.contDiffAt).comp x L.contDiff.contDiffAt
  have param : ∀ᶠ x in 𝓝[range J.curve] (J.curve a),
      ∀ t, J.curve t = x → (v x : PeriodCircle) = (t : PeriodCircle) := by
    rw [← map_curve_nhds, eventually_map]
    filter_upwards [e.open_source.mem_nhds has] with s hs
    intro t he
    have hvs : v (J.curve s) = s := e.left_inv hs
    rw [hvs]
    exact (circle_closedEmbedding J).injective he.symm
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (reg.and (eventually_nhdsWithin_iff.mp param))
  let c : ContDiffBump (J.curve a) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun x => c x * v x, ball (J.curve a) (r / 4), isOpen_ball,
    mem_ball_self (by positivity), isBounded_ball, ?_, c.hasCompactSupport.mul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport c
    · have hx' : dist x (J.curve a) ≤ r / 2 := by simpa [c.tsupport_eq, c, mem_closedBall] using hx
      exact c.contDiff.contDiffAt.mul (hsub (mem_ball.mpr (by linarith))).1
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
  · intro s hs
    change ((c (J.curve s) * v (J.curve s) : ℝ) : PeriodCircle) = s
    rw [c.one_of_mem_closedBall (ball_subset_closedBall hs), one_mul]
    exact (hsub (ball_subset_ball (by linarith : r / 4 ≤ r) hs)).2 (mem_range_self s) s rfl

/-- A finite collection of parameter charts with a smooth partition of unity along the image. -/
theorem finite_parameters (J : Knot) :
    ∃ (S : Finset ℝ) (w u : S → R3 → ℝ),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (w i) ∧ HasCompactSupport (w i) ∧
        ContDiff ℝ (⊤ : ℕ∞) (u i) ∧ HasCompactSupport (u i)) ∧
      (∀ t, ∑ i, w i (J.curve t) = 1) ∧
      ∀ i t, w i (J.curve t) ≠ 0 → (u i (J.curve t) : PeriodCircle) = (t : PeriodCircle) := by
  classical
  choose u U ho hm hb hsm hc hparam using local_parameter J
  obtain ⟨S, hS⟩ := (knotImage_compact J).elim_finite_subcover U ho
    (by rintro _ ⟨t, rfl⟩; exact mem_iUnion_of_mem t (hm t))
  have hcover : range J.curve ⊆ ⋃ i : S, U i := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hS hx)
    exact mem_iUnion_of_mem (⟨i, hi⟩ : S) hx
  obtain ⟨w, hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, R3)
    (knotImage_compact J).isClosed (fun i : S => U i) (fun i => ho i) hcover
  refine ⟨S, fun i => w i, fun i => u i, fun i => ⟨contMDiff_iff_contDiff.mp (w i).contMDiff,
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hb _).subset (hw i)), hsm _, hc _⟩,
    fun t => ?_, fun i t ht => hparam _ t (hw i (subset_closure ht))⟩
  simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_range_self t)

end Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives
