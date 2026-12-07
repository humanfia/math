import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Tube

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Metric Filter
open scoped ContDiff NNReal

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.flowGrad, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:34-41, lib 73afa41051ce.
/-- The Riesz isomorphism `StrongDual ℝ E → E` (gradient of a covector), as a real continuous
linear map. -/
noncomputable def flowGrad : StrongDual ℝ E →L[ℝ] E where
  toFun a := (InnerProductSpace.toDual ℝ E).symm a
  map_add' a b := map_add _ a b
  map_smul' c a := by
    simp
  cont := (InnerProductSpace.toDual ℝ E).symm.continuous

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.inner_flowGrad, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:43-44, lib 73afa41051ce.
theorem inner_flowGrad (a : StrongDual ℝ E) (w : E) : inner ℝ (flowGrad a) w = a w :=
  InnerProductSpace.toDual_symm_apply

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.flowUnitVec, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:46-50, lib 73afa41051ce.
/-- The vector `N` with `a N = b N = 1`, built from the gradients of `a` and `b`. -/
noncomputable def flowUnitVec (a b : StrongDual ℝ E) : E :=
  (a (flowGrad a) * b (flowGrad b) - a (flowGrad b) * b (flowGrad a))⁻¹ •
    ((b (flowGrad b) - a (flowGrad b)) • flowGrad a +
      (a (flowGrad a) - b (flowGrad a)) • flowGrad b)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.flowGram_ne_zero, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:52-84, lib 73afa41051ce.
/-- The Gram determinant of two independent covectors does not vanish. -/
theorem flowGram_ne_zero {a b : StrongDual ℝ E} (h : LinearIndependent ℝ ![a, b]) :
    a (flowGrad a) * b (flowGrad b) - a (flowGrad b) * b (flowGrad a) ≠ 0 := by
  set A := flowGrad a
  set B := flowGrad b
  have ha : ∀ w, a w = inner ℝ A w := fun w => (inner_flowGrad a w).symm
  have hb : ∀ w, b w = inner ℝ B w := fun w => (inner_flowGrad b w).symm
  have hBA : inner ℝ B A = inner ℝ A B := real_inner_comm A B
  intro hD
  rw [ha, ha, hb, hb, hBA] at hD
  set w := inner ℝ A B • A - inner ℝ A A • B with hw_def
  have hw : inner ℝ w w = 0 := by
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hBA]
    linear_combination (inner ℝ A A) * hD
  have hw0 : w = 0 := inner_self_eq_zero.1 hw
  have hcomb : inner ℝ A B • a + (-inner ℝ A A) • b = 0 := by
    ext x
    have hx : inner ℝ w x = 0 := by rw [hw0, inner_zero_left]
    simp only [w, inner_sub_left, real_inner_smul_left] at hx
    have : (inner ℝ A B • a + (-inner ℝ A A) • b) x =
        inner ℝ A B * a x - inner ℝ A A * b x := by
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [this, ha x, hb x, zero_apply]
    linarith
  obtain ⟨-, h2⟩ := LinearIndependent.pair_iff.1 h _ _ hcomb
  have hA : A = 0 := inner_self_eq_zero.1 (neg_eq_zero.1 h2)
  have : a = 0 := by
    ext x
    rw [ha, hA, inner_zero_left]
    rfl
  exact h.ne_zero 0 (by simpa using this)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.flowUnitVec_left, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:86-91, lib 73afa41051ce.
theorem flowUnitVec_left {a b : StrongDual ℝ E} (h : LinearIndependent ℝ ![a, b]) :
    a (flowUnitVec a b) = 1 := by
  have hD := flowGram_ne_zero h
  simp only [flowUnitVec, map_smul, map_add, smul_eq_mul]
  field_simp
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.flowUnitVec_right, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:93-98, lib 73afa41051ce.
theorem flowUnitVec_right {a b : StrongDual ℝ E} (h : LinearIndependent ℝ ![a, b]) :
    b (flowUnitVec a b) = 1 := by
  have hD := flowGram_ne_zero h
  simp only [flowUnitVec, map_smul, map_add, smul_eq_mul]
  field_simp
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.contDiffOn_flowUnitVec, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:100-113, lib 73afa41051ce.
theorem contDiffOn_flowUnitVec {s : Set E} {a b : E → StrongDual ℝ E} {n : WithTop ℕ∞}
    (ha : ContDiffOn ℝ n a s) (hb : ContDiffOn ℝ n b s)
    (hli : ∀ ξ ∈ s, LinearIndependent ℝ ![a ξ, b ξ]) :
    ContDiffOn ℝ n (fun ξ => flowUnitVec (a ξ) (b ξ)) s := by
  have hA : ContDiffOn ℝ n (fun ξ => flowGrad (a ξ)) s := flowGrad.contDiff.comp_contDiffOn ha
  have hB : ContDiffOn ℝ n (fun ξ => flowGrad (b ξ)) s := flowGrad.contDiff.comp_contDiffOn hb
  have haA := ha.clm_apply hA
  have haB := ha.clm_apply hB
  have hbA := hb.clm_apply hA
  have hbB := hb.clm_apply hB
  unfold flowUnitVec
  exact (((haA.mul hbB).sub (haB.mul hbA)).fun_inv
    (fun ξ hξ => flowGram_ne_zero (hli ξ hξ))).fun_smul
    (((hbB.sub haB).fun_smul hA).add ((haA.sub hbA).fun_smul hB))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.exists_ode_flow_mem_closedBall, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:122-169, lib 73afa41051ce.
open ODE in
/- Adapted from Mathlib, `IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_`
`lipschitzOnWith` and `IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_`
`continuousOn` (`Mathlib/Analysis/ODE/ExistUnique.lean`): we also record that the flow stays in
the closed ball of radius `a`. -/
/-- The Picard–Lindelöf local flow, continuous in `(x, t)`, staying in the closed ball of
radius `a`. -/
theorem exists_ode_flow_mem_closedBall {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax}
    {x₀ : E} {a r L K : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ α : E → ℝ → E, (∀ x ∈ closedBall x₀ r, α x t₀ = x ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt (α x) (f t (α x t)) (Icc tmin tmax) t ∧
        α x t ∈ closedBall x₀ a) ∧
      ContinuousOn (fun p : E × ℝ => α p.1 p.2) (closedBall x₀ r ×ˢ Icc tmin tmax) := by
  classical
  have (x) (hx : x ∈ closedBall x₀ r) := FunSpace.exists_isFixedPt_next hf hx
  choose α hα using this
  set α' := fun (x : E) ↦ if hx : x ∈ closedBall x₀ r then
    α x hx |>.compProj else 0 with hα'
  have hder : ∀ x ∈ closedBall x₀ r, α' x t₀ = x ∧
      ∀ t ∈ Icc tmin tmax, HasDerivWithinAt (α' x) (f t (α' x t)) (Icc tmin tmax) t ∧
        α' x t ∈ closedBall x₀ a := by
    intro x hx
    refine ⟨?_, fun t ht ↦ ⟨?_, ?_⟩⟩
    · rw [hα']
      beta_reduce
      rw [dite_eq_left hx, FunSpace.compProj_val, ← hα, FunSpace.next_apply₀]
    · rw [hα']
      beta_reduce
      rw [dite_eq_left hx, FunSpace.compProj_apply]
      apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
        (α x hx |>.continuous_compProj.continuousOn)
        (fun _ ht' ↦ α x hx |>.compProj_mem_closedBall hf.mul_max_le)
        x ht |>.congr_of_mem _ ht
      intro t' ht'
      nth_rw 1 [← hα]
      rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]
    · rw [hα']
      beta_reduce
      rw [dite_eq_left hx]
      exact (α x hx).compProj_mem_closedBall hf.mul_max_le
  refine ⟨α', hder, ?_⟩
  obtain ⟨L', h⟩ := FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
  have hlip : ∀ t ∈ Icc tmin tmax, LipschitzOnWith L' (α' · t) (closedBall x₀ r) := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simp_rw [hα']
    rw [dite_eq_left hx, dite_eq_left hy, FunSpace.compProj_apply, FunSpace.compProj_apply,
      ← FunSpace.toContinuousMap_apply_eq_apply, ← FunSpace.toContinuousMap_apply_eq_apply]
    have : Nonempty (Icc tmin tmax) := ⟨t₀⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.mp
    exact h x y hx hy (α x hx) (α y hy) (hα x hx) (hα y hy)
  exact continuousOn_prod_of_continuousOn_lipschitzOnWith (fun p : E × ℝ => α' p.1 p.2) L'
    (fun x hx => HasDerivWithinAt.continuousOn fun t ht => ((hder x hx).2 t ht).1) hlip

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.exists_local_ode_flow, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:171-207, lib 73afa41051ce.
/-- A `C¹` vector field near `ξ₀` has a local flow, continuous in the initial point and the time,
staying in a prescribed neighbourhood `S` of `ξ₀`. -/
theorem exists_local_ode_flow {F : E → E} {ξ₀ : E} {S : Set E} (hS : S ∈ 𝓝 ξ₀)
    (hF : ContDiffAt ℝ 1 F ξ₀) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ α : E → ℝ → E,
      (∀ x ∈ closedBall ξ₀ r, α x 0 = x ∧ ∀ t ∈ Icc (-ε) ε,
        HasDerivWithinAt (α x) (F (α x t)) (Icc (-ε) ε) t ∧ α x t ∈ S) ∧
      ContinuousOn (fun p : E × ℝ => α p.1 p.2) (closedBall ξ₀ r ×ˢ Icc (-ε) ε) := by
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hF
  obtain ⟨ρ, hρ, hρS⟩ := Metric.mem_nhds_iff.1 hS
  have hra : (r : ℝ) ≤ a := by
    have h1 := (hpl 0).mul_max_le
    have h0 : (0 : ℝ) ≤ (L : ℝ) * max ((0 + ε) - 0) (0 - (0 - ε)) := by
      have : (0 : ℝ) ≤ max ((0 + ε) - 0) (0 - (0 - ε)) := le_max_of_le_left (by linarith)
      positivity
    simp only at h1
    linarith
  set a' : ℝ≥0 := min a (ρ / 2).toNNReal with ha'_def
  have ha'pos : 0 < a' := by
    rw [ha'_def, lt_min_iff]
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) < a := lt_of_lt_of_le (by exact_mod_cast hr) hra
      exact_mod_cast this
    · exact Real.toNNReal_pos.2 (by positivity)
  obtain ⟨ε', hε', hpl'⟩ := IsPicardLindelof.exists_shrink_radius hε (hpl 0) (min_le_left a _)
    (half_lt_self ha'pos)
  obtain ⟨α, hα, hcont⟩ := exists_ode_flow_mem_closedBall hpl'
  simp only [zero_sub, zero_add] at hα hcont
  have hball : closedBall ξ₀ a' ⊆ S := by
    refine Subset.trans (closedBall_subset_ball ?_) hρS
    have h1 : (a' : ℝ) ≤ ((ρ / 2).toNNReal : ℝ) := by
      rw [ha'_def]
      exact_mod_cast min_le_right _ _
    rw [Real.coe_toNNReal _ (by positivity)] at h1
    linarith
  refine ⟨(a' / 2 : ℝ≥0), by positivity, ε', hε', α, fun x hx => ?_, hcont⟩
  refine ⟨(hα x hx).1, fun t ht => ⟨((hα x hx).2 t ht).1, hball ((hα x hx).2 t ht).2⟩⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Metric Filter
open scoped ContDiff NNReal
section Charts
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.tubeChartField, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:215-218, lib 73afa41051ce.
/-- The vector field of a chart: `flowUnitVec` of the differentials of `u` and `v` read in the
chart. -/
noncomputable def tubeChartField (u v : Y → ℝ) (e : OpenPartialHomeomorph Y E) (ξ : E) : E :=
  flowUnitVec (fderiv ℝ (u ∘ e.symm) ξ) (fderiv ℝ (v ∘ e.symm) ξ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeChart, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:220-225, lib 73afa41051ce.
/-- A chart as in `TubeFunctions`. -/
def IsTubeChart (q : Y → E) (W : Set Y) (u v : Y → ℝ) (e : OpenPartialHomeomorph Y E) :
    Prop :=
  e.source ⊆ W ∧ (∀ x ∈ e.source, e x = q x) ∧ ContDiffOn ℝ ∞ (u ∘ e.symm) e.target ∧
    ContDiffOn ℝ ∞ (v ∘ e.symm) e.target ∧
    ∀ ξ ∈ e.target, LinearIndependent ℝ ![fderiv ℝ (u ∘ e.symm) ξ, fderiv ℝ (v ∘ e.symm) ξ]

end Charts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Metric Filter
open scoped ContDiff NNReal
section Charts
variable {Y : Type*} [TopologicalSpace Y]
variable {q : Y → E} {W : Set Y} {u v : Y → ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TubeFunctions.exists_tubeChart, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:229-232, lib 73afa41051ce.
theorem TubeFunctions.exists_tubeChart (h : TubeFunctions q W u v) {y : Y} (hy : y ∈ W) :
    ∃ e, y ∈ e.source ∧ IsTubeChart q W u v e := by
  obtain ⟨e, hye, hsub, heq, hu, hv, hli⟩ := h.2 y hy
  exact ⟨e, hye, hsub, heq, hu, hv, hli⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeChart.mem_target, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:234-237, lib 73afa41051ce.
theorem IsTubeChart.mem_target {e : OpenPartialHomeomorph Y E} (he : IsTubeChart q W u v e)
    {y : Y} (hy : y ∈ e.source) : q y ∈ e.target := by
  rw [← he.2.1 y hy]
  exact e.map_source hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeChart.symm_q, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:239-242, lib 73afa41051ce.
theorem IsTubeChart.symm_q {e : OpenPartialHomeomorph Y E} (he : IsTubeChart q W u v e)
    {y : Y} (hy : y ∈ e.source) : e.symm (q y) = y := by
  rw [← he.2.1 y hy]
  exact e.left_inv hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeChart.q_symm, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:244-247, lib 73afa41051ce.
theorem IsTubeChart.q_symm {e : OpenPartialHomeomorph Y E} (he : IsTubeChart q W u v e)
    {ξ : E} (hξ : ξ ∈ e.target) : q (e.symm ξ) = ξ := by
  rw [← he.2.1 _ (e.map_target hξ)]
  exact e.right_inv hξ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeChart.contDiffOn_field, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:249-252, lib 73afa41051ce.
theorem IsTubeChart.contDiffOn_field {e : OpenPartialHomeomorph Y E}
    (he : IsTubeChart q W u v e) : ContDiffOn ℝ 1 (tubeChartField u v e) e.target :=
  contDiffOn_flowUnitVec (he.2.2.1.fderiv_of_isOpen e.open_target (by simp))
    (he.2.2.2.1.fderiv_of_isOpen e.open_target (by simp)) he.2.2.2.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeChart.hasFDerivAt_u, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:254-256, lib 73afa41051ce.
theorem IsTubeChart.hasFDerivAt_u {e : OpenPartialHomeomorph Y E} (he : IsTubeChart q W u v e)
    {ξ : E} (hξ : ξ ∈ e.target) : HasFDerivAt (u ∘ e.symm) (fderiv ℝ (u ∘ e.symm) ξ) ξ :=
  ((he.2.2.1.contDiffAt (e.open_target.mem_nhds hξ)).differentiableAt (by simp)).hasFDerivAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeChart.hasFDerivAt_v, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:258-260, lib 73afa41051ce.
theorem IsTubeChart.hasFDerivAt_v {e : OpenPartialHomeomorph Y E} (he : IsTubeChart q W u v e)
    {ξ : E} (hξ : ξ ∈ e.target) : HasFDerivAt (v ∘ e.symm) (fderiv ℝ (v ∘ e.symm) ξ) ξ :=
  ((he.2.2.2.1.contDiffAt (e.open_target.mem_nhds hξ)).differentiableAt (by simp)).hasFDerivAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.localInverse_symm_eventuallyEq, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:262-274, lib 73afa41051ce.
/-- Two local inverses of `q` agree near `q y`. -/
theorem localInverse_symm_eventuallyEq {e e' : OpenPartialHomeomorph Y E} {y : Y}
    (hy : y ∈ e.source) (hy' : y ∈ e'.source) (he : ∀ x ∈ e.source, e x = q x)
    (he' : ∀ x ∈ e'.source, e' x = q x) : e.symm =ᶠ[𝓝 (q y)] e'.symm := by
  have h1 : q y ∈ e.target := by rw [← he y hy]; exact e.map_source hy
  have h1' : q y ∈ e'.target := by rw [← he' y hy']; exact e'.map_source hy'
  have h2 : e'.symm (q y) = y := by rw [← he' y hy']; exact e'.left_inv hy'
  have h3 : ∀ᶠ ξ in 𝓝 (q y), e'.symm ξ ∈ e.source :=
    (e'.continuousAt_symm h1').preimage_mem_nhds (by rw [h2]; exact e.open_source.mem_nhds hy)
  filter_upwards [h3, e.open_target.mem_nhds h1, e'.open_target.mem_nhds h1']
    with ξ hξ1 hξ2 hξ3
  apply e.injOn (e.map_target hξ2) hξ1
  rw [e.right_inv hξ2, he _ hξ1, ← he' _ (e'.map_target hξ3), e'.right_inv hξ3]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.tubeField, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:277-282, lib 73afa41051ce.
open Classical in
/-- The canonical vector field on `Y`: the chart field read through any local inverse of `q`
(see `tubeField_eq`). -/
noncomputable def tubeField (q : Y → E) (u v : Y → ℝ) (y : Y) : E :=
  if h : ∃ e : OpenPartialHomeomorph Y E, y ∈ e.source ∧ ∀ x ∈ e.source, e x = q x then
    tubeChartField u v (Classical.choose h) (q y)
  else 0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.tubeField_eq, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:284-292, lib 73afa41051ce.
theorem tubeField_eq {e : OpenPartialHomeomorph Y E} {y : Y} (hy : y ∈ e.source)
    (he : ∀ x ∈ e.source, e x = q x) : tubeField q u v y = tubeChartField u v e (q y) := by
  have h : ∃ e : OpenPartialHomeomorph Y E, y ∈ e.source ∧ ∀ x ∈ e.source, e x = q x :=
    ⟨e, hy, he⟩
  rw [tubeField, dite_eq_left h]
  have hs := localInverse_symm_eventuallyEq (Classical.choose_spec h).1 hy
    (Classical.choose_spec h).2 he
  unfold tubeChartField
  rw [(hs.fun_comp u).fderiv_eq, (hs.fun_comp v).fderiv_eq]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeCurve, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:296-299, lib 73afa41051ce.
/-- An integral curve of the tube field on `I`, staying in `W`. -/
def IsTubeCurve (q : Y → E) (W : Set Y) (u v : Y → ℝ) (γ : ℝ → Y) (I : Set ℝ) : Prop :=
  ContinuousOn γ I ∧ ∀ s ∈ I, γ s ∈ W ∧
    HasDerivWithinAt (fun s => q (γ s)) (tubeField q u v (γ s)) I s

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeCurve.mono, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:301-303, lib 73afa41051ce.
theorem IsTubeCurve.mono {γ : ℝ → Y} {I J : Set ℝ} (h : IsTubeCurve q W u v γ I)
    (hJ : J ⊆ I) : IsTubeCurve q W u v γ J :=
  ⟨h.1.mono hJ, fun s hs => ⟨(h.2 s (hJ hs)).1, (h.2 s (hJ hs)).2.mono hJ⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeCurve.comp_const_add, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:305-313, lib 73afa41051ce.
theorem IsTubeCurve.comp_const_add {γ : ℝ → Y} {I : Set ℝ} (h : IsTubeCurve q W u v γ I)
    (c : ℝ) : IsTubeCurve q W u v (fun s => γ (c + s)) ((c + ·) ⁻¹' I) := by
  refine ⟨h.1.comp (continuous_const_add c).continuousOn (mapsTo_preimage _ _),
    fun s hs => ⟨(h.2 _ hs).1, ?_⟩⟩
  have h1 := (h.2 _ hs).2
  have h2 : HasDerivWithinAt (fun s : ℝ => c + s) 1 ((c + ·) ⁻¹' I) s :=
    ((hasDerivAt_id s).const_add c).hasDerivWithinAt
  have := h1.scomp s h2 (mapsTo_preimage _ _)
  simpa [Function.comp_def] using this

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeCurve.hasDerivWithinAt_uv, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:315-341, lib 73afa41051ce.
/-- Along an integral curve, `u` and `v` increase at unit speed. -/
theorem IsTubeCurve.hasDerivWithinAt_uv (hT : TubeFunctions q W u v) {γ : ℝ → Y}
    {I : Set ℝ} (hγ : IsTubeCurve q W u v γ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivWithinAt (fun s => u (γ s)) 1 I s ∧ HasDerivWithinAt (fun s => v (γ s)) 1 I s := by
  obtain ⟨hγW, hγd⟩ := hγ.2 s hs
  obtain ⟨e, hye, he⟩ := hT.exists_tubeChart hγW
  have hξ : q (γ s) ∈ e.target := he.mem_target hye
  rw [tubeField_eq hye he.2.1] at hγd
  have hev : ∀ᶠ s' in 𝓝[I] s, γ s' ∈ e.source :=
    (hγ.1 s hs).tendsto.eventually_mem (e.open_source.mem_nhds hye)
  have hinv : ∀ᶠ s' in 𝓝[I] s, e.symm (q (γ s')) = γ s' :=
    hev.mono fun s' hs' => he.symm_q hs'
  constructor
  · have h1 := (he.hasFDerivAt_u hξ).comp_hasDerivWithinAt s hγd
    rw [show fderiv ℝ (u ∘ e.symm) (q (γ s)) (tubeChartField u v e (q (γ s))) = 1 from
      flowUnitVec_left (he.2.2.2.2 _ hξ)] at h1
    apply h1.congr_of_eventuallyEq
    · filter_upwards [hinv] with s' hs'
      simp only [Function.comp_apply, hs']
    · simp only [Function.comp_apply, he.symm_q hye]
  · have h1 := (he.hasFDerivAt_v hξ).comp_hasDerivWithinAt s hγd
    rw [show fderiv ℝ (v ∘ e.symm) (q (γ s)) (tubeChartField u v e (q (γ s))) = 1 from
      flowUnitVec_right (he.2.2.2.2 _ hξ)] at h1
    apply h1.congr_of_eventuallyEq
    · filter_upwards [hinv] with s' hs'
      simp only [Function.comp_apply, hs']
    · simp only [Function.comp_apply, he.symm_q hye]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeCurve.uv_eq, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:343-360, lib 73afa41051ce.
/-- Along an integral curve on a convex set, `u` and `v` increase by the elapsed time. -/
theorem IsTubeCurve.uv_eq (hT : TubeFunctions q W u v) {γ : ℝ → Y} {I : Set ℝ}
    (hγ : IsTubeCurve q W u v γ I) (hI : Convex ℝ I) {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I) :
    u (γ s') = u (γ s) + (s' - s) ∧ v (γ s') = v (γ s) + (s' - s) := by
  have key : ∀ f : Y → ℝ, (∀ t ∈ I, HasDerivWithinAt (fun s => f (γ s)) 1 I t) →
      f (γ s') = f (γ s) + (s' - s) := by
    intro f hf
    have h0 : ∀ t ∈ I, HasDerivWithinAt (fun s => f (γ s) - s) 0 I t := fun t ht => by
      have := (hf t ht).sub (hasDerivWithinAt_id t I)
      rw [sub_self] at this
      exact this
    have := hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h0 (fun _ _ => by simp)
      hs hs'
    have h2 : (f (γ s') - s') - (f (γ s) - s) = 0 := by
      simpa using this
    linarith
  exact ⟨key u fun t ht => (hγ.hasDerivWithinAt_uv hT ht).1,
    key v fun t ht => (hγ.hasDerivWithinAt_uv hT ht).2⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeCurve.eventually_eq, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:362-472, lib 73afa41051ce.
/-- Local uniqueness of integral curves of the tube field. -/
theorem IsTubeCurve.eventually_eq (hT : TubeFunctions q W u v) (hq : Continuous q)
    {γ δ : ℝ → Y} {c d : ℝ} (hγ : IsTubeCurve q W u v γ (Icc c d))
    (hδ : IsTubeCurve q W u v δ (Icc c d)) {s₁ : ℝ} (hs₁ : s₁ ∈ Icc c d)
    (heq : γ s₁ = δ s₁) : ∀ᶠ s in 𝓝[Icc c d] s₁, γ s = δ s := by
  obtain ⟨hzW, -⟩ := hγ.2 s₁ hs₁
  obtain ⟨e, hze, he⟩ := hT.exists_tubeChart hzW
  have hξ : q (γ s₁) ∈ e.target := he.mem_target hze
  have hC : ContDiffAt ℝ 1 (tubeChartField u v e) (q (γ s₁)) :=
    he.contDiffOn_field.contDiffAt (e.open_target.mem_nhds hξ)
  obtain ⟨Kl, S, hS, hLip⟩ := hC.exists_lipschitzOnWith
  set G := e.source ∩ q ⁻¹' S with hG_def
  have hG : G ∈ 𝓝 (γ s₁) :=
    inter_mem (e.open_source.mem_nhds hze) (hq.continuousAt.preimage_mem_nhds hS)
  have hγG : ∀ᶠ s in 𝓝[Icc c d] s₁, γ s ∈ G := (hγ.1 s₁ hs₁).tendsto.eventually_mem hG
  have hδG : ∀ᶠ s in 𝓝[Icc c d] s₁, δ s ∈ G :=
    (hδ.1 s₁ hs₁).tendsto.eventually_mem (heq ▸ hG)
  obtain ⟨η, hη, hηG⟩ : ∃ η > 0, ∀ s ∈ Icc c d, dist s s₁ < η → γ s ∈ G ∧ δ s ∈ G := by
    have := hγG.and hδG
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
    obtain ⟨η, hη, h⟩ := this
    exact ⟨η, hη, fun s hs hd => h hd hs⟩
  have hinj : ∀ s ∈ Icc c d, dist s s₁ < η → q (γ s) = q (δ s) → γ s = δ s := by
    intro s hs hd hqs
    obtain ⟨h1, h2⟩ := hηG s hs hd
    apply e.injOn h1.1 h2.1
    rw [he.2.1 _ h1.1, he.2.1 _ h2.1, hqs]
  have hderγ : ∀ s ∈ Icc c d, dist s s₁ < η →
      HasDerivWithinAt (fun s => q (γ s)) (tubeChartField u v e (q (γ s))) (Icc c d) s := by
    intro s hs hd
    have := (hγ.2 s hs).2
    rwa [tubeField_eq (hηG s hs hd).1.1 he.2.1] at this
  have hderδ : ∀ s ∈ Icc c d, dist s s₁ < η →
      HasDerivWithinAt (fun s => q (δ s)) (tubeChartField u v e (q (δ s))) (Icc c d) s := by
    intro s hs hd
    have := (hδ.2 s hs).2
    rwa [tubeField_eq (hηG s hs hd).2.1 he.2.1] at this
  have hqγ : ContinuousOn (fun s => q (γ s)) (Icc c d) := hq.comp_continuousOn hγ.1
  have hqδ : ContinuousOn (fun s => q (δ s)) (Icc c d) := hq.comp_continuousOn hδ.1
  -- forward in time
  have hright :
      EqOn (fun s => q (γ s)) (fun s => q (δ s)) (Icc s₁ (min (s₁ + η / 2) d)) := by
    have hsub : Icc s₁ (min (s₁ + η / 2) d) ⊆ Icc c d :=
      Icc_subset_Icc hs₁.1 (min_le_right _ _)
    have hdist : ∀ s ∈ Icc s₁ (min (s₁ + η / 2) d), dist s s₁ < η := by
      intro s hs
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2, min_le_left (s₁ + η / 2) d]
    have hnhds : ∀ t ∈ Ico s₁ (min (s₁ + η / 2) d), Icc c d ∈ 𝓝[≥] t := fun t ht =>
      Icc_mem_nhdsGE_of_mem ⟨(hsub (Ico_subset_Icc_self ht)).1,
        lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => tubeChartField u v e)
      (s := fun _ => S) (K := Kl)
    · intro t _
      exact hLip
    · exact hqγ.mono hsub
    · intro t ht
      exact (hderγ t (hsub (Ico_subset_Icc_self ht)) (hdist t (Ico_subset_Icc_self ht))
        ).mono_of_mem_nhdsWithin (hnhds t ht)
    · intro t ht
      exact (hηG t (hsub (Ico_subset_Icc_self ht)) (hdist t (Ico_subset_Icc_self ht))).1.2
    · exact hqδ.mono hsub
    · intro t ht
      exact (hderδ t (hsub (Ico_subset_Icc_self ht)) (hdist t (Ico_subset_Icc_self ht))
        ).mono_of_mem_nhdsWithin (hnhds t ht)
    · intro t ht
      exact (hηG t (hsub (Ico_subset_Icc_self ht)) (hdist t (Ico_subset_Icc_self ht))).2.2
    · simp only [heq]
  -- backward in time
  have hleft :
      EqOn (fun s => q (γ s)) (fun s => q (δ s)) (Icc (max (s₁ - η / 2) c) s₁) := by
    have hsub : Icc (max (s₁ - η / 2) c) s₁ ⊆ Icc c d :=
      Icc_subset_Icc (le_max_right _ _) hs₁.2
    have hdist : ∀ s ∈ Icc (max (s₁ - η / 2) c) s₁, dist s s₁ < η := by
      intro s hs
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.1, le_max_left (s₁ - η / 2) c]
    have hnhds : ∀ t ∈ Ioc (max (s₁ - η / 2) c) s₁, Icc c d ∈ 𝓝[≤] t := fun t ht =>
      Icc_mem_nhdsLE_of_mem ⟨lt_of_le_of_lt (le_max_right _ _) ht.1,
        (hsub (Ioc_subset_Icc_self ht)).2⟩
    apply ODE_solution_unique_of_mem_Icc_left (v := fun _ => tubeChartField u v e)
      (s := fun _ => S) (K := Kl)
    · intro t _
      exact hLip
    · exact hqγ.mono hsub
    · intro t ht
      exact (hderγ t (hsub (Ioc_subset_Icc_self ht)) (hdist t (Ioc_subset_Icc_self ht))
        ).mono_of_mem_nhdsWithin (hnhds t ht)
    · intro t ht
      exact (hηG t (hsub (Ioc_subset_Icc_self ht)) (hdist t (Ioc_subset_Icc_self ht))).1.2
    · exact hqδ.mono hsub
    · intro t ht
      exact (hderδ t (hsub (Ioc_subset_Icc_self ht)) (hdist t (Ioc_subset_Icc_self ht))
        ).mono_of_mem_nhdsWithin (hnhds t ht)
    · intro t ht
      exact (hηG t (hsub (Ioc_subset_Icc_self ht)) (hdist t (Ioc_subset_Icc_self ht))).2.2
    · simp only [heq]
  have hball : ∀ᶠ s in 𝓝[Icc c d] s₁, s ∈ Icc c d ∧ s ∈ ball s₁ (η / 2) :=
    eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₁ (half_pos hη)))
  filter_upwards [hball] with s ⟨hs, hd⟩
  rw [mem_ball] at hd
  apply hinj s hs (by linarith)
  rw [Real.dist_eq] at hd
  rcases le_total s s₁ with hle | hle
  · apply hleft
    refine ⟨max_le ?_ hs.1, hle⟩
    linarith [neg_abs_le (s - s₁)]
  · apply hright
    refine ⟨hle, le_min ?_ hs.2⟩
    linarith [le_abs_self (s - s₁)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.IsTubeCurve.eqOn, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:474-497, lib 73afa41051ce.
/-- Uniqueness of integral curves of the tube field on a closed interval. -/
theorem IsTubeCurve.eqOn (hT : TubeFunctions q W u v) (hq : Continuous q) [T2Space Y]
    {γ δ : ℝ → Y} {c d : ℝ} (hγ : IsTubeCurve q W u v γ (Icc c d))
    (hδ : IsTubeCurve q W u v δ (Icc c d)) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc c d)
    (heq : γ s₀ = δ s₀) : EqOn γ δ (Icc c d) := by
  intro s hs
  have key : γ s₀ = δ s₀ ↔ γ s = δ s := by
    refine isPreconnected_Icc.induction₂ (fun x y => (γ x = δ x ↔ γ y = δ y)) ?_ ?_ ?_ hs₀ hs
    · intro x hx
      by_cases hxe : γ x = δ x
      · filter_upwards [IsTubeCurve.eventually_eq hT hq hγ hδ hx hxe] with y hy
        simp [hxe, hy]
      · have h1 : Tendsto (fun y => (γ y, δ y)) (𝓝[Icc c d] x) (𝓝 (γ x, δ x)) :=
          (hγ.1 x hx).tendsto.prodMk_nhds (hδ.1 x hx).tendsto
        have h2 : ∀ᶠ y in 𝓝[Icc c d] x, (γ y, δ y) ∈ (diagonal Y)ᶜ :=
          h1.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds (by simpa using hxe))
        filter_upwards [h2] with y hy
        simp only [mem_compl_iff, mem_diagonal_iff] at hy
        simp [hxe, hy]
    · intro x y z _ _ _ h1 h2
      exact h1.trans h2
    · intro x y _ _ h
      exact h.symm
  exact key.1 heq

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TubeFunctions.exists_local_flow, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:501-536, lib 73afa41051ce.
/-- Near any point of `W`, the tube field has a local flow, continuous in the initial point and
the time, whose flow lines are integral curves. -/
theorem TubeFunctions.exists_local_flow (hT : TubeFunctions q W u v) (hq : Continuous q)
    {y₀ : Y} (hy₀ : y₀ ∈ W) :
    ∃ (O : Set Y) (ε : ℝ) (φ : Y → ℝ → Y), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ W ∧ 0 < ε ∧
      ContinuousOn (fun p : Y × ℝ => φ p.1 p.2) (O ×ˢ Icc (-ε) ε) ∧
      ∀ y ∈ O, φ y 0 = y ∧ IsTubeCurve q W u v (φ y) (Icc (-ε) ε) := by
  obtain ⟨e, hye, he⟩ := hT.exists_tubeChart hy₀
  have hξ : q y₀ ∈ e.target := he.mem_target hye
  obtain ⟨r, hr, ε, hε, α, hα, hcont⟩ := exists_local_ode_flow (e.open_target.mem_nhds hξ)
    (he.contDiffOn_field.contDiffAt (e.open_target.mem_nhds hξ))
  set O := e.source ∩ q ⁻¹' ball (q y₀) r with hO_def
  have hO : IsOpen O := e.open_source.inter (isOpen_ball.preimage hq)
  have hOB : ∀ y ∈ O, q y ∈ closedBall (q y₀) r := fun y hy => ball_subset_closedBall hy.2
  refine ⟨O, ε, fun y t => e.symm (α (q y) t), hO, ⟨hye, (show q y₀ ∈ ball (q y₀) r from mem_ball_self hr)⟩,
    fun y hy => he.1 hy.1, hε, ?_, ?_⟩
  · have h1 : ContinuousOn (fun p : Y × ℝ => α (q p.1) p.2) (O ×ˢ Icc (-ε) ε) :=
      hcont.comp ((hq.comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun p hp => ⟨hOB _ hp.1, hp.2⟩)
    exact e.continuousOn_symm.comp h1 (fun p hp => ((hα _ (hOB _ hp.1)).2 p.2 hp.2).2)
  · intro y hy
    have hyB := hOB y hy
    have hmem : ∀ t ∈ Icc (-ε) ε, α (q y) t ∈ e.target := fun t ht =>
      ((hα _ hyB).2 t ht).2
    have hqe : ∀ t ∈ Icc (-ε) ε, q (e.symm (α (q y) t)) = α (q y) t := fun t ht =>
      he.q_symm (hmem t ht)
    refine ⟨?_, ?_, fun s hs => ⟨?_, ?_⟩⟩
    · show e.symm (α (q y) 0) = y
      rw [(hα _ hyB).1, he.symm_q hy.1]
    · exact e.continuousOn_symm.comp
        (HasDerivWithinAt.continuousOn fun t ht => ((hα _ hyB).2 t ht).1) hmem
    · exact he.1 (e.map_target (hmem s hs))
    · show HasDerivWithinAt (fun s => q (e.symm (α (q y) s)))
        (tubeField q u v (e.symm (α (q y) s))) (Icc (-ε) ε) s
      rw [tubeField_eq (e.map_target (hmem s hs)) he.2.1, hqe s hs]
      exact ((hα _ hyB).2 s hs).1.congr (fun t ht => hqe t ht) (hqe s hs)

end Charts
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Metric Filter
open scoped ContDiff NNReal

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.TubeFunctions.exists_flow, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Flow.lean:540-664, lib 73afa41051ce.
/-- A local flow increasing both tube functions at unit speed. -/
theorem TubeFunctions.exists_flow {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E}
    (hq : IsLocalHomeomorph q) {W : Set Y} {u v : Y → ℝ} (h : TubeFunctions q W u v)
    {K : Set Y} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ (W₁ W₂ : Set Y) (T : ℝ) (Φ : Y → ℝ → Y),
      IsOpen W₁ ∧ IsOpen W₂ ∧ K ⊆ W₂ ∧ W₂ ⊆ W₁ ∧ W₁ ⊆ W ∧ 0 < T ∧
      ContinuousOn (fun p : Y × ℝ => Φ p.1 p.2) (W₁ ×ˢ Icc (-T) T) ∧
      (∀ y ∈ W₁, Φ y 0 = y) ∧
      (∀ y ∈ W₁, ∀ t ∈ Icc (-T) T,
        Φ y t ∈ W ∧ u (Φ y t) = u y + t ∧ v (Φ y t) = v y + t) ∧
      (∀ y ∈ W₁, ∀ t ∈ Icc (-T) T, Φ y t ∈ W₁ → Φ (Φ y t) (-t) = y) ∧
      (∀ y ∈ W₂, ∀ t ∈ Icc (-T) T, Φ y t ∈ W₁) := by
  classical
  have hqc : Continuous q := hq.continuous
  -- local flows near every point of `W`
  have : Nonempty (Y → ℝ → Y) := ⟨fun y _ => y⟩
  have hloc := fun y (hy : y ∈ W) => h.exists_local_flow hqc hy
  choose! O ε φ hOopen hyO hOW hε hφcont hφ using hloc
  -- finitely many of them cover `K`
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover O
    (fun x hx => (hOopen x (hKW hx)).mem_nhds (hyO x (hKW hx)))
  obtain ⟨T, hT0, hTε⟩ : ∃ T : ℝ, 0 < T ∧ ∀ x ∈ t, T ≤ ε x := by
    have : ∀ᶠ T in 𝓝[>] (0 : ℝ), 0 < T ∧ ∀ x ∈ t, T ≤ ε x := by
      refine eventually_mem_nhdsWithin.and
        ((Filter.eventually_all_finset t).2 fun x hx => ?_)
      exact nhdsWithin_le_nhds (eventually_le_nhds (hε x (hKW (htK x hx))))
    exact this.exists
  set W₁ := ⋃ x ∈ t, O x with hW₁_def
  have hW₁open : IsOpen W₁ := isOpen_biUnion fun x hx => hOopen x (hKW (htK x hx))
  have hW₁W : W₁ ⊆ W := iUnion₂_subset fun x hx => hOW x (hKW (htK x hx))
  have hTI : ∀ x ∈ t, Icc (-T) T ⊆ Icc (-ε x) (ε x) := fun x hx =>
    Icc_subset_Icc (by linarith [hTε x hx]) (hTε x hx)
  have h0I : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
  -- the flow: the value of the integral curve on `[-T, T]` through `y`
  set Φ : Y → ℝ → Y := fun y =>
    if hy : ∃ γ : ℝ → Y, IsTubeCurve q W u v γ (Icc (-T) T) ∧ γ 0 = y then
      Classical.choose hy else fun _ => y with hΦ_def
  have hΦ_of : ∀ y, (∃ γ : ℝ → Y, IsTubeCurve q W u v γ (Icc (-T) T) ∧ γ 0 = y) →
      IsTubeCurve q W u v (Φ y) (Icc (-T) T) ∧ Φ y 0 = y := by
    intro y hy
    simp only [Φ, dite_eq_left hy]
    exact Classical.choose_spec hy
  have hloc' : ∀ x ∈ t, ∀ y ∈ O x,
      IsTubeCurve q W u v (φ x y) (Icc (-T) T) ∧ φ x y 0 = y := fun x hx y hy =>
    ⟨((hφ x (hKW (htK x hx)) y hy).2).mono (hTI x hx), (hφ x (hKW (htK x hx)) y hy).1⟩
  have hΦW₁ : ∀ y ∈ W₁, IsTubeCurve q W u v (Φ y) (Icc (-T) T) ∧ Φ y 0 = y := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    exact hΦ_of y ⟨φ x y, hloc' x hx y hyx⟩
  have hΦeq : ∀ x ∈ t, ∀ y ∈ O x, EqOn (Φ y) (φ x y) (Icc (-T) T) := by
    intro x hx y hy
    have h1 := hΦW₁ y (mem_iUnion₂.2 ⟨x, hx, hy⟩)
    have h2 := hloc' x hx y hy
    exact IsTubeCurve.eqOn h hqc h1.1 h2.1 h0I (h1.2.trans h2.2.symm)
  -- continuity: near each point, `Φ` is one of the finitely many local flows
  have hcontΦ : ContinuousOn (fun p : Y × ℝ => Φ p.1 p.2) (W₁ ×ˢ Icc (-T) T) := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp.1
    have h1 : ContinuousWithinAt (fun p : Y × ℝ => φ x p.1 p.2) (O x ×ˢ Icc (-T) T) p :=
      ((hφcont x (hKW (htK x hx))).mono (prod_mono subset_rfl (hTI x hx))) p ⟨hpx, hp.2⟩
    have h2 : ContinuousWithinAt (fun p : Y × ℝ => Φ p.1 p.2) (O x ×ˢ Icc (-T) T) p :=
      h1.congr (fun p' hp' => hΦeq x hx p'.1 hp'.1 hp'.2) (hΦeq x hx p.1 hpx hp.2)
    have hnhds : O x ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
      ((hOopen x (hKW (htK x hx))).prod isOpen_univ).mem_nhds ⟨hpx, trivial⟩
    rw [← continuousWithinAt_inter hnhds]
    exact h2.mono (fun p' hp' => ⟨hp'.2.1, hp'.1.2⟩)
  -- the inverse property, by uniqueness of integral curves
  have hinv : ∀ y ∈ W₁, ∀ s ∈ Icc (-T) T, Φ y s ∈ W₁ → Φ (Φ y s) (-s) = y := by
    intro y hy s hs hz
    have hγ := hΦW₁ y hy
    have hδ := hΦW₁ (Φ y s) hz
    have hJ1 : Icc (min (-s) 0) (max (-s) 0) ⊆ Icc (-T) T :=
      Icc_subset_Icc (le_min (by linarith [hs.2]) (by linarith))
        (max_le (by linarith [hs.1]) (by linarith))
    have hJ2 : Icc (min (-s) 0) (max (-s) 0) ⊆ (s + ·) ⁻¹' Icc (-T) T := by
      intro r hr
      simp only [mem_preimage, mem_Icc]
      have h1 := hr.1
      have h2 := hr.2
      rcases le_total s 0 with hs0 | hs0
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at *
        constructor <;> linarith [hs.1, hs.2]
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at *
        constructor <;> linarith [hs.1, hs.2]
    have hshift := (hγ.1.comp_const_add s).mono hJ2
    have hδJ := hδ.1.mono hJ1
    have heq := IsTubeCurve.eqOn h hqc hδJ hshift (s₀ := 0)
      ⟨min_le_right _ _, le_max_right _ _⟩ (by simp [hδ.2])
    have := heq ⟨min_le_left _ _, le_max_left _ _⟩
    simpa [hγ.2] using this
  -- shrinking the time so that flow lines from a neighbourhood of `K` stay in `W₁`
  obtain ⟨n, hn_open, hn⟩ := (_root_.continuousOn_iff'.1 hcontΦ) W₁ hW₁open
  have hKW₁ : K ⊆ W₁ := hKt
  have hKn : K ×ˢ ({0} : Set ℝ) ⊆ n := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    simp only [mem_singleton_iff] at hs
    subst hs
    have hyW₁ : y ∈ W₁ := hKW₁ hy
    have : (y, (0 : ℝ)) ∈ (fun p : Y × ℝ => Φ p.1 p.2) ⁻¹' W₁ ∩ (W₁ ×ˢ Icc (-T) T) :=
      ⟨by simp only [mem_preimage, (hΦW₁ y hyW₁).2, hyW₁], hyW₁, h0I⟩
    rw [hn] at this
    exact this.1
  obtain ⟨V, Z, hV, hZ, hKV, h0Z, hVZ⟩ :=
    generalized_tube_lemma hK isCompact_singleton hn_open hKn
  obtain ⟨τ, hτ, hτZ⟩ := Metric.isOpen_iff.1 hZ 0 (h0Z rfl)
  have hT'T : min T (τ / 2) ≤ T := min_le_left _ _
  have hIT : Icc (-min T (τ / 2)) (min T (τ / 2)) ⊆ Icc (-T) T :=
    Icc_subset_Icc (by linarith) hT'T
  refine ⟨W₁, V ∩ W₁, min T (τ / 2), Φ, hW₁open, hV.inter hW₁open,
    fun y hy => ⟨hKV hy, hKW₁ hy⟩, inter_subset_right, hW₁W, lt_min hT0 (half_pos hτ),
    hcontΦ.mono (prod_mono subset_rfl hIT), fun y hy => (hΦW₁ y hy).2, ?_,
    fun y hy s hs => hinv y hy s (hIT hs), ?_⟩
  · intro y hy s hs
    have hγ := hΦW₁ y hy
    have huv := hγ.1.uv_eq h (convex_Icc _ _) h0I (hIT hs)
    rw [hγ.2, sub_zero] at huv
    exact ⟨(hγ.1.2 s (hIT hs)).1, huv.1, huv.2⟩
  · intro y hy s hs
    have hsZ : s ∈ Z := by
      apply hτZ
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_right T (τ / 2)]
    have hmem : (y, s) ∈ n ∩ (W₁ ×ˢ Icc (-T) T) := ⟨hVZ ⟨hy.1, hsZ⟩, hy.2, hIT hs⟩
    rw [← hn] at hmem
    exact hmem.1

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
