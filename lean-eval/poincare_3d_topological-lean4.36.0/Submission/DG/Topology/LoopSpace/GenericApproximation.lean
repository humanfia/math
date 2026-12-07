-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/CurvePerturbation.lean, DifferentialGeometry/Topology/Manifold/Coincidences.lean, DifferentialGeometry/Topology/LoopSpace/FiniteSelfIntersections.lean, DifferentialGeometry/Topology/LoopSpace/FamilyDerivatives.lean, DifferentialGeometry/Topology/Compactness/Perturbation.lean, DifferentialGeometry/Topology/Manifold/MapPerturbation.lean, DifferentialGeometry/Topology/Manifold/TransversePerturbation.lean, DifferentialGeometry/Topology/LoopSpace/TransversePerturbation.lean, DifferentialGeometry/Topology/LoopSpace/GenericApproximation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Submission.DG.Analysis.Calculus.Sard
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.DiscreteSubset
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Submission.DG.Topology.VectorField.PartialDiffeomorphLinearization
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Submission.DG.External.CanonicalTopology.Topology.LoopSpace.Basic
import Submission.DG.Topology.Manifold.AddCircle
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Submission.DG.Analysis.Calculus.IteratedDerivative.Families
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Submission.DG.Topology.Compactness.Nonvanishing
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Chart
import Submission.DG.Topology.Compactness.FiniteRefinement
import Submission.DG.Topology.LoopSpace.ImmersionStability

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/CurvePerturbation.lean ======
section


noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasFDerivAt_curve_perturbation_parameter
    (c : ℝ × ℝ → F) (ρ : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) (v : F) :
    HasFDerivAt (fun w : F =>
      (c (q.1, q.2.1) - ρ (q.1, q.2.1) • w) -
      (c (q.1, q.2.2) - ρ (q.1, q.2.2) • w))
      ((ρ (q.1, q.2.2) - ρ (q.1, q.2.1)) • ContinuousLinearMap.id ℝ F) v := by
  let L : F →L[ℝ] F :=
    (ρ (q.1, q.2.2) - ρ (q.1, q.2.1)) • ContinuousLinearMap.id ℝ F
  have h : HasFDerivAt (fun w : F => (c (q.1, q.2.1) - c (q.1, q.2.2)) + L w) L v :=
    L.hasFDerivAt.const_add _
  convert h using 1
  funext w
  change c (q.1, q.2.1) - ρ (q.1, q.2.1) • w -
      (c (q.1, q.2.2) - ρ (q.1, q.2.2) • w) =
    c (q.1, q.2.1) - c (q.1, q.2.2) + (ρ (q.1, q.2.2) - ρ (q.1, q.2.1)) • w
  rw [sub_smul]
  abel

theorem surjective_fderiv_curve_perturbation_parameter
    (c : ℝ × ℝ → F) (ρ : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) (v : F)
    (hρ : ρ (q.1, q.2.1) ≠ ρ (q.1, q.2.2)) :
    Function.Surjective (fderiv ℝ (fun w : F =>
      (c (q.1, q.2.1) - ρ (q.1, q.2.1) • w) -
      (c (q.1, q.2.2) - ρ (q.1, q.2.2) • w)) v) := by
  rw [(hasFDerivAt_curve_perturbation_parameter c ρ q v).fderiv]
  intro z
  refine ⟨(ρ (q.1, q.2.2) - ρ (q.1, q.2.1))⁻¹ • z, ?_⟩
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr hρ.symm), one_smul]

theorem hasCompactSupport_curve_perturbation_sub
    (c : ℝ × ℝ → F) {ρ : ℝ × ℝ → ℝ} (hρ : HasCompactSupport ρ) (v : F) :
    HasCompactSupport (fun p => (c p - ρ p • v) - c p) := by
  convert (hρ.smul_right (f' := fun _ => v)).neg using 1
  funext p
  simp only [Pi.neg_apply]
  abel

theorem contDiffOn_curve_spacetime_perturbation
    {c : ℝ × ℝ → F} {ρ : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (hc : ContDiffOn ℝ ∞ c O) (hρ : ContDiffOn ℝ ∞ ρ O) :
    ContDiffOn ℝ ∞ (fun q : F × (ℝ × ℝ) =>
      (q.2.1, c q.2 - ρ q.2 • q.1)) (univ ×ˢ O) :=
  (contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
    ((hc.comp (s := (univ : Set F) ×ˢ O) contDiffOn_snd (fun _ h => h.2)).sub
      ((hρ.comp (s := (univ : Set F) ×ˢ O) contDiffOn_snd (fun _ h => h.2)).smul contDiffOn_fst))


theorem exists_pos_curve_perturbation_mem_open
    {c : ℝ × ℝ → F} {p₀ : ℝ × ℝ}
    (φ : ContDiffBump p₀) (hc : ContinuousOn c (closedBall p₀ φ.rOut)) {U : Set F} (hU : IsOpen U)
    (hcU : ∀ p ∈ closedBall p₀ φ.rOut, c p ∈ U) :
    ∃ δ > 0, ∀ v : F, ‖v‖ < δ → ∀ p, c p ∈ U → c p - φ p • v ∈ U := by
  have hcompact : IsCompact (c '' closedBall p₀ φ.rOut) :=
    (isCompact_closedBall p₀ φ.rOut).image_of_continuousOn hc
  obtain ⟨δ, hδ, hδU⟩ := hcompact.exists_cthickening_subset_open hU
    (by rintro _ ⟨p, hp, rfl⟩; exact hcU p hp)
  refine ⟨δ, hδ, fun v hv p hp => ?_⟩
  by_cases hpB : p ∈ closedBall p₀ φ.rOut
  · apply hδU
    apply mem_cthickening_of_dist_le _ (c p) δ (c '' closedBall p₀ φ.rOut) (by exact ⟨p, hpB, rfl⟩)
    have hdist : dist (c p - φ p • v) (c p) ≤ ‖v‖ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg φ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg v) φ.le_one
    exact hdist.trans hv.le
  · have hzero : φ p = 0 := φ.zero_of_le_dist (not_le.mp hpB).le
    simpa only [hzero, zero_smul, sub_zero] using hp

private theorem exists_norm_lt_regular_value_on
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {f : E → F} {U : Set E}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : F, ‖v‖ < ε ∧ ∀ x ∈ U, f x = v → Function.Surjective (fderiv ℝ f x) := by
  borelize F
  let μ : Measure F := MeasureTheory.Measure.addHaar
  have hnull : μ (f '' {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x)}) = 0 :=
    hf.sard hU μ
  have hae : ∀ᵐ v ∂μ, ∀ x ∈ U, f x = v → Function.Surjective (fderiv ℝ f x) := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem).mp hnull] with v hv x hx heq
    by_contra hn
    exact hv ⟨x, ⟨hx, hn⟩, heq⟩
  obtain ⟨v, hv, hreg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos μ 0 hε).ne' (ae_restrict_of_ae hae)
  exact ⟨v, by simpa only [mem_ball, dist_zero_right] using hv, hreg⟩

theorem exists_small_curve_perturbation_transverse_on_disjoint_arcs
    [FiniteDimensional ℝ F] {c : ℝ × ℝ → F} {O : Set (ℝ × ℝ)}
    (hc : ContDiffOn ℝ ∞ c O)
    {p₀ : ℝ × ℝ} (φ : ContDiffBump p₀) {V : Set F} (hV : IsOpen V)
    (hsupp : closedBall p₀ φ.rOut ⊆ O)
    (hcV : ∀ p ∈ closedBall p₀ φ.rOut, c p ∈ V)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hpairs : ∀ q ∈ U, (q.1, q.2.1) ∈ O ∧ (q.1, q.2.2) ∈ O)
    (hleft : ∀ q ∈ U, (q.1, q.2.1) ∈ closedBall p₀ φ.rIn)
    (hright : ∀ q ∈ U, φ.rOut ≤ dist (q.1, q.2.2) p₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : F, ‖v‖ < ε ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1, c p - φ p • v)) O ∧
      HasCompactSupport (fun p => (c p - φ p • v) - c p) ∧
      (∀ p, φ.rOut ≤ dist p p₀ → c p - φ p • v = c p) ∧
      (∀ p, ‖(c p - φ p • v) - c p‖ < ε) ∧
      (∀ p, c p ∈ V → c p - φ p • v ∈ V) ∧
      (∀ q ∈ U, Function.Surjective (fderiv ℝ (fun w : F =>
        (c (q.1, q.2.1) - φ (q.1, q.2.1) • w) -
        (c (q.1, q.2.2) - φ (q.1, q.2.2) • w)) v)) ∧
      ∀ q ∈ U,
        c (q.1, q.2.1) - φ (q.1, q.2.1) • v =
          c (q.1, q.2.2) - φ (q.1, q.2.2) • v →
        Function.Surjective (fderiv ℝ (fun r : ℝ × ℝ × ℝ =>
          (c (r.1, r.2.1) - φ (r.1, r.2.1) • v) -
          (c (r.1, r.2.2) - φ (r.1, r.2.2) • v)) q) := by
  let f : ℝ × ℝ × ℝ → F := fun q => c (q.1, q.2.1) - c (q.1, q.2.2)
  have hf : ContDiffOn ℝ ∞ f U :=
    (hc.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun q hq => (hpairs q hq).1)).sub
      (hc.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
        (fun q hq => (hpairs q hq).2))
  obtain ⟨δ, hδ, hδV⟩ := exists_pos_curve_perturbation_mem_open φ
    (hc.continuousOn.mono hsupp) hV hcV
  obtain ⟨v, hv, hreg⟩ := exists_norm_lt_regular_value_on hf hU (lt_min hε hδ)
  have hvε : ‖v‖ < ε := hv.trans_le (min_le_left _ _)
  have hvδ : ‖v‖ < δ := hv.trans_le (min_le_right _ _)
  have hφleft (q : ℝ × ℝ × ℝ) (hq : q ∈ U) : φ (q.1, q.2.1) = 1 :=
    φ.one_of_mem_closedBall (hleft q hq)
  have hφright (q : ℝ × ℝ × ℝ) (hq : q ∈ U) : φ (q.1, q.2.2) = 0 :=
    φ.zero_of_le_dist (hright q hq)
  refine ⟨v, hvε, contDiffOn_fst.prodMk (hc.sub (φ.contDiff.contDiffOn.smul contDiffOn_const)),
    hasCompactSupport_curve_perturbation_sub c φ.hasCompactSupport v, ?_, ?_,
    hδV v hvδ, ?_, ?_⟩
  · intro p hp
    rw [φ.zero_of_le_dist hp, zero_smul, sub_zero]
  · intro p
    have hnorm : ‖(c p - φ p • v) - c p‖ ≤ ‖v‖ := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg φ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg v) φ.le_one
    exact hnorm.trans_lt hvε
  · intro q hq
    apply surjective_fderiv_curve_perturbation_parameter
    rw [hφleft q hq, hφright q hq]
    exact one_ne_zero
  · intro q hq hcollision
    have heq : (fun r : ℝ × ℝ × ℝ =>
        (c (r.1, r.2.1) - φ (r.1, r.2.1) • v) -
        (c (r.1, r.2.2) - φ (r.1, r.2.2) • v)) =ᶠ[𝓝 q] fun r => f r - v := by
      filter_upwards [hU.mem_nhds hq] with r hr
      simp only [hφleft r hr, hφright r hr, one_smul, zero_smul, sub_zero, f]
      abel
    rw [heq.fderiv_eq, fderiv_sub_const]
    apply hreg q hq
    dsimp only [f]
    simp only [hφleft q hq, hφright q hq, one_smul, zero_smul, sub_zero] at hcollision
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hcollision).trans (add_comm _ _))

end DifferentialGeometry.Calculus

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/CurvePerturbation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/Coincidences.lean ======
section


noncomputable section

open Set Filter Manifold
open scoped Topology Manifold

namespace DifferentialGeometry.Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem eventually_eq_of_hasFDerivWithinAt_injective
    {f : E → F} {K : Set E} {x : E} {L : E →L[ℝ] F}
    (hf : HasFDerivWithinAt f L K x) (hL : Function.Injective L) :
    ∀ᶠ y in 𝓝[K] x, f y = f x → y = x := by
  obtain ⟨C, _, hC⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hL
  have hne : ∀ᶠ y in 𝓝 x, y ∈ K \ {x} → f y ≠ f x :=
    eventually_nhdsWithin_iff.mp (hf.eventually_ne (c := f x) ⟨C, hC⟩)
  filter_upwards [hne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyK heq
  by_contra hyx
  exact hy ⟨hyK, hyx⟩ heq

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

private theorem eventually_eq_of_hasMFDerivWithinAt_sub_injective
    {f g : Q → M} {K : Set Q} {x : Q} {L R : E →L[ℝ] F}
    (hf : HasMFDerivWithinAt I J f K x L)
    (hg : HasMFDerivWithinAt I J g K x R)
    (hfg : f x = g x) (hLR : Function.Injective (L - R)) :
    ∀ᶠ y in 𝓝[K] x, f y = g y → y = x := by
  let c := extChartAt J (f x)
  let d := extChartAt I x
  have hf' : HasFDerivWithinAt (fun z => c (f (d.symm z))) L
      (d.symm ⁻¹' K ∩ range I) (d x) := by
    simpa only [writtenInExtChartAt, Function.comp_def, c, d] using! hf.2
  have hg' : HasFDerivWithinAt (fun z => c (g (d.symm z))) R
      (d.symm ⁻¹' K ∩ range I) (d x) := by
    simpa only [writtenInExtChartAt, Function.comp_def, c, d, hfg] using! hg.2
  have h := eventually_eq_of_hasFDerivWithinAt_injective (hf'.sub hg') hLR
  have ht : Tendsto d (𝓝[K] x) (𝓝[d.symm ⁻¹' K ∩ range I] d x) := by
    change map (extChartAt I x) (𝓝[K] x) ≤ _
    rw [map_extChartAt_nhdsWithin]
  filter_upwards [ht.eventually h, extChartAt_source_mem_nhdsWithin (I := I) (s := K) x]
    with y hy hys heq
  apply (extChartAt I x).injOn hys (mem_extChartAt_source x)
  apply hy
  simp only [Pi.sub_apply, d, (extChartAt I x).left_inv hys, extChartAt_to_inv,
    heq, hfg, sub_self]

theorem finite_coincidences_of_hasMFDerivWithinAt_sub_injective [T2Space M]
    {f g : Q → M} {K : Set Q} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hderiv : ∀ x ∈ K, f x = g x → ∃ L R : E →L[ℝ] F,
      HasMFDerivWithinAt I J f K x L ∧
      HasMFDerivWithinAt I J g K x R ∧ Function.Injective (L - R)) :
    {x | x ∈ K ∧ f x = g x}.Finite := by
  have hcompact : IsCompact {x | x ∈ K ∧ f x = g x} := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hc : IsClosed {x : K | f x = g x} := isClosed_eq hf.domRestrict hg.domRestrict
    have hi := hc.isCompact.image continuous_subtype_val
    convert hi using 1
    ext x
    constructor
    · rintro ⟨hx, hfg⟩
      exact ⟨⟨x, hx⟩, hfg, rfl⟩
    · rintro ⟨y, hfg, rfl⟩
      exact ⟨y.2, hfg⟩
  apply hcompact.finite
  apply IsDiscrete.of_nhdsWithin
  intro x hx
  rw [Filter.le_pure_iff]
  obtain ⟨L, R, hL, hR, hLR⟩ := hderiv x hx.1 hx.2
  have h := eventually_eq_of_hasMFDerivWithinAt_sub_injective hL hR hx.2 hLR
  filter_upwards [h.filter_mono (nhdsWithin_mono x (s := {y | y ∈ K ∧ f y = g y}) (fun _ h => h.1)),
    self_mem_nhdsWithin] with y hy hyS
  exact hy hyS.2

theorem finite_coincidences_of_mfderivWithin_sub_injective [T2Space M]
    {f g : Q → M} {K : Set Q} (hK : IsCompact K)
    (hf : MDifferentiableOn I J f K)
    (hg : MDifferentiableOn I J g K)
    (htrans : ∀ x ∈ K, f x = g x → Function.Injective
      ((show E →L[ℝ] F from mfderivWithin I J f K x) -
        (show E →L[ℝ] F from mfderivWithin I J g K x))) :
    {x | x ∈ K ∧ f x = g x}.Finite := by
  apply finite_coincidences_of_hasMFDerivWithinAt_sub_injective (I := I) (J := J) hK hf.continuousOn hg.continuousOn
  intro x hx hfg
  exact ⟨_, _, (hf x hx).hasMFDerivWithinAt, (hg x hx).hasMFDerivWithinAt, htrans x hx hfg⟩

theorem finite_coincidences_of_mfderivWithin_sub_surjective [T2Space M]
    [FiniteDimensional ℝ F] (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f g : Q → M} {K : Set Q} (hK : IsCompact K)
    (hf : MDifferentiableOn I J f K)
    (hg : MDifferentiableOn I J g K)
    (htrans : ∀ x ∈ K, f x = g x → Function.Surjective
      ((show E →L[ℝ] F from mfderivWithin I J f K x) -
        (show E →L[ℝ] F from mfderivWithin I J g K x))) :
    {x | x ∈ K ∧ f x = g x}.Finite := by
  apply finite_coincidences_of_mfderivWithin_sub_injective (I := I) hK hf hg
  intro x hx hfg
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
    (htrans x hx hfg)

end DifferentialGeometry.Topology
end

noncomputable section

open Set Filter Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Topology

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ G HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I 1 Q]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J 1 M]
  [T2Space M]

theorem eventually_injective_mfderiv_sub_at_coincidences_on_isCompact
    {f g : P → Q → M} {K : Set Q} (hK : IsCompact K) {a : P}
    (hf : ∀ x ∈ K, ContMDiffAt (IP.prod I) J 1 (Function.uncurry f) (a, x))
    (hg : ∀ x ∈ K, ContMDiffAt (IP.prod I) J 1 (Function.uncurry g) (a, x))
    (hreg : ∀ x ∈ K, f a x = g a x → Function.Injective
      ((show E →L[ℝ] F from mfderiv I J (f a) x) - (show E →L[ℝ] F from mfderiv I J (g a) x))) :
    ∀ᶠ b in 𝓝 a, ∀ x ∈ K, f b x = g b x → Function.Injective
      ((show E →L[ℝ] F from mfderiv I J (f b) x) - (show E →L[ℝ] F from mfderiv I J (g b) x)) := by
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  by_cases heq : f a x = g a x
  · let A : P × Q → E →L[ℝ] F :=
      inTangentCoordinates I J Prod.snd (fun p : P × Q => f p.1 p.2)
        (fun p => mfderiv I J (f p.1) p.2) (a, x)
    let B : P × Q → E →L[ℝ] F :=
      inTangentCoordinates I J Prod.snd (fun p : P × Q => g p.1 p.2)
        (fun p => mfderiv I J (g p.1) p.2) (a, x)
    have hA : ContinuousAt A (a, x) := by
      have hbase : ContMDiffAt ((IP.prod I).prod I) J 1
          (fun q : (P × Q) × Q => f q.1.1 q.2) ((a, x), x) :=
        (hf x hx).comp ((a, x), x) (contMDiffAt_fst.fst.prodMk contMDiffAt_snd)
      exact (hbase.mfderiv (fun p : P × Q => f p.1) Prod.snd
        contMDiffAt_snd (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt
    have hB : ContinuousAt B (a, x) := by
      have hbase : ContMDiffAt ((IP.prod I).prod I) J 1
          (fun q : (P × Q) × Q => g q.1.1 q.2) ((a, x), x) :=
        (hg x hx).comp ((a, x), x) (contMDiffAt_fst.fst.prodMk contMDiffAt_snd)
      exact (hbase.mfderiv (fun p : P × Q => g p.1) Prod.snd
        contMDiffAt_snd (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt
    have hA0 : A (a, x) = mfderiv I J (f a) x := by
      dsimp only [A]
      erw [inTangentCoordinates_eq_mfderiv_comp_abuse (f := Prod.snd)
        (g := fun p : P × Q => f p.1 p.2) (x₀ := (a, x)) (x := (a, x))
        (mem_chart_source H x) (mem_chart_source H' (f a x))]
      simp only [mfderiv_extChartAt_self, mfderivWithin_range_extChartAt_symm]
      ext v
      rfl
    have hB0 : B (a, x) = mfderiv I J (g a) x := by
      dsimp only [B]
      erw [inTangentCoordinates_eq_mfderiv_comp_abuse (f := Prod.snd)
        (g := fun p : P × Q => g p.1 p.2) (x₀ := (a, x)) (x := (a, x))
        (mem_chart_source H x) (mem_chart_source H' (g a x))]
      simp only [mfderiv_extChartAt_self, mfderivWithin_range_extChartAt_symm]
      ext v
      rfl
    have hAB : ∀ᶠ p : P × Q in 𝓝 (a, x), Function.Injective (A p - B p) := by
      apply (hA.sub hB).preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
      change Function.Injective (A (a, x) - B (a, x))
      rw [hA0, hB0]
      exact hreg x hx heq
    have hsource : ∀ᶠ p : P × Q in 𝓝 (a, x), p.2 ∈ (chartAt H x).source :=
      continuous_snd.continuousAt.eventually
        ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
    have htarget : ∀ᶠ p : P × Q in 𝓝 (a, x), f p.1 p.2 ∈ (chartAt H' (f a x)).source :=
      (hf x hx).continuousAt.eventually
        ((chartAt H' (f a x)).open_source.mem_nhds (mem_chart_source H' (f a x)))
    filter_upwards [hAB, hsource, htarget] with p hp hps hpt hpeq
    have hBs : g p.1 p.2 ∈ (chartAt H' (g a x)).source := by rwa [← heq, ← hpeq]
    have hident : A p - B p =
        (mfderiv J 𝓘(ℝ, F) (extChartAt J (f a x)) (f p.1 p.2)).comp
          (((show E →L[ℝ] F from mfderiv I J (f p.1) p.2) - (show E →L[ℝ] F from mfderiv I J (g p.1) p.2)).comp
            (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
              (extChartAt I x p.2))) := by
      dsimp only [A, B]
      erw [inTangentCoordinates_eq_mfderiv_comp (f := Prod.snd)
        (g := fun p : P × Q => f p.1 p.2) (x₀ := (a, x)) (x := p) hps hpt,
        inTangentCoordinates_eq_mfderiv_comp (f := Prod.snd)
        (g := fun p : P × Q => g p.1 p.2) (x₀ := (a, x)) (x := p) hps hBs]
      rw [← heq, ← hpeq]
      ext v
      change _ - _ = (mfderiv J 𝓘(ℝ, F) (extChartAt J (f a x)) (f p.1 p.2)) (_ - _)
      exact (map_sub (mfderiv J 𝓘(ℝ, F) (extChartAt J (f a x)) (f p.1 p.2)) _ _).symm
    rw [hident] at hp
    have hsur := (isInvertible_mfderivWithin_extChartAt_symm
      ((extChartAt I x).map_source (by simpa only [extChartAt_source] using hps))).surjective
    have hcomp : Function.Injective (fun v : E =>
        (mfderiv J 𝓘(ℝ, F) (extChartAt J (f a x)) (f p.1 p.2))
          (((show E →L[ℝ] F from mfderiv I J (f p.1) p.2) -
            (show E →L[ℝ] F from mfderiv I J (g p.1) p.2)) v)) :=
      hp.of_comp_right (g := (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm
        (range I) (extChartAt I x p.2))) hsur
    exact Function.Injective.of_comp
      (f := mfderiv J 𝓘(ℝ, F) (extChartAt J (f a x)) (f p.1 p.2))
      (g := (show E →L[ℝ] F from mfderiv I J (f p.1) p.2) -
        (show E →L[ℝ] F from mfderiv I J (g p.1) p.2)) hcomp
  · filter_upwards [((hf x hx).continuousAt.prodMk (hg x hx).continuousAt).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds heq)] with p hp hpeq
    exact (hp hpeq).elim

theorem eventually_surjective_mfderiv_sub_at_coincidences_on_isCompact
    [FiniteDimensional ℝ F] (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f g : P → Q → M} {K : Set Q} (hK : IsCompact K) {a : P}
    (hf : ∀ x ∈ K, ContMDiffAt (IP.prod I) J 1 (Function.uncurry f) (a, x))
    (hg : ∀ x ∈ K, ContMDiffAt (IP.prod I) J 1 (Function.uncurry g) (a, x))
    (hreg : ∀ x ∈ K, f a x = g a x → Function.Surjective
      ((show E →L[ℝ] F from mfderiv I J (f a) x) - (show E →L[ℝ] F from mfderiv I J (g a) x))) :
    ∀ᶠ b in 𝓝 a, ∀ x ∈ K, f b x = g b x → Function.Surjective
      ((show E →L[ℝ] F from mfderiv I J (f b) x) - (show E →L[ℝ] F from mfderiv I J (g b) x)) := by
  have h := eventually_injective_mfderiv_sub_at_coincidences_on_isCompact hK hf hg
    (fun x hx heq => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
      (hreg x hx heq))
  filter_upwards [h] with b hb x hx heq
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (hb x hx heq)

end DifferentialGeometry.Topology
end

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Manifold

variable {E F EQ H HQ M Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace H] [TopologicalSpace HQ]
  {I : ModelWithCorners ℝ E H} {IQ : ModelWithCorners ℝ EQ HQ}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace Q] [ChartedSpace HQ Q] {n : ℕ∞ω}

theorem surjective_mfderiv_coincidence_iff_in_chart
    (e : PartialDiffeomorph I 𝓘(ℝ, F) M F n) (hn : n ≠ 0)
    {g₁ g₂ : Q → M} {q : Q}
    (hg₁ : MDifferentiableAt IQ I g₁ q) (hg₂ : MDifferentiableAt IQ I g₂ q)
    (hq : g₁ q = g₂ q) (hchart : g₁ q ∈ e.source) :
    Function.Surjective (mfderiv IQ 𝓘(ℝ, F) (fun z => e (g₁ z) - e (g₂ z)) q) ↔
      Function.Surjective ((show EQ →L[ℝ] E from mfderiv IQ I g₁ q) -
        (show EQ →L[ℝ] E from mfderiv IQ I g₂ q)) := by
  let A : E →L[ℝ] F := mfderiv I 𝓘(ℝ, F) e (g₁ q)
  let B₁ : EQ →L[ℝ] E := mfderiv IQ I g₁ q
  let B₂ : EQ →L[ℝ] E := mfderiv IQ I g₂ q
  have he₁ := e.mdifferentiableAt hn hchart
  have he₂ := e.mdifferentiableAt hn (hq ▸ hchart)
  let C₁ : EQ →L[ℝ] F := mfderiv IQ 𝓘(ℝ, F) (e ∘ g₁) q
  let C₂ : EQ →L[ℝ] F := mfderiv IQ 𝓘(ℝ, F) (e ∘ g₂) q
  have hd₁ : C₁ = A.comp B₁ := mfderiv_comp q he₁ hg₁
  have he₂m : (show E →L[ℝ] F from mfderiv I 𝓘(ℝ, F) e (g₂ q)) = A := by
    rw [← hq]
  have hd₂ : C₂ = A.comp B₂ := by
    calc
      C₂ = (show E →L[ℝ] F from mfderiv I 𝓘(ℝ, F) e (g₂ q)).comp B₂ :=
        mfderiv_comp q he₂ hg₂
      _ = A.comp B₂ := by rw [he₂m]
  let C : EQ →L[ℝ] F := mfderiv IQ 𝓘(ℝ, F) (fun z => e (g₁ z) - e (g₂ z)) q
  have hsub : C = C₁ - C₂ :=
    mfderiv_sub (he₁.comp q hg₁) (he₂.comp q hg₂)
  have hd : C = A.comp (B₁ - B₂) := by
    rw [hsub, hd₁, hd₂, ContinuousLinearMap.comp_sub]
  have hA : A.IsInvertible :=
    DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph e hn hchart
  change Function.Surjective C ↔ Function.Surjective (B₁ - B₂)
  rw [hd]
  constructor
  · intro hsurj y
    obtain ⟨x, hx⟩ := hsurj (A y)
    exact ⟨x, hA.injective hx⟩
  · intro hsurj
    exact hA.surjective.comp hsurj

end DifferentialGeometry.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Coincidences.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/FiniteSelfIntersections.lean ======
section


noncomputable section

open Set Manifold
open scoped Topology Manifold

namespace DifferentialGeometry.Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M]

theorem finite_nonembedding_times_of_compact_transverse_double_points
    (hdim : Module.finrank ℝ F = 3) (γ : ℝ → freeLoop M) {J : Set ℝ}
    {K S : Set (ℝ × loopCircle × loopCircle)} (hK : IsCompact K) (hKS : K ⊆ S)
    (hleft : MDifferentiableOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I
      (fun p => γ p.1 p.2.1) S)
    (hright : MDifferentiableOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I
      (fun p => γ p.1 p.2.2) S)
    (hoff : ∀ p ∈ K, p.2.1 ≠ p.2.2)
    (hcover : ∀ t ∈ J, ∀ z w : loopCircle, z ≠ w → γ t z = γ t w →
      (t, z, w) ∈ K)
    (htrans : ∀ p ∈ K, p.2.1 ≠ p.2.2 →
      γ p.1 p.2.1 = γ p.1 p.2.2 →
      Function.Surjective
        ((show (ℝ × ℝ × ℝ) →L[ℝ] F from mfderivWithin (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I
          (fun q => γ q.1 q.2.1) S p) -
        (show (ℝ × ℝ × ℝ) →L[ℝ] F from mfderivWithin (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I
          (fun q => γ q.1 q.2.2) S p))) :
    {t | t ∈ J ∧ ¬ _root_.Topology.IsEmbedding (γ t)}.Finite := by
  have hdim' : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ F := by
    simp [Module.finrank_prod, hdim]
  have hfinite : {p | p ∈ K ∧ γ p.1 p.2.1 =
      γ p.1 p.2.2}.Finite := by
    apply finite_coincidences_of_hasMFDerivWithinAt_sub_injective
      (I := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) (J := I) hK
      (hleft.continuousOn.mono hKS) (hright.continuousOn.mono hKS)
    intro p hp heq
    refine ⟨_, _, ((hleft p (hKS hp)).hasMFDerivWithinAt.mono hKS),
      ((hright p (hKS hp)).hasMFDerivWithinAt.mono hKS), ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mpr
      (htrans p hp (hoff p hp) heq)
  apply (hfinite.image Prod.fst).subset
  intro t ht
  have hnotinj : ¬ Function.Injective (γ t) := by
    intro hinj
    exact ht.2 ((γ t).continuous.isClosedEmbedding hinj).isEmbedding
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨z, w, heq, hne⟩ := hnotinj
  exact ⟨(t, z, w), ⟨hcover t ht.1 z w hne heq, heq⟩, rfl⟩

theorem exists_finset_embedding_outside_of_compact_transverse_double_points
    (hdim : Module.finrank ℝ F = 3) (γ : ℝ → freeLoop M) {J : Set ℝ}
    {K S : Set (ℝ × loopCircle × loopCircle)} (hK : IsCompact K) (hKS : K ⊆ S)
    (hleft : MDifferentiableOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I
      (fun p => γ p.1 p.2.1) S)
    (hright : MDifferentiableOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I
      (fun p => γ p.1 p.2.2) S)
    (hoff : ∀ p ∈ K, p.2.1 ≠ p.2.2)
    (hcover : ∀ t ∈ J, ∀ z w : loopCircle, z ≠ w → γ t z = γ t w →
      (t, z, w) ∈ K)
    (htrans : ∀ p ∈ K, p.2.1 ≠ p.2.2 →
      γ p.1 p.2.1 = γ p.1 p.2.2 →
      Function.Surjective
        ((show (ℝ × ℝ × ℝ) →L[ℝ] F from mfderivWithin (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I
          (fun q => γ q.1 q.2.1) S p) -
        (show (ℝ × ℝ × ℝ) →L[ℝ] F from mfderivWithin (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I
          (fun q => γ q.1 q.2.2) S p))) :
    ∃ exceptional : Finset ℝ, ∀ t ∈ J, t ∉ exceptional →
      _root_.Topology.IsEmbedding (γ t) := by
  classical
  have hfinite := finite_nonembedding_times_of_compact_transverse_double_points
    hdim γ hK hKS hleft hright hoff hcover htrans
  refine ⟨hfinite.toFinset, fun t ht hnot => ?_⟩
  by_contra hne
  exact hnot (hfinite.mem_toFinset.mpr ⟨ht, hne⟩)

end DifferentialGeometry.Topology
end

noncomputable section

open Set Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M]

theorem exists_finset_embedding_outside_of_compact_transverse_double_points_of_contMDiff
    (hdim : Module.finrank ℝ F = 3) (γ : ℝ → freeLoop M) {J : Set ℝ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 1
      (fun p : ℝ × loopCircle => γ p.1 p.2))
    {K : Set (ℝ × loopCircle × loopCircle)} (hK : IsCompact K)
    (hoff : ∀ p ∈ K, p.2.1 ≠ p.2.2)
    (hcover : ∀ t ∈ J, ∀ z w : loopCircle, z ≠ w → γ t z = γ t w →
      (t, z, w) ∈ K)
    (htrans : ∀ p ∈ K, p.2.1 ≠ p.2.2 → γ p.1 p.2.1 = γ p.1 p.2.2 →
      Function.Surjective
        ((show (ℝ × ℝ × ℝ) →L[ℝ] F from
          mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I
            (fun q : ℝ × loopCircle × loopCircle => γ q.1 q.2.1) p) -
        (show (ℝ × ℝ × ℝ) →L[ℝ] F from
          mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I
            (fun q : ℝ × loopCircle × loopCircle => γ q.1 q.2.2) p))) :
    ∃ exceptional : Finset ℝ, ∀ t ∈ J, t ∉ exceptional →
      _root_.Topology.IsEmbedding (γ t) := by
  have hleft : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I 1
      (fun q : ℝ × loopCircle × loopCircle => γ q.1 q.2.1) :=
    hγ.comp (contMDiff_fst.prodMk contMDiff_snd.fst)
  have hright : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I 1
      (fun q : ℝ × loopCircle × loopCircle => γ q.1 q.2.2) :=
    hγ.comp (contMDiff_fst.prodMk contMDiff_snd.snd)
  apply exists_finset_embedding_outside_of_compact_transverse_double_points
    hdim γ hK (subset_univ K)
    (hleft.mdifferentiable (by norm_num)).mdifferentiableOn
    (hright.mdifferentiable (by norm_num)).mdifferentiableOn hoff hcover
  intro p hp hne heq
  simpa only [mfderivWithin_univ] using htrans p hp hne heq

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/FiniteSelfIntersections.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/FamilyDerivatives.lean ======
section


noncomputable section

open Set Filter Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Topology

variable {P E F H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem eventually_uniform_loop_family_lift_derivatives
    (e : M → F) (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {f : P → ℝ × AddCircle (1 : ℝ) → M} {U : Set P} {J : Set ℝ}
    (hU : IsOpen U) (hJ : UniqueDiffOn ℝ J) (hcompact : IsCompact J)
    (hf : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ).prod 𝓘(ℝ))) I ∞
      (Function.uncurry f) (U ×ˢ J ×ˢ univ))
    {a : P} (ha : a ∈ U) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 a, ∀ m : ℕ, m ≤ n → ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ J,
      ‖iteratedFDerivWithin ℝ m
          (fun r : ℝ × ℝ => e (f p (r.2, (r.1 : AddCircle (1 : ℝ))))) (univ ×ˢ J) q -
        iteratedFDerivWithin ℝ m
          (fun r : ℝ × ℝ => e (f a (r.2, (r.1 : AddCircle (1 : ℝ))))) (univ ×ˢ J) q‖ < ε := by
  let L : P × (ℝ × ℝ) → P × (ℝ × AddCircle (1 : ℝ)) :=
    fun q => (q.1, q.2.2, (q.2.1 : AddCircle (1 : ℝ)))
  have hP : ContMDiff 𝓘(ℝ, P × (ℝ × ℝ)) 𝓘(ℝ, P) ∞
      (fun q : P × (ℝ × ℝ) => q.1) := contDiff_fst.contMDiff
  have ht : ContMDiff 𝓘(ℝ, P × (ℝ × ℝ)) 𝓘(ℝ) ∞
      (fun q : P × (ℝ × ℝ) => q.2.2) :=
    (contDiff_snd.comp contDiff_snd).contMDiff
  have hx : ContMDiff 𝓘(ℝ, P × (ℝ × ℝ)) 𝓘(ℝ) ∞
      (fun q : P × (ℝ × ℝ) => q.2.1) :=
    (contDiff_fst.comp contDiff_snd).contMDiff
  have hcircle : ContMDiff 𝓘(ℝ, P × (ℝ × ℝ)) 𝓘(ℝ) ∞
      (fun q : P × (ℝ × ℝ) => (q.2.1 : AddCircle (1 : ℝ))) :=
    AddCircle.contMDiff_coe.comp hx
  have hL : ContMDiff 𝓘(ℝ, P × (ℝ × ℝ))
      (𝓘(ℝ, P).prod (𝓘(ℝ).prod 𝓘(ℝ))) ∞ L :=
    hP.prodMk (ht.prodMk hcircle)
  have hcomp : ContMDiffOn 𝓘(ℝ, P × (ℝ × ℝ)) I ∞
      (fun q : P × (ℝ × ℝ) => f q.1 (q.2.2, (q.2.1 : AddCircle (1 : ℝ))))
      (U ×ˢ univ ×ˢ J) := by
    exact hf.comp hL.contMDiffOn (fun q hq => ⟨hq.1, hq.2.2, mem_univ _⟩)
  have hecomp : ContDiffOn ℝ ∞
      (fun q : P × (ℝ × ℝ) => e (f q.1 (q.2.2, (q.2.1 : AddCircle (1 : ℝ)))))
      (U ×ˢ univ ×ˢ J) :=
    contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn hcomp)
  exact DifferentialGeometry.Analysis.eventually_uniform_iteratedFDerivWithin_prod_slice
    hU (uniqueDiffOn_univ.prod hJ) hecomp ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod hcompact)
      (prod_mono (subset_univ _) subset_rfl) ha n hε

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/FamilyDerivatives.lean ======

-- ====== begin DifferentialGeometry/Topology/Compactness/Perturbation.lean ======
section


open Set Metric

namespace Topology.IsInducing

variable {X M F : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [PseudoMetricSpace F] {e : M → F}

theorem exists_uniform_dist_mem_of_isCompact (he : IsInducing e)
    {K V : Set M} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist (e y) (e x) < δ → y ∈ V := by
  obtain ⟨U, hU, hUV⟩ := he.isOpen_iff.mp hV
  have hKU : e '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    have hxV := hKV hx
    rwa [← hUV] at hxV
  obtain ⟨δ, hδ, hδU⟩ := (hK.image he.continuous).exists_thickening_subset_open hU hKU
  refine ⟨δ, hδ, fun x hx y hxy => ?_⟩
  rw [← hUV]
  exact hδU (mem_thickening_iff.mpr ⟨e x, ⟨x, hx, rfl⟩, hxy⟩)

theorem exists_uniform_dist_mem_of_continuousOn (he : IsInducing e)
    {f : X → M} {K : Set X} {V : Set M} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hV : IsOpen V) (hfV : MapsTo f K V) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist (e y) (e (f x)) < δ → y ∈ V := by
  obtain ⟨δ, hδ, hδV⟩ := he.exists_uniform_dist_mem_of_isCompact
    (hK.image_of_continuousOn hf) hV hfV.image_subset
  exact ⟨δ, hδ, fun x hx y hy => hδV (f x) ⟨x, hx, rfl⟩ y hy⟩

theorem exists_uniform_dist_mem_finite_of_continuousOn (he : IsInducing e)
    {ι : Type*} [Finite ι] {f : X → M} {K : ι → Set X} {V : ι → Set M}
    (hK : ∀ i, IsCompact (K i)) (hf : ∀ i, ContinuousOn f (K i))
    (hV : ∀ i, IsOpen (V i)) (hfV : ∀ i, MapsTo f (K i) (V i)) :
    ∃ δ > 0, ∀ i, ∀ x ∈ K i, ∀ y, dist (e y) (e (f x)) < δ → y ∈ V i := by
  choose δ hδ hδV using fun i =>
    he.exists_uniform_dist_mem_of_continuousOn (hK i) (hf i) (hV i) (hfV i)
  obtain ⟨ε, hε, hεδ⟩ := Pi.exists_forall_pos_add_lt hδ
  refine ⟨ε, hε, fun i x hx y hy => hδV i x hx y (hy.trans ?_)⟩
  simpa only [zero_add] using hεδ i

end Topology.IsInducing

open Set

namespace DifferentialGeometry.Topology

theorem exists_pos_coincidence_subset_of_isCompact
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {K W : Set X} {f g : X → Y} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) (hW : IsOpen W)
    (hcover : ∀ x ∈ K, f x = g x → x ∈ W) :
    ∃ ε > 0, ∀ f' g' : X → Y,
      (∀ x ∈ K, dist (f' x) (f x) < ε) →
      (∀ x ∈ K, dist (g' x) (g x) < ε) →
      ∀ x ∈ K, f' x = g' x → x ∈ W := by
  have hdist : ContinuousOn (fun x => dist (f x) (g x)) K :=
    fun x hx => (hf x hx).dist (hg x hx)
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_lt_norm_of_isCompact
    (f := fun x => dist (f x) (g x)) (hK.diff hW)
    (hdist.mono sdiff_subset) (fun x hx =>
      dist_ne_zero.mpr (fun heq => hx.2 (hcover x hx.1 heq)))
  refine ⟨δ / 3, by linarith, ?_⟩
  intro f' g' hf' hg' x hx heq
  by_contra hxW
  have hsep : δ < dist (f x) (g x) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hbound x ⟨hx, hxW⟩
  have htri : dist (f x) (g x) ≤ dist (f' x) (f x) + dist (g' x) (g x) := by
    calc
      dist (f x) (g x) ≤ dist (f x) (f' x) + dist (f' x) (g x) :=
        dist_triangle _ _ _
      _ = dist (f' x) (f x) + dist (g' x) (g x) := by
        rw [dist_comm (f x) (f' x), heq]
  linarith [hf' x hx, hg' x hx]

theorem exists_pos_coincidence_subset_of_norm_sub_lt
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {K W : Set X} {f g : X → E} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) (hW : IsOpen W)
    (hcover : ∀ x ∈ K, f x = g x → x ∈ W) :
    ∃ ε > 0, ∀ f' g' : X → E,
      (∀ x ∈ K, ‖f' x - f x‖ < ε) →
      (∀ x ∈ K, ‖g' x - g x‖ < ε) →
      ∀ x ∈ K, f' x = g' x → x ∈ W := by
  simpa only [dist_eq_norm] using
    exists_pos_coincidence_subset_of_isCompact hK hf hg hW hcover

end DifferentialGeometry.Topology

open Set

namespace DifferentialGeometry.Topology

theorem exists_pos_coincidence_subset_of_comp_injective
    {P Q M F : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace M] [NormedAddCommGroup F]
    {K W : Set Q} (hK : IsCompact K) (hW : IsOpen W)
    {γ : P → M} {e : M → F} (hγ : Continuous γ) (he : Continuous e)
    (hei : Function.Injective e) {l r : Q → P} (hl : Continuous l) (hr : Continuous r)
    (hcover : ∀ q ∈ K, γ (l q) = γ (r q) → q ∈ W) :
    ∃ ε > 0, ∀ β : P → M,
      (∀ p ∈ (l '' K) ∪ (r '' K), ‖e (β p) - e (γ p)‖ < ε) →
      ∀ q ∈ K, β (l q) = β (r q) → q ∈ W := by
  obtain ⟨ε, hε, hstable⟩ :=
    DifferentialGeometry.Topology.exists_pos_coincidence_subset_of_norm_sub_lt hK
      (he.comp (hγ.comp hl)).continuousOn (he.comp (hγ.comp hr)).continuousOn hW
      (fun q hq heq => hcover q hq (hei heq))
  refine ⟨ε, hε, ?_⟩
  intro β hβ q hq heq
  exact hstable (fun q => e (β (l q))) (fun q => e (β (r q)))
    (fun q hq => hβ (l q) (Or.inl ⟨q, hq, rfl⟩))
    (fun q hq => hβ (r q) (Or.inr ⟨q, hq, rfl⟩)) q hq (congrArg e heq)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Compactness/Perturbation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/MapPerturbation.lean ======
section


noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F EP H G HP M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace HP]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {IP : ModelWithCorners 𝕜 EP HP}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

def patchMap (e : PartialDiffeomorph I J M N n) (f : P → M) (g : P → N) (x : P) : M := by
  classical
  exact if f x ∈ e.source then e.symm (g x) else f x

theorem patchMap_of_mem (e : PartialDiffeomorph I J M N n) (f : P → M) (g : P → N)
    {x : P} (hx : f x ∈ e.source) : patchMap e f g x = e.symm (g x) :=
  ite_eq_left hx

theorem patchMap_of_not_mem (e : PartialDiffeomorph I J M N n) (f : P → M) (g : P → N)
    {x : P} (hx : f x ∉ e.source) : patchMap e f g x = f x :=
  ite_eq_right hx

theorem patchMap_eq_self (e : PartialDiffeomorph I J M N n) (f : P → M) (g : P → N)
    {x : P} (hx : g x = e (f x)) : patchMap e f g x = f x := by
  by_cases h : f x ∈ e.source
  · rw [patchMap_of_mem e f g h, hx]
    exact e.left_inv h
  · exact patchMap_of_not_mem e f g h

theorem patchMap_mem_source (e : PartialDiffeomorph I J M N n) (f : P → M) (g : P → N)
    {x : P} (hx : f x ∈ e.source) (hg : g x ∈ e.target) :
    patchMap e f g x ∈ e.source := by
  rw [patchMap_of_mem e f g hx]
  exact e.map_target hg

theorem apply_patchMap (e : PartialDiffeomorph I J M N n) (f : P → M) (g : P → N)
    {x : P} (hx : f x ∈ e.source) (hg : g x ∈ e.target) :
    e (patchMap e f g x) = g x := by
  rw [patchMap_of_mem e f g hx]
  exact e.right_inv hg

theorem patchMap_eq_iff (e : PartialDiffeomorph I J M N n) (f : P → M) (g : P → N)
    {x y : P} (hx : f x ∈ e.source) (hy : f y ∈ e.source)
    (hgx : g x ∈ e.target) (hgy : g y ∈ e.target) :
    patchMap e f g x = patchMap e f g y ↔ g x = g y := by
  constructor
  · intro h
    simpa only [apply_patchMap e f g hx hgx, apply_patchMap e f g hy hgy] using congrArg e h
  · intro h
    rw [patchMap_of_mem e f g hx, patchMap_of_mem e f g hy, h]

variable [TopologicalSpace P] [ChartedSpace HP P]

theorem contMDiffOn_patchMap (e : PartialDiffeomorph I J M N n)
    {f : P → M} {g : P → N} {S K : Set P}
    (hf : ContMDiffOn IP I n f S)
    (hg : ContMDiffOn IP J n g (S ∩ f ⁻¹' e.source))
    (hmap : MapsTo g (S ∩ f ⁻¹' e.source) e.target)
    (hK : IsClosed K) (hKsource : S ∩ K ⊆ f ⁻¹' e.source)
    (hagree : ∀ x ∈ S, x ∉ K → g x = e (f x)) :
    ContMDiffOn IP I n (patchMap e f g) S := by
  intro x hx
  by_cases hxs : f x ∈ e.source
  · have hnear : f ⁻¹' e.source ∈ 𝓝[S] x :=
      (hf x hx).continuousWithinAt (e.open_source.mem_nhds hxs)
    have hgx : ContMDiffWithinAt IP J n g S x :=
      (hg x ⟨hx, hxs⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnear)
    have hi := e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds (hmap ⟨hx, hxs⟩))
    apply (hi.comp_contMDiffWithinAt x hgx).congr_of_eventuallyEq_of_mem _ hx
    filter_upwards [hnear] with y hy
    exact patchMap_of_mem e f g hy
  · have hxK : x ∉ K := fun h => hxs (hKsource ⟨hx, h⟩)
    apply (hf x hx).congr_of_eventuallyEq_of_mem _ hx
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (hK.isOpen_compl.mem_nhds hxK)] with y hy hyK
    exact patchMap_eq_self e f g (hagree y hy hyK)

end PartialDiffeomorph

namespace PartialDiffeomorph

variable {E F EP H HP M P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace H] [TopologicalSpace HP]
  {I : ModelWithCorners ℝ E H} {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace P] [ChartedSpace HP P] {n : ℕ∞ω}

theorem exists_pos_contMDiffOn_patchMap_bump
    (e : PartialDiffeomorph I 𝓘(ℝ, F) M F n)
    {f : P → M} {ρ : P → ℝ} {S : Set P}
    (hf : ContMDiffOn IP I n f S) (hρ : ContMDiffOn IP 𝓘(ℝ) n ρ S)
    (hcompact : IsCompact (S ∩ tsupport ρ)) (hsupport : S ∩ tsupport ρ ⊆ f ⁻¹' e.source)
    (hbound : ∀ x, ‖ρ x‖ ≤ 1) :
    ∃ δ > 0,
      ContMDiffOn (𝓘(ℝ, F).prod IP) I n
        (fun q : F × P => e.patchMap f (fun x => e (f x) - ρ x • q.1) q.2)
        (ball 0 δ ×ˢ S) ∧
      (∀ v : F, ‖v‖ < δ → ∀ x ∈ S, f x ∈ e.source →
        e (f x) - ρ x • v ∈ e.target) ∧
      (∀ v : F, ∀ x, x ∉ tsupport ρ →
        e.patchMap f (fun y => e (f y) - ρ y • v) x = f x) ∧
      (∀ x, e.patchMap f (fun y => e (f y) - ρ y • (0 : F)) x = f x) ∧
      ∀ v : F, ∀ x, ‖(e (f x) - ρ x • v) - e (f x)‖ ≤ ‖v‖ := by
  have hc : ContMDiffOn IP 𝓘(ℝ, F) n (fun x => e (f x)) (S ∩ f ⁻¹' e.source) :=
    e.contMDiffOn.comp (hf.mono inter_subset_left) inter_subset_right
  have hK : IsCompact ((fun x => e (f x)) '' (S ∩ tsupport ρ)) :=
    hcompact.image_of_continuousOn (hc.continuousOn.mono (fun _ h => ⟨h.1, hsupport h⟩))
  obtain ⟨δ, hδ, hδtarget⟩ := hK.exists_cthickening_subset_open e.open_target
    (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hsupport hx))
  have hsmall (v : F) (x : P) :
      ‖(e (f x) - ρ x • v) - e (f x)‖ ≤ ‖v‖ := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg v) (hbound x)
  have hmap (v : F) (hv : ‖v‖ < δ) (x : P) (hx : x ∈ S)
      (hxf : f x ∈ e.source) : e (f x) - ρ x • v ∈ e.target := by
    by_cases hxK : x ∈ tsupport ρ
    · apply hδtarget
      apply mem_cthickening_of_dist_le _ (e (f x)) δ
        ((fun x => e (f x)) '' (S ∩ tsupport ρ)) ⟨x, ⟨hx, hxK⟩, rfl⟩
      simpa only [dist_eq_norm] using (hsmall v x).trans hv.le
    · rw [image_eq_zero_of_notMem_tsupport hxK, zero_smul, sub_zero]
      exact e.map_source hxf
  have hfixed (v : F) (x : P) (hx : x ∉ tsupport ρ) :
      e.patchMap f (fun y => e (f y) - ρ y • v) x = f x := by
    apply patchMap_eq_self
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, sub_zero]
  refine ⟨δ, hδ, ?_, hmap, hfixed, ?_, hsmall⟩
  · let T : Set (F × P) := ball 0 δ ×ˢ S
    let f' : F × P → M := fun q => f q.2
    let g' : F × P → F := fun q => e (f q.2) - ρ q.2 • q.1
    have hf' : ContMDiffOn (𝓘(ℝ, F).prod IP) I n f' T :=
      hf.comp contMDiffOn_snd (fun _ h => h.2)
    have hρ' : ContMDiffOn (𝓘(ℝ, F).prod IP) 𝓘(ℝ) n (fun q : F × P => ρ q.2) T :=
      hρ.comp contMDiffOn_snd (fun _ h => h.2)
    have hg' : ContMDiffOn (𝓘(ℝ, F).prod IP) 𝓘(ℝ, F) n g' (T ∩ f' ⁻¹' e.source) :=
      (e.contMDiffOn.comp (hf'.mono inter_subset_left) inter_subset_right).sub
        ((hρ'.mono inter_subset_left).smul contMDiffOn_fst)
    apply contMDiffOn_patchMap e hf' hg'
    · rintro q ⟨hq, hqf⟩
      exact hmap q.1 (by simpa only [mem_ball, dist_zero_right] using hq.1) q.2 hq.2 hqf
    · exact (isClosed_tsupport ρ).preimage continuous_snd
    · rintro q ⟨hq, hqK⟩
      exact hsupport ⟨hq.2, hqK⟩
    · intro q _ hqK
      change e (f q.2) - ρ q.2 • q.1 = e (f q.2)
      rw [image_eq_zero_of_notMem_tsupport hqK, zero_smul, sub_zero]
  · intro x
    apply patchMap_eq_self
    rw [smul_zero, sub_zero]

end PartialDiffeomorph

namespace DifferentialGeometry.Manifold

variable {E F EP H HP M P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace H] [TopologicalSpace HP]
  {I : ModelWithCorners ℝ E H} {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace P] [ChartedSpace HP P] [T2Space P] [IsManifold IP ∞ P]

theorem exists_contMDiffOn_chart_perturbation
    (e : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    {f : P → M} {S B : Set P} (hf : ContMDiffOn IP I ∞ f S)
    (hS : IsClosed S) (hB : IsClosed B) {x₀ : P}
    (hx₀ : x₀ ∈ S) (hx₀B : x₀ ∉ B) (hchart : f x₀ ∈ e.source) :
    ∃ (ρ : P → ℝ) (δ : ℝ),
      ContMDiff IP 𝓘(ℝ) ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧ ρ =ᶠ[𝓝 x₀] 1 ∧
      (∀ x ∈ B, ρ x = 0) ∧
      S ∩ tsupport ρ ⊆ f ⁻¹' e.source ∧ 0 < δ ∧
      ContMDiffOn (𝓘(ℝ, F).prod IP) I ∞
        (fun q : F × P => e.patchMap f (fun x => e (f x) - ρ x • q.1) q.2)
        (ball 0 δ ×ˢ S) ∧
      (∀ v : F, ‖v‖ < δ → ∀ x ∈ S, f x ∈ e.source →
        e (f x) - ρ x • v ∈ e.target) ∧
      (∀ v : F, ∀ x, x ∉ tsupport ρ →
        e.patchMap f (fun y => e (f y) - ρ y • v) x = f x) ∧
      (∀ x, e.patchMap f (fun y => e (f y) - ρ y • (0 : F)) x = f x) ∧
      ∀ v : F, ∀ x, ‖(e (f x) - ρ x • v) - e (f x)‖ ≤ ‖v‖ := by
  have hnear : f ⁻¹' e.source ∈ 𝓝[S] x₀ :=
    (hf x₀ hx₀).continuousWithinAt (e.open_source.mem_nhds hchart)
  obtain ⟨V, hV, hxV, hVS⟩ := mem_nhdsWithin.mp hnear
  obtain ⟨φ, _, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IP) x₀).mem_iff.mp
    (inter_mem (hV.mem_nhds hxV) (hB.isOpen_compl.mem_nhds hx₀B))
  have hsupp : S ∩ tsupport φ ⊆ f ⁻¹' e.source := by
    intro x hx
    exact hVS ⟨(hφ hx.2).1, hx.1⟩
  obtain ⟨δ, hδ, hjoint, htarget, hfixed, hzero, hsmall⟩ :=
    e.exists_pos_contMDiffOn_patchMap_bump hf φ.contMDiff.contMDiffOn
      (φ.hasCompactSupport.inter_left hS) hsupp
      (fun x => by rw [Real.norm_of_nonneg φ.nonneg]; exact φ.le_one)
  refine ⟨φ, δ, φ.contMDiff, φ.hasCompactSupport,
    fun _ => ⟨φ.nonneg, φ.le_one⟩, φ.eventuallyEq_one, ?_, hsupp, hδ,
    hjoint, htarget, hfixed, hzero, hsmall⟩
  intro x hxB
  exact image_eq_zero_of_notMem_tsupport (fun h => (hφ h).2 hxB)

end DifferentialGeometry.Manifold

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/MapPerturbation.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/TransversePerturbation.lean ======
section


noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Manifold

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem exists_small_curve_chart_perturbation_transverse_on_disjoint_arcs
    (e : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    {γ : ℝ × ℝ → M} {S : Set (ℝ × ℝ)}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ γ S)
    {p₀ : ℝ × ℝ} (φ : ContDiffBump p₀)
    (hsupp : closedBall p₀ φ.rOut ⊆ S ∩ γ ⁻¹' e.source)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hpairs : ∀ q ∈ U,
      (q.1, q.2.1) ∈ S ∩ γ ⁻¹' e.source ∧ (q.1, q.2.2) ∈ S ∩ γ ⁻¹' e.source)
    (hleft : ∀ q ∈ U, (q.1, q.2.1) ∈ closedBall p₀ φ.rIn)
    (hright : ∀ q ∈ U, φ.rOut ≤ dist (q.1, q.2.2) p₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : F) (β : ℝ × ℝ → M),
      ‖v‖ < ε ∧
      β = e.patchMap γ (fun p => e (γ p) - φ p • v) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I) ∞ (fun p => (p.1, β p)) S ∧
      (∀ p, φ.rOut ≤ dist p p₀ → β p = γ p) ∧
      (∀ p, γ p ∈ e.source →
        β p ∈ e.source ∧ e (β p) = e (γ p) - φ p • v ∧
          ‖e (β p) - e (γ p)‖ < ε) ∧
      ∀ q ∈ U, β (q.1, q.2.1) = β (q.1, q.2.2) →
        Function.Surjective (fderiv ℝ (fun r : ℝ × ℝ × ℝ =>
          e (β (r.1, r.2.1)) - e (β (r.1, r.2.2))) q) := by
  let c : ℝ × ℝ → F := fun p => e (γ p)
  have hc : ContDiffOn ℝ ∞ c (S ∩ γ ⁻¹' e.source) :=
    (e.contMDiffOn.comp (hγ.mono inter_subset_left) inter_subset_right).contDiffOn
  obtain ⟨v, hv, _, _, hfix, hsmall, htarget, _, htrans⟩ :=
    Calculus.exists_small_curve_perturbation_transverse_on_disjoint_arcs hc φ e.open_target
      hsupp (fun p hp => e.map_source (hsupp hp).2) hU hpairs hleft hright hε
  let d : ℝ × ℝ → F := fun p => c p - φ p • v
  let β := e.patchMap γ d
  have hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ β S := by
    apply e.contMDiffOn_patchMap hγ
      (hc.sub (φ.contDiff.contDiffOn.smul contDiffOn_const)).contMDiffOn
      (fun p hp => htarget p (e.map_source hp.2)) isClosed_closedBall
    · intro p hp
      exact (hsupp hp.2).2
    · intro p _ hp
      exact hfix p (not_le.mp hp).le
  have hcoords (p : ℝ × ℝ) (hp : γ p ∈ e.source) :
      β p ∈ e.source ∧ e (β p) = d p :=
    ⟨e.patchMap_mem_source γ d hp (htarget p (e.map_source hp)),
      e.apply_patchMap γ d hp (htarget p (e.map_source hp))⟩
  refine ⟨v, β, hv, rfl, contDiffOn_fst.contMDiffOn.prodMk hβ, ?_, ?_, ?_⟩
  · intro p hp
    exact e.patchMap_eq_self γ d (hfix p hp)
  · intro p hp
    refine ⟨(hcoords p hp).1, (hcoords p hp).2, ?_⟩
    rw [(hcoords p hp).2]
    exact hsmall p
  · intro q hq hcollision
    have heq : (fun r : ℝ × ℝ × ℝ => e (β (r.1, r.2.1)) - e (β (r.1, r.2.2)))
        =ᶠ[𝓝 q] (fun r => d (r.1, r.2.1) - d (r.1, r.2.2)) := by
      filter_upwards [hU.mem_nhds hq] with r hr
      rw [(hcoords _ (hpairs r hr).1.2).2, (hcoords _ (hpairs r hr).2.2).2]
    rw [heq.fderiv_eq]
    apply htrans q hq
    exact (hcoords _ (hpairs q hq).1.2).2.symm.trans
      ((congrArg e hcollision).trans (hcoords _ (hpairs q hq).2.2).2)

end DifferentialGeometry.Manifold

end

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.Manifold

variable {E F H Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Q] [ChartedSpace H Q]

theorem exists_norm_lt_regular_value_on_partialDiffeomorph
    (a : PartialDiffeomorph I 𝓘(ℝ, E) Q E ∞)
    {f : Q → F} {U : Set Q} (hf : ContMDiffOn I 𝓘(ℝ, F) ∞ f U)
    (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : F, ‖v‖ < ε ∧ ∀ q ∈ U ∩ a.source, f q = v →
      Function.Surjective (mfderiv I 𝓘(ℝ, F) f q) := by
  borelize F
  let μ : Measure F := MeasureTheory.Measure.addHaar
  let V : Set E := a.target ∩ a.symm ⁻¹' U
  let g : E → F := f ∘ a.symm
  have hV : IsOpen V := a.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hU
  have hg : ContDiffOn ℝ ∞ g V :=
    (hf.comp (a.symm.contMDiffOn.mono inter_subset_left) inter_subset_right).contDiffOn
  have hnull : μ (g '' {z | z ∈ V ∧ ¬ Function.Surjective (fderiv ℝ g z)}) = 0 :=
    hg.sard hV μ
  have hae : ∀ᵐ v ∂μ, ∀ z ∈ V, g z = v → Function.Surjective (fderiv ℝ g z) := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem).mp hnull] with v hv z hz heq
    by_contra hn
    exact hv ⟨z, ⟨hz, hn⟩, heq⟩
  obtain ⟨v, hv, hreg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos μ 0 hε).ne' (ae_restrict_of_ae hae)
  refine ⟨v, by simpa only [mem_ball, dist_zero_right] using hv, ?_⟩
  intro q hq hqv
  have hqa : a.symm (a q) = q := a.left_inv hq.2
  have hz : a q ∈ V := ⟨a.map_source hq.2, by change a.symm (a q) ∈ U; rw [hqa]; exact hq.1⟩
  have hsurj : Function.Surjective (fderiv ℝ g (a q)) :=
    hreg _ hz (by change f (a.symm (a q)) = v; rw [hqa]; exact hqv)
  have hinv := a.symm.mdifferentiableAt (by simp) (a.map_source hq.2)
  have hf' : MDifferentiableAt I 𝓘(ℝ, F) f (a.symm (a q)) := by
    rw [hqa]
    exact (hf.contMDiffAt (hU.mem_nhds hq.1)).mdifferentiableAt (by simp)
  have heq := mfderiv_comp (a q) hf' hinv
  change Function.Surjective (fderiv ℝ (f ∘ a.symm) (a q)) at hsurj
  have hsurjM : Function.Surjective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ a.symm) (a q)) := by
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (a.symm (a q)))).symm.surjective.comp
      (hsurj.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) (a q)).surjective)
  rw [hqa] at heq
  rw [heq] at hsurjM
  exact Function.Surjective.of_comp hsurjM

end DifferentialGeometry.Manifold

namespace DifferentialGeometry.Manifold

variable {E F EP EQ H HP HQ M P Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
  [TopologicalSpace H] [TopologicalSpace HP] [TopologicalSpace HQ]
  {I : ModelWithCorners ℝ E H} {IP : ModelWithCorners ℝ EP HP}
  {IQ : ModelWithCorners ℝ EQ HQ}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace P] [ChartedSpace HP P]
  [TopologicalSpace Q] [ChartedSpace HQ Q]

theorem exists_small_chart_perturbation_transverse_on_pair_region
    (e : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    (a : PartialDiffeomorph IQ 𝓘(ℝ, EQ) Q EQ ∞)
    {f : P → M} {ρ : P → ℝ} {S : Set P}
    (hf : ContMDiffOn IP I ∞ f S) (hρ : ContMDiffOn IP 𝓘(ℝ) ∞ ρ S)
    (hcompact : IsCompact (S ∩ tsupport ρ)) (hsupport : S ∩ tsupport ρ ⊆ f ⁻¹' e.source)
    (hbound : ∀ x, ‖ρ x‖ ≤ 1)
    {U : Set Q} (hU : IsOpen U) {l r : Q → P}
    (hl : ContMDiffOn IQ IP ∞ l U) (hr : ContMDiffOn IQ IP ∞ r U)
    (hlmap : MapsTo l U (S ∩ f ⁻¹' e.source))
    (hrmap : MapsTo r U (S ∩ f ⁻¹' e.source))
    (hleft : ∀ q ∈ U, ρ (l q) = 1) (hright : ∀ q ∈ U, ρ (r q) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : F) (β : P → M), ‖v‖ < ε ∧
      β = e.patchMap f (fun p => e (f p) - ρ p • v) ∧
      ContMDiffOn IP I ∞ β S ∧
      (∀ p, p ∉ tsupport ρ → β p = f p) ∧
      (∀ p ∈ S, f p ∈ e.source →
        β p ∈ e.source ∧ e (β p) = e (f p) - ρ p • v ∧
          ‖e (β p) - e (f p)‖ < ε) ∧
      ∀ q ∈ U ∩ a.source, β (l q) = β (r q) →
        Function.Surjective ((show EQ →L[ℝ] E from mfderiv IQ I (β ∘ l) q) -
          (show EQ →L[ℝ] E from mfderiv IQ I (β ∘ r) q)) := by
  obtain ⟨δ, hδ, hjoint, htarget, hfixed, _, hsmall⟩ :=
    e.exists_pos_contMDiffOn_patchMap_bump hf hρ hcompact hsupport hbound
  let D : Q → F := fun q => e (f (l q)) - e (f (r q))
  have hc : ContMDiffOn IP 𝓘(ℝ, F) ∞ (fun p => e (f p)) (S ∩ f ⁻¹' e.source) :=
    e.contMDiffOn.comp (hf.mono inter_subset_left) inter_subset_right
  have hD : ContMDiffOn IQ 𝓘(ℝ, F) ∞ D U :=
    (hc.comp hl hlmap).sub (hc.comp hr hrmap)
  obtain ⟨v, hv, hreg⟩ := exists_norm_lt_regular_value_on_partialDiffeomorph a hD hU
    (lt_min hε hδ)
  have hvε : ‖v‖ < ε := hv.trans_le (min_le_left _ _)
  have hvδ : ‖v‖ < δ := hv.trans_le (min_le_right _ _)
  let d : P → F := fun p => e (f p) - ρ p • v
  let β := e.patchMap f d
  have hβ : ContMDiffOn IP I ∞ β S :=
    hjoint.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun p hp => ⟨by simpa only [mem_ball, dist_zero_right] using hvδ, hp⟩)
  have hcoords (p : P) (hp : p ∈ S) (hpf : f p ∈ e.source) :
      β p ∈ e.source ∧ e (β p) = d p :=
    ⟨e.patchMap_mem_source f d hpf (htarget v hvδ p hp hpf),
      e.apply_patchMap f d hpf (htarget v hvδ p hp hpf)⟩
  refine ⟨v, β, hvε, rfl, hβ, hfixed v, ?_, ?_⟩
  · intro p hp hpf
    refine ⟨(hcoords p hp hpf).1, (hcoords p hp hpf).2, ?_⟩
    rw [(hcoords p hp hpf).2]
    exact (hsmall v p).trans_lt hvε
  · intro q hq hcollision
    have hgl : MDifferentiableAt IQ I (β ∘ l) q :=
      ((hβ.comp hl (fun z hz => (hlmap hz).1)).contMDiffAt
        (hU.mem_nhds hq.1)).mdifferentiableAt (by simp)
    have hgr : MDifferentiableAt IQ I (β ∘ r) q :=
      ((hβ.comp hr (fun z hz => (hrmap hz).1)).contMDiffAt
        (hU.mem_nhds hq.1)).mdifferentiableAt (by simp)
    apply (surjective_mfderiv_coincidence_iff_in_chart e (by simp) hgl hgr hcollision
      (hcoords _ (hlmap hq.1).1 (hlmap hq.1).2).1).mp
    have heq : (fun z => e (β (l z)) - e (β (r z))) =ᶠ[𝓝 q] (fun z => D z - v) := by
      filter_upwards [hU.mem_nhds hq.1] with z hz
      rw [(hcoords _ (hlmap hz).1 (hlmap hz).2).2,
        (hcoords _ (hrmap hz).1 (hrmap hz).2).2]
      dsimp only [d, D]
      rw [hleft z hz, hright z hz, one_smul, zero_smul, sub_zero]
      abel
    have hderiv : mfderiv IQ 𝓘(ℝ, F) (fun z => D z - v) q =
        mfderiv IQ 𝓘(ℝ, F) D q := by
      change mfderiv IQ 𝓘(ℝ, F) (D - fun _ => v) q = _
      rw [mfderiv_sub ((hD.contMDiffAt (hU.mem_nhds hq.1)).mdifferentiableAt (by simp))
        mdifferentiableAt_const, mfderiv_const]
      exact sub_zero _
    dsimp only [Function.comp_apply]
    rw [heq.mfderiv_eq, hderiv]
    apply hreg q hq
    have hzero : e (β (l q)) - e (β (r q)) = 0 := by rw [hcollision, sub_self]
    rw [heq.eq_of_nhds] at hzero
    exact sub_eq_zero.mp hzero

end DifferentialGeometry.Manifold

namespace DifferentialGeometry.Manifold

variable {E F EP EQ H HP HQ M P Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
  [TopologicalSpace H] [TopologicalSpace HP] [TopologicalSpace HQ]
  {I : ModelWithCorners ℝ E H} {IP : ModelWithCorners ℝ EP HP}
  {IQ : ModelWithCorners ℝ EQ HQ} [IQ.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace P] [ChartedSpace HP P] [T2Space P] [IsManifold IP ∞ P]
  [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]

theorem exists_local_chart_perturbation_transverse
    (e : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    {f : P → M} {S : Set P} (hf : ContMDiffOn IP I ∞ f S) (hS : IsOpen S)
    {l r : Q → P} (hl : ContMDiff IQ IP ∞ l) (hr : ContMDiff IQ IP ∞ r)
    (q₀ : Q) (hlS : l q₀ ∈ S) (hrS : r q₀ ∈ S) (hneq : l q₀ ≠ r q₀)
    (hlchart : f (l q₀) ∈ e.source) (hrchart : f (r q₀) ∈ e.source) :
    ∃ (ρ : P → ℝ) (U : Set Q) (δ : ℝ),
      ContMDiff IP 𝓘(ℝ) ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧ tsupport ρ ⊆ S ∩ f ⁻¹' e.source ∧
      IsOpen U ∧ q₀ ∈ U ∧
      (∀ q ∈ U, ρ (l q) = 1 ∧ ρ (r q) = 0 ∧
        l q ∈ S ∩ f ⁻¹' e.source ∧ r q ∈ S ∩ f ⁻¹' e.source) ∧ 0 < δ ∧
      ContMDiffOn (𝓘(ℝ, F).prod IP) I ∞
        (fun q : F × P => e.patchMap f (fun x => e (f x) - ρ x • q.1) q.2)
        (ball 0 δ ×ˢ S) ∧
      ∀ ε > 0, ∃ (v : F) (β : P → M), ‖v‖ < ε ∧
        β = e.patchMap f (fun p => e (f p) - ρ p • v) ∧
        ContMDiffOn IP I ∞ β S ∧
        (∀ p, p ∉ tsupport ρ → β p = f p) ∧
        (∀ p ∈ S, f p ∈ e.source →
          β p ∈ e.source ∧ e (β p) = e (f p) - ρ p • v ∧
            ‖e (β p) - e (f p)‖ < ε) ∧
        ∀ q ∈ U, β (l q) = β (r q) →
          Function.Surjective ((show EQ →L[ℝ] E from mfderiv IQ I (β ∘ l) q) -
            (show EQ →L[ℝ] E from mfderiv IQ I (β ∘ r) q)) := by
  let V : Set P := S ∩ f ⁻¹' e.source
  have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage hS e.open_source
  have hleftV : l q₀ ∈ V := ⟨hlS, hlchart⟩
  have hrightV : r q₀ ∈ V := ⟨hrS, hrchart⟩
  obtain ⟨φ, _, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IP) (l q₀)).mem_iff.mp
    (inter_mem (hV.mem_nhds hleftV)
      (isClosed_singleton.isOpen_compl.mem_nhds hneq))
  have hsupp : tsupport φ ⊆ S ∩ f ⁻¹' e.source := fun _ h => (hφ h).1
  have hcompact : IsCompact (S ∩ tsupport φ) := by
    rw [inter_eq_right.mpr (hsupp.trans inter_subset_left)]
    exact φ.hasCompactSupport
  have hzero : (φ : P → ℝ) =ᶠ[𝓝 (r q₀)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => (hφ h).2 (mem_singleton _))
  let a := DifferentialGeometry.PartialDiffeomorph.extChartAt IQ ∞ q₀
  have hqa : q₀ ∈ a.source := mem_extChartAt_source q₀
  have hev : ∀ᶠ q in 𝓝 q₀,
      q ∈ a.source ∧ φ (l q) = 1 ∧ φ (r q) = 0 ∧ l q ∈ V ∧ r q ∈ V := by
    filter_upwards [a.open_source.mem_nhds hqa,
      hl.continuous.continuousAt.tendsto.eventually φ.eventuallyEq_one,
      hr.continuous.continuousAt.tendsto.eventually hzero,
      hl.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hleftV),
      hr.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hrightV)] with q hqa h1 h0 hlq hrq
    exact ⟨hqa, h1, h0, hlq, hrq⟩
  obtain ⟨U, hUall, hU, hqU⟩ := eventually_nhds_iff.mp hev
  have hbound (x : P) : ‖φ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg φ.nonneg]
    exact φ.le_one
  have hsupp' : S ∩ tsupport φ ⊆ f ⁻¹' e.source := fun _ h => (hsupp h.2).2
  obtain ⟨δ, hδ, hjoint, _, _, _, _⟩ :=
    e.exists_pos_contMDiffOn_patchMap_bump hf φ.contMDiff.contMDiffOn hcompact hsupp' hbound
  refine ⟨φ, U, δ, φ.contMDiff, φ.hasCompactSupport, fun _ => ⟨φ.nonneg, φ.le_one⟩,
    hsupp, hU, hqU, fun q hq => (hUall q hq).2, hδ, hjoint, ?_⟩
  intro ε hε
  obtain ⟨v, β, hv, hβdef, hβ, hfixed, hcoords, htrans⟩ :=
    exists_small_chart_perturbation_transverse_on_pair_region e a hf φ.contMDiff.contMDiffOn
      hcompact hsupp' hbound hU hl.contMDiffOn hr.contMDiffOn
      (fun q hq => (hUall q hq).2.2.2.1)
      (fun q hq => (hUall q hq).2.2.2.2)
      (fun q hq => (hUall q hq).2.1) (fun q hq => (hUall q hq).2.2.1) hε
  exact ⟨v, β, hv, hβdef, hβ, hfixed, hcoords,
    fun q hq => htrans q ⟨hq, (hUall q hq).1⟩⟩

end DifferentialGeometry.Manifold

end

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Manifold

variable {E EP EQ H HP HQ M P Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
  [TopologicalSpace H] [TopologicalSpace HP] [TopologicalSpace HQ]
  {I : ModelWithCorners ℝ E H} {IP : ModelWithCorners ℝ EP HP}
  {IQ : ModelWithCorners ℝ EQ HQ} [I.Boundaryless] [IQ.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [TopologicalSpace P] [ChartedSpace HP P] [T2Space P] [IsManifold IP ∞ P]
  [TopologicalSpace Q] [ChartedSpace HQ Q] [T2Space Q] [IsManifold IQ ∞ Q]

theorem exists_finite_compact_coincidence_cover
    {f : P → M} (hf : ContMDiff IP I ∞ f)
    {l r : Q → P} (hl : ContMDiff IQ IP ∞ l) (hr : ContMDiff IQ IP ∞ r)
    {K : Set Q} (hK : IsCompact K) (hneq : ∀ q ∈ K, l q ≠ r q) :
    let Z : Set Q := {q | q ∈ K ∧ f (l q) = f (r q)}
    ∃ (t : Finset Z)
      (e : Z → PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
      (a : Z → PartialDiffeomorph IQ 𝓘(ℝ, EQ) Q EQ ∞)
      (ρ : Z → P → ℝ) (U A : Z → Set Q) (B : Z → Set P),
      (∀ i : Z,
        ContMDiff IP 𝓘(ℝ) ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧
        (∀ x, ρ i x ∈ Icc (0 : ℝ) 1) ∧
        IsOpen (U i) ∧ (i : Q) ∈ U i ∧ IsCompact (closure (U i)) ∧
        IsCompact (A i) ∧ A i ⊆ U i ∧ closure (U i) ⊆ (a i).source ∧
        IsCompact (B i) ∧ tsupport (ρ i) ⊆ B i ∧
        MapsTo l (closure (U i)) (B i) ∧ MapsTo r (closure (U i)) (B i) ∧
        B i ⊆ f ⁻¹' (e i).source ∧
        ∀ q ∈ closure (U i), ρ i (l q) = 1 ∧ ρ i (r q) = 0) ∧
      Z ⊆ ⋃ i ∈ t, interior (A i) := by
  classical
  let _ : LocallyCompactSpace Q := _root_.Manifold.locallyCompact_of_finiteDimensional IQ
  let Z : Set Q := {q | q ∈ K ∧ f (l q) = f (r q)}
  have hZ : IsCompact Z := hK.inter_right
    (isClosed_eq (hf.continuous.comp hl.continuous) (hf.continuous.comp hr.continuous))
  let e : Z → PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ :=
    fun i => DifferentialGeometry.PartialDiffeomorph.extChartAt I ∞ (f (l i))
  let a : Z → PartialDiffeomorph IQ 𝓘(ℝ, EQ) Q EQ ∞ :=
    fun i => DifferentialGeometry.PartialDiffeomorph.extChartAt IQ ∞ (i : Q)
  have hlocal (i : Z) : ∃ (ρ : P → ℝ) (U : Set Q) (B : Set P),
      ContMDiff IP 𝓘(ℝ) ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧ IsOpen U ∧ (i : Q) ∈ U ∧
      IsCompact (closure U) ∧ closure U ⊆ (a i).source ∧
      IsCompact B ∧ tsupport ρ ⊆ B ∧
      MapsTo l (closure U) B ∧ MapsTo r (closure U) B ∧
      B ⊆ f ⁻¹' (e i).source ∧
      ∀ q ∈ closure U, ρ (l q) = 1 ∧ ρ (r q) = 0 := by
    have hlchart : f (l i) ∈ (e i).source := mem_extChartAt_source (f (l i))
    have hrchart : f (r i) ∈ (e i).source := i.property.2 ▸ hlchart
    obtain ⟨ρ, V, δ, hρ, hcompact, hbound, hsupp, hV, hiV, hpairs, _, _, _⟩ :=
      exists_local_chart_perturbation_transverse (e i) hf.contMDiffOn isOpen_univ hl hr
        (i : Q) (mem_univ _) (mem_univ _) (hneq i i.property.1) hlchart hrchart
    have hisource : (i : Q) ∈ (a i).source := mem_extChartAt_source (I := IQ) (i : Q)
    obtain ⟨U, hU, hiU, hUV, hUc⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := (i : Q))) (hV.inter (a i).open_source)
      (singleton_subset_iff.mpr ⟨hiV, hisource⟩)
    let B : Set P := tsupport ρ ∪ (l '' closure U) ∪ (r '' closure U)
    have hBc : IsCompact B := (hcompact.union (hUc.image hl.continuous)).union
      (hUc.image hr.continuous)
    have hsB : tsupport ρ ⊆ B := fun _ hx => Or.inl (Or.inl hx)
    have hlB : MapsTo l (closure U) B := fun q hq => Or.inl (Or.inr ⟨q, hq, rfl⟩)
    have hrB : MapsTo r (closure U) B := fun q hq => Or.inr ⟨q, hq, rfl⟩
    have hBsource : B ⊆ f ⁻¹' (e i).source := by
      intro x hx
      rcases hx with (hx | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
      · exact (hsupp hx).2
      · exact (hpairs q (hUV hq).1).2.2.1.2
      · exact (hpairs q (hUV hq).1).2.2.2.2
    exact ⟨ρ, U, B, hρ, hcompact, hbound, hU, hiU (mem_singleton _), hUc,
      fun _ hq => (hUV hq).2, hBc, hsB, hlB, hrB, hBsource,
      fun q hq => ⟨(hpairs q (hUV hq).1).1, (hpairs q (hUV hq).1).2.1⟩⟩
  choose ρ U B hρ hcompact hbound hU hiU hUc hsource hBc hsB hlB hrB hBsource hpairs using hlocal
  obtain ⟨t, W, hW, hcover⟩ := hZ.exists_finite_subcover_isCompact_closure U
    (fun i => (hU i).mem_nhds (hiU i))
  refine ⟨t, e, a, ρ, U, fun i => closure (W i), B, ?_, ?_⟩
  · intro i
    exact ⟨hρ i, hcompact i, hbound i, hU i, hiU i, hUc i,
      (hW i).2.2.1, (hW i).2.2.2, hsource i, hBc i, hsB i, hlB i, hrB i,
      hBsource i, hpairs i⟩
  · intro q hq
    obtain ⟨i, hit, hqi⟩ := mem_iUnion₂.mp (hcover hq)
    exact mem_iUnion₂.mpr ⟨i, hit, mem_interior.mpr
      ⟨W i, subset_closure, (hW i).1, hqi⟩⟩

end DifferentialGeometry.Manifold

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/TransversePerturbation.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/TransversePerturbation.lean ======
section


noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.Manifold

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem exists_local_loop_family_perturbation_transverse
    (e : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    {γ : ℝ × AddCircle (1 : ℝ) → M} {S : Set (ℝ × AddCircle (1 : ℝ))}
    (hγ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ γ S) (hS : IsOpen S)
    (t₀ : ℝ) (z₀ w₀ : AddCircle (1 : ℝ)) (hzw : z₀ ≠ w₀)
    (hzS : (t₀, z₀) ∈ S) (hwS : (t₀, w₀) ∈ S)
    (hzchart : γ (t₀, z₀) ∈ e.source) (hwchart : γ (t₀, w₀) ∈ e.source) :
    ∃ (ρ : ℝ × AddCircle (1 : ℝ) → ℝ)
      (U : Set (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) (δ : ℝ),
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧ tsupport ρ ⊆ S ∩ γ ⁻¹' e.source ∧
      IsOpen U ∧ (t₀, z₀, w₀) ∈ U ∧
      (∀ q ∈ U, ρ (q.1, q.2.1) = 1 ∧ ρ (q.1, q.2.2) = 0 ∧
        (q.1, q.2.1) ∈ S ∩ γ ⁻¹' e.source ∧ (q.1, q.2.2) ∈ S ∩ γ ⁻¹' e.source) ∧ 0 < δ ∧
      ContMDiffOn (𝓘(ℝ, F).prod (𝓘(ℝ).prod 𝓘(ℝ))) I ∞
        (fun q : F × (ℝ × AddCircle (1 : ℝ)) =>
          e.patchMap γ (fun x => e (γ x) - ρ x • q.1) q.2)
        (ball 0 δ ×ˢ S) ∧
      ∀ ε > 0, ∃ (v : F) (β : ℝ × AddCircle (1 : ℝ) → M), ‖v‖ < ε ∧
        β = e.patchMap γ (fun p => e (γ p) - ρ p • v) ∧
        ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) ∞ (fun p => (p.1, β p)) S ∧
        (∀ p, p ∉ tsupport ρ → β p = γ p) ∧
        (∀ p ∈ S, γ p ∈ e.source →
          β p ∈ e.source ∧ e (β p) = e (γ p) - ρ p • v ∧
            ‖e (β p) - e (γ p)‖ < ε) ∧
        ∀ q ∈ U, β (q.1, q.2.1) = β (q.1, q.2.2) →
          Function.Surjective
            ((show (ℝ × ℝ × ℝ) →L[ℝ] E from
              mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) I
                (fun z : ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => β (z.1, z.2.1)) q) -
             (show (ℝ × ℝ × ℝ) →L[ℝ] E from
              mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) I
                (fun z : ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => β (z.1, z.2.2)) q)) := by
  let l : ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℝ × AddCircle (1 : ℝ) :=
    fun q => (q.1, q.2.1)
  let r : ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℝ × AddCircle (1 : ℝ) :=
    fun q => (q.1, q.2.2)
  have hl : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ l :=
    contMDiff_fst.prodMk contMDiff_snd.fst
  have hr : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ r :=
    contMDiff_fst.prodMk contMDiff_snd.snd
  obtain ⟨ρ, U, δ, hρ, hcompact, hbound, hsupp, hU, hqU, hpairs, hδ, hjoint, hperturb⟩ :=
    exists_local_chart_perturbation_transverse e hγ hS hl hr (t₀, z₀, w₀) hzS hwS
      (fun h => hzw (congrArg Prod.snd h)) hzchart hwchart
  refine ⟨ρ, U, δ, hρ, hcompact, hbound, hsupp, hU, hqU, hpairs, hδ, hjoint, ?_⟩
  intro ε hε
  obtain ⟨v, β, hv, hβdef, hβ, hfixed, hcoords, htrans⟩ := hperturb ε hε
  exact ⟨v, β, hv, hβdef, contMDiffOn_fst.prodMk hβ, hfixed, hcoords, htrans⟩

end DifferentialGeometry.Manifold

end

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Manifold

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

theorem exists_finite_loop_family_coincidence_cover
    {γ : ℝ × AddCircle (1 : ℝ) → M}
    (hγ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ γ)
    {a b δ : ℝ} (hδ : 0 < δ) :
    let K : Set (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
      {q | q.1 ∈ Icc a b ∧ δ ≤ dist q.2.1 q.2.2}
    let Z : Set (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
      {q | q ∈ K ∧ γ (q.1, q.2.1) = γ (q.1, q.2.2)}
    ∃ (t : Finset Z)
      (e : Z → PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
      (c : Z → PartialDiffeomorph (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ)))
        𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) (ℝ × ℝ × ℝ) ∞)
      (ρ : Z → (ℝ × AddCircle (1 : ℝ)) → ℝ)
      (U A : Z → Set (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
      (B : Z → Set (ℝ × AddCircle (1 : ℝ))),
      IsCompact K ∧
      (∀ i : Z,
        ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧
        (∀ x, ρ i x ∈ Icc (0 : ℝ) 1) ∧
        IsOpen (U i) ∧ (i : ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ∈ U i ∧
        IsCompact (closure (U i)) ∧ IsCompact (A i) ∧ A i ⊆ U i ∧
        closure (U i) ⊆ (c i).source ∧ IsCompact (B i) ∧ tsupport (ρ i) ⊆ B i ∧
        MapsTo (fun q => (q.1, q.2.1)) (closure (U i)) (B i) ∧
        MapsTo (fun q => (q.1, q.2.2)) (closure (U i)) (B i) ∧
        B i ⊆ γ ⁻¹' (e i).source ∧
        ∀ q ∈ closure (U i), ρ i (q.1, q.2.1) = 1 ∧ ρ i (q.1, q.2.2) = 0) ∧
      Z ⊆ ⋃ i ∈ t, interior (A i) := by
  let K : Set (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    {q | q.1 ∈ Icc a b ∧ δ ≤ dist q.2.1 q.2.2}
  have hK : IsCompact K := by
    have heq : K = (Icc a b ×ˢ univ) ∩
        {q : ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) | δ ≤ dist q.2.1 q.2.2} := by
      ext q
      simp only [K, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true]
    rw [heq]
    exact (isCompact_Icc.prod isCompact_univ).inter_right
      (isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd))
  let l : ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℝ × AddCircle (1 : ℝ) :=
    fun q => (q.1, q.2.1)
  let r : ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → ℝ × AddCircle (1 : ℝ) :=
    fun q => (q.1, q.2.2)
  have hl : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ l :=
    contMDiff_fst.prodMk contMDiff_snd.fst
  have hr : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ r :=
    contMDiff_fst.prodMk contMDiff_snd.snd
  have hneq : ∀ q ∈ K, l q ≠ r q := by
    intro q hq heq
    have heq' : q.2.1 = q.2.2 := congrArg Prod.snd heq
    have hbound := hq.2
    rw [heq', dist_self] at hbound
    exact hδ.not_ge hbound
  obtain ⟨t, e, c, ρ, U, A, B, hlocal, hcover⟩ :=
    exists_finite_compact_coincidence_cover hγ hl hr hK hneq
  exact ⟨t, e, c, ρ, U, A, B, hK, hlocal, hcover⟩

end DifferentialGeometry.Manifold

end

noncomputable section

open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Manifold

private theorem exists_finite_approximation_of_local_perturbations
    {A ι : Type*} (C : A → A → ℝ → Prop) (P : A → Prop) (T : ι → A → Prop)
    (c : A) (hc : P c) {R : ℝ} (hR : 0 < R)
    (hrefl : ∀ ε, 0 < ε → C c c ε)
    (htriangle : ∀ {f g h ε δ}, C g f ε → C f h δ → C g h (ε + δ))
    (hmono : ∀ {f g ε δ}, ε ≤ δ → C f g ε → C f g δ)
    (hstep : ∀ f, P f → C f c R → ∀ t : Finset ι, (∀ i ∈ t, T i f) →
      ∀ i, ∀ δ, 0 < δ → ∃ g, P g ∧ C g f δ ∧ T i g ∧ ∀ j ∈ t, T j g)
    (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, P g ∧ C g c ε ∧ ∀ i ∈ s, T i g := by
  classical
  have hbounded : ∀ s : Finset ι, ∀ ε, 0 < ε → ε ≤ R →
      ∃ g, P g ∧ C g c ε ∧ ∀ i ∈ s, T i g := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ε hε _
      exact ⟨c, hc, hrefl ε hε, by simp⟩
    | @insert i s _ ih =>
      intro ε hε hεR
      have hhalf : 0 < ε / 2 := by positivity
      have hhalfR : ε / 2 ≤ R := by linarith
      obtain ⟨f, hf, hfC, hfT⟩ := ih (ε / 2) hhalf hhalfR
      obtain ⟨g, hg, hgC, hgi, hgT⟩ := hstep f hf (hmono hhalfR hfC) s hfT i
        (ε / 2) hhalf
      exact ⟨g, hg, by simpa using htriangle hgC hfC, by
        intro j hj
        simp only [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact hgi
        · exact hgT j hj⟩
  obtain ⟨g, hg, hgC, hgT⟩ := hbounded s (min ε R) (lt_min hε hR) (min_le_right _ _)
  exact ⟨g, hg, hmono (min_le_left _ _) hgC, hgT⟩

private theorem exists_approximation_of_local_perturbations
    {A ι : Type*} [Finite ι] (C : A → A → ℝ → Prop) (P : A → Prop) (T : ι → A → Prop)
    (c : A) (hc : P c) {R : ℝ} (hR : 0 < R)
    (hrefl : ∀ ε, 0 < ε → C c c ε)
    (htriangle : ∀ {f g h ε δ}, C g f ε → C f h δ → C g h (ε + δ))
    (hmono : ∀ {f g ε δ}, ε ≤ δ → C f g ε → C f g δ)
    (hstep : ∀ f, P f → C f c R → ∀ t : Finset ι, (∀ i ∈ t, T i f) →
      ∀ i, ∀ δ, 0 < δ → ∃ g, P g ∧ C g f δ ∧ T i g ∧ ∀ j ∈ t, T j g)
    {ε : ℝ} (hε : 0 < ε) : ∃ g, P g ∧ C g c ε ∧ ∀ i, T i g := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨g, hg, hgC, hgT⟩ := exists_finite_approximation_of_local_perturbations
    C P T c hc hR hrefl htriangle hmono hstep Finset.univ hε
  exact ⟨g, hg, hgC, fun i => hgT i (Finset.mem_univ i)⟩


local notation "Circle" => AddCircle (1 : ℝ)
local notation "Loop" => ℝ × Circle
local notation "Pairs" => ℝ × Circle × Circle
local notation "IL" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ)
local notation "IQ" => ModelWithCorners.prod 𝓘(ℝ) (ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ))

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [T2Space M] in
private theorem eventually_uniform_embedding_dist
    (j : M → F) (hj : Continuous j)
    {f : E → Loop → M} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn (Function.uncurry f) (ball 0 δ ×ˢ univ))
    {B : Set Loop} (hB : IsCompact B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ p ∈ B, dist (j (f v p)) (j (f 0 p)) < ε := by
  obtain ⟨W, hW, hclose⟩ := hB.mem_uniformity_of_prod
    (f := fun v p => j (f v p)) (q := (0 : E))
    ((hj.comp_continuousOn hf).mono (prod_mono subset_rfl (subset_univ B)))
    (by simpa only [mem_ball, dist_self] using hδ) (Metric.dist_mem_uniformity hε)
  rw [isOpen_ball.nhdsWithin_eq (by simpa only [mem_ball, dist_self] using hδ)] at hW
  filter_upwards [hW] with v hv p hp
  exact hclose v hv p hp

private theorem eventually_patchMap_preserves_transverse
    (hdim : Module.finrank ℝ E = 3)
    (e : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    {c : Loop → M} {ρ : Loop → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hjoint : ContMDiffOn (𝓘(ℝ, E).prod IL) I ∞
      (fun q : E × Loop => e.patchMap c (fun p => e (c p) - ρ p • q.1) q.2)
      (ball 0 δ ×ˢ univ))
    {L : Set Pairs} (hL : IsCompact L)
    (htrans : ∀ q ∈ L, c (q.1, q.2.1) = c (q.1, q.2.2) →
      Function.Surjective
        ((show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
          (fun z : Pairs => c (z.1, z.2.1)) q) -
         (show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
          (fun z : Pairs => c (z.1, z.2.2)) q))) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ q ∈ L,
      e.patchMap c (fun p => e (c p) - ρ p • v) (q.1, q.2.1) =
      e.patchMap c (fun p => e (c p) - ρ p • v) (q.1, q.2.2) →
      Function.Surjective
        ((show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
          (fun z : Pairs => e.patchMap c (fun p => e (c p) - ρ p • v) (z.1, z.2.1)) q) -
         (show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
          (fun z : Pairs => e.patchMap c (fun p => e (c p) - ρ p • v) (z.1, z.2.2)) q)) := by
  let f : E → Pairs → M := fun v q =>
    e.patchMap c (fun p => e (c p) - ρ p • v) (q.1, q.2.1)
  let g : E → Pairs → M := fun v q =>
    e.patchMap c (fun p => e (c p) - ρ p • v) (q.1, q.2.2)
  have hzero (p : Loop) : e.patchMap c (fun y => e (c y) - ρ y • (0 : E)) p = c p := by
    apply e.patchMap_eq_self
    rw [smul_zero, sub_zero]
  have hf (q : Pairs) : ContMDiffAt (𝓘(ℝ, E).prod IQ) I 1
      (Function.uncurry f) (0, q) := by
    have h := hjoint.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      (show ((0 : E), (q.1, q.2.1)) ∈ ball 0 δ ×ˢ univ from
        ⟨by simpa only [mem_ball, dist_self] using hδ, mem_univ _⟩))
    have hmap : ContMDiffAt (𝓘(ℝ, E).prod IQ) (𝓘(ℝ, E).prod IL) ∞
        (fun z : E × Pairs => (z.1, z.2.1, z.2.2.1)) (0, q) :=
      contMDiffAt_fst.prodMk (contMDiffAt_snd.fst.prodMk contMDiffAt_snd.snd.fst)
    exact (h.comp (0, q) hmap).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hg (q : Pairs) : ContMDiffAt (𝓘(ℝ, E).prod IQ) I 1
      (Function.uncurry g) (0, q) := by
    have h := hjoint.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      (show ((0 : E), (q.1, q.2.2)) ∈ ball 0 δ ×ˢ univ from
        ⟨by simpa only [mem_ball, dist_self] using hδ, mem_univ _⟩))
    have hmap : ContMDiffAt (𝓘(ℝ, E).prod IQ) (𝓘(ℝ, E).prod IL) ∞
        (fun z : E × Pairs => (z.1, z.2.1, z.2.2.2)) (0, q) :=
      contMDiffAt_fst.prodMk (contMDiffAt_snd.fst.prodMk contMDiffAt_snd.snd.snd)
    exact (h.comp (0, q) hmap).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hfzero : f 0 = fun q => c (q.1, q.2.1) := funext fun q => hzero _
  have hgzero : g 0 = fun q => c (q.1, q.2.2) := funext fun q => hzero _
  apply DifferentialGeometry.Topology.eventually_surjective_mfderiv_sub_at_coincidences_on_isCompact
    (show Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E by simp [hdim])
    hL (fun q _ => hf q) (fun q _ => hg q)
  intro q hq heq
  change f 0 q = g 0 q at heq
  rw [hfzero, hgzero] at heq
  change Function.Surjective ((show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I (f 0) q) -
    (show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I (g 0) q))
  rw [hfzero, hgzero]
  exact htrans q hq heq

theorem exists_small_loop_family_chart_perturbation_preserving_transverse
    (hdim : Module.finrank ℝ E = 3)
    (j : M → F) (hj : ContMDiff I 𝓘(ℝ, F) ∞ j)
    (e : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    (a : PartialDiffeomorph IQ 𝓘(ℝ, ℝ × ℝ × ℝ) Pairs (ℝ × ℝ × ℝ) ∞)
    {c : Loop → M} (hc : ContMDiff IL I ∞ c)
    {ρ : Loop → ℝ} (hρ : ContMDiff IL 𝓘(ℝ) ∞ ρ)
    (hcompact : HasCompactSupport ρ) (hsupport : tsupport ρ ⊆ c ⁻¹' e.source)
    (hbound : ∀ p, ‖ρ p‖ ≤ 1)
    {U : Set Pairs} (hU : IsOpen U)
    (hpairs : ∀ q ∈ U, c (q.1, q.2.1) ∈ e.source ∧ c (q.1, q.2.2) ∈ e.source)
    (hleft : ∀ q ∈ U, ρ (q.1, q.2.1) = 1)
    (hright : ∀ q ∈ U, ρ (q.1, q.2.2) = 0)
    {B : Set Loop} (hB : IsCompact B)
    {J : Set ℝ} (hJ : IsCompact J) (hJD : UniqueDiffOn ℝ J)
    {L : Set Pairs} (hL : IsCompact L)
    (htrans : ∀ q ∈ L, c (q.1, q.2.1) = c (q.1, q.2.2) →
      Function.Surjective
        ((show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
          (fun z : Pairs => c (z.1, z.2.1)) q) -
         (show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
          (fun z : Pairs => c (z.1, z.2.2)) q)))
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : E) (β : Loop → M), ‖v‖ < ε ∧
      β = e.patchMap c (fun p => e (c p) - ρ p • v) ∧
      ContMDiff IL I ∞ β ∧
      (∀ p, p ∉ tsupport ρ → β p = c p) ∧
      (∀ p ∈ B, dist (j (β p)) (j (c p)) < ε) ∧
      (∀ m : ℕ, m ≤ n → ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ J,
        ‖iteratedFDerivWithin ℝ m
            (fun r : ℝ × ℝ => j (β (r.2, (r.1 : Circle)))) (univ ×ˢ J) q -
          iteratedFDerivWithin ℝ m
            (fun r : ℝ × ℝ => j (c (r.2, (r.1 : Circle)))) (univ ×ˢ J) q‖ < ε) ∧
      ∀ q ∈ L ∪ (U ∩ a.source), β (q.1, q.2.1) = β (q.1, q.2.2) →
        Function.Surjective
          ((show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
            (fun z : Pairs => β (z.1, z.2.1)) q) -
           (show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
            (fun z : Pairs => β (z.1, z.2.2)) q)) := by
  have hsupp : univ ∩ tsupport ρ ⊆ c ⁻¹' e.source := fun _ h => hsupport h.2
  obtain ⟨δ, hδ, hjoint, _, _, hzero, _⟩ :=
    e.exists_pos_contMDiffOn_patchMap_bump hc.contMDiffOn hρ.contMDiffOn
      (by simpa only [univ_inter] using hcompact.isCompact) hsupp hbound
  let b : E → Loop → M := fun v => e.patchMap c (fun p => e (c p) - ρ p • v)
  have hbzero : b 0 = c := funext hzero
  have hC0 : ∀ᶠ v in 𝓝 (0 : E), ∀ p ∈ B, dist (j (b v p)) (j (c p)) < ε := by
    simpa only [hbzero] using eventually_uniform_embedding_dist j hj.continuous (f := b) hδ
      hjoint.continuousOn hB hε
  have hjets : ∀ᶠ v in 𝓝 (0 : E), ∀ m : ℕ, m ≤ n → ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ J,
      ‖iteratedFDerivWithin ℝ m
          (fun r : ℝ × ℝ => j (b v (r.2, (r.1 : Circle)))) (univ ×ˢ J) q -
        iteratedFDerivWithin ℝ m
          (fun r : ℝ × ℝ => j (c (r.2, (r.1 : Circle)))) (univ ×ˢ J) q‖ < ε := by
    have hbjoint : ContMDiffOn (𝓘(ℝ, E).prod IL) I ∞
        (Function.uncurry b) (ball (0 : E) δ ×ˢ J ×ˢ univ) :=
      hjoint.mono (prod_mono subset_rfl (subset_univ (J ×ˢ univ)))
    have h := DifferentialGeometry.Topology.eventually_uniform_loop_family_lift_derivatives
      j hj (f := b) (a := (0 : E)) isOpen_ball hJD hJ hbjoint
      (by simpa only [mem_ball, dist_self] using hδ) n hε
    rw [hbzero] at h
    exact h
  have hpreserve := eventually_patchMap_preserves_transverse hdim e hδ hjoint hL htrans
  obtain ⟨η, hη, hηall⟩ := Metric.eventually_nhds_iff.mp (hC0.and (hjets.and hpreserve))
  let l : Pairs → Loop := fun q => (q.1, q.2.1)
  let r : Pairs → Loop := fun q => (q.1, q.2.2)
  have hl : ContMDiff IQ IL ∞ l := contMDiff_fst.prodMk contMDiff_snd.fst
  have hr : ContMDiff IQ IL ∞ r := contMDiff_fst.prodMk contMDiff_snd.snd
  obtain ⟨v, β, hv, hβdef, hβ, hfixed, _, hnew⟩ :=
    exists_small_chart_perturbation_transverse_on_pair_region e a hc.contMDiffOn
      hρ.contMDiffOn (by simpa only [univ_inter] using hcompact.isCompact) hsupp hbound hU
      hl.contMDiffOn hr.contMDiffOn
      (fun q hq => ⟨mem_univ _, (hpairs q hq).1⟩)
      (fun q hq => ⟨mem_univ _, (hpairs q hq).2⟩) hleft hright (lt_min hε hη)
  have hvε : ‖v‖ < ε := hv.trans_le (min_le_left _ _)
  have hvη : dist v 0 < η := by
    simpa only [dist_zero_right] using hv.trans_le (min_le_right _ _)
  obtain ⟨hvC0, hvjets, hvold⟩ := hηall hvη
  refine ⟨v, β, hvε, hβdef, contMDiffOn_univ.mp hβ, hfixed, ?_, ?_, ?_⟩
  · simpa only [hβdef] using hvC0
  · simpa only [hβdef] using hvjets
  · intro q hq heq
    rcases hq with hq | hq
    · rw [hβdef] at heq ⊢
      exact hvold q hq heq
    · exact hnew q hq heq

theorem exists_loop_family_perturbation_transverse_on_finite_union
    (hdim : Module.finrank ℝ E = 3)
    (j : M → F) (hj : ContMDiff I 𝓘(ℝ, F) ∞ j) (hjind : Topology.IsInducing j)
    {ι : Type*} [Finite ι]
    (e : ι → PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    (a : ι → PartialDiffeomorph IQ 𝓘(ℝ, ℝ × ℝ × ℝ) Pairs (ℝ × ℝ × ℝ) ∞)
    (ρ : ι → Loop → ℝ) (U A : ι → Set Pairs) (K : ι → Set Loop)
    (hρ : ∀ i, ContMDiff IL 𝓘(ℝ) ∞ (ρ i))
    (hcompact : ∀ i, HasCompactSupport (ρ i)) (hbound : ∀ i p, ‖ρ i p‖ ≤ 1)
    (hU : ∀ i, IsOpen (U i)) (hA : ∀ i, IsCompact (A i))
    (hAU : ∀ i, A i ⊆ U i ∩ (a i).source)
    (hK : ∀ i, IsCompact (K i)) (hsupp : ∀ i, tsupport (ρ i) ⊆ K i)
    (hpairs : ∀ i q, q ∈ U i → (q.1, q.2.1) ∈ K i ∧ (q.1, q.2.2) ∈ K i)
    (hleft : ∀ i q, q ∈ U i → ρ i (q.1, q.2.1) = 1)
    (hright : ∀ i q, q ∈ U i → ρ i (q.1, q.2.2) = 0)
    {c : Loop → M} (hc : ContMDiff IL I ∞ c)
    (hcK : ∀ i, MapsTo c (K i) (e i).source)
    {B : Set Loop} (hB : IsCompact B)
    {J : Set ℝ} (hJ : IsCompact J) (hJD : UniqueDiffOn ℝ J)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : Loop → M, ContMDiff IL I ∞ β ∧
      (∀ p, p ∉ ⋃ i, tsupport (ρ i) → β p = c p) ∧
      (∀ p ∈ B, dist (j (β p)) (j (c p)) < ε) ∧
      (∀ m : ℕ, m ≤ n → ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ J,
        ‖iteratedFDerivWithin ℝ m
            (fun r : ℝ × ℝ => j (β (r.2, (r.1 : Circle)))) (univ ×ˢ J) q -
          iteratedFDerivWithin ℝ m
            (fun r : ℝ × ℝ => j (c (r.2, (r.1 : Circle)))) (univ ×ˢ J) q‖ < ε) ∧
      ∀ i q, q ∈ A i → β (q.1, q.2.1) = β (q.1, q.2.2) →
        Function.Surjective
          ((show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
            (fun z : Pairs => β (z.1, z.2.1)) q) -
           (show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
            (fun z : Pairs => β (z.1, z.2.2)) q)) := by
  classical
  let B' : Set Loop := B ∪ ⋃ i, K i
  have hB' : IsCompact B' := hB.union (isCompact_iUnion hK)
  obtain ⟨R, hR, hRmem⟩ := hjind.exists_uniform_dist_mem_finite_of_continuousOn
    hK (fun _ => hc.continuous.continuousOn) (fun i => (e i).open_source) hcK
  let C : (Loop → M) → (Loop → M) → ℝ → Prop := fun f g η =>
    (∀ p ∈ B', dist (j (f p)) (j (g p)) < η) ∧
    (∀ m : ℕ, m ≤ n → ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ J,
      ‖iteratedFDerivWithin ℝ m
          (fun r : ℝ × ℝ => j (f (r.2, (r.1 : Circle)))) (univ ×ˢ J) q -
        iteratedFDerivWithin ℝ m
          (fun r : ℝ × ℝ => j (g (r.2, (r.1 : Circle)))) (univ ×ˢ J) q‖ < η)
  let P : (Loop → M) → Prop := fun f => ContMDiff IL I ∞ f ∧
    ∀ p, p ∉ ⋃ i, tsupport (ρ i) → f p = c p
  let T : ι → (Loop → M) → Prop := fun i f => ∀ q ∈ A i,
    f (q.1, q.2.1) = f (q.1, q.2.2) →
      Function.Surjective
        ((show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
          (fun z : Pairs => f (z.1, z.2.1)) q) -
         (show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
          (fun z : Pairs => f (z.1, z.2.2)) q))
  have hrefl (η : ℝ) (hη : 0 < η) : C c c η := by
    constructor
    · intro p hp
      simpa only [dist_self] using hη
    · intro m hm q hq
      simpa only [sub_self, norm_zero] using hη
  have htriangle {f g h : Loop → M} {η κ : ℝ} (hgf : C g f η) (hfh : C f h κ) :
      C g h (η + κ) := by
    constructor
    · intro p hp
      exact (dist_triangle _ (j (f p)) _).trans_lt (add_lt_add (hgf.1 p hp) (hfh.1 p hp))
    · intro m hm q hq
      exact (norm_sub_le_norm_sub_add_norm_sub _
        (iteratedFDerivWithin ℝ m
          (fun r : ℝ × ℝ => j (f (r.2, (r.1 : Circle)))) (univ ×ˢ J) q) _).trans_lt
          (add_lt_add (hgf.2 m hm q hq) (hfh.2 m hm q hq))
  have hmono {f g : Loop → M} {η κ : ℝ} (hηκ : η ≤ κ) (hfg : C f g η) : C f g κ :=
    ⟨fun p hp => (hfg.1 p hp).trans_le hηκ,
      fun m hm q hq => (hfg.2 m hm q hq).trans_le hηκ⟩
  have hstep (f : Loop → M) (hf : P f) (hfC : C f c R)
      (t : Finset ι) (hft : ∀ i ∈ t, T i f) (i : ι) (η : ℝ) (hη : 0 < η) :
      ∃ g, P g ∧ C g f η ∧ T i g ∧ ∀ k ∈ t, T k g := by
    have hfmaps (k : ι) : MapsTo f (K k) (e k).source := by
      intro p hp
      exact hRmem k p hp (f p) (hfC.1 p (Or.inr (mem_iUnion.mpr ⟨k, hp⟩)))
    have hL : IsCompact (⋃ k ∈ t, A k) :=
      t.finite_toSet.isCompact_biUnion (fun k _ => hA k)
    have htrans : ∀ q ∈ ⋃ k ∈ t, A k, f (q.1, q.2.1) = f (q.1, q.2.2) →
        Function.Surjective
          ((show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
            (fun z : Pairs => f (z.1, z.2.1)) q) -
           (show (ℝ × ℝ × ℝ) →L[ℝ] E from mfderiv IQ I
            (fun z : Pairs => f (z.1, z.2.2)) q)) := by
      intro q hq
      obtain ⟨k, hkt, hqk⟩ := mem_iUnion₂.mp hq
      exact hft k hkt q hqk
    obtain ⟨v, g, _, _, hg, hfixed, hC0, hjets, htrans'⟩ :=
      exists_small_loop_family_chart_perturbation_preserving_transverse hdim j hj (e i) (a i)
        hf.1 (hρ i) (hcompact i) (fun p hp => hfmaps i (hsupp i hp)) (hbound i)
        (hU i) (fun q hq => ⟨hfmaps i (hpairs i q hq).1, hfmaps i (hpairs i q hq).2⟩)
        (hleft i) (hright i) hB' hJ hJD hL htrans n hη
    refine ⟨g, ⟨hg, ?_⟩, ⟨hC0, hjets⟩, ?_, ?_⟩
    · intro p hp
      exact (hfixed p (fun h => hp (mem_iUnion.mpr ⟨i, h⟩))).trans (hf.2 p hp)
    · intro q hq heq
      exact htrans' q (Or.inr (hAU i hq)) heq
    · intro k hk q hq heq
      exact htrans' q (Or.inl (mem_iUnion₂.mpr ⟨k, hk, hq⟩)) heq
  obtain ⟨β, hβ, hβC, hβT⟩ := exists_approximation_of_local_perturbations
    C P T c ⟨hc, fun _ _ => rfl⟩ hR hrefl htriangle hmono hstep hε
  exact ⟨β, hβ.1, hβ.2, fun p hp => hβC.1 p (Or.inl hp), hβC.2, hβT⟩

end DifferentialGeometry.Manifold

end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/TransversePerturbation.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/GenericApproximation.lean ======
section


noncomputable section

open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Topology

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_generic_loop_family_approximation_of_contMDiff
    (hdim : Module.finrank ℝ E = 3)
    (e : M → F) (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (hemb : _root_.Topology.IsEmbedding e)
    (heinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) e x))
    (c : ℝ × AddCircle (1 : ℝ) → M) {a b : ℝ} (hab : a < b)
    (hc : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ c)
    (hi : ∀ x t, t ∈ Icc a b →
      mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => c (t, (y : AddCircle (1 : ℝ)))) x (1 : ℝ) ≠ 0)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ × AddCircle (1 : ℝ) → M,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ β ∧
      (∀ x t, t ∈ Icc a b →
        mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => β (t, (y : AddCircle (1 : ℝ)))) x (1 : ℝ) ≠ 0) ∧
      (∃ exceptional : Finset ℝ, ∀ t ∈ Icc a b, t ∉ exceptional →
        _root_.Topology.IsEmbedding (fun z => β (t, z))) ∧
      ∀ m : ℕ, m ≤ n → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
        ‖iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => e (β (q.2, (q.1 : AddCircle (1 : ℝ)))))
            (univ ×ˢ Icc a b) p -
          iteratedFDerivWithin ℝ m
            (fun q : ℝ × ℝ => e (c (q.2, (q.1 : AddCircle (1 : ℝ)))))
            (univ ×ˢ Icc a b) p‖ < ε := by
  classical
  have hlift {f : ℝ × AddCircle (1 : ℝ) → M}
      (hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ f) (J : Set ℝ) :
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => f (p.2, (p.1 : AddCircle (1 : ℝ)))) (univ ×ˢ J) := by
    have hcoe : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
        (fun p : ℝ × ℝ => (p.2, (p.1 : AddCircle (1 : ℝ)))) :=
      contDiff_snd.contMDiff.prodMk (AddCircle.contMDiff_coe.comp contDiff_fst.contMDiff)
    exact (hf.comp hcoe).contMDiffOn
  obtain ⟨η, hη, δ, hδ, hstable⟩ :=
    exists_loop_family_immersion_separation_radius e he heinj c hab (hlift hc _) hi
  let K : Set (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    {q | q.1 ∈ Icc a b ∧ δ ≤ dist q.2.1 q.2.2}
  let Z : Set (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    {q | q ∈ K ∧ c (q.1, q.2.1) = c (q.1, q.2.2)}
  obtain ⟨t, charts, pairCharts, ρ, U, A, B, hK, hlocal, hcover⟩ :=
    DifferentialGeometry.Manifold.exists_finite_loop_family_coincidence_cover (a := a) (b := b) hc hδ
  change IsCompact K at hK
  change Z ⊆ ⋃ i ∈ t, interior (A i) at hcover
  choose hρ hρcompact hρbound hU hUi hUcompact hA hAU hpairCharts hB hsupp hlB hrB hBchart hcut using hlocal
  let W := ⋃ i ∈ t, interior (A i)
  have hW : IsOpen W := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior
  let l : (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) → ℝ × AddCircle (1 : ℝ) :=
    fun q => (q.1, q.2.1)
  let r : (ℝ × AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) → ℝ × AddCircle (1 : ℝ) :=
    fun q => (q.1, q.2.2)
  have hl : Continuous l := continuous_fst.prodMk continuous_snd.fst
  have hr : Continuous r := continuous_fst.prodMk continuous_snd.snd
  obtain ⟨ζ, hζ, hnocollision⟩ := DifferentialGeometry.Topology.exists_pos_coincidence_subset_of_comp_injective
    hK hW hc.continuous he.continuous hemb.injective hl hr
      (fun q hq heq => hcover ⟨hq, heq⟩)
  let ι := {i // i ∈ t}
  have hfootprint : IsCompact (l '' K ∪ r '' K) := (hK.image hl).union (hK.image hr)
  obtain ⟨β, hβ, _, hβclose, hβjets, hβtrans⟩ :=
    DifferentialGeometry.Manifold.exists_loop_family_perturbation_transverse_on_finite_union
      hdim e he hemb.isInducing
      (ι := ι) (fun i => charts i.1) (fun i => pairCharts i.1) (fun i => ρ i.1)
      (fun i => U i.1) (fun i => A i.1) (fun i => B i.1)
      (fun i => hρ i.1) (fun i => hρcompact i.1)
      (fun i p => by rw [Real.norm_of_nonneg (hρbound i.1 p).1]; exact (hρbound i.1 p).2)
      (fun i => hU i.1) (fun i => hA i.1)
      (fun i p hp => ⟨hAU i.1 hp, hpairCharts i.1 (subset_closure (hAU i.1 hp))⟩)
      (fun i => hB i.1) (fun i => hsupp i.1)
      (fun i q hq => ⟨hlB i.1 (subset_closure hq), hrB i.1 (subset_closure hq)⟩)
      (fun i q hq => (hcut i.1 q (subset_closure hq)).1)
      (fun i q hq => (hcut i.1 q (subset_closure hq)).2)
      hc (fun i => hBchart i.1) hfootprint isCompact_Icc (uniqueDiffOn_Icc hab)
      (max 1 n) (lt_min hε (lt_min hη hζ))
  let Γ : ℝ → freeLoop M := fun t =>
    ⟨fun z => β (t, z), hβ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨hΓi, hΓsep⟩ := hstable β (hlift hβ _) (fun q hq =>
    (hβjets 1 (le_max_left _ _) q hq).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hcontain : ∀ q ∈ K, β (l q) = β (r q) → q ∈ W := by
    apply hnocollision β
    intro p hp
    have h := (hβclose p hp).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [dist_eq_norm] using h
  have hbad : ∃ exceptional : Finset ℝ, ∀ t ∈ Icc a b, t ∉ exceptional → _root_.Topology.IsEmbedding (Γ t) := by
    apply DifferentialGeometry.Topology.exists_finset_embedding_outside_of_compact_transverse_double_points_of_contMDiff
      hdim Γ (hβ.of_le (by simp)) hK
    · intro q hq heq
      have h := hq.2
      rw [heq, dist_self] at h
      exact hδ.not_ge h
    · intro t ht z w hne heq
      exact ⟨ht, hΓsep t ht z w hne heq⟩
    · intro q hq hne heq
      have hqW := hcontain q hq heq
      obtain ⟨i, hit, hiA⟩ := mem_iUnion₂.mp hqW
      exact hβtrans ⟨i, hit⟩ q (interior_subset hiA) heq
  refine ⟨β, hβ, hΓi, hbad, ?_⟩
  intro m hm p hp
  exact (hβjets m (hm.trans (le_max_right _ _)) p hp).trans_le (min_le_left _ _)

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/GenericApproximation.lean ======
