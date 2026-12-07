-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/SmoothTrajectory.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.PicardPaths

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push

open Set Function Filter Topology Manifold
open scoped ContDiff RealInnerProductSpace

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.picardCurve.
def Degree.SmoothODE.picardCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : C(E, E)) (p : E) (τ : ℝ) (u : C(PathTime, E)) (t : ℝ) : E :=
  p + τ • (∫ s in (0 : ℝ)..t, v (u (pathClamp s)))

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.picardCurve_zero.
theorem Degree.SmoothODE.picardCurve_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : C(E, E)) (p : E) (τ : ℝ) (u : C(PathTime, E)) : picardCurve v p τ u 0 = p := by
  simp only [picardCurve, intervalIntegral.integral_same, smul_zero, add_zero]

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.hasDerivAt_picardCurve.
theorem Degree.SmoothODE.hasDerivAt_picardCurve {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : C(E, E)) (p : E) (τ : ℝ) (u : C(PathTime, E))
    (t : ℝ) : HasDerivAt (picardCurve v p τ u) (τ • v (u (pathClamp t))) t :=
  ((hasDerivAt_pathPrimitive (v.comp u) t).const_smul τ).const_add p

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.picardCurve_eq_path.
theorem Degree.SmoothODE.picardCurve_eq_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : C(E, E)) {p : E} {τ : ℝ} {u : C(PathTime, E)}
    (heq : ∀ t : PathTime, u t = p + τ • (∫ s in (0 : ℝ)..(t : ℝ), v (u (pathClamp s)))) {t : ℝ}
    (ht : t ∈ Set.Icc (-2 : ℝ) 2) : picardCurve v p τ u t = u (pathClamp t) := by
  have hc : pathClamp t = ⟨t, ht⟩ := Set.projIcc_of_mem _ ht
  rw [hc]
  exact (heq ⟨t, ht⟩).symm

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.hasDerivAt_picardCurve_of_fixedPoint.
theorem Degree.SmoothODE.hasDerivAt_picardCurve_of_fixedPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : C(E, E)) {p : E} {τ : ℝ} {u : C(PathTime, E)}
    (heq : ∀ t : PathTime, u t = p + τ • (∫ s in (0 : ℝ)..(t : ℝ), v (u (pathClamp s)))) {t : ℝ}
    (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
    HasDerivAt (picardCurve v p τ u) (τ • v (picardCurve v p τ u t)) t := by
  rw [picardCurve_eq_path v heq ht]
  exact hasDerivAt_picardCurve v p τ u t

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.exists_smooth_picard_endpoints.
theorem Degree.SmoothODE.exists_smooth_picard_endpoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : C(E, E)) (hv : ContDiff ℝ ∞ v) (x : E) :
    ∃ (U : Set (E × ℝ)) (u : E × ℝ → C(PathTime, E)) (g : E × ℝ → E),
      IsOpen U ∧
        (x, 0) ∈ U ∧
          u (x, 0) = ContinuousMap.const PathTime x ∧
            ContDiffOn ℝ ∞ u U ∧
              ContDiffOn ℝ ∞ g U ∧
                (∀ q, g q = u q ⟨1, by norm_num⟩) ∧
                  ∀ q ∈ U,
                    (picardCurve v q.1 q.2 (u q) 0 = q.1) ∧
                      (picardCurve v q.1 q.2 (u q) 1 = g q) ∧
                        (∀ t ∈ Set.Icc (-2 : ℝ) 2,
                            picardCurve v q.1 q.2 (u q) t = u q (pathClamp t)) ∧
                          ∀ t ∈ Set.Icc (-2 : ℝ) 2,
                            HasDerivAt (picardCurve v q.1 q.2 (u q))
                              (q.2 • v (picardCurve v q.1 q.2 (u q) t)) t := by
  obtain ⟨U, u, hU, hx, hux, hu, heq⟩ := exists_smooth_picard_paths v hv x
  let g (q : E × ℝ) := u q ⟨1, by norm_num⟩
  let L : C(PathTime, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (⟨1, by norm_num⟩ : PathTime)
  have hg : ContDiffOn ℝ ∞ g U := L.contDiff.comp_contDiffOn hu
  refine ⟨U, u, g, hU, hx, hux, hu, hg, fun _ => rfl, ?_⟩
  intro q hq
  refine
    ⟨picardCurve_zero v _ _ _, ?_, fun t ht => picardCurve_eq_path v (heq q hq) ht, fun t ht =>
      hasDerivAt_picardCurve_of_fixedPoint v (heq q hq) ht⟩
  have hh := picardCurve_eq_path v (heq q hq) (t := 1) (by norm_num)
  have hc : pathClamp 1 = (⟨1, by norm_num⟩ : PathTime) := Set.projIcc_of_mem _ (by norm_num)
  exact hh.trans (congrArg (u q) hc)

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.ordinary_curve_eqOn_of_contDiff.
theorem Degree.SmoothODE.ordinary_curve_eqOn_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} (hv : ContDiff ℝ 1 v) {γ η : ℝ → E} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b) (hγ : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (v (γ t)) t)
    (hη : ∀ t ∈ Set.Ioo a b, HasDerivAt η (v (η t)) t) (heq : γ t₀ = η t₀) :
    Set.EqOn γ η (Set.Ioo a b) := by
  let V : (x : E) → TangentSpace 𝓘(ℝ, E) x := fun x => v x
  have hV :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) 1 (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    (tangentBundleModelSpaceDiffeomorph 𝓘(ℝ, E) 1).symm.contMDiff.comp
      (contDiff_id.prodMk hv).contMDiff
  have hγM : IsMIntegralCurveOn γ V (Set.Ioo a b) := by
    intro t ht
    exact (hγ t ht).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hηM : IsMIntegralCurveOn η V (Set.Ioo a b) := by
    intro t ht
    exact (hη t ht).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht₀ hV hγM hηM heq

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.picard_endpoint_eq_local_solution.
theorem Degree.SmoothODE.picard_endpoint_eq_local_solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : C(E, E)) (hv : ContDiff ℝ ∞ v) {p : E} {τ ε : ℝ} (hτ : |τ| < ε / 2)
    {u : C(PathTime, E)} {g : E} (hzero : picardCurve v p τ u 0 = p)
    (hend : picardCurve v p τ u 1 = g)
    (hcurve :
      ∀ t ∈ Set.Icc (-2 : ℝ) 2,
        HasDerivAt (picardCurve v p τ u) (τ • v (picardCurve v p τ u t)) t)
    {α : ℝ → E} (hαzero : α 0 = p) (hα : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt α (v (α t)) t) :
    g = α τ := by
  have hscaled : ContDiff ℝ 1 (fun y : E => τ • v y) := contDiff_const.smul (hv.of_le (by simp))
  have hη (r : ℝ) (hr : r ∈ Set.Ioo (-2 : ℝ) 2) :
    HasDerivAt (fun s : ℝ => α (s * τ)) (τ • v (α (r * τ))) r := by
    have hrt : r * τ ∈ Set.Ioo (-ε) ε := by
      apply abs_lt.mp
      rw [abs_mul]
      have hrabs : |r| ≤ 2 := (abs_lt.mpr hr).le
      have hh := mul_le_mul_of_nonneg_right hrabs (abs_nonneg τ)
      linarith
    have hd := (hα (r * τ) hrt).scomp r ((hasDerivAt_id r).mul_const τ)
    change HasDerivAt (fun s : ℝ => α (s * τ)) ((1 * τ) • v (α (r * τ))) r at hd
    simpa only [one_mul] using hd
  have heq :=
    ordinary_curve_eqOn_of_contDiff hscaled (show (0 : ℝ) ∈ Set.Ioo (-2) 2 by norm_num)
      (fun t ht => hcurve t ⟨ht.1.le, ht.2.le⟩) hη
      (by simpa only [MulZeroClass.zero_mul] using hzero.trans hαzero.symm)
  have hh := heq (x := 1) (by norm_num)
  simpa only [hend, one_mul] using hh

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.contDiffAt_ordinary_localFlow.
theorem Degree.SmoothODE.contDiffAt_ordinary_localFlow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : C(E, E)) (hv : ContDiff ℝ ∞ v) {P : Set E}
    (hP : IsOpen P) {x : E} (hx : x ∈ P) {ε : ℝ} (hε : 0 < ε) {H : E × ℝ → E}
    (hinit : ∀ p ∈ P, H (p, 0) = p)
    (hH : ∀ p ∈ P, ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt (fun s : ℝ => H (p, s)) (v (H (p, t))) t) :
    ContDiffAt ℝ ∞ H (x, 0) := by
  obtain ⟨U, u, g, hU, hxU, -, -, hg, -, hpaths⟩ := exists_smooth_picard_endpoints v hv x
  apply (hg.contDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq
  have hsmall : Set.Ioo (-(ε / 2)) (ε / 2) ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (neg_lt_zero.mpr (half_pos hε)) (half_pos hε)
  filter_upwards [hU.mem_nhds hxU, prod_mem_nhds (hP.mem_nhds hx) hsmall] with q hq hqsmall
  obtain ⟨hzero, hend, -, hcurve⟩ := hpaths q hq
  exact
    (picard_endpoint_eq_local_solution v hv (abs_lt.mpr hqsmall.2) hzero hend hcurve
        (hinit q.1 hqsmall.1) (hH q.1 hqsmall.1)).symm

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Smale.DiskFraming.starConvex_thickening_zero.
theorem Smale.DiskFraming.starConvex_thickening_zero {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] {K : Set D} (hK : StarConvex ℝ (0 : D) K) (δ : ℝ) :
    StarConvex ℝ (0 : D) (Metric.thickening δ K) := by
  rw [starConvex_zero_iff]
  intro x hx a ha₀ ha₁
  obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.mp hx
  apply Metric.mem_thickening_iff.mpr
  refine ⟨a • z, hK.smul_mem hz ha₀ ha₁, ?_⟩
  calc
    Dist.dist (a • x) (a • z) = a * Dist.dist x z := by
      simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha₀]
    _ ≤ Dist.dist x z := (mul_le_of_le_one_left dist_nonneg ha₁)
    _ < δ := hxz

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Smale.DiskFraming.exists_smooth_map_into_neighborhood.
theorem Smale.DiskFraming.exists_smooth_map_into_neighborhood {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [FiniteDimensional ℝ D] {K U : Set D} (hK : IsCompact K) (hz : (0 : D) ∈ K)
    (hstar : StarConvex ℝ (0 : D) K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ρ : D → D,
      ContDiff ℝ ∞ ρ ∧
        Set.MapsTo ρ Set.univ U ∧ ∃ V : Set D, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ Set.EqOn ρ id V := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  let W := Metric.thickening δ K
  have hW : IsOpen W := Metric.isOpen_thickening
  have hKW : K ⊆ W := Metric.self_subset_thickening hδ K
  have hstarW : StarConvex ℝ (0 : D) W := starConvex_thickening_zero hstar δ
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between hK hW hKW
  obtain ⟨β, hβ, hβrange, hβsupport, hβone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓘(ℝ, D)) (n := (⊤ : ℕ∞)) hW hL.isClosed hLW
  let ρ : D → D := fun x => β x • x
  refine
    ⟨ρ, hβ.contDiff.smul contDiff_id, ?_, interior L, isOpen_interior, hKL, fun x hx =>
      hδU (hLW (interior_subset hx)), ?_⟩
  · intro x _
    have hb := hβrange (Set.mem_range_self x)
    by_cases hx : x ∈ W
    · exact hδU (hstarW.smul_mem hx hb.1 hb.2)
    · have hb0 : β x = 0 := by
        by_contra hn
        have hxs : x ∈ Function.support β := hn
        rw [hβsupport] at hxs
        exact hx hxs
      change β x • x ∈ U
      rw [hb0, zero_smul]
      exact hKU hz
  · intro x hx
    change β x • x = x
    rw [(hβone x).mp (interior_subset hx), one_smul]

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Smale.exists_smooth_extension_near_starConvex.
theorem Smale.exists_smooth_extension_near_starConvex {D G H N : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [FiniteDimensional ℝ D] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {J : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {f : D → N} {K U : Set D} (hK : IsCompact K) (hz : (0 : D) ∈ K)
    (hstar : StarConvex ℝ (0 : D) K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ, D) J ∞ f U) :
    ∃ g : D → N,
      ContMDiff 𝓘(ℝ, D) J ∞ g ∧ ∃ V : Set D, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ Set.EqOn g f V := by
  obtain ⟨ρ, hρ, hρU, V, hV, hKV, hVU, hρid⟩ :=
    DiskFraming.exists_smooth_map_into_neighborhood hK hz hstar hU hKU
  refine ⟨f ∘ ρ, contMDiffOn_univ.mp (hf.comp hρ.contMDiff.contMDiffOn hρU), V, hV, hKV, hVU, ?_⟩
  intro x hx
  exact congrArg f (hρid hx)

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Smale.exists_smooth_extension_near_point.
theorem Smale.exists_smooth_extension_near_point {D G H N : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [FiniteDimensional ℝ D] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {J : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {f : D → N} {U : Set D} {x₀ : D} (hf : ContMDiffOn 𝓘(ℝ, D) J ∞ f U) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U) : ∃ g : D → N, ContMDiff 𝓘(ℝ, D) J ∞ g ∧ g =ᶠ[𝓝 x₀] f := by
  let shift : D → D := fun x => x + x₀
  have hshift : ContDiff ℝ ∞ shift := contDiff_id.add contDiff_const
  have hf' : ContMDiffOn 𝓘(ℝ, D) J ∞ (f ∘ shift) (shift ⁻¹' U) :=
    hf.comp hshift.contMDiff.contMDiffOn (fun _ hx => hx)
  have hzero : ({0} : Set D) ⊆ shift ⁻¹' U := by
    intro x hx
    have hx0 : x = 0 := hx
    subst x
    simpa only [shift, Set.mem_preimage, zero_add] using hx₀
  obtain ⟨g, hg, V, hV, h0V, _, heq⟩ :=
    exists_smooth_extension_near_starConvex isCompact_singleton (Set.mem_singleton 0)
      (starConvex_singleton (0 : D)) (hU.preimage hshift.continuous) hzero hf'
  let g' : D → N := fun x => g (x - x₀)
  have hg' : ContMDiff 𝓘(ℝ, D) J ∞ g' := hg.comp (contDiff_id.sub contDiff_const).contMDiff
  have htime : Filter.Tendsto (fun x : D => x - x₀) (𝓝 x₀) (𝓝 0) := by
    have htime' : Filter.Tendsto (fun x : D => x - x₀) (𝓝 x₀) (𝓝 (x₀ - x₀)) :=
      (continuous_id.sub continuous_const : Continuous (fun x : D => x - x₀)).continuousAt.tendsto
    rwa [sub_self] at htime'
  refine ⟨g', hg', ?_⟩
  filter_upwards [htime (hV.mem_nhds (h0V (Set.mem_singleton 0)))] with x hx
  change g (x - x₀) = f x
  simpa only [Function.comp_apply, shift, sub_add_cancel] using heq hx

-- Adapted from LeanPool.HopfProblem, Recognition/Smale4.lean,
-- Degree.SmoothODE.contDiffAt_local_field_flow.
theorem Degree.SmoothODE.contDiffAt_local_field_flow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v : E → E} {O P : Set E} (hv : ContDiffOn ℝ ∞ v O)
    (hO : IsOpen O) {x : E} (hxO : x ∈ O) (hP : IsOpen P) (hxP : x ∈ P) {ε : ℝ} (hε : 0 < ε)
    {H : E × ℝ → E} (hc : ContinuousAt H (x, 0)) (hinit : ∀ p ∈ P, H (p, 0) = p)
    (hH : ∀ p ∈ P, ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt (fun s : ℝ => H (p, s)) (v (H (p, t))) t) :
    ContDiffAt ℝ ∞ H (x, 0) := by
  obtain ⟨w, hwM, heq⟩ := Smale.exists_smooth_extension_near_point hv.contMDiffOn hO hxO
  have hw : ContDiff ℝ ∞ w := contMDiff_iff_contDiff.mp hwM
  have hevent : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), w (H q) = v (H q) := by
    have heq' : w =ᶠ[𝓝 (H (x, 0))] v := by rwa [hinit x hxP]
    exact hc heq'
  have hdom : P ×ˢ Set.Ioo (-ε) ε ∈ 𝓝 (x, (0 : ℝ)) :=
    prod_mem_nhds (hP.mem_nhds hxP) (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
  have hdom' : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), q ∈ P ×ˢ Set.Ioo (-ε) ε := hdom
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp (hdom'.and hevent)
  have hrect (p : E) (hp : p ∈ Metric.ball x δ) (t : ℝ) (ht : t ∈ Set.Ioo (-δ) δ) :
    (p, t) ∈ P ×ˢ Set.Ioo (-ε) ε ∧ w (H (p, t)) = v (H (p, t)) := by
    apply hsub
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hp, by simpa only [dist_zero_right, Real.norm_eq_abs] using abs_lt.mpr ht⟩
  let W : C(E, E) := ⟨w, hw.continuous⟩
  apply contDiffAt_ordinary_localFlow W hw Metric.isOpen_ball (Metric.mem_ball_self hδ) hδ
  · intro p hp
    exact hinit p (hrect p hp 0 ⟨neg_lt_zero.mpr hδ, hδ⟩).1.1
  · intro p hp t ht
    have hh := hrect p hp t ht
    have hd := hH p hh.1.1 t hh.1.2
    change HasDerivAt (fun s => H (p, s)) (w (H (p, t))) t
    rw [hh.2]
    exact hd

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
