-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Distance/SublevelMinimizer.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TerminalCurvatureEscape.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Submission.DG.Geometry.Metric.Distance.CompactMinimizer
import Submission.DG.Geometry.Metric.Comparison.Finiteness
import Submission.DG.Topology.FirstExit
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarBall
import Submission.DG.Geometry.Metric.Distance.Ball

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Distance/SublevelMinimizer.lean ======
section


noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
private theorem exists_first_level
    (f : M → ℝ) (hf : Continuous f) {A : ℝ} {p z : M}
    (hp : f p < A) (hz : A ≤ f z)
    {γ : ℝ → M} (hγ : ContinuousOn γ (Icc 0 1)) (hγ0 : γ 0 = p) (hγ1 : γ 1 = z) :
    ∃ t ∈ Ioc (0 : ℝ) 1, f (γ t) = A ∧ ∀ s ∈ Icc 0 t, f (γ s) ≤ A := by
  let U : Set M := {x | f x < A}
  have hU : IsOpen U := isOpen_lt hf continuous_const
  have hpU : γ 0 ∈ interior U := by rw [hU.interior_eq, hγ0]; exact hp
  have hzU : γ 1 ∉ interior U := by rw [hU.interior_eq, hγ1]; exact not_lt_of_ge hz
  obtain ⟨t, ht, hbefore, hfront⟩ :=
    exists_first_exit_frontier_of_not_mem_interior zero_lt_one hγ hpU hzU
  have heq : f (γ t) = A := frontier_lt_subset_eq hf continuous_const hfront
  refine ⟨t, ht, heq, ?_⟩
  intro s hs
  rcases lt_or_eq_of_le hs.2 with hst | rfl
  · exact (hbefore s ⟨hs.1, hst⟩ |> interior_subset).le
  · exact heq.le

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] [T2Space M] [SigmaCompactSpace M] in
private theorem nearest_level_edist_le
    (g g' : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : Continuous f)
    {A : ℝ} {p q z : M} (hp : f p < A) (hz : A ≤ f z)
    (heq : ∀ x, f x ≤ A → g'.inner x = g.inner x)
    (hnearest : ∀ y, f y = A → riemannianEDistOf g' p q ≤ riemannianEDistOf g' p y) :
    riemannianEDistOf g' p q ≤ riemannianEDistOf g p z := by
  by_contra hnot
  obtain ⟨γ, hγ0, hγ1, hγ, hlength⟩ := exists_lt_of_edistOf_lt g (lt_of_not_ge hnot)
  obtain ⟨t, ht, hlevel, hprefix⟩ := exists_first_level f hf hp hz hγ.continuousOn hγ0 hγ1
  have hlen : metricPathELength g' γ 0 t = metricPathELength g γ 0 t :=
    metricPathELength_congr g g' (fun s hs => heq _ (hprefix s ⟨hs.1.le, hs.2.le⟩))
  have hdist := edistOf_le_metricPathELength g' ht.1.le
    (hγ.mono (Icc_subset_Icc le_rfl ht.2))
  rw [hγ0, hlen] at hdist
  have hbound := (hnearest (γ t) hlevel).trans
    (hdist.trans (metricPathELength_mono g γ le_rfl ht.2))
  exact (not_lt_of_ge hbound) hlength

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space (TangentBundle I M)] in
private theorem exists_closest_level_in_complete_extension
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : Continuous f)
    {A : ℝ} (hK : IsCompact {x | f x ≤ A}) (p z : M)
    (hp : f p < A) (hz : A ≤ f z) (hfinite : riemannianEDistOf g p z ≠ ⊤) :
    ∃ (g' : SmoothRiemannianMetric I M) (U : Set M) (q : M),
      RiemannianMetricComplete g' ∧ IsOpen U ∧ {x | f x ≤ A} ⊆ U ∧
      (∀ x ∈ U, g'.inner x = g.inner x) ∧
      (∀ x (v : TangentSpace I x), g.inner x v v ≤ g'.inner x v v) ∧
      f q = A ∧ riemannianEDistOf g' p q ≠ ⊤ ∧
      riemannianEDistOf g p q = riemannianEDistOf g' p q ∧
      riemannianEDistOf g p q ≤ riemannianEDistOf g p z ∧
      ∀ y, f y = A → riemannianEDistOf g' p q ≤ riemannianEDistOf g' p y := by
  obtain ⟨g', U, hcomplete, hU, hKU, heq, hmono⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact g hK
  have hpath : ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = z ∧ ContinuousOn γ (Icc 0 1) := by
    obtain ⟨γ, h0, h1, hγ, _⟩ := exists_lt_of_edistOf_lt g (lt_top_iff_ne_top.mpr hfinite)
    exact ⟨γ, h0, h1, hγ.continuousOn⟩
  obtain ⟨γ, h0, h1, hγ⟩ := hpath
  obtain ⟨t, ht, hlevel, _⟩ := exists_first_level f hf hp hz hγ h0 h1
  let level : Set M := {x | f x = A}
  have hlevelK : IsCompact level := hK.of_isClosed_subset
    (isClosed_eq hf continuous_const) (fun _ hx => hx.le)
  have hne : level.Nonempty := ⟨γ t, hlevel⟩
  have hcont : Continuous (fun y => riemannianEDistOf g' p y) := by
    unfold riemannianEDistOf
    exact Riemannian.continuous_riemannianEDist g' p
  obtain ⟨q, hq, hmin⟩ := hlevelK.exists_isMinOn hne hcont.continuousOn
  have hnearest : ∀ y, f y = A → riemannianEDistOf g' p q ≤ riemannianEDistOf g' p y := hmin
  have hnearOriginal : ∀ y, A ≤ f y → riemannianEDistOf g' p q ≤ riemannianEDistOf g p y :=
    fun y hy => nearest_level_edist_le g g' f hf hp hy
      (fun x hx => heq x (hKU hx)) hnearest
  have heqdist : riemannianEDistOf g p q = riemannianEDistOf g' p q :=
    le_antisymm (edistOf_mono g g' hmono p q) (hnearOriginal q hq.ge)
  have hfinq : riemannianEDistOf g' p q ≠ ⊤ := ne_top_of_le_ne_top hfinite (hnearOriginal z hz)
  exact ⟨g', U, q, hcomplete, hU, hKU, heq, hmono, hq, hfinq, heqdist,
    heqdist ▸ hnearOriginal z hz, hnearest⟩


attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_minimizing_segment_to_level_of_isCompact_sublevel
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : Continuous f)
    {A : ℝ} (hK : IsCompact {x | f x ≤ A}) (p z : M)
    (hp : f p < A) (hz : A ≤ f z) (hfinite : riemannianEDistOf g p z ≠ ⊤) :
    ∃ (q : M) (gamma : ℝ → M),
      f q = A ∧ riemannianEDistOf g p q ≠ ⊤ ∧
      riemannianEDistOf g p q ≤ riemannianEDistOf g p z ∧
      gamma 0 = p ∧ gamma (riemannianEDistOf g p q).toReal = q ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ gamma (Icc 0 (riemannianEDistOf g p q).toReal) ∧
      (∀ t ∈ Ico 0 (riemannianEDistOf g p q).toReal, f (gamma t) < A) ∧
      (∀ t ∈ Icc 0 (riemannianEDistOf g p q).toReal, f (gamma t) ≤ A) ∧
      ∀ s ∈ Icc 0 (riemannianEDistOf g p q).toReal,
        ∀ t ∈ Icc 0 (riemannianEDistOf g p q).toReal,
          riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t| := by
  obtain ⟨g', U, q, hcomplete, hU, hKU, heq, hmono, hq, hfinq, heqdist, hqz, hnearest⟩ :=
    exists_closest_level_in_complete_extension g f hf hK p z hp hz hfinite
  let L := (riemannianEDistOf g' p q).toReal
  have hnonzero : riemannianEDistOf g' p q ≠ 0 := by
    intro hzero
    let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
    let _ : RegularSpace M := inferInstance
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g'.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
      ⟨g'.inner, g'.contMDiff.continuous, fun _ _ _ => rfl⟩
    have hpq : p = q := Riemannian.Exponential.riemannianEDist_eq_zero_imp_eq (I := I) p q hzero
    exact hp.ne (hpq ▸ hq)
  have hL : 0 < L := ENNReal.toReal_pos hnonzero hfinq
  have hr : riemannianEDistOf g' p q < ENNReal.ofReal (L + 1) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfinq).mpr (lt_add_one _)
  obtain ⟨gamma, h0, h1, hsmooth, hmin⟩ :=
    Riemannian.exists_distance_parametrized_minimizer_of_isCompact_riemannianClosedBall g' p q hr
      (hcomplete.closedEBall_isCompact p (L + 1))
  have hbelow : ∀ t ∈ Ico 0 L, f (gamma t) < A := by
    intro t ht
    by_contra hhigh
    have hft : A ≤ f (gamma t) := le_of_not_gt hhigh
    have hc : ContinuousOn (f ∘ gamma) (Icc 0 t) :=
      hf.comp_continuousOn (hsmooth.continuousOn.mono (Icc_subset_Icc le_rfl ht.2.le))
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ht.1 hc (by
      simp only [Function.comp_apply, h0]
      exact ⟨hp.le, hft⟩)
    have hnear := hnearest (gamma u) hfu
    rw [← h0, hmin 0 ⟨le_rfl, hL.le⟩ u ⟨hu.1, hu.2.trans ht.2.le⟩,
      zero_sub, abs_neg, abs_of_nonneg hu.1, h0] at hnear
    have hreal : L ≤ u := ENNReal.toReal_le_of_le_ofReal hu.1 hnear
    exact (not_lt_of_ge hreal) (hu.2.trans_lt ht.2)
  have hmem : ∀ t ∈ Icc 0 L, f (gamma t) ≤ A := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with htL | rfl
    · exact (hbelow t ⟨ht.1, htL⟩).le
    · simpa only [L, h1] using hq.le
  have hlength (s t : ℝ) (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
      riemannianEDistOf g (gamma s) (gamma t) ≤ ENNReal.ofReal (t - s) := by
    have hle := edistOf_mono g g' hmono (gamma s) (gamma t)
    rw [hmin s hs t ht, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] at hle
    exact hle
  have hordered (s t : ℝ) (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
      riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal (t - s) := by
    have hstfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlength s t hs ht hst)
    have h0s := hlength 0 s ⟨le_rfl, hL.le⟩ hs hs.1
    have htL := hlength t L ht ⟨hL.le, le_rfl⟩ ht.2
    have htri := (riemannianEDistOf_triangle g (gamma 0) (gamma s) (gamma L)).trans
      (add_le_add le_rfl (riemannianEDistOf_triangle g (gamma s) (gamma t) (gamma L)))
    have hbound := htri.trans (add_le_add h0s (add_le_add le_rfl htL))
    rw [h0, h1, heqdist, sub_zero] at hbound
    have hre := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.add_ne_top.mpr ⟨hstfin, ENNReal.ofReal_ne_top⟩⟩) hbound
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨hstfin, ENNReal.ofReal_ne_top⟩),
      ENNReal.toReal_add hstfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)] at hre
    have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlength s t hs ht hst)
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hst)] at hu
    have heqd : (riemannianEDistOf g (gamma s) (gamma t)).toReal = t - s := by
      change L ≤ s + ((riemannianEDistOf g (gamma s) (gamma t)).toReal + (L - t)) at hre
      linarith
    exact (ENNReal.ofReal_toReal hstfin).symm.trans (congrArg ENNReal.ofReal heqd)
  refine ⟨q, gamma, hq, heqdist ▸ hfinq, hqz, h0, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [heqdist] using h1
  · simpa only [heqdist] using hsmooth
  · simpa only [heqdist] using hbelow
  · simpa only [heqdist] using hmem
  · intro s hs t ht
    rw [heqdist] at hs ht
    rcases le_total s t with hst | hts
    · rw [hordered s t hs ht hst, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    · rw [riemannianEDistOf_comm g (gamma s) (gamma t), hordered t s ht hs hts,
        abs_of_nonneg (sub_nonneg.mpr hts)]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Distance/SublevelMinimizer.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TerminalCurvatureEscape.lean ======
section


noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private theorem exists_radius_of_not_eventually_bounded
    {M : ℕ → Type*} (d : ∀ n, M n → ℝ≥0∞) (f : ∀ n, M n → ℝ)
    {r₀ : ℝ}
    (hsmall : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y, d n y < ENNReal.ofReal r₀ → f n y ≤ C)
    (hfail : ∃ r : ℝ, 0 < r ∧ ¬ ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ y, d n y < ENNReal.ofReal r → f n y ≤ C) :
    ∃ R : ℝ, r₀ ≤ R ∧
      (∀ r : ℝ, r < R → ∃ C : ℝ,
        ∀ᶠ n in atTop, ∀ y, d n y < ENNReal.ofReal r → f n y ≤ C) ∧
      (∀ r : ℝ, R < r → ∀ C : ℝ, ∀ N : ℕ,
        ∃ n, N ≤ n ∧ ∃ y, d n y < ENNReal.ofReal r ∧ C < f n y) := by
  let S : Set ℝ := {r | ∃ C : ℝ,
    ∀ᶠ n in atTop, ∀ y, d n y < ENNReal.ofReal r → f n y ≤ C}
  have hSne : S.Nonempty := ⟨r₀, hsmall⟩
  obtain ⟨rBad, _, hbad⟩ := hfail
  have hSbdd : BddAbove S := by
    refine ⟨rBad, fun r hr => le_of_not_gt fun hlt => ?_⟩
    apply hbad
    obtain ⟨C, hC⟩ := hr
    refine ⟨C, hC.mono fun n hn y hy => hn y ?_⟩
    exact hy.trans_le (ENNReal.ofReal_le_ofReal hlt.le)
  refine ⟨sSup S, le_csSup hSbdd hsmall, ?_, ?_⟩
  · intro r hr
    obtain ⟨s, hs, hrs⟩ := (lt_csSup_iff hSbdd hSne).mp hr
    obtain ⟨C, hC⟩ := hs
    exact ⟨C, hC.mono fun n hn y hy => hn y
      (hy.trans_le (ENNReal.ofReal_le_ofReal hrs.le))⟩
  · intro r hr C N
    by_contra! h
    have hrS : r ∈ S := ⟨C, eventually_atTop.mpr ⟨N, h⟩⟩
    exact (not_le_of_gt hr) (le_csSup hSbdd hrS)

private theorem abs_sub_lt_div_of_escape_radii {R d : ℝ} {k : ℕ} (hR : 0 < R)
    (hlo : R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤ d)
    (hhi : d < R * (((k : ℝ) + 2) / ((k : ℝ) + 1))) :
    |d - R| < R / ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hkey1 : R - R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) = R / ((k : ℝ) + 2) := by
    field_simp [hk2]
    ring
  have hkey2 : R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) - R = R / ((k : ℝ) + 1) := by
    field_simp
    ring
  have h1 : R - d ≤ R / ((k : ℝ) + 2) := by linarith
  have h2 : d - R < R / ((k : ℝ) + 1) := by linarith
  have h3 : R / ((k : ℝ) + 2) < R / ((k : ℝ) + 1) :=
    div_lt_div_of_pos_left hR (by positivity) (by linarith)
  rw [abs_lt]
  constructor <;> linarith

private theorem exists_subsequence_radius_escape
    {M : ℕ → Type*} (d : ∀ n, M n → ℝ≥0∞) (f : ∀ n, M n → ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsmall : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y, d n y < ENNReal.ofReal r₀ → f n y ≤ C)
    (hfail : ∃ r : ℝ, 0 < r ∧ ¬ ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ y, d n y < ENNReal.ofReal r → f n y ≤ C) :
    ∃ (R : ℝ) (ind : ℕ → ℕ), r₀ ≤ R ∧ StrictMono ind ∧
      (∀ r : ℝ, r < R → ∃ C : ℝ,
        ∀ᶠ n in atTop, ∀ y, d n y < ENNReal.ofReal r → f n y ≤ C) ∧
      ∃ y : ∀ n, M (ind n),
        (∀ n, d (ind n) (y n) ≠ ⊤) ∧
        Tendsto (fun n => (d (ind n) (y n)).toReal) atTop (𝓝 R) ∧
        Tendsto (fun n => f (ind n) (y n)) atTop atTop := by
  classical
  obtain ⟨R, hR₀, hinner, houter⟩ := exists_radius_of_not_eventually_bounded d f hsmall hfail
  have hR : 0 < R := hr₀.trans_le hR₀
  let rIn (k : ℕ) := R * (((k : ℝ) + 1) / ((k : ℝ) + 2))
  let rOut (k : ℕ) := R * (((k : ℝ) + 2) / ((k : ℝ) + 1))
  have hIn (k : ℕ) : 0 < rIn k ∧ rIn k < R := by
    have hk : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact ⟨by dsimp [rIn]; positivity, by dsimp [rIn]; nlinarith⟩
  have hOut (k : ℕ) : R < rOut k := by
    have hk : 1 < ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    dsimp [rOut]
    nlinarith
  choose C hC using fun k => hinner (rIn k) (hIn k).2
  choose start hstart using fun k => eventually_atTop.mp (hC k)
  have hgood (k N : ℕ) : ∃ n, N ≤ n ∧ ∃ y,
      ENNReal.ofReal (rIn k) ≤ d n y ∧ d n y < ENNReal.ofReal (rOut k) ∧
      (k : ℝ) < f n y := by
    obtain ⟨n, hn, y, hyd, hyf⟩ := houter (rOut k) (hOut k) (max (C k) k) (max N (start k))
    refine ⟨n, (le_max_left _ _).trans hn, y, ?_, hyd, (le_max_right _ _).trans_lt hyf⟩
    by_contra hlo
    have hs := hstart k n ((le_max_right _ _).trans hn) y (lt_of_not_ge hlo)
    exact (not_lt_of_ge hs) ((le_max_left _ _).trans_lt hyf)
  let base : ℕ := Classical.choose (hgood 0 0)
  let step : ℕ → ℕ → ℕ := fun k prev => Classical.choose (hgood (k + 1) (prev + 1))
  let ind : ℕ → ℕ := fun k => Nat.rec base step k
  have hind (k : ℕ) : ind k < ind (k + 1) :=
    Nat.lt_of_succ_le (Classical.choose_spec (hgood (k + 1) (ind k + 1))).1
  have hpoint (k : ℕ) : ∃ y : M (ind k),
      ENNReal.ofReal (rIn k) ≤ d (ind k) y ∧
      d (ind k) y < ENNReal.ofReal (rOut k) ∧ (k : ℝ) < f (ind k) y := by
    cases k with
    | zero => exact (Classical.choose_spec (hgood 0 0)).2
    | succ k => exact (Classical.choose_spec (hgood (k + 1) (ind k + 1))).2
  choose y hy using hpoint
  have hfinite (k) : d (ind k) (y k) ≠ ⊤ := ne_top_of_lt (hy k).2.1
  have habs (k) : |(d (ind k) (y k)).toReal - R| < R / ((k : ℝ) + 1) := by
    apply abs_sub_lt_div_of_escape_radii hR
    · exact (ENNReal.ofReal_le_iff_le_toReal (hfinite k)).mp (hy k).1
    · exact ENNReal.toReal_lt_of_lt_ofReal (hy k).2.1
  have hlim : Tendsto (fun k : ℕ => R / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
  have habslim := squeeze_zero (fun k => abs_nonneg _) (fun k => (habs k).le) hlim
  refine ⟨R, ind, hR₀, strictMono_nat_of_lt_succ hind, hinner, y, hfinite, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro eps heps
    filter_upwards [habslim.eventually (eventually_lt_nhds heps)] with k hk
    rwa [Real.dist_eq]
  · apply tendsto_atTop_mono (fun n => (hy n).2.2.le)
    exact tendsto_natCast_atTop_atTop (R := ℝ)


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (CanonicalWitness)
open scoped _root_.Manifold ContDiff NNReal

universe u

private theorem tendsto_radius_of_inner_bounds_of_escape
    {M : ℕ → Type*} (d : ∀ n, M n → ℝ≥0∞) (f : ∀ n, M n → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hinner : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ y, d n y < ENNReal.ofReal r → f n y ≤ C)
    (z y : ∀ n, M n) (hfinite : ∀ n, d n (z n) ≠ ⊤)
    (hupper : ∀ n, d n (y n) ≤ d n (z n))
    (hdist : Tendsto (fun n => (d n (z n)).toReal) atTop (𝓝 R))
    (hscalar : Tendsto (fun n => f n (y n)) atTop atTop) :
    (∀ n, d n (y n) ≠ ⊤) ∧ Tendsto (fun n => (d n (y n)).toReal) atTop (𝓝 R) := by
  have hfin (n) : d n (y n) ≠ ⊤ := ne_top_of_le_ne_top (hfinite n) (hupper n)
  refine ⟨hfin, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    obtain ⟨r, hrlo, hrhi⟩ := exists_between (max_lt (by linarith : (0 : ℝ) < R) ha)
    have hr : 0 < r := (le_max_left _ _).trans_lt hrlo
    have har : a < r := (le_max_right _ _).trans_lt hrlo
    obtain ⟨C, hC⟩ := hinner r hr hrhi
    filter_upwards [hC, hscalar.eventually_gt_atTop C] with n hn hhigh
    have hnot : ¬ d n (y n) < ENNReal.ofReal r := fun h => (not_lt_of_ge (hn _ h)) hhigh
    have hlow : r ≤ (d n (y n)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (hfin n)).mp (le_of_not_gt hnot)
    exact har.trans_le hlow
  · intro b hb
    filter_upwards [hdist.eventually_lt_const hb] with n hn
    exact (ENNReal.toReal_mono (hfinite n) (hupper n)).trans_lt hn


theorem exists_terminal_scalar_escape_radius_of_derivative_bounds
    (P : ℕ → OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (x : ∀ n, (G n).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (C : ℝ≥0) (q : ℕ → ℝ) (hqQ : ∀ n, q n ≤ Q n)
    (hgradient : ∀ n, ∀ y : (P n).Carrier, ∀ t ∈ Ioo (a n) (s n),
      q n < (G n).flow.scalar t y → ∀ v : TangentSpace ThreeModel y,
        |scalarDifferential (G n).flow t y v| ≤ C * (G n).flow.scalar t y *
          Real.sqrt ((G n).flow.scalar t y) * Real.sqrt (((G n).flow.base.metric t).inner y v v))
    (D : ℕ → ℝ≥0)
    (htime : ∀ n, ∀ y : (P n).Carrier, ∀ t ∈ Ioo (a n) (s n),
      q n < (G n).flow.scalar t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ D n * (G n).flow.scalar t y ^ 2)
    (hx : ∀ n, metricScalarAt (L n).metric (x n) ≤ Q n)
    (hfail : ∃ r : ℝ, 0 < r ∧ ¬ ∃ A : ℝ,
      ∀ᶠ n in atTop, ∀ y : (G n).terminalRegularOpen,
        riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) y < ENNReal.ofReal r →
          metricScalarAt (L n).metric y / Q n ≤ A) :
    ∃ (R : ℝ) (ind : ℕ → ℕ), 0 < R ∧ StrictMono ind ∧
      (∀ r : ℝ, 0 < r → r < R → ∃ A : ℝ,
        ∀ᶠ n in atTop,
          IsCompact (riemannianClosedBallOf
            (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r) ∧
          ∀ y : (G n).terminalRegularOpen,
            y ∈ riemannianClosedBallOf
              (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r →
              metricScalarAt (L n).metric y / Q n ≤ A) ∧
      ∃ y : ∀ n, (G (ind n)).terminalRegularOpen,
        (∀ n, riemannianEDistOf
          (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (x (ind n)) (y n) ≠ ⊤) ∧
        Tendsto (fun n => (riemannianEDistOf
          (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (x (ind n)) (y n)).toReal)
          atTop (𝓝 R) ∧
        Tendsto (fun n => metricScalarAt (L (ind n)).metric (y n) / Q (ind n)) atTop atTop := by
  let d := fun n (y : (G n).terminalRegularOpen) =>
    riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) y
  let f := fun n (y : (G n).terminalRegularOpen) => metricScalarAt (L n).metric y / Q n
  let r₀ := localPropagationRadius C / (2 * Real.sqrt 2)
  have hr₀ : 0 < r₀ := div_pos (localPropagationRadius_pos C.coe_nonneg) (by positivity)
  have hsmall : ∃ A : ℝ, ∀ᶠ n in atTop, ∀ y, d n y < ENNReal.ofReal r₀ → f n y ≤ A := by
    refine ⟨6, Eventually.of_forall fun n y hy => ?_⟩
    have hball : y ∈ riemannianClosedBallOf (L n).metric (x n)
        (localPropagationRadius C / (2 * Real.sqrt (2 * Q n))) := by
      have heq : r₀ = Real.sqrt (Q n) *
          (localPropagationRadius C / (2 * Real.sqrt (2 * Q n))) := by
        dsimp [r₀]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr (hQ n))]
      have hclosed : y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r₀ := hy.le
      rw [heq, DifferentialGeometry.riemannianClosedBallOf_scaleMetric] at hclosed
      exact hclosed
    exact (div_le_iff₀ (hQ n)).mpr
      ((L n).scalar_le_on_small_ball_of_gradient_bound C (hQ n) (hqQ n) (hgradient n) (x n) (hx n) y hball)
  obtain ⟨R, ind, hR, hind, hinner, y, hfinite, hdist, hscalar⟩ :=
    exists_subsequence_radius_escape d f hr₀ hsmall hfail
  refine ⟨R, ind, hr₀.trans_le hR, hind, ?_, y, hfinite, hdist, hscalar⟩
  intro r hr hrR
  obtain ⟨A, hA⟩ := hinner ((r + R) / 2) (by linarith)
  refine ⟨A, hA.mono fun n hn => ?_⟩
  have hbound : ∀ y : (G n).terminalRegularOpen,
      y ∈ riemannianClosedBallOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r →
        metricScalarAt (L n).metric y / Q n ≤ A := by
    intro y hy
    exact hn y (hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)))
  refine ⟨?_, hbound⟩
  have hderiv : ∀ y : (P n).Carrier, ∀ t ∈ Ioo (a n) (s n), Q n < (G n).flow.scalar t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ D n * (G n).flow.scalar t y ^ 2 := by
    intro y t ht hy
    exact htime n y t ht ((hqQ n).trans_lt hy)
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      (G n).lt (G n).flow (G n).equation (by simp [ThreeSpace])
  apply ((L n).isCompact_scalar_sublevel_of_time_derivative_bound
    (hQ n) hderiv hPhi hpinch (A * Q n)).of_isClosed_subset
  · exact isClosed_le (by
      unfold riemannianEDistOf
      exact DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist _ (x n))
      continuous_const
  · intro y hy
    exact (div_le_iff₀ (hQ n)).mp (hbound y hy)


theorem exists_terminal_scalar_escape_radius
    (P : ℕ → OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (x : ∀ n, (G n).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    {eps C1 : ℝ} (C : ℝ≥0) (q : ℕ → ℝ) (hqQ : ∀ n, q n ≤ Q n)
    (hcanonical : ∀ n, ∀ y : (P n).Carrier, ∀ t ∈ Ioo (a n) (s n),
      q n < (G n).flow.scalar t y →
      Nonempty (CanonicalWitness (G n).flow eps C1 C y t))
    (hx : ∀ n, metricScalarAt (L n).metric (x n) ≤ Q n)
    (hfail : ∃ r : ℝ, 0 < r ∧ ¬ ∃ A : ℝ,
      ∀ᶠ n in atTop, ∀ y : (G n).terminalRegularOpen,
        riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (x n) y < ENNReal.ofReal r →
          metricScalarAt (L n).metric y / Q n ≤ A) :
    ∃ (R : ℝ) (ind : ℕ → ℕ), 0 < R ∧ StrictMono ind ∧
      (∀ r : ℝ, 0 < r → r < R → ∃ A : ℝ,
        ∀ᶠ n in atTop,
          IsCompact (riemannianClosedBallOf
            (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r) ∧
          ∀ y : (G n).terminalRegularOpen,
            y ∈ riemannianClosedBallOf
              (scaleMetric (Q n) (hQ n) (L n).metric) (x n) r →
              metricScalarAt (L n).metric y / Q n ≤ A) ∧
      ∃ y : ∀ n, (G (ind n)).terminalRegularOpen,
        (∀ n, riemannianEDistOf
          (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (x (ind n)) (y n) ≠ ⊤) ∧
        Tendsto (fun n => (riemannianEDistOf
          (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (x (ind n)) (y n)).toReal)
          atTop (𝓝 R) ∧
        Tendsto (fun n => metricScalarAt (L (ind n)).metric (y n) / Q (ind n)) atTop atTop := by
  exact exists_terminal_scalar_escape_radius_of_derivative_bounds P a s G L x Q hQ C q hqQ
    (fun n z t ht hz v => (hcanonical n z t ht hz).some.gradient v) (fun _ => C)
    (fun n z t ht hz => (hcanonical n z t ht hz).some.time_derivative) hx hfail


private local instance {P : OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

private theorem terminal_level_sublevel_isCompact
    {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}
    (L : G.TerminalLimitMetric) {q : ℝ} (hq : 0 < q) (D : ℝ≥0)
    (htime : ∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ D * G.flow.scalar t x ^ 2)
    (A : ℝ) : IsCompact {x : G.terminalRegularOpen | metricScalarAt L.metric x ≤ A} := by
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [ThreeSpace])
  exact L.isCompact_scalar_sublevel_of_time_derivative_bound hq htime hPhi hpinch A

private theorem exists_terminal_scalar_level_minimizers
    (P : ℕ → OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (p z : ∀ n, (G n).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (D : ℕ → ℝ≥0)
    (htime : ∀ n, ∀ x : (P n).Carrier, ∀ t ∈ Ioo (a n) (s n), Q n < (G n).flow.scalar t x →
      |derivWithin (fun v => (G n).flow.scalar v x) (Iic t) t| ≤ D n * (G n).flow.scalar t x ^ 2)
    (hp : ∀ n, metricScalarAt (L n).metric (p n) ≤ Q n)
    (hhigh : ∀ n, 2 ≤ metricScalarAt (L n).metric (z n) / Q n)
    (hfinite : ∀ n, riemannianEDistOf (L n).metric (p n) (z n) ≠ ⊤) :
    ∃ (A : ℕ → ℝ) (y : ∀ n, (G n).terminalRegularOpen)
      (gamma : ∀ n, ℝ → (G n).terminalRegularOpen),
      (∀ n, A n = min ((n : ℝ) + 2) (metricScalarAt (L n).metric (z n) / Q n)) ∧
      (∀ n, metricScalarAt (L n).metric (y n) / Q n = A n) ∧
      (∀ n, riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (y n) ≠ ⊤) ∧
      (∀ n, riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (y n) ≤
        riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (z n)) ∧
      ∀ n,
        let ell := (riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (y n)).toReal
        gamma n 0 = p n ∧ gamma n ell = y n ∧
        ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel ∞ (gamma n) (Icc 0 ell) ∧
        (∀ t ∈ Ico 0 ell, metricScalarAt (L n).metric (gamma n t) / Q n < A n) ∧
        (∀ t ∈ Icc 0 ell, metricScalarAt (L n).metric (gamma n t) / Q n ≤ A n) ∧
        ∀ t ∈ Icc 0 ell, ∀ u ∈ Icc 0 ell,
          riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (gamma n t) (gamma n u) =
            ENNReal.ofReal |t - u| := by
  classical
  let A : ℕ → ℝ := fun n => min ((n : ℝ) + 2) (metricScalarAt (L n).metric (z n) / Q n)
  have hA (n) : 2 ≤ A n := le_min (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hhigh n)
  let g := fun n => scaleMetric (Q n) (hQ n) (L n).metric
  let f := fun n (x : (G n).terminalRegularOpen) => metricScalarAt (L n).metric x / Q n
  have hf (n) : Continuous (f n) := (metricScalar_smooth (L n).metric).continuous.div_const _
  have hK (n) : IsCompact {x : (G n).terminalRegularOpen | f n x ≤ A n} := by
    have heq : {x : (G n).terminalRegularOpen | f n x ≤ A n} =
        {x : (G n).terminalRegularOpen | metricScalarAt (L n).metric x ≤ A n * Q n} := by
      ext x
      exact div_le_iff₀ (hQ n)
    rw [heq]
    exact terminal_level_sublevel_isCompact (L n) (hQ n) (D n) (htime n) (A n * Q n)
  have hpA (n) : f n (p n) < A n := by
    have hbase : f n (p n) ≤ 1 := (div_le_one (hQ n)).mpr (hp n)
    linarith [hA n]
  have hzA (n) : A n ≤ f n (z n) := min_le_right _ _
  have hfin (n) : riemannianEDistOf (g n) (p n) (z n) ≠ ⊤ := by
    rw [DifferentialGeometry.edistOf_scale]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinite n)
  choose y gamma hlevel hfiniteY hle hzero hend hsmooth hbelow hbound hdist using
    fun n => Geometry.exists_minimizing_segment_to_level_of_isCompact_sublevel
      (g n) (f n) (hf n) (hK n) (p n) (z n) (hpA n) (hzA n) (hfin n)
  exact ⟨A, y, gamma, fun _ => rfl, hlevel, hfiniteY, hle,
    fun n => ⟨hzero n, hend n, hsmooth n, hbelow n, hbound n, hdist n⟩⟩


theorem exists_terminal_minimizing_segments_at_scalar_escape_radius
    (P : ℕ → OrientedThreeStage.{u}) (a s : ℕ → ℝ)
    (G : ∀ n, (P n).IncomingSlab (a n) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (p z : ∀ n, (G n).terminalRegularOpen)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (D : ℕ → ℝ≥0)
    (htime : ∀ n, ∀ x : (P n).Carrier, ∀ t ∈ Ioo (a n) (s n), Q n < (G n).flow.scalar t x →
      |derivWithin (fun v => (G n).flow.scalar v x) (Iic t) t| ≤ D n * (G n).flow.scalar t x ^ 2)
    (hp : ∀ n, metricScalarAt (L n).metric (p n) ≤ Q n)
    (hfinite : ∀ n, riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (z n) ≠ ⊤)
    {R : ℝ} (hR : 0 < R)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric (Q n) (hQ n) (L n).metric) (p n) (z n)).toReal) atTop (𝓝 R))
    (hhigh : Tendsto (fun n => metricScalarAt (L n).metric (z n) / Q n) atTop atTop)
    (hinner : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ y : (G n).terminalRegularOpen,
        riemannianEDistOf (scaleMetric (Q n) (hQ n) (L n).metric) (p n) y < ENNReal.ofReal r →
          metricScalarAt (L n).metric y / Q n ≤ C) :
    ∃ (ind : ℕ → ℕ), StrictMono ind ∧
      ∃ (A ell : ℕ → ℝ) (y : ∀ n, (G (ind n)).terminalRegularOpen)
        (gamma : ∀ n, ℝ → (G (ind n)).terminalRegularOpen),
        (∀ n, A n = min ((n : ℝ) + 2) (metricScalarAt (L (ind n)).metric (z (ind n)) / Q (ind n))) ∧
        Tendsto A atTop atTop ∧ Tendsto ell atTop (𝓝 R) ∧
        (∀ n, 0 < ell n) ∧
        (∀ n, metricScalarAt (L (ind n)).metric (y n) / Q (ind n) = A n) ∧
        (∀ n, riemannianEDistOf (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric)
          (p (ind n)) (y n) = ENNReal.ofReal (ell n)) ∧
        (∀ n, ENNReal.ofReal (ell n) ≤ riemannianEDistOf
          (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) (z (ind n))) ∧
        (∀ n, gamma n 0 = p (ind n) ∧ gamma n (ell n) = y n) ∧
        (∀ n, ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel ∞ (gamma n) (Icc 0 (ell n))) ∧
        (∀ n, ∀ t ∈ Ico 0 (ell n), metricScalarAt (L (ind n)).metric (gamma n t) / Q (ind n) < A n) ∧
        (∀ n, ∀ t ∈ Icc 0 (ell n), metricScalarAt (L (ind n)).metric (gamma n t) / Q (ind n) ≤ A n) ∧
        ∀ n, ∀ t ∈ Icc 0 (ell n), ∀ u ∈ Icc 0 (ell n),
          riemannianEDistOf (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric)
            (gamma n t) (gamma n u) = ENNReal.ofReal |t - u| := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hhigh.eventually_ge_atTop 2)
  let ind : ℕ → ℕ := fun n => n + N
  have hind : StrictMono ind := fun _ _ h => Nat.add_lt_add_right h N
  have hfinOriginal (n) : riemannianEDistOf (L (ind n)).metric (p (ind n)) (z (ind n)) ≠ ⊤ := by
    have hh := hfinite (ind n)
    rw [DifferentialGeometry.edistOf_scale] at hh
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr (hQ (ind n))))] at hh
    exact hh rfl
  obtain ⟨A, y, gamma, hA, hlevel, hfiny, hle, hsegments⟩ :=
    exists_terminal_scalar_level_minimizers (P ∘ ind) (a ∘ ind) (s ∘ ind)
      (fun n => G (ind n)) (fun n => L (ind n)) (fun n => p (ind n)) (fun n => z (ind n))
      (Q ∘ ind) (fun n => hQ (ind n)) (D ∘ ind) (fun n => htime (ind n))
      (fun n => hp (ind n)) (fun n => hN (ind n) (Nat.le_add_left N n)) hfinOriginal
  simp only [Function.comp_apply] at hA hlevel hfiny hle hsegments
  let ell := fun n => (riemannianEDistOf
    (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) (y n)).toReal
  have hAhigh : Tendsto A atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop B,
      (hhigh.comp hind.tendsto_atTop).eventually_ge_atTop B] with n hn hzn
    rw [hA n]
    exact le_min (by linarith) hzn
  have hinner' : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ,
      ∀ᶠ n in atTop, ∀ x : (G (ind n)).terminalRegularOpen,
        riemannianEDistOf (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) x <
          ENNReal.ofReal r → metricScalarAt (L (ind n)).metric x / Q (ind n) ≤ C := by
    intro r hr hrR
    obtain ⟨C, hC⟩ := hinner r hr hrR
    exact ⟨C, hind.tendsto_atTop.eventually hC⟩
  have hYhigh : Tendsto (fun n => metricScalarAt (L (ind n)).metric (y n) / Q (ind n)) atTop atTop := by
    simpa only [hlevel] using hAhigh
  have hell := (tendsto_radius_of_inner_bounds_of_escape
    (fun n x => riemannianEDistOf (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) x)
    (fun n x => metricScalarAt (L (ind n)).metric x / Q (ind n)) hR hinner'
    (fun n => z (ind n)) y (fun n => hfinite (ind n)) hle
    (hdist.comp hind.tendsto_atTop) hYhigh).2
  have hellpos (n) : 0 < ell n := by
    have hA2 : 2 ≤ A n := by
      rw [hA n]
      exact le_min (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hN (ind n) (Nat.le_add_left N n))
    have hne : (p (ind n)) ≠ y n := by
      intro h
      have hbase := (div_le_one (hQ (ind n))).mpr (hp (ind n))
      rw [h, hlevel n] at hbase
      linarith
    have hdne : riemannianEDistOf
        (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) (y n) ≠ 0 := by
      intro hzero
      have hseg := (hsegments n).1
      have hend := (hsegments n).2.1
      rw [hzero, ENNReal.toReal_zero, hseg] at hend
      exact hne hend
    exact ENNReal.toReal_pos hdne (hfiny n)
  have heqd (n) : riemannianEDistOf
      (scaleMetric (Q (ind n)) (hQ (ind n)) (L (ind n)).metric) (p (ind n)) (y n) = ENNReal.ofReal (ell n) :=
    (ENNReal.ofReal_toReal (hfiny n)).symm
  refine ⟨ind, hind, A, ell, y, gamma, hA, hAhigh, hell, hellpos, hlevel, heqd,
    (fun n => (heqd n).symm ▸ hle n), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n => ⟨(hsegments n).1, (hsegments n).2.1⟩
  · exact fun n => (hsegments n).2.2.1
  · exact fun n => (hsegments n).2.2.2.1
  · exact fun n => (hsegments n).2.2.2.2.1
  · exact fun n => (hsegments n).2.2.2.2.2

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TerminalCurvatureEscape.lean ======
