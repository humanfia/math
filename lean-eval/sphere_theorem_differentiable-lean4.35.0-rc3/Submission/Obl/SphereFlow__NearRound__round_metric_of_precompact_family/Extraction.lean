import Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family.Defs
import Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence.Euclidean
import Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence.ChartCover
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Chart
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Bridge

/-!
# Extracting a convergent subsequence of metrics

From uniform bounds on all chart jets of a sequence of metrics (paired with smooth fields):

* `exists_pointwise_subsequence`: a subsequence along which the metrics converge pointwise as
  bilinear forms. The metric coefficients against finitely many global fields which equal the
  coordinate frames near the points of a finite chart cover are extracted simultaneously with
  the accepted Euclidean compactness theorem of o090.
* `jets_of_pointwise`: once the metrics converge pointwise, every chart jet of every pairing with
  smooth fields converges locally uniformly (no further extraction is needed: every subsequence
  has a further one whose jets converge, and the limit is forced by the pointwise limit).
-/

open Bundle Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family

open Submission.Obl.SphereFlow__StationaryLimit__smooth_subsequence
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise convergence and uniform bounds on all derivatives on a closed ball give uniform
convergence of every derivative on the open ball. -/
theorem jets_tendstoUniformlyOn_of_pointwise (F : ℕ → E → ℝ) (F₀ : E → ℝ) (c : E) (r : ℝ)
    (hF : ∀ j z, z ∈ closedBall c r → ContDiffAt ℝ ∞ (F j) z)
    (hb : ∀ m, ∃ B : ℝ, ∀ j z, z ∈ closedBall c r → ‖iteratedFDeriv ℝ m (F j) z‖ ≤ B)
    (hp : ∀ z ∈ ball c r, Tendsto (fun j => F j z) atTop (𝓝 (F₀ z))) (m : ℕ) :
    TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (F j)) (iteratedFDeriv ℝ m F₀) atTop
      (ball c r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hne
  obtain ⟨σ, u, hσ, hu⟩ := euclidean_subsequence (A := Unit) (fun _ j => F (ψ j))
    (fun _ => c) (fun _ => r) (fun _ j z hz => hF (ψ j) z hz)
    (fun _ m => by
      obtain ⟨B, hB⟩ := hb m
      exact ⟨B, fun j z hz => hB (ψ j) z hz⟩)
  obtain ⟨-, hconv⟩ := hu ()
  have hsub : Tendsto (fun j => ψ (σ j)) atTop atTop :=
    hψ.tendsto_atTop.comp hσ.tendsto_atTop
  have heq : EqOn (u ()) F₀ (ball c r) := by
    intro z hz
    have ht := (hconv 0).tendsto_at hz
    have ht' := (continuousMultilinearCurryFin0 ℝ E ℝ).continuous.continuousAt.tendsto.comp ht
    have h1 : Tendsto (fun j => F (ψ (σ j)) z) atTop (𝓝 (u () z)) := by
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply,
        continuousMultilinearCurryFin0_apply] using ht'
    exact tendsto_nhds_unique h1 ((hp z hz).comp hsub)
  have hm : TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (F (ψ (σ j))))
      (iteratedFDeriv ℝ m F₀) atTop (ball c r) := by
    refine (hconv m).congr_right ?_
    intro z hz
    exact ((heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).iteratedFDeriv ℝ m).self_of_nhds
  obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.mp hm ε hε).exists
  exact hψP (σ j) hj

/-- Convergence of a sequence of bilinear forms on the pairs of vectors of a basis gives
convergence on all pairs of vectors. -/
theorem tendsto_bilin_of_basis {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ E)
    (T : ℕ → E →L[ℝ] E →L[ℝ] ℝ) (Lm : ι → ι → ℝ)
    (h : ∀ i k, Tendsto (fun j => T j (e i) (e k)) atTop (𝓝 (Lm i k))) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, ∀ u v, Tendsto (fun j => T j u v) atTop (𝓝 (B u v)) := by
  classical
  let cl : ι → E →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (e.coord i)
  refine ⟨∑ i, ∑ k, Lm i k • (cl i).smulRight (cl k), fun u v => ?_⟩
  have hexp : ∀ j, T j u v = ∑ i, ∑ k, e.repr u i * e.repr v k * T j (e i) (e k) := by
    intro j
    conv_lhs => rw [← e.sum_repr u, ← e.sum_repr v]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hB : (∑ i, ∑ k, Lm i k • (cl i).smulRight (cl k)) u v =
      ∑ i, ∑ k, e.repr u i * e.repr v k * Lm i k := by
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, cl,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hB]
  refine (tendsto_congr hexp).mpr ?_
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
    (h i k).const_mul (e.repr u i * e.repr v k)

end Euclidean

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]

/-- Uniform bounds on all chart jets of a sequence of metrics paired with smooth fields. -/
abbrev JetBounded (G : ℕ → RiemannianMetric (TangentSpace I : M → Type _)) : Prop :=
  ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
    ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∀ k : ℕ, ∃ B : ℝ, ∀ j : ℕ, ∀ y ∈ U,
      ‖iteratedFDeriv ℝ k (fun z : E => (G j).inner ((extChartAt I x₀).symm z)
        (X ((extChartAt I x₀).symm z)) (Y ((extChartAt I x₀).symm z)))
        (extChartAt I x₀ y)‖ ≤ B

/-- Pointwise convergence of jet-bounded metrics upgrades to locally uniform convergence of
all chart jets of all pairings with smooth fields. -/
theorem jets_of_pointwise (G : ℕ → RiemannianMetric (TangentSpace I : M → Type _))
    (hG : ∀ j, SmoothMetric (G j)) (hb : JetBounded G)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hp : ∀ x (u v : TangentSpace I x), Tendsto (fun j => (G j).inner x u v) atTop
      (𝓝 (B x u v))) :
    ∀ X Y : (x : M) → TangentSpace I x, SmoothField X → SmoothField Y →
      ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∀ k : ℕ, ∃ F,
        TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (fun z =>
          (G j).inner ((extChartAt I x).symm z) (X ((extChartAt I x).symm z))
            (Y ((extChartAt I x).symm z)))) F atTop U := by
  intro X Y hX hY x
  obtain ⟨r, hr⟩ := exists_chart_radii (I := I) (fun j y => (G j).inner y (X y) (Y y))
    (hb X Y hX hY)
  obtain ⟨hr0, hsub, hbd⟩ := hr x
  refine ⟨ball (extChartAt I x x) (r x), ball_mem_nhds _ hr0, fun k =>
    ⟨iteratedFDeriv ℝ k (fun z => B ((extChartAt I x).symm z) (X ((extChartAt I x).symm z))
      (Y ((extChartAt I x).symm z))), ?_⟩⟩
  refine jets_tendstoUniformlyOn_of_pointwise (fun j z => (G j).inner ((extChartAt I x).symm z)
      (X ((extChartAt I x).symm z)) (Y ((extChartAt I x).symm z)))
    (fun z => B ((extChartAt I x).symm z) (X ((extChartAt I x).symm z))
      (Y ((extChartAt I x).symm z))) (extChartAt I x x) (r x) ?_ hbd ?_ k
  · intro j z hz
    exact (contDiffOn_comp_extChartAt_symm x (hG j X Y hX hY)).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (hsub hz))
  · intro z _
    exact hp _ _ _

variable [CompleteSpace E] [T2Space M] [CompactSpace M]

/-- A jet-bounded sequence of metrics has a subsequence converging pointwise as bilinear
forms. -/
theorem exists_pointwise_subsequence (G : ℕ → RiemannianMetric (TangentSpace I : M → Type _))
    (hG : ∀ j, SmoothMetric (G j)) (hb : JetBounded G) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ B : M → E →L[ℝ] E →L[ℝ] ℝ,
      ∀ x (u v : TangentSpace I x), Tendsto (fun j => (G (σ j)).inner x u v) atTop
        (𝓝 (B x u v)) := by
  classical
  let n := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  -- global smooth fields which are the coordinate frame near a point
  have hfield : ∀ (p : M) (i : Fin n), ∃ X : (y : M) → TangentSpace I y,
      SmoothField X ∧ ∀ᶠ y in 𝓝 p, X y = frameMap I p y (b i) := fun p i =>
    crl_exists_field p p (mem_chart_source H p) (b i)
  choose Xf hXs hXe using hfield
  -- neighbourhoods where these fields are the frame and their pairings have bounded jets
  have hU : ∀ p : M, ∃ U ∈ 𝓝 p,
      (∀ y ∈ U, y ∈ (chartAt H p).source ∧ ∀ i, Xf p i y = frameMap I p y (b i)) ∧
      ∀ i k m, ∃ B : ℝ, ∀ j : ℕ, ∀ y ∈ U,
        ‖iteratedFDeriv ℝ m (fun z : E => (G j).inner ((extChartAt I p).symm z)
          (Xf p i ((extChartAt I p).symm z)) (Xf p k ((extChartAt I p).symm z)))
          (extChartAt I p y)‖ ≤ B := by
    intro p
    choose V hV hVb using fun ik : Fin n × Fin n =>
      hb (Xf p ik.1) (Xf p ik.2) (hXs p ik.1) (hXs p ik.2) p
    have h1 : ∀ᶠ y in 𝓝 p, y ∈ (chartAt H p).source :=
      (chartAt H p).open_source.mem_nhds (mem_chart_source H p)
    have hW : ∀ᶠ y in 𝓝 p, y ∈ (chartAt H p).source ∧ ∀ i, Xf p i y = frameMap I p y (b i) :=
      h1.and (eventually_all.mpr (hXe p))
    refine ⟨{y | y ∈ (chartAt H p).source ∧ ∀ i, Xf p i y = frameMap I p y (b i)} ∩
      ⋂ ik, V ik, inter_mem hW (iInter_mem.mpr hV), fun y hy => hy.1, fun i k m => ?_⟩
    obtain ⟨B, hB⟩ := hVb (i, k) m
    exact ⟨B, fun j y hy => hB j y (mem_iInter.mp hy.2 (i, k))⟩
  choose U hUn hUf hUb using hU
  -- chart radii
  have hr : ∀ p : M, ∃ r : ℝ, 0 < r ∧ closedBall (extChartAt I p p) r ⊆
      (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U p := fun p =>
    nhds_basis_closedBall.mem_iff.mp
      (inter_mem (extChartAt_target_mem_nhds (I := I) p)
        (extChartAt_preimage_mem_nhds (I := I) (hUn p)))
  choose r hr0 hrsub using hr
  obtain ⟨s, hs⟩ := finite_chartBall_cover (I := I) r hr0
  -- the finitely many coordinate coefficient functions
  let F : {p // p ∈ s} × Fin n × Fin n → ℕ → E → ℝ := fun a j z =>
    (G j).inner ((extChartAt I a.1.val).symm z) (Xf a.1.val a.2.1 ((extChartAt I a.1.val).symm z))
      (Xf a.1.val a.2.2 ((extChartAt I a.1.val).symm z))
  have hF : ∀ a j z, z ∈ closedBall (extChartAt I a.1.val a.1.val) (r a.1.val) →
      ContDiffAt ℝ ∞ (F a j) z := by
    intro a j z hz
    exact (contDiffOn_comp_extChartAt_symm a.1.val
      (hG j (Xf a.1.val a.2.1) (Xf a.1.val a.2.2) (hXs _ _) (hXs _ _))).contDiffAt
      ((isOpen_extChartAt_target a.1.val).mem_nhds (hrsub a.1.val hz).1)
  have hFb : ∀ a m, ∃ B : ℝ, ∀ j z, z ∈ closedBall (extChartAt I a.1.val a.1.val) (r a.1.val) →
      ‖iteratedFDeriv ℝ m (F a j) z‖ ≤ B := by
    intro a m
    obtain ⟨B, hB⟩ := hUb a.1.val a.2.1 a.2.2 m
    refine ⟨B, fun j z hz => ?_⟩
    have h := hB j ((extChartAt I a.1.val).symm z) (hrsub a.1.val hz).2
    rwa [(extChartAt I a.1.val).right_inv (hrsub a.1.val hz).1] at h
  obtain ⟨σ, u, hσ, hu⟩ := euclidean_subsequence F (fun a => extChartAt I a.1.val a.1.val)
    (fun a => r a.1.val) hF hFb
  -- points of a chart ball of the cover lie where the fields are the frame
  have hmemU : ∀ p : M, ∀ y ∈ chartBall I p (r p), y ∈ U p := by
    intro p y hy
    have hzb : extChartAt I p y ∈ closedBall (extChartAt I p p) (r p) :=
      ball_subset_closedBall hy.2
    have h := (hrsub p hzb).2
    rwa [mem_preimage, (extChartAt I p).left_inv hy.1] at h
  -- convergence of the frame coefficients
  have hval : ∀ (p : {p // p ∈ s}) (i k : Fin n) (y : M), y ∈ chartBall I p.val (r p.val) →
      Tendsto (fun j => (G (σ j)).inner y (frameMap I p.val y (b i)) (frameMap I p.val y (b k)))
        atTop (𝓝 (u (p, i, k) (extChartAt I p.val y))) := by
    intro p i k y hy
    have hyU := hmemU p.val y hy
    have hFy : ∀ j, F (p, i, k) j (extChartAt I p.val y) =
        (G j).inner y (frameMap I p.val y (b i)) (frameMap I p.val y (b k)) := by
      intro j
      show (G j).inner ((extChartAt I p.val).symm (extChartAt I p.val y))
          (Xf p.val i ((extChartAt I p.val).symm (extChartAt I p.val y)))
          (Xf p.val k ((extChartAt I p.val).symm (extChartAt I p.val y))) = _
      rw [(extChartAt I p.val).left_inv hy.1, (hUf p.val y hyU).2 i, (hUf p.val y hyU).2 k]
    have ht := ((hu (p, i, k)).2 0).tendsto_at hy.2
    have ht' := (continuousMultilinearCurryFin0 ℝ E ℝ).continuous.continuousAt.tendsto.comp ht
    simp only [Function.comp_def, iteratedFDeriv_zero_apply,
      continuousMultilinearCurryFin0_apply] at ht'
    exact (tendsto_congr fun j => hFy (σ j)).mp ht'
  have hconv : ∀ y : M, ∃ By : E →L[ℝ] E →L[ℝ] ℝ, ∀ v w : TangentSpace I y,
      Tendsto (fun j => (G (σ j)).inner y v w) atTop (𝓝 (By v w)) := by
    intro y
    obtain ⟨p, hp, hy⟩ := hs y
    let e := frameBasis (I := I) b p y (hUf p y (hmemU p y hy)).1
    exact tendsto_bilin_of_basis e (fun j => ((G (σ j)).inner y : E →L[ℝ] E →L[ℝ] ℝ))
      (fun i k => u (⟨p, hp⟩, i, k) (extChartAt I p y)) fun i k => by
        simp only [e, frameBasis_apply]
        exact hval ⟨p, hp⟩ i k y hy
  choose B hB using hconv
  exact ⟨σ, hσ, B, hB⟩

end Manifold

end Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family
