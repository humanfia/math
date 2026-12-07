import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.SystemOp

/-!
# Auxiliary results for the existence of a Ricci–DeTurck flow

* `fderiv_sum_mul`: the product rule for `Σ_α f_α g_α`.
* `FrameSetup.metJ12_eq`: if the coordinate metric coefficients of a metric `h` in chart `k` are
  `jH0 (T k z) (ŵ z)` for a smooth `ŵ` (the chart representation of the unknown), then its
  coordinate 1- and 2-jets are `jH1` and `jH2` of the chart jets of `ŵ` (chain rule through `e`
  and product rule).
* `FrameSetup.contMDiffOn_of_charts`: joint smoothness on `[0, T) × M` of a time-dependent
  function smooth in every chart of the atlas.
* `exists_time_small`: a continuous function on `[0, T) × M` (`M` compact) vanishing at time `0`
  stays small on `[0, T') × M` for some `T' > 0` (tube lemma).
* `FrameSetup.exists_frame_coords`: coordinates of tangent vectors in the coordinate frame.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology BigOperators

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.SystemGeometry
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

/-- The product rule for a finite sum of products. -/
lemma fderiv_sum_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*}
    [Fintype ι] {f g : ι → X → ℝ} {z : X} (hf : ∀ α, DifferentiableAt ℝ (f α) z)
    (hg : ∀ α, DifferentiableAt ℝ (g α) z) (v : X) :
    fderiv ℝ (fun ζ => ∑ α, f α ζ * g α ζ) z v =
      ∑ α, (fderiv ℝ (f α) z v * g α z + f α z * fderiv ℝ (g α) z v) := by
  have h : HasFDerivAt (fun ζ => ∑ α, f α ζ * g α ζ)
      (∑ α, (f α z • fderiv ℝ (g α) z + g α z • fderiv ℝ (f α) z)) z :=
    HasFDerivAt.fun_sum fun α _ => (hf α).hasFDerivAt.mul (hg α).hasFDerivAt
  rw [h.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
    smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun α _ => by ring

/-- **Tube lemma**: a continuous function on `[0, T) × X` (`X` compact) vanishing at time `0`
stays below `ε` on `[0, T') × X` for some `0 < T' ≤ T`. -/
lemma exists_time_small {X : Type*} [TopologicalSpace X] [CompactSpace X] {T : ℝ} (hT : 0 < T)
    {f : ℝ → X → ℝ} (hf : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Ico 0 T ×ˢ univ))
    (h0 : ∀ x, f 0 x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ T' > 0, T' ≤ T ∧ ∀ t ∈ Ico 0 T', ∀ x, f t x < ε := by
  set g : ℝ × X → ℝ := fun p => f (max p.1 0) p.2 with hg
  have hgc : ∀ x, ContinuousAt g (0, x) := by
    intro x
    have hφ : Continuous (fun p : ℝ × X => (max p.1 0, p.2)) :=
      (continuous_fst.max continuous_const).prodMk continuous_snd
    have hmem : (fun p : ℝ × X => (max p.1 0, p.2)) ((0 : ℝ), x) ∈ Ico 0 T ×ˢ (univ : Set X) := by
      simp only [max_self]
      exact ⟨⟨le_rfl, hT⟩, mem_univ _⟩
    have hpre : (fun p : ℝ × X => (max p.1 0, p.2)) ⁻¹' (Ico 0 T ×ˢ univ) ∈
        𝓝[univ] ((0 : ℝ), x) := by
      rw [nhdsWithin_univ]
      have hopen : {p : ℝ × X | p.1 < T} ∈ 𝓝 ((0 : ℝ), x) :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds (by simpa using hT)
      filter_upwards [hopen] with p hp
      exact ⟨⟨le_max_right _ _, max_lt hp hT⟩, mem_univ _⟩
    have h1 := ContinuousWithinAt.comp_of_preimage_mem_nhdsWithin
      (f := fun p : ℝ × X => (max p.1 0, p.2)) (x := ((0 : ℝ), x)) (hf _ hmem)
      hφ.continuousWithinAt hpre
    rw [continuousWithinAt_univ] at h1
    simpa [Function.comp_def, hg] using h1
  have hev : ∀ y ∈ (univ : Set X), ∀ᶠ p : ℝ × X in 𝓝 ((0 : ℝ), y), g (p.1, p.2) < ε := by
    intro y _
    have hlt : g (0, y) < ε := by simp [hg, h0, hε]
    filter_upwards [(hgc y).eventually (Iio_mem_nhds hlt)] with p hp
    simpa using hp
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun s y => g (s, y) < ε) hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp this
  refine ⟨min δ T, lt_min hδ hT, min_le_right _ _, fun t ht x => ?_⟩
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_le (min_le_left _ _)
  have := hball hdist x (mem_univ x)
  simpa [hg, max_eq_left ht.1] using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] {d : ℕ}

namespace FrameSetup

variable (D : FrameSetup I M d)

/-- **The coordinate jets of a decoded metric**: if the coordinate metric coefficients of `h` in
chart `k` are `jH0 (T k z) (ŵ z)` with `ŵ` smooth, then its coordinate 1- and 2-jets are `jH1`
and `jH2` of the chart jets of `ŵ`. -/
lemma metJ12_eq (h : RiemannianMetric (TangentSpace I : M → Type _)) {k : D.A.ι}
    {ŵ : Fin D.N → Rn d → ℝ} (hŵ : ∀ α, ContDiffOn ℝ ∞ (ŵ α) (D.A.ch k).target)
    (h0 : ∀ z ∈ (D.A.ch k).target,
      metJ0 D.b h (D.pt k) (D.e.symm z) = jH0 (D.T k z) (fun α => ŵ α z))
    {z : Rn d} (hz : z ∈ (D.A.ch k).target) :
    metJ1 D.b h (D.pt k) (D.e.symm z) = jH1 (D.T k z) (D.dT k z) (fun α => ŵ α z)
        (fun α a => fderiv ℝ (ŵ α) z (eb a)) ∧
      metJ2 D.b h (D.pt k) (D.e.symm z) = jH2 (D.T k z) (D.dT k z) (D.ddT k z)
        (fun α => ŵ α z) (fun α a => fderiv ℝ (ŵ α) z (eb a))
        (fun α a a' => fderiv ℝ (fun ζ => fderiv ℝ (ŵ α) ζ (eb a')) z (eb a)) := by
  have hO := (D.A.ch k).open_target
  have hda : ∀ {f : Rn d → ℝ}, ContDiffOn ℝ ∞ f (D.A.ch k).target →
      ∀ ζ ∈ (D.A.ch k).target, DifferentiableAt ℝ f ζ := fun hf ζ hζ =>
    (hf.contDiffAt (hO.mem_nhds hζ)).differentiableAt (by simp)
  set Φ : Fin d → Fin d → Rn d → ℝ := fun i j ζ => ∑ α, ŵ α ζ * D.T k ζ α i j with hΦ
  -- the coordinate metric coefficients are `Φ ∘ e`
  have hev : ∀ i j, ∀ z'' ∈ (extChartAt I (D.pt k)).target,
      (fun y => coordMetric1 h (D.pt k) y (D.b i) (D.b j)) =ᶠ[𝓝 z''] (Φ i j ∘ D.e) := by
    intro i j z'' hz''
    filter_upwards [(isOpen_extChartAt_target (D.pt k)).mem_nhds hz''] with y hy
    have hy' : D.e y ∈ (D.A.ch k).target :=
      (D.mem_target_iff k _).mpr (by simpa using hy)
    have := congrFun (congrFun (h0 (D.e y) hy') i) j
    simp only [metJ0, ContinuousLinearEquiv.symm_apply_apply] at this
    simpa [Function.comp_def, hΦ, jH0] using this
  have hJ1 : ∀ z'' ∈ (extChartAt I (D.pt k)).target, ∀ a i j,
      metJ1 D.b h (D.pt k) z'' a i j = fderiv ℝ (Φ i j) (D.e z'') (eb a) := by
    intro z'' hz'' a i j
    simp only [metJ1]
    rw [(hev i j z'' hz'').fderiv_eq, ContinuousLinearEquiv.comp_right_fderiv]
    simp [D.he a]
  have hz' : D.e.symm z ∈ (extChartAt I (D.pt k)).target := (D.mem_target_iff k z).mp hz
  have hJ2 : ∀ a a' i j, metJ2 D.b h (D.pt k) (D.e.symm z) a a' i j =
      fderiv ℝ (fun ζ => fderiv ℝ (Φ i j) ζ (eb a')) z (eb a) := by
    intro a a' i j
    simp only [metJ2]
    have hev2 : (fun z'' => fderiv ℝ (fun y => coordMetric1 h (D.pt k) y (D.b i) (D.b j)) z''
        (D.b a')) =ᶠ[𝓝 (D.e.symm z)] ((fun ζ => fderiv ℝ (Φ i j) ζ (eb a')) ∘ D.e) := by
      filter_upwards [(isOpen_extChartAt_target (D.pt k)).mem_nhds hz'] with y hy
      have := hJ1 y hy a' i j
      simp only [metJ1] at this
      simpa using this
    rw [hev2.fderiv_eq, ContinuousLinearEquiv.comp_right_fderiv]
    simp [D.he a]
  -- the product rule
  have hD : ∀ ζ ∈ (D.A.ch k).target, ∀ a i j, fderiv ℝ (Φ i j) ζ (eb a) =
      ∑ α, (fderiv ℝ (ŵ α) ζ (eb a) * D.T k ζ α i j + ŵ α ζ * D.dT k ζ α a i j) :=
    fun ζ hζ a i j => fderiv_sum_mul (fun α => hda (hŵ α) ζ hζ)
      (fun α => hda (D.T_contDiffOn k α i j) ζ hζ) (eb a)
  refine ⟨?_, ?_⟩
  · funext a i j
    rw [hJ1 _ hz', ContinuousLinearEquiv.apply_symm_apply, hD z hz]
    rfl
  · funext a a' i j
    rw [hJ2]
    have hdw : ∀ α, ContDiffOn ℝ ∞ (fun ζ => fderiv ℝ (ŵ α) ζ (eb a')) (D.A.ch k).target :=
      fun α => ((hŵ α).fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
    have hev3 : (fun ζ => fderiv ℝ (Φ i j) ζ (eb a')) =ᶠ[𝓝 z]
        ((fun ζ => ∑ α, fderiv ℝ (ŵ α) ζ (eb a') * D.T k ζ α i j) +
          (fun ζ => ∑ α, ŵ α ζ * D.dT k ζ α a' i j)) := by
      filter_upwards [hO.mem_nhds hz] with ζ hζ
      rw [hD ζ hζ a' i j, Pi.add_apply, ← Finset.sum_add_distrib]
    have hd1 : DifferentiableAt ℝ (fun ζ => ∑ α, fderiv ℝ (ŵ α) ζ (eb a') * D.T k ζ α i j) z :=
      hda (ContDiffOn.sum fun α _ => (hdw α).mul (D.T_contDiffOn k α i j)) z hz
    have hd2 : DifferentiableAt ℝ (fun ζ => ∑ α, ŵ α ζ * D.dT k ζ α a' i j) z :=
      hda (ContDiffOn.sum fun α _ => (hŵ α).mul (D.dT_contDiffOn k α a' i j)) z hz
    rw [hev3.fderiv_eq, fderiv_add hd1 hd2, add_apply,
      fderiv_sum_mul (fun α => hda (hdw α) z hz) (fun α => hda (D.T_contDiffOn k α i j) z hz),
      fderiv_sum_mul (fun α => hda (hŵ α) z hz) (fun α => hda (D.dT_contDiffOn k α a' i j) z hz),
      ← Finset.sum_add_distrib]
    simp only [jH2]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [dT, ddT]
    ring

/-- Joint smoothness on `[0, T) × M` of a time-dependent function smooth in every chart. -/
lemma contMDiffOn_of_charts {T : ℝ} {f : ℝ → M → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Rn d => f p.1 ((D.A.ch i).symm p.2))
      (Ico 0 T ×ˢ (D.A.ch i).target)) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (Ico 0 T ×ˢ univ) := by
  intro p hp
  obtain ⟨i, hi⟩ := CoreB2.exists_sigma_ne D.A p.2
  have hx' : p.2 ∈ (D.A.ch i).source := D.A.σ_supp i (subset_tsupport _ hi)
  have hx : p.2 ∈ (chartAt H (D.pt i)).source := by rw [← D.ch_source i]; exact hx'
  have hΦ : ContMDiffAt ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ (ℝ × Rn d)) ∞
      (fun q : ℝ × M => (q.1, D.A.ch i q.2)) p :=
    contMDiffAt_fst.prodMk_space ((D.contMDiffAt_ch hx).comp p contMDiffAt_snd)
  have hŵ : ContMDiffWithinAt (modelWithCornersSelf ℝ (ℝ × Rn d)) (modelWithCornersSelf ℝ ℝ) ∞
      (fun q : ℝ × Rn d => f q.1 ((D.A.ch i).symm q.2)) (Ico 0 T ×ˢ (D.A.ch i).target)
      (p.1, D.A.ch i p.2) :=
    (hf i _ ⟨hp.1, (D.A.ch i).map_source hx'⟩).contMDiffWithinAt
  have hmaps : MapsTo (fun q : ℝ × M => (q.1, D.A.ch i q.2)) (Ico 0 T ×ˢ (D.A.ch i).source)
      (Ico 0 T ×ˢ (D.A.ch i).target) := fun q hq => ⟨hq.1, (D.A.ch i).map_source hq.2⟩
  have hcomp := hŵ.comp p hΦ.contMDiffWithinAt hmaps
  have hcomp' : ContMDiffWithinAt ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun q : ℝ × M => f q.1 q.2) (Ico 0 T ×ˢ (D.A.ch i).source) p := by
    refine hcomp.congr (fun q hq => ?_) ?_
    · simp [(D.A.ch i).left_inv hq.2]
    · simp [(D.A.ch i).left_inv hx']
  have hs : Ico 0 T ×ˢ (D.A.ch i).source = (Ico 0 T ×ˢ univ) ∩ (univ ×ˢ (D.A.ch i).source) := by
    ext q
    simp
  rw [hs, contMDiffWithinAt_inter] at hcomp'
  · exact hcomp'
  · exact prod_mem_nhds univ_mem ((D.A.ch i).open_source.mem_nhds hx')

/-- Coordinates of a tangent vector in the coordinate frame of chart `k`. -/
lemma exists_frame_coords {k : D.A.ι} {x : M} (hx : x ∈ (chartAt H (D.pt k)).source)
    (v : TangentSpace I x) :
    ∃ vc : Fin d → ℝ, frameMap I (D.pt k) x (∑ i, vc i • D.b i) = v := by
  have hb := mem_baseSet_of_mem_chart (I := I) hx
  refine ⟨fun i => D.b.repr ((trivializationAt E (TangentSpace I : M → Type _) (D.pt k)).continuousLinearMapAt ℝ x v) i, ?_⟩
  simp only []
  rw [D.b.sum_repr, frameMap, Bundle.Trivialization.symmL_continuousLinearMapAt _ hb]

end FrameSetup

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF
