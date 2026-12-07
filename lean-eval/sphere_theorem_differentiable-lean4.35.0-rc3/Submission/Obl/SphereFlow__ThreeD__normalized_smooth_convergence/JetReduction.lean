import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.DecayReduction
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.Interpolation
import Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.Smooth

/-!
# Chart convergence from the power rate and uniform chart jets

The power rate `|2 (T - t) Q_t(v) - g_t(v,v)| ≤ C (T - t)^α g_t(v,v)` makes every normalized
pairing `(4 (T - t))⁻¹ g_t(u, w)` uniformly Cauchy as `t → T⁻`, with modulus
`K |(T - t)^α - (T - s)^α|`. Together with uniform bounds on the chart jets of every order of the
normalized pairing of two smooth fields, the interpolation lemma gives the chart convergence of
the frozen target. With `normalized_metric_lower_bound_of_ricci_defect` this proves the whole
frozen conclusion from the two analytic inputs: the power rate and the uniform chart jets.
-/

open Set Filter Metric Bundle
open scoped Topology ContDiff Manifold

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

/-- An integrable power bound on a relative time derivative bounds a nonnegative function from
above all the way to the singular time. -/
lemma upper_bound_of_relative_power_derivative
    {q q' : ℝ → ℝ} {T C α : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (hα : 0 < α)
    (hq : ∀ t ∈ Ico 0 T, 0 ≤ q t)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (q' t) (Ico 0 T) t)
    (hbound : ∀ t ∈ Ico 0 T, |q' t| ≤ C * (T - t) ^ (α - 1) * q t) :
    ∀ t ∈ Ico 0 T, q t ≤ Real.exp ((C / α) * T ^ α) * q 0 := by
  set A : ℝ → ℝ := fun s => (C / α) * (T - s) ^ α with hA
  have hAd : ∀ t ∈ Ico 0 T, HasDerivWithinAt A (-(C * (T - t) ^ (α - 1))) (Ico 0 T) t := by
    intro t ht
    have h := (hasDerivAt_power_primitive (C := C) hα ht.2).neg
    have heq : A = fun u => -(-(C / α) * (T - u) ^ α) := by
      funext u; simp only [hA]; ring
    rw [heq]
    exact h.hasDerivWithinAt
  have hd' (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun s => Real.exp (A s) * q s)
        (Real.exp (A t) * (q' t - C * (T - t) ^ (α - 1) * q t)) (Ico 0 T) t := by
    convert (hAd t ht).exp.mul (hd t ht) using 1
    ring
  have hanti : AntitoneOn (fun s => Real.exp (A s) * q s) (Ico 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
      (fun t ht => (hd' t ht).continuousWithinAt)
      (fun t ht => (hd' t (interior_subset ht)).mono interior_subset)
    intro t ht
    have h1 := hbound t (interior_subset ht)
    have h2 : q' t ≤ C * (T - t) ^ (α - 1) * q t := (le_abs_self _).trans h1
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  intro t ht
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have h := hanti h0 ht ht.1
  have hAt : 0 ≤ A t := by
    have : 0 ≤ (T - t) ^ α := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
    have hCα : 0 ≤ C / α := div_nonneg hC hα.le
    exact mul_nonneg hCα this
  have hA0 : A 0 = (C / α) * T ^ α := by simp [hA]
  have hexp : 1 ≤ Real.exp (A t) := Real.one_le_exp hAt
  calc q t ≤ Real.exp (A t) * q t := le_mul_of_one_le_left (hq t ht) hexp
    _ ≤ Real.exp (A 0) * q 0 := h
    _ = Real.exp ((C / α) * T ^ α) * q 0 := by rw [hA0]

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Under the power rate, each normalized pairing `t ↦ (4 (T - t))⁻¹ g_t(v,v)` varies by at most
`K |(T - t)^α - (T - s)^α|`, with `K` proportional to `g_0(v,v)`. -/
lemma normalized_pairing_variation
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hT : 0 < T)
    (hflow : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (he : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
        |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) -
            (g t).inner x v v| ≤ C * (T - t) ^ α * (g t).inner x v v)
    (x : M) (v : TangentSpace I x) {s t : ℝ} (hs : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T) :
    |(4 * (T - t))⁻¹ * (g t).inner x v v - (4 * (T - s))⁻¹ * (g s).inner x v v| ≤
      (C * (Real.exp ((C / α) * T ^ α) * ((4 * T)⁻¹ * (g 0).inner x v v)) / α) *
        |(T - t) ^ α - (T - s) ^ α| := by
  set q : ℝ → ℝ := fun s => (4 * (T - s))⁻¹ * (g s).inner x v v with hqdef
  set q' : ℝ → ℝ := fun s =>
    ((g s).inner x v v - 2 * (T - s) *
      LinearMap.trace ℝ E (((R s x).flip v).flip v)) / (4 * (T - s) ^ 2) with hq'def
  have hd : ∀ u ∈ Ico 0 T, HasDerivWithinAt q (q' u) (Ico 0 T) u :=
    fun u hu => hasDerivWithinAt_normalized_pairing (hflow u hu x v) hu.2
  have hb : ∀ u ∈ Ico 0 T, |q' u| ≤ C * (T - u) ^ (α - 1) * q u := by
    intro u hu
    have h := abs_normalized_derivative_le hu.2 (he u hu x v)
    have heq : (C * (T - u) ^ α) / (T - u) = C * (T - u) ^ (α - 1) := by
      rw [Real.rpow_sub_one (sub_pos.mpr hu.2).ne']
      ring
    rw [heq] at h
    exact h
  have hq : ∀ u ∈ Ico 0 T, 0 ≤ q u := fun u hu =>
    mul_nonneg (inv_nonneg.mpr (by linarith [hu.2])) (((g u).toCore x).re_inner_nonneg v)
  have hup := upper_bound_of_relative_power_derivative hT hC hα hq hd hb
  set Q0 : ℝ := Real.exp ((C / α) * T ^ α) * q 0 with hQ0
  have hQ0nn : 0 ≤ Q0 := mul_nonneg (Real.exp_pos _).le (hq 0 ⟨le_rfl, hT⟩)
  have hf : ∀ u ∈ Ioo 0 T, HasDerivAt q (q' u) u := fun u hu =>
    (hd u ⟨hu.1.le, hu.2⟩).hasDerivAt (Ico_mem_nhds hu.1 hu.2)
  have hA : ∀ u ∈ Ioo 0 T, HasDerivAt (fun u : ℝ => -((C * Q0) / α) * (T - u) ^ α)
      ((C * Q0) * (T - u) ^ (α - 1)) u := fun u hu => hasDerivAt_power_primitive hα hu.2
  have hbd : ∀ u ∈ Ioo 0 T, ‖q' u‖ ≤ (C * Q0) * (T - u) ^ (α - 1) := by
    intro u hu
    rw [Real.norm_eq_abs]
    have h1 := hb u ⟨hu.1.le, hu.2⟩
    have h2 := hup u ⟨hu.1.le, hu.2⟩
    have hpow : 0 ≤ (T - u) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _
    calc |q' u| ≤ C * (T - u) ^ (α - 1) * q u := h1
      _ ≤ C * (T - u) ^ (α - 1) * Q0 := by gcongr
      _ = (C * Q0) * (T - u) ^ (α - 1) := by ring
  have h := norm_sub_le_abs_sub_of_derivative_bound hf hA hbd hs ht
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  have hk : 0 ≤ (C * Q0) / α := div_nonneg (mul_nonneg hC hQ0nn) hα.le
  rw [show -((C * Q0) / α) * (T - t) ^ α - -((C * Q0) / α) * (T - s) ^ α =
      -(((C * Q0) / α) * ((T - t) ^ α - (T - s) ^ α)) by ring, abs_neg, abs_mul,
    abs_of_nonneg hk]
  simp only [hQ0, hqdef, sub_zero]

/-- Polarization of the normalized pairing. -/
lemma normalized_inner_polarization (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (x : M) (u w : TangentSpace I x) (a : ℝ) :
    a * g.inner x u w = (a * g.inner x (u + w) (u + w) - a * g.inner x (u - w) (u - w)) / 4 := by
  have hs : g.inner x w u = g.inner x u w := g.symm x w u
  simp only [map_add, map_sub, add_apply, sub_apply]
  rw [hs]
  ring

/-- The parallelogram identity for the metric. -/
lemma inner_add_add_add_inner_sub_sub (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (x : M) (u w : TangentSpace I x) :
    g.inner x (u + w) (u + w) + g.inner x (u - w) (u - w) =
      2 * g.inner x u u + 2 * g.inner x w w := by
  simp only [map_add, map_sub, add_apply, sub_apply]
  ring

/-- Under the power rate, the normalized pairing of two vectors varies by at most
`K (g_0(u,u) + g_0(w,w)) |(T - t)^α - (T - s)^α|`. -/
lemma normalized_pair_variation
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hT : 0 < T)
    (hflow : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (he : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
        |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) -
            (g t).inner x v v| ≤ C * (T - t) ^ α * (g t).inner x v v)
    (x : M) (u w : TangentSpace I x) {s t : ℝ} (hs : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T) :
    |(4 * (T - t))⁻¹ * (g t).inner x u w - (4 * (T - s))⁻¹ * (g s).inner x u w| ≤
      (C * Real.exp ((C / α) * T ^ α) * (4 * T)⁻¹ / α) *
        (((g 0).inner x u u + (g 0).inner x w w) / 2) * |(T - t) ^ α - (T - s) ^ α| := by
  have h1 := normalized_pairing_variation T g R hT hflow hC hα he x (u + w) hs ht
  have h2 := normalized_pairing_variation T g R hT hflow hC hα he x (u - w) hs ht
  rw [normalized_inner_polarization (g t) x u w, normalized_inner_polarization (g s) x u w]
  have hpar := inner_add_add_add_inner_sub_sub (g 0) x u w
  set K : ℝ := C * Real.exp ((C / α) * T ^ α) * (4 * T)⁻¹ / α with hK
  have hK1 : ∀ v, (C * (Real.exp ((C / α) * T ^ α) * ((4 * T)⁻¹ * (g 0).inner x v v)) / α) =
      K * (g 0).inner x v v := fun v => by rw [hK]; ring
  rw [hK1] at h1 h2
  set D : ℝ := |(T - t) ^ α - (T - s) ^ α| with hD
  set a := (4 * (T - t))⁻¹ * (g t).inner x (u + w) (u + w)
  set b := (4 * (T - t))⁻¹ * (g t).inner x (u - w) (u - w)
  set c := (4 * (T - s))⁻¹ * (g s).inner x (u + w) (u + w)
  set d := (4 * (T - s))⁻¹ * (g s).inner x (u - w) (u - w)
  have hrw : (a - b) / 4 - (c - d) / 4 = ((a - c) - (b - d)) / 4 := by ring
  rw [hrw, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc |(a - c) - (b - d)| / 4 ≤ (|a - c| + |b - d|) / 4 := by
        gcongr
        exact abs_sub _ _
    _ ≤ (K * (g 0).inner x (u + w) (u + w) * D + K * (g 0).inner x (u - w) (u - w) * D) / 4 := by
        gcongr
    _ = K * (((g 0).inner x u u + (g 0).inner x w w) / 2) * D := by
        rw [show K * (g 0).inner x (u + w) (u + w) * D + K * (g 0).inner x (u - w) (u - w) * D =
            K * ((g 0).inner x (u + w) (u + w) + (g 0).inner x (u - w) (u - w)) * D by ring, hpar]
        ring

end Flow

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- A time slice of the pairing of two smooth fields is smooth. -/
lemma pairing_slice_contMDiff
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ))
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
      (fun x => Bundle.TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
      (fun x => Bundle.TotalSpace.mk' E x (Y x)))
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun q : M => (g t).inner q (X q) (Y q)) := by
  have h1 := Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.metric_pairing_smooth
    g (Ico 0 T) hsm X Y hX hY
  apply contMDiffOn_univ.mp
  exact h1.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun q _ => ⟨ht, mem_univ q⟩)

/-- Each time slice of the normalized pairing of two smooth fields is smooth in the chart. -/
lemma normalized_chart_pairing_contDiffOn
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ))
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
      (fun x => Bundle.TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
      (fun x => Bundle.TotalSpace.mk' E x (Y x)))
    (x₀ : M) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiffOn ℝ ∞ (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
      (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y)))
      (extChartAt I x₀).target := by
  have h2 := pairing_slice_contMDiff T g hsm X Y hX hY ht
  have h3 := h2.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
  have h4 := contMDiffOn_iff_contDiffOn.mp h3
  exact contDiffOn_const.mul h4

variable [ModelWithCorners.Boundaryless I] [CompactSpace M]

/-- Chart convergence from the power rate and eventual chart-jet bounds. The
time after which a derivative bound holds may depend on its order. -/
theorem chartwise_convergence_of_rate_and_eventual_jets
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hT : 0 < T)
    (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ))
    (hflow : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    (hrate : ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
        |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) -
            (g t).inner x v v| ≤ C * (T - t) ^ α * (g t).inner x v v)
    (hjets : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀), ∀ k : ℕ, ∃ B : ℝ, ∀ᶠ t in nhdsWithin T (Iio T), ∀ z ∈ U,
        ‖iteratedFDeriv ℝ k (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
          (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) z‖ ≤ B) :
    ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀), ∀ k : ℕ,
        ∃ F : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ,
          TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ k
            (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
              (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) z)
            F (nhdsWithin T (Iio T)) U := by
  intro X Y hX hY x₀
  obtain ⟨C, α, hC, hα, he⟩ := hrate
  obtain ⟨U, hU, hUB⟩ := hjets X Y hX hY x₀
  set c := extChartAt I x₀ x₀ with hc
  set f : ℝ → E → ℝ := fun t y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
      (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y)) with hfdef
  have hV : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  have hUV : U ∩ (extChartAt I x₀).target ∈ 𝓝 c :=
    inter_mem hU (hV.mem_nhds (mem_extChartAt_target x₀))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hUV
  set r := ε / 4 with hr
  have hr0 : 0 < r := by positivity
  have hcb : closedBall c (2 * r) ⊆ U ∩ (extChartAt I x₀).target :=
    (closedBall_subset_ball (by linarith)).trans hball
  refine ⟨closedBall c r, closedBall_mem_nhds c hr0, fun k => ?_⟩
  have hTmem : Ioo 0 T ∈ 𝓝[<] T := Ioo_mem_nhdsLT hT
  have hf : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (f t) (extChartAt I x₀).target := by
    filter_upwards [hTmem] with t ht
    exact normalized_chart_pairing_contDiffOn T g hsm X Y hX hY x₀ ⟨ht.1.le, ht.2⟩
  -- a bound for `g_0(X, X) + g_0(Y, Y)` on the compact manifold
  obtain ⟨Bnd, hBnd⟩ : ∃ Bnd : ℝ, ∀ q : M,
      (g 0).inner q (X q) (X q) + (g 0).inner q (Y q) (Y q) ≤ Bnd := by
    have h0T : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
    have hcont : Continuous (fun q : M =>
        (g 0).inner q (X q) (X q) + (g 0).inner q (Y q) (Y q)) :=
      (pairing_slice_contMDiff T g hsm X X hX hX h0T).continuous.add
        (pairing_slice_contMDiff T g hsm Y Y hY hY h0T).continuous
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨B, fun q => (le_abs_self _).trans (by simpa using hB q (mem_univ q))⟩
  set K : ℝ := C * Real.exp ((C / α) * T ^ α) * (4 * T)⁻¹ / α with hK
  have hK0 : 0 ≤ K := by positivity
  have hvar : ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T, ∀ y,
      |f t y - f s y| ≤ K * (|Bnd| / 2) * |(T - t) ^ α - (T - s) ^ α| := by
    intro s hs t ht y
    have h := normalized_pair_variation T g R hT hflow hC hα he ((extChartAt I x₀).symm y)
      (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y)) hs ht
    refine h.trans ?_
    have hb := hBnd ((extChartAt I x₀).symm y)
    gcongr
    linarith [le_abs_self Bnd]
  have hpow : Tendsto (fun t : ℝ => (T - t) ^ α) (𝓝[<] T) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => (T - t) ^ α) T := by
      fun_prop (disch := positivity)
    simpa [Real.zero_rpow hα.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : ∀ ε > 0, ∀ᶠ p in 𝓝[<] T ×ˢ 𝓝[<] T, ∀ y ∈ closedBall c (2 * r),
      ‖f p.1 y - f p.2 y‖ ≤ ε := by
    intro ε hε
    set L : ℝ := K * (|Bnd| / 2) + 1 with hL
    have hL0 : 0 < L := by positivity
    have hsmall : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T ∧ (T - t) ^ α < ε / L :=
      (show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T from hTmem).and
        (hpow.eventually (gt_mem_nhds (div_pos hε hL0)))
    filter_upwards [hsmall.prod_mk hsmall] with p hp y hy
    obtain ⟨⟨ht, hta⟩, ⟨hs, hsa⟩⟩ := hp
    rw [Real.norm_eq_abs]
    refine (hvar p.2 hs p.1 ht y).trans ?_
    have hta0 : 0 ≤ (T - p.1) ^ α := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
    have hsa0 : 0 ≤ (T - p.2) ^ α := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
    have hD : |(T - p.1) ^ α - (T - p.2) ^ α| ≤ ε / L := by
      rw [abs_le]
      constructor <;> linarith
    calc K * (|Bnd| / 2) * |(T - p.1) ^ α - (T - p.2) ^ α| ≤ L * (ε / L) := by
          have h1 : K * (|Bnd| / 2) ≤ L := by linarith
          have h2 : 0 ≤ K * (|Bnd| / 2) := by positivity
          calc K * (|Bnd| / 2) * |(T - p.1) ^ α - (T - p.2) ^ α|
              ≤ K * (|Bnd| / 2) * (ε / L) := by gcongr
            _ ≤ L * (ε / L) := by gcongr
      _ = ε := by field_simp
  have hB : ∀ m : ℕ, ∃ B, ∀ᶠ t in 𝓝[<] T, ∀ y ∈ closedBall c (2 * r),
      ‖iteratedFDeriv ℝ m (f t) y‖ ≤ B := by
    intro m
    obtain ⟨B, hBm⟩ := hUB m
    refine ⟨B, ?_⟩
    filter_upwards [hBm] with t ht y hy
    exact ht y (hcb hy).1
  exact exists_tendstoUniformlyOn_iteratedFDeriv hV hf hr0 (hcb.trans inter_subset_right) h0 hB k

/-- Chart convergence from bounds valid on the whole time interval. -/
theorem chartwise_convergence_of_rate_and_jets
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hT : 0 < T)
    (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ))
    (hflow : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    (hrate : ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
        |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) -
            (g t).inner x v v| ≤ C * (T - t) ^ α * (g t).inner x v v)
    (hjets : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀), ∀ k : ℕ, ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ z ∈ U,
        ‖iteratedFDeriv ℝ k (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
          (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) z‖ ≤ B) :
    ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀), ∀ k : ℕ,
        ∃ F : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ,
          TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ k
            (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
              (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) z)
            F (nhdsWithin T (Iio T)) U := by
  apply chartwise_convergence_of_rate_and_eventual_jets T g R hT hsm hflow hrate
  intro X Y hX hY x₀
  obtain ⟨U, hU, hB⟩ := hjets X Y hX hY x₀
  refine ⟨U, hU, fun k => ?_⟩
  obtain ⟨B, hBk⟩ := hB k
  refine ⟨B, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht z hz
  exact hBk t ⟨ht.1.le, ht.2⟩ z hz

/-- **The frozen conclusion from the two analytic inputs**: the power rate of the normalized
Ricci defect and uniform bounds on the chart jets of the normalized pairings. -/
theorem normalized_smooth_convergence_of_rate_and_jets
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hT : 0 < T)
    (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ))
    (hflow : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    (hrate : ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
        |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) -
            (g t).inner x v v| ≤ C * (T - t) ^ α * (g t).inner x v v)
    (hjets : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀), ∀ k : ℕ, ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ z ∈ U,
        ‖iteratedFDeriv ℝ k (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
          (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) z‖ ≤ B) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Set.Ico 0 T, ∀ x (v : TangentSpace I x),
        κ * (g 0).inner x v v ≤ (4 * (T - t))⁻¹ * (g t).inner x v v) ∧
      ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (X x)) →
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
        ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀), ∀ k : ℕ,
          ∃ F : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ,
            TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ k
              (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
                (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) z)
              F (nhdsWithin T (Set.Iio T)) U :=
  ⟨normalized_metric_lower_bound_of_ricci_defect T g R hT hflow hrate,
    chartwise_convergence_of_rate_and_jets T g R hT hsm hflow hrate hjets⟩

/-- The frozen conclusion needs only eventual derivative bounds, with a possibly
different starting time at each order and a common spatial neighbourhood. -/
theorem normalized_smooth_convergence_of_rate_and_eventual_jets
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hT : 0 < T)
    (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ))
    (hflow : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    (hrate : ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
        |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) -
            (g t).inner x v v| ≤ C * (T - t) ^ α * (g t).inner x v v)
    (hjets : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀), ∀ k : ℕ, ∃ B : ℝ, ∀ᶠ t in nhdsWithin T (Iio T), ∀ z ∈ U,
        ‖iteratedFDeriv ℝ k (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
          (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) z‖ ≤ B) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Set.Ico 0 T, ∀ x (v : TangentSpace I x),
        κ * (g 0).inner x v v ≤ (4 * (T - t))⁻¹ * (g t).inner x v v) ∧
      ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (X x)) →
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
        ∀ x₀ : M, ∃ U ∈ nhds (extChartAt I x₀ x₀), ∀ k : ℕ,
          ∃ F : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ,
            TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ k
              (fun y => (4 * (T - t))⁻¹ * (g t).inner ((extChartAt I x₀).symm y)
                (X ((extChartAt I x₀).symm y)) (Y ((extChartAt I x₀).symm y))) z)
              F (nhdsWithin T (Set.Iio T)) U :=
  ⟨normalized_metric_lower_bound_of_ricci_defect T g R hT hflow hrate,
    chartwise_convergence_of_rate_and_eventual_jets T g R hT hsm hflow hrate hjets⟩

end Chart

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
