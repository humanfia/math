import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.EndpointODE

/-!
# Smooth extension of curves past the ends of their interval

Manifold half (E1) of the endpoint step of the insurance proof of o121: a curve `c` which is
smooth on `(0, L)` and which, in the extended chart at each endpoint, solves a smooth second
order equation `y'' = Φ(y, y')` with bounded velocity, agrees on `[0, L]` (and near every point
of `(0, L)`) with a curve smooth on all of `ℝ`. The speed of a `C¹` curve in a continuous metric
is continuous, so unit speed on `(0, L)` gives unit speed on `[0, L]`.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace EndpointODE

open Set Filter Function Bundle
open scoped Topology ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The speed of a `C¹` curve in a continuous Riemannian metric is continuous. -/
theorem continuous_speed [IsManifold I 1 M] (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)))
    {γ : ℝ → M} (hγ : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 γ) :
    Continuous (fun s => h.inner (γ s) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1)) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨h.inner, hh, fun _ _ _ => rfl⟩⟩
  have h1 := hγ.continuous_tangentMap le_rfl
  have h2 : Continuous (fun s : ℝ =>
      (⟨s, (1 : ℝ)⟩ : TangentBundle (modelWithCornersSelf ℝ ℝ) ℝ)) := by
    have := (tangentBundleModelSpaceHomeomorph (modelWithCornersSelf ℝ ℝ)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))
    exact this
  have hT : Continuous (fun s : ℝ =>
      (⟨γ s, mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1⟩ :
        TotalSpace E (TangentSpace I : M → Type _))) := h1.comp h2
  have := Continuous.inner_bundle hT hT
  exact this

/-- Unit speed on `(0, L)` gives unit speed on `[0, L]` for a `C¹` curve. -/
theorem unit_speed_Icc_of_Ioo [IsManifold I 1 M]
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)))
    {γ : ℝ → M} (hγ : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 γ) {L : ℝ} (hL : 0 < L)
    (hunit : ∀ s ∈ Ioo 0 L, h.inner (γ s) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1) = 1) :
    ∀ s ∈ Icc 0 L, h.inner (γ s) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1) = 1 := by
  intro s hs
  have hcl : s ∈ closure (Ioo 0 L) := by rw [closure_Ioo hL.ne]; exact hs
  exact (isClosed_eq (continuous_speed h hh hγ) continuous_const).closure_subset_iff.mpr
    hunit hcl

variable [IsManifold I ∞ M] [I.Boundaryless]

/-- Left end: a curve which, in the extended chart at `c 0`, solves a smooth second order
equation with bounded velocity on `(0, s₁)` extends smoothly to `(-δ, s₁)`. -/
theorem extend_curve_left {c : ℝ → M} {s₁ : ℝ} (hs₁ : 0 < s₁)
    (hc0 : Tendsto c (𝓝[>] 0) (𝓝 (c 0)))
    (hsrc : ∀ s ∈ Ioo 0 s₁, c s ∈ (extChartAt I (c 0)).source)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I (c 0)).target)
    (hU0 : extChartAt I (c 0) (c 0) ∈ U)
    {Φ : E → E → E} (hΦ : ContDiffOn ℝ ∞ (fun p : E × E => Φ p.1 p.2) (U ×ˢ univ))
    {y' : ℝ → E}
    (hy : ∀ s ∈ Ioo 0 s₁, HasDerivAt (fun u => extChartAt I (c 0) (c u)) (y' s) s ∧
      HasDerivAt y' (Φ (extChartAt I (c 0) (c s)) (y' s)) s ∧ extChartAt I (c 0) (c s) ∈ U)
    {B : ℝ} (hB : ∀ s ∈ Ioo 0 s₁, ‖y' s‖ ≤ B) :
    ∃ δ > 0, ∃ γ : ℝ → M, ContMDiffOn (modelWithCornersSelf ℝ ℝ) I ∞ γ (Ioo (-δ) s₁) ∧
      γ 0 = c 0 ∧ EqOn γ c (Ioo 0 s₁) := by
  have hlim : Tendsto (fun u => extChartAt I (c 0) (c u)) (𝓝[>] 0)
      (𝓝 (extChartAt I (c 0) (c 0))) :=
    (continuousAt_extChartAt (c 0)).tendsto.comp hc0
  obtain ⟨δ, hδ, z, z', hz0, hzy, -, hz, hzs⟩ :=
    extend_left_second hU hΦ hs₁ hy hU0 hlim hB
  refine ⟨δ, hδ, fun s => (extChartAt I (c 0)).symm (z s), ?_, ?_, ?_⟩
  · have hz' : ContMDiffOn (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ∞ z
        (Ioo (-δ) s₁) := hzs.contMDiffOn
    exact (contMDiffOn_extChartAt_symm (c 0)).comp hz' (fun s hs => hUt (hz s hs).2.2)
  · simp only [hz0]
    exact extChartAt_to_inv (c 0)
  · intro s hs
    simp only [hzy hs]
    exact (extChartAt I (c 0)).left_inv (hsrc s hs)

/-- Right end: a curve which, in the extended chart at `c L`, solves a smooth second order
equation with bounded velocity on `(a, L)` extends smoothly to `(a, L + δ)`. -/
theorem extend_curve_right {c : ℝ → M} {a L : ℝ} (haL : a < L)
    (hcL : Tendsto c (𝓝[<] L) (𝓝 (c L)))
    (hsrc : ∀ s ∈ Ioo a L, c s ∈ (extChartAt I (c L)).source)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I (c L)).target)
    (hUL : extChartAt I (c L) (c L) ∈ U)
    {Φ : E → E → E} (hΦ : ContDiffOn ℝ ∞ (fun p : E × E => Φ p.1 p.2) (U ×ˢ univ))
    {y' : ℝ → E}
    (hy : ∀ s ∈ Ioo a L, HasDerivAt (fun u => extChartAt I (c L) (c u)) (y' s) s ∧
      HasDerivAt y' (Φ (extChartAt I (c L) (c s)) (y' s)) s ∧ extChartAt I (c L) (c s) ∈ U)
    {B : ℝ} (hB : ∀ s ∈ Ioo a L, ‖y' s‖ ≤ B) :
    ∃ δ > 0, ∃ γ : ℝ → M, ContMDiffOn (modelWithCornersSelf ℝ ℝ) I ∞ γ (Ioo a (L + δ)) ∧
      γ L = c L ∧ EqOn γ c (Ioo a L) := by
  set φ := extChartAt I (c L) with hφ
  -- translate `(a, L)` to `(0, L - a)`
  have hb : 0 < L - a := by linarith
  have hshift : ∀ u, HasDerivAt (fun v : ℝ => a + v) 1 u := fun u => by
    simpa using (hasDerivAt_id u).const_add a
  have hmaps : ∀ s ∈ Ioo 0 (L - a), a + s ∈ Ioo a L := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hy₂ : ∀ s ∈ Ioo 0 (L - a), HasDerivAt (fun u => φ (c (a + u))) (y' (a + s)) s ∧
      HasDerivAt (fun u => y' (a + u)) (Φ (φ (c (a + s))) (y' (a + s))) s ∧
      φ (c (a + s)) ∈ U := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hy (a + s) (hmaps s hs)
    refine ⟨?_, ?_, h3⟩
    · have h := h1.scomp s (hshift s)
      rw [one_smul] at h
      exact h
    · have h := h2.scomp s (hshift s)
      rw [one_smul] at h
      exact h
  have hlim : Tendsto (fun u => φ (c (a + u))) (𝓝[<] (L - a)) (𝓝 (φ (c L))) := by
    have h1 : Tendsto (fun u => a + u) (𝓝[<] (L - a)) (𝓝[<] L) := by
      have hc : Tendsto (fun u : ℝ => a + u) (𝓝 (L - a)) (𝓝 L) := by
        have := (tendsto_const_nhds (x := a)).add (tendsto_id (x := 𝓝 (L - a)))
        simpa using this
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hc.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [mem_Iio] at hu ⊢
      linarith
    exact (continuousAt_extChartAt (c L)).tendsto.comp (hcL.comp h1)
  obtain ⟨δ, hδ, z, z', hzb, hzy, -, hz, hzs⟩ :=
    extend_right_second hU hΦ hb hy₂ hUL hlim (B := B) (fun s hs => hB (a + s) (hmaps s hs))
  refine ⟨δ, hδ, fun s => φ.symm (z (s - a)), ?_, ?_, ?_⟩
  · have hz' : ContMDiffOn (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ∞ z
        (Ioo 0 (L - a + δ)) := hzs.contMDiffOn
    have hsub : ContMDiffOn (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ∞
        (fun s : ℝ => s - a) (Ioo a (L + δ)) :=
      (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn
    have hz'' := hz'.comp hsub (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact (contMDiffOn_extChartAt_symm (c L)).comp hz''
      (fun s hs => hUt (hz (s - a) ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2)
  · simp only [sub_sub_cancel_left, show L - a = L - a from rfl]
    rw [show L - a = L - a from rfl, hzb]
    exact extChartAt_to_inv (c L)
  · intro s hs
    have hs' : s - a ∈ Ioo 0 (L - a) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [hzy hs', add_sub_cancel]
    exact φ.left_inv (hsrc s hs)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] in
/-- Glue the two end extensions with the curve and make the result smooth on all of `ℝ`. -/
theorem glue_and_clamp {c : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hc : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I ∞ c (Ioo 0 L))
    {δ₀ s₁ : ℝ} (hδ₀ : 0 < δ₀) (hs₁ : 0 < s₁) (hs₁L : s₁ ≤ L) {γ₀ : ℝ → M}
    (hγ₀ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I ∞ γ₀ (Ioo (-δ₀) s₁)) (hγ₀0 : γ₀ 0 = c 0)
    (hγ₀c : EqOn γ₀ c (Ioo 0 s₁))
    {δ₁ a₁ : ℝ} (hδ₁ : 0 < δ₁) (ha₁ : 0 ≤ a₁) (ha₁L : a₁ < L) {γ₁ : ℝ → M}
    (hγ₁ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I ∞ γ₁ (Ioo a₁ (L + δ₁))) (hγ₁L : γ₁ L = c L)
    (hγ₁c : EqOn γ₁ c (Ioo a₁ L)) :
    ∃ γ : ℝ → M, ContMDiff (modelWithCornersSelf ℝ ℝ) I ∞ γ ∧ EqOn γ c (Icc 0 L) ∧
      ∀ s ∈ Ioo 0 L, γ =ᶠ[𝓝 s] c := by
  set g : ℝ → M := fun s => if s ≤ 0 then γ₀ s else if s < L then c s else γ₁ s with hgdef
  set δ := min δ₀ δ₁ with hδdef
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hgc : ∀ s ∈ Ioo 0 L, g =ᶠ[𝓝 s] c := by
    intro s hs
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    simp only [hgdef, not_le.mpr hu.1, hu.2, ite_false, ite_true]
  have hg : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I ∞ g (Ioo (0 - δ) (L + δ)) := by
    intro s hs
    apply ContMDiffAt.contMDiffWithinAt
    rcases lt_trichotomy s 0 with h0 | h0 | h0
    · have he : g =ᶠ[𝓝 s] γ₀ := by
        filter_upwards [isOpen_Iio.mem_nhds h0] with u hu
        simp only [hgdef, le_of_lt (show u < 0 from hu), ite_true]
      have hs' : s ∈ Ioo (-δ₀) s₁ := ⟨by linarith [hs.1, min_le_left δ₀ δ₁], by linarith⟩
      exact (hγ₀.contMDiffAt (isOpen_Ioo.mem_nhds hs')).congr_of_eventuallyEq he
    · subst h0
      have he : g =ᶠ[𝓝 0] γ₀ := by
        filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-δ₀) s₁ from
          ⟨by linarith, hs₁⟩)] with u hu
        by_cases hu0 : u ≤ 0
        · simp only [hgdef, hu0, ite_true]
        · have hu0' : 0 < u := lt_of_not_ge hu0
          simp only [hgdef, hu0, ite_false, show u < L by linarith [hu.2], ite_true]
          exact (hγ₀c ⟨hu0', hu.2⟩).symm
      exact (hγ₀.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hs₁⟩)).congr_of_eventuallyEq he
    · rcases lt_trichotomy s L with hL' | hL' | hL'
      · exact ((hc.contMDiffAt (isOpen_Ioo.mem_nhds ⟨h0, hL'⟩)).congr_of_eventuallyEq
          (hgc s ⟨h0, hL'⟩))
      · subst hL'
        have he : g =ᶠ[𝓝 s] γ₁ := by
          filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo a₁ (s + δ₁) from
            ⟨ha₁L, by linarith⟩)] with u hu
          by_cases huL : u < s
          · have hu0 : 0 < u := lt_of_le_of_lt ha₁ hu.1
            simp only [hgdef, not_le.mpr hu0, huL, ite_false, ite_true]
            exact (hγ₁c ⟨hu.1, huL⟩).symm
          · have hu0 : 0 < u := by linarith [not_lt.mp huL]
            simp only [hgdef, not_le.mpr hu0, huL, ite_false]
        exact (hγ₁.contMDiffAt (isOpen_Ioo.mem_nhds ⟨ha₁L, by linarith⟩)).congr_of_eventuallyEq he
      · have he : g =ᶠ[𝓝 s] γ₁ := by
          filter_upwards [isOpen_Ioi.mem_nhds hL'] with u hu
          have hu0 : 0 < u := by linarith [show L < u from hu]
          simp only [hgdef, not_le.mpr hu0, not_lt.mpr (le_of_lt (show L < u from hu)),
            ite_false]
        have hs' : s ∈ Ioo a₁ (L + δ₁) := ⟨by linarith, by linarith [hs.2, min_le_right δ₀ δ₁]⟩
        exact (hγ₁.contMDiffAt (isOpen_Ioo.mem_nhds hs')).congr_of_eventuallyEq he
  obtain ⟨γ, hγ, hγg⟩ := exists_contMDiff_eqOn_of_contMDiffOn hL.le hδ hg
  have hγg' : ∀ s ∈ Icc 0 L, γ s = g s := fun s hs =>
    hγg ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨γ, hγ, ?_, ?_⟩
  · intro s hs
    rw [hγg' s hs]
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · subst h0
      simp only [hgdef, le_refl, ite_true]
      exact hγ₀0
    · rcases eq_or_lt_of_le hs.2 with hL' | hL'
      · subst hL'
        simp only [hgdef, not_le.mpr h0, lt_irrefl, ite_false]
        exact hγ₁L
      · simp only [hgdef, not_le.mpr h0, hL', ite_false, ite_true]
  · intro s hs
    have h1 : γ =ᶠ[𝓝 s] g := by
      filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo (0 - δ / 3) (L + δ / 3) from
        ⟨by linarith [hs.1], by linarith [hs.2]⟩)] with u hu
      exact hγg hu
    exact h1.trans (hgc s hs)

end EndpointODE

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
