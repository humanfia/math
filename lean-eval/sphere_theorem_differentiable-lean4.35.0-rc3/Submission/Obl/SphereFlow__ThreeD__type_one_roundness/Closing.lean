import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.Reduction

/-!
# Spatial uniformity from a gradient estimate and a closing lemma

The remaining hypothesis `huni` of `type_one_roundness_of_uniformity` follows from two
statements of different nature:

* `hG` (Hamilton's gradient estimate for the flow): for every `η > 0`, eventually
  `(dS(v))² ≤ η² S_max³` for every unit vector `v`, where `S` is the scalar curvature;
* `hMy` (a static Myers-type closing lemma): on a compact connected Riemannian 3-manifold with
  `Ric ≥ κ S g`, a scalar curvature whose differential is at most `η S_max^{3/2}` satisfies
  `S ≥ (1 - θ) S_max` everywhere, once `η` is small in terms of `κ` and `θ`.
-/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Spatial uniformity of the Ricci curvature from the gradient estimate `hG` and the closing
lemma `hMy`. -/
theorem uniformity_of_gradient_closing
    (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3) (hT : 0 < T)
    (hg : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
    (hper : ∀ t ∈ Ico 0 T,
      (c t).ContMDiffCovariantDerivative ∞ ∧ (c t).torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk (g t)) (c t) ∧
      (∀ X Y Z : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
        ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧
      (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t))
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (hpinch : ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (v ≠ 0 → 0 < LinearMap.trace ℝ E (((R t x).flip v).flip v)) ∧
      ((g t).inner x v v = 1 → (g t).inner x w w = 1 →
        ε * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v) ∧
        |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
          C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ)))
    (hG : ∀ S : ℝ → M → ℝ,
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
        (fun p : ℝ × M => S p.1 p.2) (Ico 0 T ×ˢ univ) →
      (∀ t ∈ Ico 0 T, ∀ x (e : Fin (Module.finrank ℝ E) → TangentSpace I x),
        (∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0) →
          S t x = ∑ i, LinearMap.trace ℝ E (((R t x).flip (e i)).flip (e i))) →
      ∀ η : ℝ, 0 < η → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀ : M, (∀ y, S t y ≤ S t x₀) →
        ∀ x (v : TangentSpace I x), (g t).inner x v v = 1 →
          (mvfderiv I (S t) x v) ^ 2 ≤ η ^ 2 * S t x₀ ^ 3)
    (hMy : ∀ κ θ : ℝ, 0 < κ → 0 < θ → ∃ η : ℝ, 0 < η ∧
      ∀ (h : RiemannianMetric (TangentSpace I : M → Type _))
        (D : CovariantDerivative I E (TangentSpace I : M → Type _))
        (Rh : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (S : M → ℝ),
        ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
          (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)) →
        D.ContMDiffCovariantDerivative ∞ → D.torsion = 0 →
        @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
          (RiemannianBundle.mk h) D →
        (∀ X Y Z : (x : M) → TangentSpace I x,
          ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
          ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
          ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
          ∀ x, Rh x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv D X Y Z x) →
        ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ S → (∀ x, 0 < S x) →
        (∀ x (e : Fin (Module.finrank ℝ E) → TangentSpace I x),
          (∀ i j, h.inner x (e i) (e j) = if i = j then 1 else 0) →
            S x = ∑ i, LinearMap.trace ℝ E (((Rh x).flip (e i)).flip (e i))) →
        (∀ x (v : TangentSpace I x), h.inner x v v = 1 →
          κ * S x ≤ LinearMap.trace ℝ E (((Rh x).flip v).flip v)) →
        ∀ x₀ : M, (∀ y, S y ≤ S x₀) →
        (∀ x (v : TangentSpace I x), h.inner x v v = 1 →
          (mvfderiv I S x v) ^ 2 ≤ η ^ 2 * S x₀ ^ 3) →
        ∀ x, (1 - θ) * S x₀ ≤ S x) :
    ∀ η : ℝ, 0 < η → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ (x y : M)
      (v : TangentSpace I x) (w : TangentSpace I y), (g t).inner x v v = 1 →
        (g t).inner y w w = 1 →
          LinearMap.trace ℝ E (((R t x).flip v).flip v) ≤
            (1 + η) * LinearMap.trace ℝ E (((R t y).flip w).flip w) := by
  obtain ⟨κ, δ, C, hκ, hδ, hP⟩ := hpinch
  have hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v) :=
    fun t ht x v hv => (hP t ht x v v).1 hv
  have hlow : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        κ * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v) :=
    fun t ht x v w hv hw => ((hP t ht x v w).2 hv hw).1
  have hsub : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
            C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ) :=
    fun t ht x v w hv hw => ((hP t ht x v w).2 hv hw).2
  have F : FlowGeometry T g c R :=
    ⟨hg, fun t ht => ⟨(hper t ht).1, (hper t ht).2.1, (hper t ht).2.2.1, (hper t ht).2.2.2.1⟩⟩
  have hev := fun t ht => (hper t ht).2.2.2.2
  let S : ℝ → M → ℝ := fun t x => scalarTrace (g t) (R t) x
  have hSsmooth : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) ∞
      (fun p : ℝ × M => S p.1 p.2) (Ico 0 T ×ˢ univ) := F.scalar_smooth hT
  have hframe : ∀ t ∈ Ico 0 T, ∀ x (e : Fin (Module.finrank ℝ E) → TangentSpace I x),
      (∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0) →
        S t x = ∑ i, LinearMap.trace ℝ E (((R t x).flip (e i)).flip (e i)) :=
    fun t _ x e he => scalarTrace_eq_sum (g t) (R t) x e he
  have hslice : ∀ t ∈ Ico 0 T, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (S t) := by
    intro t ht
    have hm : ContMDiff I ((modelWithCornersSelf ℝ ℝ).prod I) ∞ (fun x : M => (t, x)) :=
      contMDiff_const.prodMk contMDiff_id
    have := hSsmooth.comp hm.contMDiffOn (s := univ) (fun x _ => ⟨ht, mem_univ x⟩)
    exact contMDiffOn_univ.mp this
  have hdim0 : 0 < Module.finrank ℝ E := by rw [hdim]; norm_num
  have hSpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < S t x := fun t ht x =>
    scalarTrace_pos (g t) (R t) hdim0 (hpos t ht) x
  -- lower Ricci bound in terms of the scalar trace
  have hκS : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), (g t).inner x v v = 1 →
      κ / 3 * S t x ≤ LinearMap.trace ℝ E (((R t x).flip v).flip v) := by
    intro t ht x v hv
    have h := (scalarTrace_compare_unit (g t) (R t) hdim x (hlow t ht x) v hv).2
    change κ * S t x ≤ 3 * _ at h
    linarith
  -- maxima exist
  have hmaxex : ∀ t ∈ Ico 0 T, ∃ x₀, ∀ y, S t y ≤ S t x₀ := by
    intro t ht
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (hslice t ht).continuous.continuousOn
    exact ⟨x₀, fun y => hx₀ (mem_univ y)⟩
  -- closing at each late time
  have hclose_at : ∀ θ : ℝ, 0 < θ → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀, (∀ y, S t y ≤ S t x₀) →
      ∀ x, (1 - θ) * S t x₀ ≤ S t x := by
    intro θ hθ
    obtain ⟨η₁, hη₁, hclose⟩ := hMy (κ / 3) θ (by positivity) hθ
    obtain ⟨a, ha, hgrad⟩ := hG S hSsmooth hframe η₁ hη₁
    refine ⟨a, ha, ?_⟩
    intro t ht x₀ hx₀
    have ht0 : t ∈ Ico 0 T := ⟨ha.1.trans ht.1, ht.2⟩
    obtain ⟨hc, htor, hmet, hR, -⟩ := hper t ht0
    exact hclose (g t) (c t) (R t) (S t)
      (Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.metric_slice_smooth
        g (Ico 0 T) hg ht0) hc htor hmet hR (hslice t ht0) (hSpos t ht0) (hframe t ht0)
      (hκS t ht0) x₀ hx₀ (hgrad t ht x₀ hx₀)
  -- uniform blow-up
  have hlarge : ∀ B : ℝ, ∃ b ∈ Ico 0 T, ∀ t ∈ Ico b T, ∀ x, B ≤ S t x := by
    obtain ⟨a₁, ha₁, hc₁⟩ := hclose_at (1 / 4) (by norm_num)
    have hcomp : ∀ t ∈ Ico a₁ T, ∀ x y, S t x ≤ (4 / 3) * S t y := by
      intro t ht x y
      have ht0 : t ∈ Ico 0 T := ⟨ha₁.1.trans ht.1, ht.2⟩
      obtain ⟨x₀, hx₀⟩ := hmaxex t ht0
      have h1 := hc₁ t ht x₀ hx₀ y
      have h2 := hx₀ x
      linarith
    exact scalar_uniform_blowup_of_comparison S (show (0 : ℝ) < 4 / 3 by norm_num) ha₁
      hSsmooth.continuousOn
      (fun t ht x hx => by
        obtain ⟨d, hd, hdc⟩ := F.scalar_minimum hT hdim hev ht x hx
        exact ⟨d, hd, (mul_nonneg (by norm_num) (sq_nonneg _)).trans hdc⟩)
      (scalarTrace_unbounded g R hdim hκ hpos hlow hblow) hcomp
  -- the uniformity
  intro η hη
  set θ := min (1 / 4 : ℝ) (η / 8) with hθdef
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ4 : θ ≤ 1 / 4 := min_le_left _ _
  have hθ8 : θ ≤ η / 8 := min_le_right _ _
  obtain ⟨a₁, ha₁, hc₁⟩ := hclose_at θ hθ
  obtain ⟨B, hB, hthr⟩ := pinching_threshold C δ θ hδ hθ
  obtain ⟨b, hb, hbig⟩ := hlarge (3 * B / κ)
  refine ⟨max a₁ b, ⟨ha₁.1.trans (le_max_left _ _), max_lt ha₁.2 hb.2⟩, ?_⟩
  intro t ht x y v w hv hw
  have ht0 : t ∈ Ico 0 T := ⟨ha₁.1.trans ((le_max_left _ _).trans ht.1), ht.2⟩
  have hta : t ∈ Ico a₁ T := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  have htb : t ∈ Ico b T := ⟨(le_max_right _ _).trans ht.1, ht.2⟩
  obtain ⟨x₀, hx₀⟩ := hmaxex t ht0
  -- relative pinching of a unit Ricci value at a point of large curvature
  have hrel : ∀ (z : M) (u : TangentSpace I z), (g t).inner z u u = 1 →
      3 * (1 - θ) * LinearMap.trace ℝ E (((R t z).flip u).flip u) ≤ S t z ∧
      S t z ≤ 3 * (1 + θ) * LinearMap.trace ℝ E (((R t z).flip u).flip u) := by
    intro z u hu
    have hq : B ≤ LinearMap.trace ℝ E (((R t z).flip u).flip u) := by
      have h1 := hκS t ht0 z u hu
      have h2 := hbig t htb z
      have h3 : κ / 3 * (3 * B / κ) = B := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ κ / 3 by positivity)]
    have hpu := scalarTrace_pinching_unit (g t) (R t) hdim z (hsub t ht0 z) u hu
    have hth := hthr _ hq
    change |S t z - 3 * _| ≤ _ at hpu
    rw [abs_le] at hpu
    constructor <;> nlinarith [hpu.1, hpu.2, hth]
  have hx := hrel x v hv
  have hy := hrel y w hw
  have hSx : S t x ≤ S t x₀ := hx₀ x
  have hSy : (1 - θ) * S t x₀ ≤ S t y := hc₁ t hta x₀ hx₀ y
  have hS0 : 0 < S t x₀ := hSpos t ht0 x₀
  set qx := LinearMap.trace ℝ E (((R t x).flip v).flip v)
  set qy := LinearMap.trace ℝ E (((R t y).flip w).flip w)
  have hqy : 0 < qy := hpos t ht0 y w (by intro h; simp [h] at hw)
  -- qx ≤ S_max / (3(1-θ)) and qy ≥ (1-θ) S_max / (3(1+θ))
  have h1 : 3 * (1 - θ) * qx ≤ S t x₀ := hx.1.trans hSx
  have h2 : (1 - θ) * S t x₀ ≤ 3 * (1 + θ) * qy := hSy.trans hy.2
  -- (1 + θ) ≤ (1 + η)(1 - θ)²
  have hkey : 1 + θ ≤ (1 + η) * (1 - θ) ^ 2 := by
    have : θ * (3 + 2 * η) ≤ η := by
      rcases le_total η 2 with hη2 | hη2
      · nlinarith
      · nlinarith
    nlinarith [sq_nonneg θ]
  have hpos1 : 0 < 1 - θ := by linarith
  -- combine
  have h3 : 3 * (1 - θ) ^ 2 * qx ≤ 3 * (1 + θ) * qy := by nlinarith
  have h4 : (1 - θ) ^ 2 * qx ≤ (1 + θ) * qy := by linarith
  have h5 : (1 + θ) * qy ≤ (1 + η) * (1 - θ) ^ 2 * qy := by nlinarith
  have hsq : 0 < (1 - θ) ^ 2 := by positivity
  nlinarith

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
