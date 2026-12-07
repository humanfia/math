import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GradFinal

/-!
# The closing step with a sectional curvature bound

The Myers comparison available to us (o122 `myers_length_bound`) needs a lower bound on the
*sectional* curvature along the minimizing curve, while `Closing.lean`'s `hMy` only assumes
`Ric ≥ κ S`; in dimension three the latter does not give positive sectional curvature. Here the
static closing lemma is restated as `StaticClosing`, with the hypotheses of o121–o123 (a weakly
smooth metric, a torsion-free compatible connection) and a sectional lower bound `κ S(x₀)` on
the region `{S ≥ (1 - θ) S(x₀)}`.

On the flow, power pinching makes every sectional curvature at least `S/10` where `S` is large
(`sectional_lower_of_pinched`), and the maxima of `S` diverge, so the sectional hypothesis holds at
late times (`late_sectional_lower_bound`). With Hamilton's gradient estimate
(`gradient_closing_input`) this gives the closing at late times (`closing_at_of_static`), and
`type_one_roundness_of_static_closing` derives the frozen conclusion from `StaticClosing` alone.
-/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I M) in
/-- The static closing lemma (Myers): on the region where `S` is at least `(1 - θ) S(x₀)`, every
sectional curvature is at least `κ S(x₀)`; if `|dS| ≤ η S(x₀)^{3/2}` with `η` small in terms of
`κ, θ`, then `S ≥ (1 - θ) S(x₀)` everywhere. -/
def StaticClosing : Prop :=
  ∀ κ θ : ℝ, 0 < κ → 0 < θ → ∃ η : ℝ, 0 < η ∧
    ∀ (h : RiemannianMetric (TangentSpace I : M → Type _))
      (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (S : M → ℝ),
      (∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => h.inner x (X x) (Y x))) →
      D.torsion = 0 →
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk h) D →
      ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ S → (∀ x, 0 < S x) →
      ∀ x₀ : M, (∀ y, S y ≤ S x₀) →
      (∀ x, (1 - θ) * S x₀ ≤ S x → ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 → h.inner x (X x) (Y x) = 0 →
        κ * S x₀ ≤ h.inner x (LeanEval.Geometry.SphereTheorem.curv D X Y Y x) (X x)) →
      (∀ x (v : TangentSpace I x), h.inner x v v = 1 →
        (mvfderiv I S x v) ^ 2 ≤ η ^ 2 * S x₀ ^ 3) →
      ∀ x, (1 - θ) * S x₀ ≤ S x

/-- A smooth metric (as a section) pairs smooth vector fields to smooth functions. -/
theorem metric_weakly_smooth (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)))
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x))) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => h.inner x (X x) (Y x)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨h.inner, hh, fun _ _ _ => rfl⟩
  have hXY : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞
      (fun x => @inner ℝ (TangentSpace I x) _ (X x) (Y x)) :=
    ContMDiff.inner_bundle (E := TangentSpace I) hX hY
  exact hXY

/-- Pointwise algebra in dimension three: if all unit Ricci values at `x` agree up to the factor
`9/8`, every sectional curvature at `x` is at least `S/10`. -/
theorem sectional_lower_of_pinched [T2Space M]
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (h.inner x)))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : D.ContMDiffCovariantDerivative ∞) (htor : D.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk h) D)
    (Rh : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hR : ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, Rh x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv D X Y Z x)
    (hdim : Module.finrank ℝ E = 3) (x : M)
    (hrel : ∀ v w : TangentSpace I x, h.inner x v v = 1 → h.inner x w w = 1 →
      (8 / 9 : ℝ) * LinearMap.trace ℝ E (((Rh x).flip w).flip w) ≤
        LinearMap.trace ℝ E (((Rh x).flip v).flip v))
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)))
    (hXX : h.inner x (X x) (X x) = 1) (hYY : h.inner x (Y x) (Y x) = 1)
    (hXY : h.inner x (X x) (Y x) = 0) :
    scalarTrace h Rh x / 10 ≤
      h.inner x (LeanEval.Geometry.SphereTheorem.curv D X Y Y x) (X x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨h.inner, hh, fun _ _ _ => rfl⟩
  let : D.ContMDiffCovariantDerivative ∞ := hD
  obtain ⟨hf, hl, -⟩ :=
    Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.lowerCurvature_symmetries
      D htor hmet Rh hR x
  obtain ⟨b, hb0, hb1⟩ := extend_orthonormal_pair_three (V := TangentSpace I x) hdim
    (X x) (Y x) hXX hYY hXY
  have hid := sectional_eq_ricci_three (V := TangentSpace I x) (Rh x) hf hl b
  rw [hb0, hb1] at hid
  have hid' : 2 * h.inner x (Rh x (X x) (Y x) (Y x)) (X x) =
      LinearMap.trace ℝ E (((Rh x).flip (X x)).flip (X x)) +
      LinearMap.trace ℝ E (((Rh x).flip (Y x)).flip (Y x)) -
      LinearMap.trace ℝ E (((Rh x).flip (b 2)).flip (b 2)) := hid
  have hb : ∀ i j, h.inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite
  have hunit : ∀ i, h.inner x (b i) (b i) = 1 := fun i => by simpa using hb i i
  have h0 := scalarTrace_compare_unit h Rh hdim (κ := 8 / 9) x hrel (X x) hXX
  have h1 := scalarTrace_compare_unit h Rh hdim (κ := 8 / 9) x hrel (Y x) hYY
  have h2 := scalarTrace_compare_unit h Rh hdim (κ := 8 / 9) x hrel (b 2) (hunit 2)
  rw [hR X Y Y hX hY hY x] at hid'
  linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- At late times, every sectional curvature at a point where the scalar curvature is at least
half its maximum is at least `S_max / 20`. -/
theorem late_sectional_lower_bound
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
          C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ))) :
    ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀ : M,
      (∀ y, scalarTrace (g t) (R t) y ≤ scalarTrace (g t) (R t) x₀) →
      ∀ x, scalarTrace (g t) (R t) x₀ / 2 ≤ scalarTrace (g t) (R t) x →
      ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        (g t).inner x (X x) (X x) = 1 → (g t).inner x (Y x) (Y x) = 1 →
        (g t).inner x (X x) (Y x) = 0 →
        scalarTrace (g t) (R t) x₀ / 20 ≤
          (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (c t) X Y Y x) (X x) := by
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
  obtain ⟨B, hB, hthr⟩ := pinching_threshold C δ (1 / 8) hδ (by norm_num)
  obtain ⟨a, ha, hlarge⟩ := F.scalar_maxima_large hT hdim hev hκ hpos hlow hblow (6 * B / κ)
  refine ⟨a, ha, ?_⟩
  intro t ht x₀ hx₀ x hx X Y hX hY hXX hYY hXY
  have ht0 : t ∈ Ico 0 T := ⟨ha.1.trans ht.1, ht.2⟩
  obtain ⟨hc, htor, hmet, hR, -⟩ := hper t ht0
  have hS₀ : 6 * B / κ ≤ scalarTrace (g t) (R t) x₀ := hlarge t ht x₀ hx₀
  have hSx : 3 * B / κ ≤ scalarTrace (g t) (R t) x := by
    have : 6 * B / κ / 2 = 3 * B / κ := by ring
    linarith
  -- every unit Ricci value at `x` is at least `B`
  have hqB : ∀ w : TangentSpace I x, (g t).inner x w w = 1 →
      B ≤ LinearMap.trace ℝ E (((R t x).flip w).flip w) := by
    intro w hw
    have h2 := (scalarTrace_compare_unit (g t) (R t) hdim x (hlow t ht0 x) w hw).2
    have h3 : κ * (3 * B / κ) ≤ κ * scalarTrace (g t) (R t) x :=
      mul_le_mul_of_nonneg_left hSx hκ.le
    rw [show κ * (3 * B / κ) = 3 * B by field_simp] at h3
    linarith
  -- hence all unit Ricci values at `x` agree up to the factor `9/8`
  have hrel : ∀ v w : TangentSpace I x, (g t).inner x v v = 1 → (g t).inner x w w = 1 →
      (8 / 9 : ℝ) * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
        LinearMap.trace ℝ E (((R t x).flip v).flip v) := by
    intro v w hv hw
    have h1 := hsub t ht0 x w v hw hv
    have h2 := hthr _ (hqB v hv)
    have h3 := (abs_le.mp (h1.trans h2)).2
    linarith
  have hsec := sectional_lower_of_pinched (g t)
    (Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.metric_slice_smooth
      g (Ico 0 T) hg ht0) (c t) hc htor hmet (R t) hR hdim x hrel X Y hX hY hXX hYY hXY
  linarith

/-- Spatial uniformity of the Ricci curvature from the closing at late times. -/
theorem uniformity_of_closing_at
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
    (hclose : ∀ θ : ℝ, 0 < θ → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀ : M,
      (∀ y, scalarTrace (g t) (R t) y ≤ scalarTrace (g t) (R t) x₀) →
      ∀ x, (1 - θ) * scalarTrace (g t) (R t) x₀ ≤ scalarTrace (g t) (R t) x) :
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
  have hclose_at : ∀ θ : ℝ, 0 < θ → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀, (∀ y, S t y ≤ S t x₀) →
      ∀ x, (1 - θ) * S t x₀ ≤ S t x := hclose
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


/-- The closing at late times from the static closing lemma, Hamilton's gradient estimate and the
late sectional lower bound. -/
theorem closing_at_of_static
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
    (hMy : StaticClosing I M) :
    ∀ θ : ℝ, 0 < θ → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀ : M,
      (∀ y, scalarTrace (g t) (R t) y ≤ scalarTrace (g t) (R t) x₀) →
      ∀ x, (1 - θ) * scalarTrace (g t) (R t) x₀ ≤ scalarTrace (g t) (R t) x := by
  intro θ hθ
  obtain ⟨κ, δ, C, hκ, hδ, hP⟩ := id hpinch
  have hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v) :=
    fun t ht x v hv => (hP t ht x v v).1 hv
  have F : FlowGeometry T g c R :=
    ⟨hg, fun t ht => ⟨(hper t ht).1, (hper t ht).2.1, (hper t ht).2.2.1, (hper t ht).2.2.2.1⟩⟩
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
  set θ' := min θ (1 / 2) with hθ'def
  have hθ' : 0 < θ' := lt_min hθ (by norm_num)
  have hθ'θ : θ' ≤ θ := min_le_left _ _
  have hθ'2 : θ' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨η, hη, hclose⟩ := hMy (1 / 20) θ' (by norm_num) hθ'
  obtain ⟨a₁, ha₁, hgrad⟩ :=
    gradient_closing_input T g c R hdim hT hg hper hblow hpinch S hSsmooth hframe η hη
  obtain ⟨a₂, ha₂, hsec⟩ :=
    late_sectional_lower_bound T g c R hdim hT hg hper hblow hpinch
  refine ⟨max a₁ a₂, ⟨ha₁.1.trans (le_max_left _ _), max_lt ha₁.2 ha₂.2⟩, ?_⟩
  intro t ht x₀ hx₀ x
  have ht1 : t ∈ Ico a₁ T := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  have ht2 : t ∈ Ico a₂ T := ⟨(le_max_right _ _).trans ht.1, ht.2⟩
  have ht0 : t ∈ Ico 0 T := ⟨ha₁.1.trans ht1.1, ht.2⟩
  obtain ⟨hc, htor, hmet, hR, -⟩ := hper t ht0
  have hgt := Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.metric_slice_smooth
    g (Ico 0 T) hg ht0
  have hS0 : 0 < S t x₀ := hSpos t ht0 x₀
  have hmain := hclose (g t) (c t) (S t) (metric_weakly_smooth (g t) hgt) htor hmet
    (hslice t ht0) (hSpos t ht0) x₀ hx₀
    (fun y hy X Y hX hY hXX hYY hXY => by
      have hy2 : S t x₀ / 2 ≤ S t y := by
        have := mul_le_mul_of_nonneg_right hθ'2 hS0.le
        linarith
      have := hsec t ht2 x₀ hx₀ y hy2 X Y hX hY hXX hYY hXY
      change 1 / 20 * S t x₀ ≤ _
      linarith)
    (hgrad t ht1 x₀ hx₀) x
  change (1 - θ) * S t x₀ ≤ S t x
  have := mul_le_mul_of_nonneg_right hθ'θ hS0.le
  linarith

/-- Type I roundness from the static closing lemma `StaticClosing` alone. -/
theorem type_one_roundness_of_static_closing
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
    (hMy : StaticClosing I M) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Ico 0 T, ∀ t ∈ Ico t₀ T, ∀ x (u v : TangentSpace I x),
      |4 * (T - t) * (g t).inner x (R t x u v v) u -
        ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
        ε * ((g t).inner x u u * (g t).inner x v v) :=
  type_one_roundness_of_uniformity T g c R hdim hT hg hper hblow hpinch
    (uniformity_of_closing_at T g c R hdim hT hg hper hblow hpinch
      (closing_at_of_static T g c R hdim hT hg hper hblow hpinch hMy))

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
