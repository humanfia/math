import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.MaxFinite
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ScalarPinching

/-!
# Reduction of Type I roundness to spatial uniformity of the Ricci curvature

All of the frozen statement is derived here from one further hypothesis, `huni`: for every
`η > 0`, eventually every unit Ricci value at any point is at most `(1 + η)` times every unit
Ricci value at any other point (`Ric_max / Ric_min → 1`). The scalar curvature evolution at
spatial extrema, the obstruction, the pinching and the ODE comparison supply the rest.
-/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Spatial uniformity of the unit Ricci values gives the spatial scalar ratio. -/
theorem scalarTrace_ratio_of_uniform
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (κ : ℝ) (x y : M)
    (huni : ∀ (v : TangentSpace I x) (w : TangentSpace I y), g.inner x v v = 1 →
      g.inner y w w = 1 →
        LinearMap.trace ℝ E (((R x).flip v).flip v) ≤
          κ * LinearMap.trace ℝ E (((R y).flip w).flip w)) :
    scalarTrace g R x ≤ κ * scalarTrace g R y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let bx := stdOrthonormalBasis ℝ (TangentSpace I x)
  let byy := stdOrthonormalBasis ℝ (TangentSpace I y)
  have hbx : ∀ i j, g.inner x (bx i) (bx j) = if i = j then 1 else 0 := bx.inner_eq_ite
  have hby : ∀ i j, g.inner y (byy i) (byy j) = if i = j then 1 else 0 := byy.inner_eq_ite
  rw [scalarTrace_eq_sum g R x (fun i => bx i) hbx, scalarTrace_eq_sum g R y (fun i => byy i) hby,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => huni (bx i) (byy i) ?_ ?_
  · simpa using hbx i i
  · simpa using hby i i

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The frozen Type I roundness conclusion follows from the hypotheses of the obligation and
the spatial uniformity of the Ricci curvature. -/
theorem type_one_roundness_of_uniformity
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
    (huni : ∀ η : ℝ, 0 < η → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ (x y : M)
      (v : TangentSpace I x) (w : TangentSpace I y), (g t).inner x v v = 1 →
        (g t).inner y w w = 1 →
          LinearMap.trace ℝ E (((R t x).flip v).flip v) ≤
            (1 + η) * LinearMap.trace ℝ E (((R t y).flip w).flip w)) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Ico 0 T, ∀ t ∈ Ico t₀ T, ∀ x (u v : TangentSpace I x),
      |4 * (T - t) * (g t).inner x (R t x u v v) u -
        ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
        ε * ((g t).inner x u u * (g t).inner x v v) := by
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
  have hcont : ContinuousOn (fun p : ℝ × M => S p.1 p.2) (Ico 0 T ×ˢ univ) :=
    (F.scalar_smooth hT).continuousOn
  have hdim0 : 0 < Module.finrank ℝ E := by rw [hdim]; norm_num
  have hSpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < S t x := fun t ht x =>
    scalarTrace_pos (g t) (R t) hdim0 (hpos t ht) x
  have hSmin : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, S t x ≤ S t y) →
      ∃ d, HasDerivWithinAt (fun s => S s x) d (Ico 0 T) t ∧ (2 / 3 : ℝ) * S t x ^ 2 ≤ d :=
    fun t ht x hx => F.scalar_minimum hT hdim hev ht x hx
  have hSblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, S t x ≤ B :=
    scalarTrace_unbounded g R hdim hκ hpos hlow hblow
  have hSratio : ∀ η : ℝ, 0 < η → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x y,
      S t x ≤ (1 + η) * S t y := by
    intro η hη
    obtain ⟨a, ha, h⟩ := huni η hη
    exact ⟨a, ha, fun t ht x y =>
      scalarTrace_ratio_of_uniform (g t) (R t) (1 + η) x y (h t ht x y)⟩
  -- uniform divergence of the scalar curvature
  have hlarge : ∀ B : ℝ, ∃ b ∈ Ico 0 T, ∀ t ∈ Ico b T, ∀ x, B ≤ S t x := by
    obtain ⟨a₁, ha₁, hcomp⟩ := hSratio 1 one_pos
    exact scalar_uniform_blowup_of_comparison S (show (0 : ℝ) < 1 + 1 by norm_num) ha₁ hcont
      (fun t ht x hx => by
        obtain ⟨d, hd, hdc⟩ := hSmin t ht x hx
        exact ⟨d, hd, (mul_nonneg (by norm_num) (sq_nonneg _)).trans hdc⟩) hSblow hcomp
  -- the evolution inequality at spatial maxima
  have hSmax : ∀ η : ℝ, 0 < η → ∃ a ∈ Ico 0 T, ∀ t ∈ Ioo a T, ∀ x, (∀ y, S t y ≤ S t x) →
      ∃ d, HasDerivWithinAt (fun s => S s x) d (Ico 0 T) t ∧
        d ≤ ((2 / 3 : ℝ) + η) * S t x ^ 2 := by
    intro η hη
    set η' := min 1 (κ ^ 2 * η / 2) with hη'def
    have hη' : 0 < η' := lt_min one_pos (by positivity)
    have hη'1 : η' ≤ 1 := min_le_left _ _
    have hη'2 : η' ≤ κ ^ 2 * η / 2 := min_le_right _ _
    obtain ⟨B, hB, hthr⟩ := pinching_threshold C δ η' hδ hη'
    obtain ⟨b, hb, hbig⟩ := hlarge (3 * B / κ)
    refine ⟨b, hb, ?_⟩
    intro t ht x hx
    have ht0 : t ∈ Ico 0 T := ⟨hb.1.trans ht.1.le, ht.2⟩
    have htI : t ∈ Ioo 0 T := ⟨lt_of_le_of_lt hb.1 ht.1, ht.2⟩
    have hSx : 3 * B / κ ≤ S t x := hbig t ⟨ht.1.le, ht.2⟩ x
    set ρ := η' * S t x / (3 * κ) with hρdef
    have hρ : ∀ v w : TangentSpace I x, (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤ ρ := by
      intro v w hv hw
      have hcmp := scalarTrace_compare_unit (g t) (R t) hdim x (hlow t ht0 x) w hw
      have hqB : B ≤ LinearMap.trace ℝ E (((R t x).flip w).flip w) := by
        have h1 : κ * (3 * B / κ) ≤ κ * S t x := mul_le_mul_of_nonneg_left hSx hκ.le
        rw [mul_div_cancel₀ _ hκ.ne'] at h1
        have h2 := hcmp.2
        change κ * S t x ≤ 3 * _ at h2
        linarith
      have hqS : LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤ S t x / (3 * κ) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := hcmp.1
        change 3 * κ * _ ≤ S t x at h1
        linarith
      calc _ ≤ C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ) :=
            hsub t ht0 x v w hv hw
        _ ≤ η' * LinearMap.trace ℝ E (((R t x).flip w).flip w) := hthr _ hqB
        _ ≤ η' * (S t x / (3 * κ)) := mul_le_mul_of_nonneg_left hqS hη'.le
        _ = ρ := by rw [hρdef]; ring
    obtain ⟨d, hd, hdb⟩ := F.scalar_maximum hT hdim hev htI x hx ρ hρ
    refine ⟨d, hd, hdb.trans ?_⟩
    have hS0 : 0 < S t x := hSpos t ht0 x
    have hρsq : 18 * ρ ^ 2 = 2 * η' ^ 2 / κ ^ 2 * S t x ^ 2 := by
      rw [hρdef]; field_simp; ring
    have hsq : η' ^ 2 ≤ η' := by nlinarith
    have hcoef : 2 * η' ^ 2 / κ ^ 2 ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    change (2 / 3 : ℝ) * S t x ^ 2 + 18 * ρ ^ 2 ≤ ((2 / 3 : ℝ) + η) * S t x ^ 2
    rw [hρsq]
    nlinarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg (S t x))]
  -- the scalar extinction rate, then the unit Ricci rate, then the sectional conclusion
  have hrate := scalar_rate_of_extremal_evolution S (c := 2 / 3) (by norm_num) hcont hSpos
    hSmin hSmax hSblow hSratio
  have hric := ricci_rate_of_scalar_rate g R hdim hκ hδ hpos hlow hsub hrate
  exact type_one_roundness_of_ricci_rate T g c R hdim hg
    (fun t ht => ⟨(hper t ht).1, (hper t ht).2.1, (hper t ht).2.2.1, (hper t ht).2.2.2.1⟩)
    hric

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
