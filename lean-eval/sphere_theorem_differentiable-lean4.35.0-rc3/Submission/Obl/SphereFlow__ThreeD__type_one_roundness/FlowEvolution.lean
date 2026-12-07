import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ScalarGeometry
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.WeightedEvolution

/-! Scalar evolution for a smooth family on `[0, ∞)` with a variable time speed. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The immortal-parameter geometry supplied by a time change of a finite-time flow. -/
structure IciGeometry
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop where
  smooth : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
    (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
    (fun p : ℝ × M => @TotalSpace.mk' M
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ici 0 ×ˢ univ)
  regular : ∀ t, 0 ≤ t → (c t).ContMDiffCovariantDerivative ∞
  torsion : ∀ t, 0 ≤ t → (c t).torsion = 0
  compatible : ∀ t, 0 ≤ t →
    @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk (g t)) (c t)
  curvature : ∀ t, 0 ≤ t → ∀ X Y Z : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
    ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x

variable {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- Polarization converts a scaled quadratic flow equation into its coordinate form. -/
theorem IciGeometry.coordinate_flow
    (F : IciGeometry g c R) (a : ℝ → ℝ)
    (hev : ∀ t, 0 ≤ t → ∀ x (v : TangentSpace I x), ∃ d,
      HasDerivWithinAt (fun s => (g s).inner x v v) d (Ici 0) t ∧
        a t * d = -2 * LinearMap.trace ℝ E (((R t x).flip v).flip v))
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (x₀ : M) :
    ∀ p ∈ dom I x₀, ∀ i j,
      a p.1 * pd (dom I x₀) ((1 : ℝ), (0 : E)) (gco b g x₀ i j) p =
        -(ricci (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀)) i j p +
          ricci (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀)) j i p) := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩ i j
  let x := (extChartAt I x₀).symm y
  have hx : x ∈ (chartAt H x₀).source := mem_source_of_mem_target hy
  let u := frameMap I x₀ x (b i)
  let v := frameMap I x₀ x (b j)
  obtain ⟨d₁, hd₁, he₁⟩ := hev t ht x (u + v)
  obtain ⟨d₂, hd₂, he₂⟩ := hev t ht x u
  obtain ⟨d₃, hd₃, he₃⟩ := hev t ht x v
  have hpol : (fun s => gco b g x₀ i j (s, y)) =
      fun s => ((g s).inner x (u + v) (u + v) -
        (g s).inner x u u - (g s).inner x v v) / 2 := by
    funext s
    change (g s).inner x u v = _
    simp only [map_add, add_apply]
    rw [(g s).symm x v u]
    ring
  have hder : HasDerivWithinAt (fun s => gco b g x₀ i j (s, y))
      ((d₁ - d₂ - d₃) / 2) (Ici 0) t := by
    rw [hpol]
    exact ((hd₁.sub hd₂).sub hd₃).div_const 2
  have hpd := pd_time_hasDerivWithinAt (isOpen_target x₀) ht hy
    ((gco_contDiffOn b g F.smooth x₀ i j).differentiableOn (by simp) _ ⟨ht, hy⟩)
  have heq := (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ hpd hder
  change pd (dom I x₀) ((1 : ℝ), (0 : E)) (gco b g x₀ i j) (t, y) =
    (d₁ - d₂ - d₃) / 2 at heq
  have hscale : a t * ((d₁ - d₂ - d₃) / 2) =
      -(ricInt (R t) x u v + ricInt (R t) x v u) := by
    change a t * d₁ = -2 * ricBil (R t) x (u + v) (u + v) at he₁
    change a t * d₂ = -2 * ricBil (R t) x u u at he₂
    change a t * d₃ = -2 * ricBil (R t) x v v at he₃
    simp only [map_add, LinearMap.add_apply] at he₁
    change a t * ((d₁ - d₂ - d₃) / 2) = -(ricBil (R t) x u v + ricBil (R t) x v u)
    nlinarith
  rw [heq, hscale]
  have hij := ricInt_frame b g F.smooth c R F.regular F.torsion F.compatible F.curvature
    x₀ ht hx i j
  have hji := ricInt_frame b g F.smooth c R F.regular F.torsion F.compatible F.curvature
    x₀ ht hx j i
  have hxy : extChartAt I x₀ x = y := (extChartAt I x₀).right_inv hy
  rw [hxy] at hij hji
  rw [hij, hji]

/-- A time-only function has zero spatial partial derivatives on the chart domain. -/
theorem pd_time_only (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (x₀ : M) (v : E) {t : ℝ} {y : E} (ht : 0 ≤ t)
    (hy : y ∈ (extChartAt I x₀).target) :
    pd (dom I x₀) ((0 : ℝ), v) (fun p : ℝ × E => a p.1) (t, y) = 0 := by
  have hf : ContDiff ℝ ∞ (fun p : ℝ × E => a p.1) := ha.comp contDiff_fst
  change pd (Ici 0 ×ˢ (extChartAt I x₀).target) ((0 : ℝ), v)
    (fun p : ℝ × E => a p.1) (t, y) = 0
  rw [pd_space_eq (isOpen_target x₀) ht hy
    (hf.differentiable (by simp)).differentiableAt.differentiableWithinAt]
  simp

/-- At a scalar minimum, the scaled time derivative is bounded below by `(2/3) S²`. -/
theorem IciGeometry.scalar_minimum
    (F : IciGeometry g c R) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hev : ∀ t, 0 ≤ t → ∀ x (v : TangentSpace I x), ∃ d,
      HasDerivWithinAt (fun s => (g s).inner x v v) d (Ici 0) t ∧
        a t * d = -2 * LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hdim : Module.finrank ℝ E = 3) {t : ℝ} (ht : 0 < t) (x : M)
    (hmin : ∀ y, scalarTrace (g t) (R t) x ≤ scalarTrace (g t) (R t) y) :
    ∃ d, HasDerivAt (fun s => scalarTrace (g s) (R s) x) d t ∧
      (2 / 3 : ℝ) * scalarTrace (g t) (R t) x ^ 2 ≤ a t * d := by
  let b := Module.finBasis ℝ E
  let G := gco b g x
  let D := Dco I b x
  let f := scal D G (invMat G)
  let y₀ := extChartAt I x x
  have hy₀ : y₀ ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hxs : x ∈ (chartAt H x).source := mem_chart_source H x
  have hfs : ContDiffOn ℝ ∞ f (dom I x) := Sco_contDiffOn b g F.smooth x
  have hS (s : ℝ) (hs : 0 ≤ s) {z : M} (hz : z ∈ (chartAt H x).source) :
      scalarTrace (g s) (R s) z = f (s, extChartAt I x z) :=
    Sint_eq b g F.smooth c R F.regular F.torsion F.compatible F.curvature x hs hz
  have hSx : scalarTrace (g t) (R t) x = f (t, y₀) := hS t ht.le hxs
  have hlocal : IsLocalMin (fun y => f (t, y)) y₀ := by
    filter_upwards [(isOpen_target x).mem_nhds hy₀] with y hy
    have hyx := (extChartAt I x).right_inv hy
    have hz := hS t ht.le (mem_source_of_mem_target hy)
    rw [hyx] at hz
    rw [← hSx, ← hz]
    exact hmin _
  have hp : dom I x ∈ 𝓝 (t, y₀) :=
    prod_mem_nhds (Ici_mem_nhds ht) ((isOpen_target x).mem_nhds hy₀)
  have hevolution : a t * pd (dom I x) ((1 : ℝ), (0 : E)) f (t, y₀) =
      lap D G (invMat G) f (t, y₀) + 2 * ricSq D G (invMat G) (t, y₀) :=
    scalar_evolution_at_rescaled (dom I x) (t, y₀) hp b G (fun p => a p.1)
      (gco_contDiffOn b g F.smooth x) (ha.comp contDiff_fst).contDiffOn
      (fun i j p _ => gco_symm b g x i j p) (det_ne_zero_dom b g x)
      (fun i p hp => pd_time_only a ha x (b i) hp.1 hp.2)
      (F.coordinate_flow a hev b x)
  refine ⟨pd (dom I x) ((1 : ℝ), (0 : E)) f (t, y₀), ?_, ?_⟩
  · apply (hasDerivAt_time (isOpen_target x) hfs ht hy₀).congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds ht] with s hs
    exact hS s hs hxs
  · rw [hevolution, hSx]
    have hP : (Matrix.of fun i j => invMat G i j (t, y₀)).PosDef :=
      (gram_posDef_of_mem b g x (p := (t, y₀)) hy₀).inv
    have hzero : ∀ k, D k f (t, y₀) = 0 := fun k =>
      pd_eq_zero_of_isLocalMin (isOpen_target x) hfs ht hy₀ hlocal (b k)
    have hlap : 0 ≤ lap D G (invMat G) f (t, y₀) := by
      rw [lap_apply_point]
      simp only [hzero, mul_zero, Finset.sum_const_zero, sub_zero]
      exact sum_mul_nonneg_of_posDef _ _ hP
        (fun z => hessian_nonneg_of_isLocalMin (isOpen_target x) b hfs ht hy₀ hlocal z)
    have hQ : (Matrix.of fun i j => ricci D G (invMat G) i j (t, y₀)).IsSymm := by
      ext i j
      exact ricci_symm_at (dom I x) (t, y₀) hp b G (gco_contDiffOn b g F.smooth x)
        (fun i j p _ => gco_symm b g x i j p) (det_ne_zero_dom b g x) j i
    have hsq := sq_trace_le _ _ hP hQ
    simp only [Matrix.of_apply, hdim, Nat.cast_ofNat] at hsq
    have hs : f (t, y₀) = ∑ i, ∑ j, invMat G i j (t, y₀) *
        ricci D G (invMat G) i j (t, y₀) := scal_apply_point _
    rw [hs, ricSq_apply_point]
    nlinarith [hsq]

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
