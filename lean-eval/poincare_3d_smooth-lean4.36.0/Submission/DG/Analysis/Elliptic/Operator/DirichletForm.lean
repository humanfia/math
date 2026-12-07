-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Intrinsic/Lp/H1.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/Intrinsic.lean, DifferentialGeometry/Analysis/Elliptic/Operator/DirichletForm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Submission.DG.Analysis.Sobolev.Intrinsic.Lp.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.WithLp
import Submission.DG.Analysis.Integration.L2.Pairing.Defs
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Intrinsic/Lp/H1.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold Topology ContDiff ENNReal NNReal Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace IntrinsicH1Lp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [Module.Finite ℝ E] in
private lemma g_inner_zero_left
    (g : SmoothRiemannianMetric I M) (x : M) (y : TangentSpace I x) :
    g.inner x (0 : TangentSpace I x) y = 0 := by
  rw [map_zero, zero_apply]

omit [Module.Finite ℝ E] in
private lemma g_inner_add_left
    (g : SmoothRiemannianMetric I M) (x : M) (v w y : TangentSpace I x) :
    g.inner x (v + w) y = g.inner x v y + g.inner x w y := by
  rw [map_add (g.inner x), add_apply]

omit [Module.Finite ℝ E] in
private lemma g_inner_add_right
    (g : SmoothRiemannianMetric I M) (x : M) (v w y : TangentSpace I x) :
    g.inner x v (w + y) = g.inner x v w + g.inner x v y := by
  rw [map_add (g.inner x v)]

omit [Module.Finite ℝ E] in
private lemma g_inner_smul_left
    (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ) (v y : TangentSpace I x) :
    g.inner x (c • v) y = c * g.inner x v y := by
  rw [map_smul (g.inner x), smul_apply, smul_eq_mul]

omit [Module.Finite ℝ E] in
private lemma g_inner_neg_left
    (g : SmoothRiemannianMetric I M) (x : M) (v y : TangentSpace I x) :
    g.inner x (-v) y = - g.inner x v y := by
  rw [map_neg, neg_apply]

omit [Module.Finite ℝ E] in
private lemma g_norm_const_smul
    (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ) (v : TangentSpace I x) :
    Real.sqrt (g.inner x (c • v) (c • v)) =
      |c| * Real.sqrt (g.inner x v v) := by
  rw [g_inner_smul_left g x c v (c • v),
    map_smul (g.inner x v), smul_eq_mul]
  rw [show c * (c * g.inner x v v) = c ^ 2 * g.inner x v v from by ring]
  rw [Real.sqrt_mul (sq_nonneg c)]
  rw [Real.sqrt_sq_eq_abs]

omit [Module.Finite ℝ E] in
private lemma g_norm_neg
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    Real.sqrt (g.inner x (-v) (-v)) = Real.sqrt (g.inner x v v) := by
  rw [g_inner_neg_left g x v (-v), map_neg]
  simp

omit [Module.Finite ℝ E] in
private lemma g_norm_triangle
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    Real.sqrt (g.inner x (v + w) (v + w)) ≤
      Real.sqrt (g.inner x v v) + Real.sqrt (g.inner x w w) := by
  set a := g.inner x v v
  set b := g.inner x w w
  set c := g.inner x v w
  have ha_nn : 0 ≤ a := by
    rcases eq_or_ne v 0 with hv0 | hv0
    · simp [a, hv0]
    · exact (g.pos x v hv0).le
  have hb_nn : 0 ≤ b := by
    rcases eq_or_ne w 0 with hw0 | hw0
    · simp [b, hw0]
    · exact (g.pos x w hw0).le
  have hCS_sq : c ^ 2 ≤ a * b := by
    have hquad : ∀ t : ℝ, 0 ≤ t * t * a + 2 * t * c + b := by
      intro t
      have hpos : 0 ≤ g.inner x (t • v + w) (t • v + w) := by
        rcases eq_or_ne (t • v + w) 0 with hz | hnz
        · rw [hz, g_inner_zero_left]
        · exact (g.pos x _ hnz).le
      have h_expand : g.inner x (t • v + w) (t • v + w) =
          t * t * a + 2 * t * c + b := by
        rw [g_inner_add_left g x (t • v) w (t • v + w),
            map_add (g.inner x (t • v)) (t • v) w,
            map_add (g.inner x w) (t • v) w,
            g_inner_smul_left g x t v (t • v),
            g_inner_smul_left g x t v w,
            map_smul (g.inner x v) t v,
            map_smul (g.inner x w) t v]
        simp only [smul_eq_mul]
        have hsymm : g.inner x w v = g.inner x v w := g.symm x w v
        rw [hsymm]; ring
      rw [h_expand] at hpos
      exact hpos
    rcases lt_or_eq_of_le ha_nn with ha_pos | ha_zero
    · have hroot := hquad (-c / a)
      have hsimp : -c / a * (-c / a) * a + 2 * (-c / a) * c + b =
          b - c^2 / a := by field_simp; ring
      rw [hsimp] at hroot
      have hcsa : c ^ 2 / a ≤ b := by linarith
      have h1 : c ^ 2 = a * (c ^ 2 / a) := by field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left hcsa ha_nn
    · have ha_eq : a = 0 := ha_zero.symm
      have hv_zero : v = 0 := by
        by_contra hne
        have hpos : 0 < g.inner x v v := g.pos x v hne
        rw [show g.inner x v v = a from rfl, ha_eq] at hpos
        exact lt_irrefl 0 hpos
      have hc_eq : c = 0 := by
        change g.inner x v w = 0
        rw [hv_zero]
        exact g_inner_zero_left g x w
      rw [hc_eq, ha_eq]; simp
  have hC : |c| ≤ Real.sqrt (a * b) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hCS_sq
  have hsqrt_mul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b :=
    Real.sqrt_mul ha_nn b
  rw [hsqrt_mul] at hC
  have hc_le : c ≤ Real.sqrt a * Real.sqrt b := (le_abs_self c).trans hC
  have h_expand : g.inner x (v + w) (v + w) =
      a + 2 * c + b := by
    rw [g_inner_add_left g x v w (v + w),
      map_add (g.inner x v) v w, map_add (g.inner x w) v w]
    have hsymm : g.inner x w v = g.inner x v w := g.symm x w v
    rw [hsymm]; ring
  rw [h_expand]
  have h_le_sq : a + 2 * c + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have h_sq_expand : (Real.sqrt a + Real.sqrt b) ^ 2 =
        a + 2 * (Real.sqrt a * Real.sqrt b) + b := by
      have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_nn
      have hb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb_nn
      nlinarith [ha_sq, hb_sq]
    rw [h_sq_expand]
    linarith
  have h_nn : 0 ≤ Real.sqrt a + Real.sqrt b :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h_sqrt_le := Real.sqrt_le_sqrt h_le_sq
  rw [show Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) = Real.sqrt a + Real.sqrt b
      from Real.sqrt_sq h_nn] at h_sqrt_le
  exact h_sqrt_le

theorem hasWeakRiemannianGradLp_congr_ae
    [hcompact : CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [hboundaryless : I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u u' : M → ℝ} {G G' : M → E}
    (hu : u =ᵐ[riemannianVolumeMeasure I M g] u')
    (hG : G =ᵐ[riemannianVolumeMeasure I M g] G')
    (h : HasWeakRiemannianGradLp (I := I) (M := M) g u G) :
    HasWeakRiemannianGradLp (I := I) (M := M) g u' G' := by
  let _ := hcompact
  let _ := hboundaryless
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  refine ⟨?_, ?_⟩
  · intro Y
    have hcong : (fun x : M => g.inner x (G' x) (Y x))
        =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => g.inner x (G x) (Y x)) := by
      filter_upwards [hG] with x hx
      rw [hx]
    exact (h.1 Y).congr hcong.symm
  · intro X hX
    have hLHS : (fun x : M => g.inner x (G' x) (X x))
        =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => g.inner x (G x) (X x)) := by
      filter_upwards [hG] with x hx
      rw [hx]
    have hRHS : (fun x : M => u' x * divergenceG (I := I) g X x)
        =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => u x * divergenceG (I := I) g X x) := by
      filter_upwards [hu] with x hx
      rw [hx]
    rw [integral_congr_ae hLHS, integral_congr_ae hRHS]
    exact h.2 X hX

theorem memLp_g_norm_congr_ae
    [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {G G' : M → E} {p : ℝ≥0∞}
    (hG : G =ᵐ[riemannianVolumeMeasure I M g] G')
    (h : MemLp (fun x : M => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g)) :
    MemLp (fun x : M => Real.sqrt (g.inner x (G' x) (G' x))) p
      (riemannianVolumeMeasure I M g) := by
  refine (memLp_congr_ae ?_).mp h
  filter_upwards [hG] with x hx
  rw [hx]

def PairAEMeasurable
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (G : M → E) : Prop :=
  ∀ V : M → E, AEStronglyMeasurable V (riemannianVolumeMeasure I M g) →
    AEStronglyMeasurable (fun x : M => g.inner x (G x) (V x))
      (riemannianVolumeMeasure I M g)

namespace PairAEMeasurable

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

omit [CompactSpace M] in
omit [I.Boundaryless] in
theorem zero (g : SmoothRiemannianMetric I M) :
    PairAEMeasurable (I := I) (M := M) g (fun _ : M => (0 : E)) := by
  intro V _
  have hcongr : (fun x : M =>
      g.inner x ((fun _ : M => (0 : E)) x) (V x)) =
      (fun _ : M => (0 : ℝ)) := by
    funext x
    change g.inner x (0 : TangentSpace I x) (V x) = 0
    exact g_inner_zero_left g x (V x)
  rw [hcongr]
  exact aestronglyMeasurable_const

omit [CompactSpace M] in
omit [I.Boundaryless] in
theorem add {g : SmoothRiemannianMetric I M} {G G' : M → E}
    (hG : PairAEMeasurable (I := I) (M := M) g G)
    (hG' : PairAEMeasurable (I := I) (M := M) g G') :
    PairAEMeasurable (I := I) (M := M) g (fun x => G x + G' x) := by
  intro V hV
  have hcongr : (fun x : M =>
      g.inner x ((fun y : M => G y + G' y) x) (V x)) =
      (fun x : M => g.inner x (G x) (V x) + g.inner x (G' x) (V x)) := by
    funext x
    exact g_inner_add_left g x (G x) (G' x) (V x)
  rw [hcongr]
  exact (hG V hV).add (hG' V hV)

omit [CompactSpace M] in
omit [I.Boundaryless] in
theorem const_smul {g : SmoothRiemannianMetric I M} {G : M → E} (c : ℝ)
    (hG : PairAEMeasurable (I := I) (M := M) g G) :
    PairAEMeasurable (I := I) (M := M) g (fun x => c • G x) := by
  intro V hV
  have hcongr : (fun x : M =>
      g.inner x ((fun y : M => c • G y) x) (V x)) =
      (fun x : M => c * g.inner x (G x) (V x)) := by
    funext x
    exact g_inner_smul_left g x c (G x) (V x)
  rw [hcongr]
  exact (hG V hV).const_mul c

omit [CompactSpace M] [I.Boundaryless] in
theorem neg {g : SmoothRiemannianMetric I M} {G : M → E}
    (hG : PairAEMeasurable (I := I) (M := M) g G) :
    PairAEMeasurable (I := I) (M := M) g (fun x => -G x) := by
  have h := const_smul (I := I) (M := M) (-1 : ℝ) hG
  have heq : (fun x : M => (-1 : ℝ) • G x) = (fun x : M => -G x) := by
    funext x; rw [neg_one_smul]
  rw [heq] at h
  exact h

omit [CompactSpace M] in
omit [I.Boundaryless] in
theorem congr_ae {g : SmoothRiemannianMetric I M} {G G' : M → E}
    (hG : G =ᵐ[riemannianVolumeMeasure I M g] G')
    (h : PairAEMeasurable (I := I) (M := M) g G) :
    PairAEMeasurable (I := I) (M := M) g G' := by
  intro V hV
  have hcong : (fun x : M => g.inner x (G' x) (V x))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => g.inner x (G x) (V x)) := by
    filter_upwards [hG] with x hx
    rw [hx]
  exact (h V hV).congr hcong.symm

end PairAEMeasurable

def MemH1Lp [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    Prop :=
  ∃ G : Lp E 2 (riemannianVolumeMeasure I M g),
    HasWeakRiemannianGradLp (I := I) (M := M) g
      (fun x : M => (u : M → ℝ) x) (fun x : M => (G : M → E) x) ∧
    MemLp (fun x : M => Real.sqrt (g.inner x ((G : M → E) x) ((G : M → E) x))) 2
      (riemannianVolumeMeasure I M g) ∧
    PairAEMeasurable (I := I) (M := M) g (fun x : M => (G : M → E) x)

namespace MemH1Lp

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

theorem zero (g : SmoothRiemannianMetric I M) :
    MemH1Lp (I := I) (M := M) g (0 : Lp ℝ 2 (riemannianVolumeMeasure I M g)) := by
  refine ⟨(0 : Lp E 2 (riemannianVolumeMeasure I M g)), ?_, ?_, ?_⟩
  · have h0u : (fun x : M => ((0 : Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : ℝ)) := by
      have h := Lp.coeFn_zero (E := ℝ) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))
      filter_upwards [h] with x hx
      exact hx
    have h0G : (fun x : M => ((0 : Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : E)) := by
      have h := Lp.coeFn_zero (E := E) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))
      filter_upwards [h] with x hx
      exact hx
    exact hasWeakRiemannianGradLp_congr_ae (I := I) (M := M) (g := g)
      h0u.symm h0G.symm (HasWeakRiemannianGradLp.zero (I := I) (M := M) g)
  · have h0G : (fun x : M => ((0 : Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : E)) := by
      have h := Lp.coeFn_zero (E := E) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))
      filter_upwards [h] with x hx
      exact hx
    refine memLp_g_norm_congr_ae (I := I) (M := M) (g := g) (p := 2) h0G.symm ?_
    have hcongr : (fun x : M => Real.sqrt
          (g.inner x ((fun _ : M => (0 : E)) x) ((fun _ : M => (0 : E)) x))) =
        (fun _ : M => (0 : ℝ)) := by
      funext x
      change Real.sqrt (g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x)) = 0
      rw [g_inner_zero_left g x (0 : TangentSpace I x)]
      exact Real.sqrt_zero
    rw [hcongr]
    exact MemLp.zero
  · have h0G : (fun x : M => ((0 : Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : E)) := by
      have h := Lp.coeFn_zero (E := E) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))
      filter_upwards [h] with x hx
      exact hx
    exact PairAEMeasurable.congr_ae (I := I) (M := M) (g := g) h0G.symm
      (PairAEMeasurable.zero (I := I) (M := M) g)

theorem const_smul (g : SmoothRiemannianMetric I M) (c : ℝ)
    {u : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hu : MemH1Lp (I := I) (M := M) g u) :
    MemH1Lp (I := I) (M := M) g (c • u) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  obtain ⟨G, hG_weak, hG_p, hG_pair⟩ := hu
  refine ⟨c • G, ?_, ?_, ?_⟩
  · have h_smul_G : (fun x : M => ((c • G : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c • (G : M → E) x) := by
      filter_upwards [Lp.coeFn_smul c G] with x hx
      exact hx
    have h_smul_u : (fun x : M => ((c • u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
          M → ℝ) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c * (u : M → ℝ) x) := by
      filter_upwards [Lp.coeFn_smul c u] with x hx
      simpa using hx
    have h_smul : HasWeakRiemannianGradLp (I := I) (M := M) g
        (fun x : M => c * (u : M → ℝ) x) (fun x : M => c • (G : M → E) x) :=
      HasWeakRiemannianGradLp.const_smul (I := I) (M := M) (p := 2) (by norm_num) c
        hG_weak (Lp.memLp u)
    exact hasWeakRiemannianGradLp_congr_ae (I := I) (M := M) (g := g)
      h_smul_u.symm h_smul_G.symm h_smul
  · have h_smul_G : (fun x : M => ((c • G : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c • (G : M → E) x) := by
      filter_upwards [Lp.coeFn_smul c G] with x hx
      exact hx
    refine memLp_g_norm_congr_ae (I := I) (M := M) (g := g) (p := 2) h_smul_G.symm ?_
    have hcongr : (fun x : M => Real.sqrt
        (g.inner x ((fun y : M => c • (G : M → E) y) x)
          ((fun y : M => c • (G : M → E) y) x))) =
        (fun x : M => |c| * Real.sqrt (g.inner x ((G : M → E) x) ((G : M → E) x))) := by
      funext x
      exact g_norm_const_smul g x c ((G : M → E) x)
    rw [hcongr]
    exact hG_p.const_mul (|c|)
  · have h_smul_G : (fun x : M => ((c • G : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c • (G : M → E) x) := by
      filter_upwards [Lp.coeFn_smul c G] with x hx
      exact hx
    exact PairAEMeasurable.congr_ae (I := I) (M := M) (g := g) h_smul_G.symm
      (PairAEMeasurable.const_smul (I := I) (M := M) c hG_pair)

theorem neg (g : SmoothRiemannianMetric I M)
    {u : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hu : MemH1Lp (I := I) (M := M) g u) :
    MemH1Lp (I := I) (M := M) g (-u) := by
  have h := const_smul (I := I) (M := M) g (-1 : ℝ) hu
  have h_eq : ((-1 : ℝ) • u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) = -u := by
    rw [neg_one_smul]
  rw [h_eq] at h
  exact h

end MemH1Lp

namespace MemH1Lp

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

theorem add (g : SmoothRiemannianMetric I M)
    {u v : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hu : MemH1Lp (I := I) (M := M) g u)
    (hv : MemH1Lp (I := I) (M := M) g v) :
    MemH1Lp (I := I) (M := M) g (u + v) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  obtain ⟨G, hG_weak, hG_p, hG_pair⟩ := hu
  obtain ⟨G', hG'_weak, hG'_p, hG'_pair⟩ := hv
  refine ⟨G + G', ?_, ?_, ?_⟩
  · have h_sum_G : (fun x : M => ((G + G' : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => (G : M → E) x + (G' : M → E) x) := by
      filter_upwards [Lp.coeFn_add G G'] with x hx
      exact hx
    have h_sum_u : (fun x : M => ((u + v : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
          M → ℝ) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => (u : M → ℝ) x + (v : M → ℝ) x) := by
      filter_upwards [Lp.coeFn_add u v] with x hx
      exact hx
    have h_add : HasWeakRiemannianGradLp (I := I) (M := M) g
        (fun x : M => (u : M → ℝ) x + (v : M → ℝ) x)
        (fun x : M => (G : M → E) x + (G' : M → E) x) :=
      HasWeakRiemannianGradLp.add (I := I) (M := M) (p := 2) (by norm_num)
        hG_weak hG'_weak (Lp.memLp u) (Lp.memLp v) hG_p hG'_p
    exact hasWeakRiemannianGradLp_congr_ae (I := I) (M := M) (g := g)
      h_sum_u.symm h_sum_G.symm h_add
  · have h_sum_G : (fun x : M => ((G + G' : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => (G : M → E) x + (G' : M → E) x) := by
      filter_upwards [Lp.coeFn_add G G'] with x hx
      exact hx
    refine memLp_g_norm_congr_ae (I := I) (M := M) (g := g) (p := 2) h_sum_G.symm ?_
    have hAESM : AEStronglyMeasurable
        (fun x : M => Real.sqrt
          (g.inner x ((fun y : M => (G : M → E) y + (G' : M → E) y) x)
            ((fun y : M => (G : M → E) y + (G' : M → E) y) x)))
        (riemannianVolumeMeasure I M g) := by
      have hGG : AEStronglyMeasurable
          (fun x : M => g.inner x ((G : M → E) x) ((G : M → E) x))
          (riemannianVolumeMeasure I M g) :=
        hG_pair (fun x : M => (G : M → E) x) (Lp.aestronglyMeasurable G)
      have hGG' : AEStronglyMeasurable
          (fun x : M => g.inner x ((G : M → E) x) ((G' : M → E) x))
          (riemannianVolumeMeasure I M g) :=
        hG_pair (fun x : M => (G' : M → E) x) (Lp.aestronglyMeasurable G')
      have hG'G' : AEStronglyMeasurable
          (fun x : M => g.inner x ((G' : M → E) x) ((G' : M → E) x))
          (riemannianVolumeMeasure I M g) :=
        hG'_pair (fun x : M => (G' : M → E) x) (Lp.aestronglyMeasurable G')
      have hsum_aem : AEStronglyMeasurable
          (fun x : M => g.inner x ((G : M → E) x + (G' : M → E) x)
            ((G : M → E) x + (G' : M → E) x))
          (riemannianVolumeMeasure I M g) := by
        have hpt : ∀ x : M,
            g.inner x ((G : M → E) x + (G' : M → E) x)
              ((G : M → E) x + (G' : M → E) x) =
            g.inner x ((G : M → E) x) ((G : M → E) x) +
              (g.inner x ((G : M → E) x) ((G' : M → E) x) +
              (g.inner x ((G' : M → E) x) ((G : M → E) x) +
              g.inner x ((G' : M → E) x) ((G' : M → E) x))) := by
          intro x
          calc g.inner x ((G : M → E) x + (G' : M → E) x)
                ((G : M → E) x + (G' : M → E) x)
              = g.inner x ((G : M → E) x) ((G : M → E) x + (G' : M → E) x) +
                g.inner x ((G' : M → E) x) ((G : M → E) x + (G' : M → E) x) :=
                g_inner_add_left g x ((G : M → E) x) ((G' : M → E) x)
                  ((G : M → E) x + (G' : M → E) x)
            _ = (g.inner x ((G : M → E) x) ((G : M → E) x) +
                  g.inner x ((G : M → E) x) ((G' : M → E) x)) +
                (g.inner x ((G' : M → E) x) ((G : M → E) x) +
                  g.inner x ((G' : M → E) x) ((G' : M → E) x)) := by
                congr 1
                · exact g_inner_add_right g x ((G : M → E) x)
                    ((G : M → E) x) ((G' : M → E) x)
                · exact g_inner_add_right g x ((G' : M → E) x)
                    ((G : M → E) x) ((G' : M → E) x)
            _ = g.inner x ((G : M → E) x) ((G : M → E) x) +
                  (g.inner x ((G : M → E) x) ((G' : M → E) x) +
                  (g.inner x ((G' : M → E) x) ((G : M → E) x) +
                  g.inner x ((G' : M → E) x) ((G' : M → E) x))) := by ring
        have hcong : (fun x : M => g.inner x ((G : M → E) x + (G' : M → E) x)
              ((G : M → E) x + (G' : M → E) x)) =
            (fun x : M => g.inner x ((G : M → E) x) ((G : M → E) x) +
              (g.inner x ((G : M → E) x) ((G' : M → E) x) +
              (g.inner x ((G' : M → E) x) ((G : M → E) x) +
              g.inner x ((G' : M → E) x) ((G' : M → E) x)))) := by
          funext x; exact hpt x
        rw [hcong]
        have hG'G : AEStronglyMeasurable
            (fun x : M => g.inner x ((G' : M → E) x) ((G : M → E) x))
            (riemannianVolumeMeasure I M g) := by
          have hcong2 : (fun x : M => g.inner x ((G' : M → E) x) ((G : M → E) x)) =
              (fun x : M => g.inner x ((G : M → E) x) ((G' : M → E) x)) := by
            funext x
            exact g.symm x ((G' : M → E) x) ((G : M → E) x)
          rw [hcong2]
          exact hGG'
        exact hGG.add (hGG'.add (hG'G.add hG'G'))
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hsum_aem
    refine MemLp.of_le (g := fun x : M =>
        Real.sqrt (g.inner x ((G : M → E) x) ((G : M → E) x)) +
          Real.sqrt (g.inner x ((G' : M → E) x) ((G' : M → E) x)))
      (hG_p.add hG'_p) hAESM ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    have htri := g_norm_triangle (I := I) (M := M) g x
      ((G : M → E) x) ((G' : M → E) x)
    have hLHS_nn : 0 ≤ Real.sqrt
        (g.inner x ((fun y : M => (G : M → E) y + (G' : M → E) y) x)
          ((fun y : M => (G : M → E) y + (G' : M → E) y) x)) :=
      Real.sqrt_nonneg _
    have hRHS_nn : 0 ≤ Real.sqrt (g.inner x ((G : M → E) x) ((G : M → E) x)) +
        Real.sqrt (g.inner x ((G' : M → E) x) ((G' : M → E) x)) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs (Real.sqrt _),
      Real.norm_eq_abs (Real.sqrt _ + Real.sqrt _),
      abs_of_nonneg hLHS_nn, abs_of_nonneg hRHS_nn]
    exact htri
  · have h_sum_G : (fun x : M => ((G + G' : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => (G : M → E) x + (G' : M → E) x) := by
      filter_upwards [Lp.coeFn_add G G'] with x hx
      exact hx
    have hsum_pair : PairAEMeasurable (I := I) (M := M) g
        (fun x : M => (G : M → E) x + (G' : M → E) x) :=
      PairAEMeasurable.add (I := I) (M := M) (g := g) hG_pair hG'_pair
    exact PairAEMeasurable.congr_ae (I := I) (M := M) (g := g) h_sum_G.symm hsum_pair

theorem sub (g : SmoothRiemannianMetric I M)
    {u v : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hu : MemH1Lp (I := I) (M := M) g u)
    (hv : MemH1Lp (I := I) (M := M) g v) :
    MemH1Lp (I := I) (M := M) g (u - v) := by
  have h := add (I := I) (M := M) g hu (neg (I := I) (M := M) g hv)
  rw [show (u + -v : Lp ℝ 2 (riemannianVolumeMeasure I M g)) = u - v from by
    rw [sub_eq_add_neg]] at h
  exact h

end MemH1Lp

end IntrinsicH1Lp
end Sobolev
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Intrinsic/Lp/H1.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/Intrinsic.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold Topology ContDiff ENNReal NNReal Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Analysis.Sobolev.IntrinsicH1Lp

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [Module.Finite ℝ E] in
private lemma g_inner_zero_left
    (g : SmoothRiemannianMetric I M) (x : M) (y : TangentSpace I x) :
    g.inner x (0 : TangentSpace I x) y = 0 := by
  rw [map_zero, zero_apply]

omit [Module.Finite ℝ E] in
private lemma g_inner_zero_right
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    g.inner x v (0 : TangentSpace I x) = 0 := by
  rw [ContinuousLinearMap.map_zero]

omit [Module.Finite ℝ E] in
private lemma g_inner_add_left
    (g : SmoothRiemannianMetric I M) (x : M) (v w y : TangentSpace I x) :
    g.inner x (v + w) y = g.inner x v y + g.inner x w y := by
  rw [map_add (g.inner x), add_apply]

omit [Module.Finite ℝ E] in
private lemma g_inner_add_right
    (g : SmoothRiemannianMetric I M) (x : M) (v y w : TangentSpace I x) :
    g.inner x v (y + w) = g.inner x v y + g.inner x v w :=
  ContinuousLinearMap.map_add (g.inner x v) y w

omit [Module.Finite ℝ E] in
private lemma g_inner_smul_left
    (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ) (v y : TangentSpace I x) :
    g.inner x (c • v) y = c * g.inner x v y := by
  rw [map_smul (g.inner x), smul_apply, smul_eq_mul]

omit [Module.Finite ℝ E] in
private lemma g_inner_smul_right
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) (c : ℝ)
    (y : TangentSpace I x) :
    g.inner x v (c • y) = c * g.inner x v y := by
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]

omit [Module.Finite ℝ E] in
private lemma g_inner_add_diag
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    g.inner x (v + w) (v + w) =
      g.inner x v v + 2 * g.inner x v w + g.inner x w w := by
  rw [g_inner_add_left g x v w (v + w),
    g_inner_add_right g x v v w, g_inner_add_right g x w v w]
  have hsymm : g.inner x w v = g.inner x v w := g.symm x w v
  rw [hsymm]; ring

omit [Module.Finite ℝ E] in
private lemma g_norm_triangle
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    Real.sqrt (g.inner x (v + w) (v + w)) ≤
      Real.sqrt (g.inner x v v) + Real.sqrt (g.inner x w w) := by
  set a := g.inner x v v
  set b := g.inner x w w
  set c := g.inner x v w
  have ha_nn : 0 ≤ a := by
    rcases eq_or_ne v 0 with hv0 | hv0
    · simp [a, hv0]
    · exact (g.pos x v hv0).le
  have hb_nn : 0 ≤ b := by
    rcases eq_or_ne w 0 with hw0 | hw0
    · simp [b, hw0]
    · exact (g.pos x w hw0).le
  have hCS_sq : c ^ 2 ≤ a * b := by
    have hquad : ∀ t : ℝ, 0 ≤ t * t * a + 2 * t * c + b := by
      intro t
      have hpos : 0 ≤ g.inner x (t • v + w) (t • v + w) := by
        rcases eq_or_ne (t • v + w) 0 with hz | hnz
        · rw [hz]; exact le_of_eq (g_inner_zero_left g x _).symm
        · exact (g.pos x _ hnz).le
      have h_expand : g.inner x (t • v + w) (t • v + w) =
          t * t * a + 2 * t * c + b := by
        rw [g_inner_add_left g x (t • v) w (t • v + w),
            g_inner_add_right g x (t • v) (t • v) w,
            g_inner_add_right g x w (t • v) w,
            g_inner_smul_left g x t v (t • v),
            g_inner_smul_left g x t v w,
            g_inner_smul_right g x v t v,
            g_inner_smul_right g x w t v]
        have hsymm : g.inner x w v = g.inner x v w := g.symm x w v
        rw [hsymm]; ring
      rw [h_expand] at hpos
      exact hpos
    rcases lt_or_eq_of_le ha_nn with ha_pos | ha_zero
    · have hroot := hquad (-c / a)
      have hsimp : -c / a * (-c / a) * a + 2 * (-c / a) * c + b = b - c^2 / a := by
        field_simp; ring
      rw [hsimp] at hroot
      have hcsa : c ^ 2 / a ≤ b := by linarith
      have h1 : c ^ 2 = a * (c ^ 2 / a) := by field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left hcsa ha_nn
    · have ha_eq : a = 0 := ha_zero.symm
      have hv_zero : v = 0 := by
        by_contra hne
        have hpos : 0 < g.inner x v v := g.pos x v hne
        rw [show g.inner x v v = a from rfl, ha_eq] at hpos
        exact lt_irrefl 0 hpos
      have hc_eq : c = 0 := by
        change g.inner x v w = 0
        rw [hv_zero]; exact g_inner_zero_left g x w
      rw [hc_eq, ha_eq]; simp
  have hsqrt_mul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b :=
    Real.sqrt_mul ha_nn b
  have hC : |c| ≤ Real.sqrt a * Real.sqrt b := by
    rw [← Real.sqrt_sq_eq_abs, ← hsqrt_mul]
    exact Real.sqrt_le_sqrt hCS_sq
  have hc_le : c ≤ Real.sqrt a * Real.sqrt b := (le_abs_self c).trans hC
  have h_expand : g.inner x (v + w) (v + w) = a + 2 * c + b :=
    g_inner_add_diag g x v w
  rw [h_expand]
  have h_le_sq : a + 2 * c + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have h_sq_expand : (Real.sqrt a + Real.sqrt b) ^ 2 =
        a + 2 * (Real.sqrt a * Real.sqrt b) + b := by
      have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_nn
      have hb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb_nn
      nlinarith [ha_sq, hb_sq]
    rw [h_sq_expand]; linarith
  have h_nn : 0 ≤ Real.sqrt a + Real.sqrt b :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h_sqrt_le := Real.sqrt_le_sqrt h_le_sq
  rw [show Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) = Real.sqrt a + Real.sqrt b
      from Real.sqrt_sq h_nn] at h_sqrt_le
  exact h_sqrt_le

omit [Module.Finite ℝ E] in
private lemma g_norm_const_smul
    (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ) (v : TangentSpace I x) :
    Real.sqrt (g.inner x (c • v) (c • v)) =
      |c| * Real.sqrt (g.inner x v v) := by
  rw [g_inner_smul_left g x c v (c • v), g_inner_smul_right g x v c v]
  rw [show c * (c * g.inner x v v) = c ^ 2 * g.inner x v v from by ring]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

abbrev H1Bundle [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) : Type _ :=
  WithLp 2 ((Lp ℝ 2 (riemannianVolumeMeasure I M g)) ×
    (Lp E 2 (riemannianVolumeMeasure I M g)))

def IsH1Pair [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (G : Lp E 2 (riemannianVolumeMeasure I M g)) : Prop :=
  HasWeakRiemannianGradLp (I := I) (M := M) g
    (fun x : M => (u : M → ℝ) x) (fun x : M => (G : M → E) x) ∧
  MemLp (fun x : M => Real.sqrt (g.inner x ((G : M → E) x) ((G : M → E) x))) 2
    (riemannianVolumeMeasure I M g) ∧
  PairAEMeasurable (I := I) (M := M) g (fun x : M => (G : M → E) x)

namespace IsH1Pair

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

theorem zero (g : SmoothRiemannianMetric I M) :
    IsH1Pair (I := I) (M := M) g
      (0 : Lp ℝ 2 (riemannianVolumeMeasure I M g))
      (0 : Lp E 2 (riemannianVolumeMeasure I M g)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0u : (fun x : M => ((0 : Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : ℝ)) := by
      have h := Lp.coeFn_zero (E := ℝ) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))
      filter_upwards [h] with x hx
      exact hx
    have h0G : (fun x : M => ((0 : Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : E)) := by
      have h := Lp.coeFn_zero (E := E) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))
      filter_upwards [h] with x hx
      exact hx
    exact hasWeakRiemannianGradLp_congr_ae (I := I) (M := M) (g := g)
      h0u.symm h0G.symm (HasWeakRiemannianGradLp.zero (I := I) (M := M) g)
  · have h0G : (fun x : M => ((0 : Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : E)) := by
      have h := Lp.coeFn_zero (E := E) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))
      filter_upwards [h] with x hx
      exact hx
    refine memLp_g_norm_congr_ae (I := I) (M := M) (g := g) (p := 2) h0G.symm ?_
    have hcongr : (fun x : M => Real.sqrt
          (g.inner x ((fun _ : M => (0 : E)) x) ((fun _ : M => (0 : E)) x))) =
        (fun _ : M => (0 : ℝ)) := by
      funext x
      change Real.sqrt (g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x)) = 0
      have hg0 : g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x) = 0 := by
        simp
      rw [hg0]; exact Real.sqrt_zero
    rw [hcongr]
    exact MemLp.zero
  · have h0G : (fun x : M => ((0 : Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : E)) := by
      have h := Lp.coeFn_zero (E := E) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))
      filter_upwards [h] with x hx
      exact hx
    exact PairAEMeasurable.congr_ae (I := I) (M := M) (g := g) h0G.symm
      (PairAEMeasurable.zero (I := I) (M := M) g)

theorem add (g : SmoothRiemannianMetric I M)
    {u v : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    {G G' : Lp E 2 (riemannianVolumeMeasure I M g)}
    (hu : IsH1Pair (I := I) (M := M) g u G)
    (hv : IsH1Pair (I := I) (M := M) g v G') :
    IsH1Pair (I := I) (M := M) g (u + v) (G + G') := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  obtain ⟨hG_weak, hG_p, hG_pair⟩ := hu
  obtain ⟨hG'_weak, hG'_p, hG'_pair⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · have h_sum_G : (fun x : M => ((G + G' : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => (G : M → E) x + (G' : M → E) x) := by
      filter_upwards [Lp.coeFn_add G G'] with x hx; exact hx
    have h_sum_u : (fun x : M => ((u + v : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
          M → ℝ) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => (u : M → ℝ) x + (v : M → ℝ) x) := by
      filter_upwards [Lp.coeFn_add u v] with x hx; exact hx
    have h_add : HasWeakRiemannianGradLp (I := I) (M := M) g
        (fun x : M => (u : M → ℝ) x + (v : M → ℝ) x)
        (fun x : M => (G : M → E) x + (G' : M → E) x) :=
      HasWeakRiemannianGradLp.add (I := I) (M := M) (p := 2) (by norm_num)
        hG_weak hG'_weak (Lp.memLp u) (Lp.memLp v) hG_p hG'_p
    exact hasWeakRiemannianGradLp_congr_ae (I := I) (M := M) (g := g)
      h_sum_u.symm h_sum_G.symm h_add
  · have h_sum_G : (fun x : M => ((G + G' : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => (G : M → E) x + (G' : M → E) x) := by
      filter_upwards [Lp.coeFn_add G G'] with x hx; exact hx
    refine memLp_g_norm_congr_ae (I := I) (M := M) (g := g) (p := 2) h_sum_G.symm ?_
    have hAESM : AEStronglyMeasurable
        (fun x : M => Real.sqrt
          (g.inner x ((fun y : M => (G : M → E) y + (G' : M → E) y) x)
            ((fun y : M => (G : M → E) y + (G' : M → E) y) x)))
        (riemannianVolumeMeasure I M g) := by
      have hGG : AEStronglyMeasurable
          (fun x : M => g.inner x ((G : M → E) x) ((G : M → E) x))
          (riemannianVolumeMeasure I M g) :=
        hG_pair (fun x : M => (G : M → E) x) (Lp.aestronglyMeasurable G)
      have hGG' : AEStronglyMeasurable
          (fun x : M => g.inner x ((G : M → E) x) ((G' : M → E) x))
          (riemannianVolumeMeasure I M g) :=
        hG_pair (fun x : M => (G' : M → E) x) (Lp.aestronglyMeasurable G')
      have hG'G' : AEStronglyMeasurable
          (fun x : M => g.inner x ((G' : M → E) x) ((G' : M → E) x))
          (riemannianVolumeMeasure I M g) :=
        hG'_pair (fun x : M => (G' : M → E) x) (Lp.aestronglyMeasurable G')
      have hG'G : AEStronglyMeasurable
          (fun x : M => g.inner x ((G' : M → E) x) ((G : M → E) x))
          (riemannianVolumeMeasure I M g) := by
        have hcong2 : (fun x : M => g.inner x ((G' : M → E) x) ((G : M → E) x)) =
            (fun x : M => g.inner x ((G : M → E) x) ((G' : M → E) x)) := by
          funext x
          exact g.symm x ((G' : M → E) x) ((G : M → E) x)
        rw [hcong2]; exact hGG'
      have hsum_aem : AEStronglyMeasurable
          (fun x : M => g.inner x ((G : M → E) x + (G' : M → E) x)
            ((G : M → E) x + (G' : M → E) x))
          (riemannianVolumeMeasure I M g) := by
        have hpt : ∀ x : M,
            g.inner x ((G : M → E) x + (G' : M → E) x)
              ((G : M → E) x + (G' : M → E) x) =
            g.inner x ((G : M → E) x) ((G : M → E) x) +
              (g.inner x ((G : M → E) x) ((G' : M → E) x) +
              (g.inner x ((G' : M → E) x) ((G : M → E) x) +
              g.inner x ((G' : M → E) x) ((G' : M → E) x))) := by
          intro x
          calc g.inner x ((G : M → E) x + (G' : M → E) x)
                  ((G : M → E) x + (G' : M → E) x)
              = g.inner x ((G : M → E) x) ((G : M → E) x + (G' : M → E) x) +
                g.inner x ((G' : M → E) x) ((G : M → E) x + (G' : M → E) x) :=
                g_inner_add_left g x ((G : M → E) x) ((G' : M → E) x)
                  ((G : M → E) x + (G' : M → E) x)
            _ = (g.inner x ((G : M → E) x) ((G : M → E) x) +
                  g.inner x ((G : M → E) x) ((G' : M → E) x)) +
                (g.inner x ((G' : M → E) x) ((G : M → E) x) +
                  g.inner x ((G' : M → E) x) ((G' : M → E) x)) := by
                congr 1
                · exact g_inner_add_right g x ((G : M → E) x)
                    ((G : M → E) x) ((G' : M → E) x)
                · exact g_inner_add_right g x ((G' : M → E) x)
                    ((G : M → E) x) ((G' : M → E) x)
            _ = g.inner x ((G : M → E) x) ((G : M → E) x) +
                  (g.inner x ((G : M → E) x) ((G' : M → E) x) +
                  (g.inner x ((G' : M → E) x) ((G : M → E) x) +
                  g.inner x ((G' : M → E) x) ((G' : M → E) x))) := by ring
        have hcong : (fun x : M => g.inner x ((G : M → E) x + (G' : M → E) x)
              ((G : M → E) x + (G' : M → E) x)) =
            (fun x : M => g.inner x ((G : M → E) x) ((G : M → E) x) +
              (g.inner x ((G : M → E) x) ((G' : M → E) x) +
              (g.inner x ((G' : M → E) x) ((G : M → E) x) +
              g.inner x ((G' : M → E) x) ((G' : M → E) x)))) := by
          funext x; exact hpt x
        rw [hcong]
        exact hGG.add (hGG'.add (hG'G.add hG'G'))
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hsum_aem
    refine MemLp.of_le (g := fun x : M =>
        Real.sqrt (g.inner x ((G : M → E) x) ((G : M → E) x)) +
          Real.sqrt (g.inner x ((G' : M → E) x) ((G' : M → E) x)))
      (hG_p.add hG'_p) hAESM ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    have h_tri := g_norm_triangle (I := I) (M := M) g x
      ((G : M → E) x) ((G' : M → E) x)
    have hLHS_nn : 0 ≤ Real.sqrt
        (g.inner x ((fun y : M => (G : M → E) y + (G' : M → E) y) x)
          ((fun y : M => (G : M → E) y + (G' : M → E) y) x)) :=
      Real.sqrt_nonneg _
    have hRHS_nn : 0 ≤ Real.sqrt (g.inner x ((G : M → E) x) ((G : M → E) x)) +
        Real.sqrt (g.inner x ((G' : M → E) x) ((G' : M → E) x)) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs (Real.sqrt _),
      Real.norm_eq_abs (Real.sqrt _ + Real.sqrt _),
      abs_of_nonneg hLHS_nn, abs_of_nonneg hRHS_nn]
    exact h_tri
  · have h_sum_G : (fun x : M => ((G + G' : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => (G : M → E) x + (G' : M → E) x) := by
      filter_upwards [Lp.coeFn_add G G'] with x hx; exact hx
    have hsum_pair : PairAEMeasurable (I := I) (M := M) g
        (fun x : M => (G : M → E) x + (G' : M → E) x) :=
      PairAEMeasurable.add (I := I) (M := M) (g := g) hG_pair hG'_pair
    exact PairAEMeasurable.congr_ae (I := I) (M := M) (g := g) h_sum_G.symm hsum_pair

theorem const_smul (g : SmoothRiemannianMetric I M) (c : ℝ)
    {u : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    {G : Lp E 2 (riemannianVolumeMeasure I M g)}
    (hu : IsH1Pair (I := I) (M := M) g u G) :
    IsH1Pair (I := I) (M := M) g (c • u) (c • G) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  obtain ⟨hG_weak, hG_p, hG_pair⟩ := hu
  refine ⟨?_, ?_, ?_⟩
  · have h_smul_G : (fun x : M => ((c • G : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c • (G : M → E) x) := by
      filter_upwards [Lp.coeFn_smul c G] with x hx; exact hx
    have h_smul_u : (fun x : M => ((c • u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
          M → ℝ) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c * (u : M → ℝ) x) := by
      filter_upwards [Lp.coeFn_smul c u] with x hx; simpa using hx
    have h_smul : HasWeakRiemannianGradLp (I := I) (M := M) g
        (fun x : M => c * (u : M → ℝ) x) (fun x : M => c • (G : M → E) x) :=
      HasWeakRiemannianGradLp.const_smul (I := I) (M := M) (p := 2) (by norm_num) c
        hG_weak (Lp.memLp u)
    exact hasWeakRiemannianGradLp_congr_ae (I := I) (M := M) (g := g)
      h_smul_u.symm h_smul_G.symm h_smul
  · have h_smul_G : (fun x : M => ((c • G : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c • (G : M → E) x) := by
      filter_upwards [Lp.coeFn_smul c G] with x hx; exact hx
    refine memLp_g_norm_congr_ae (I := I) (M := M) (g := g) (p := 2) h_smul_G.symm ?_
    have hpt : ∀ x : M, Real.sqrt (g.inner x (c • (G : M → E) x) (c • (G : M → E) x)) =
        |c| * Real.sqrt (g.inner x ((G : M → E) x) ((G : M → E) x)) := fun x =>
      g_norm_const_smul g x c ((G : M → E) x)
    have hcongr : (fun x : M => Real.sqrt
        (g.inner x ((fun y : M => c • (G : M → E) y) x)
          ((fun y : M => c • (G : M → E) y) x))) =
        (fun x : M => |c| * Real.sqrt (g.inner x ((G : M → E) x) ((G : M → E) x))) := by
      funext x; exact hpt x
    rw [hcongr]
    exact hG_p.const_mul (|c|)
  · have h_smul_G : (fun x : M => ((c • G : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c • (G : M → E) x) := by
      filter_upwards [Lp.coeFn_smul c G] with x hx; exact hx
    have hsmul_pair : PairAEMeasurable (I := I) (M := M) g
        (fun x : M => c • (G : M → E) x) :=
      PairAEMeasurable.const_smul (I := I) (M := M) c hG_pair
    exact PairAEMeasurable.congr_ae (I := I) (M := M) (g := g) h_smul_G.symm hsmul_pair

end IsH1Pair

def H1IntrinsicSubmodule
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) :
    Submodule ℝ (H1Bundle (I := I) (M := M) g) where
  carrier := { p : H1Bundle (I := I) (M := M) g |
    IsH1Pair (I := I) (M := M) g (WithLp.ofLp p).1 (WithLp.ofLp p).2 }
  add_mem' {p q} hp hq := by
    change IsH1Pair (I := I) (M := M) g (WithLp.ofLp (p + q)).1 (WithLp.ofLp (p + q)).2
    have hofLp_add : WithLp.ofLp (p + q) = WithLp.ofLp p + WithLp.ofLp q := by
      simp
    have h1 : (WithLp.ofLp (p + q)).1 = (WithLp.ofLp p).1 + (WithLp.ofLp q).1 := by
      rw [hofLp_add]; rfl
    have h2 : (WithLp.ofLp (p + q)).2 = (WithLp.ofLp p).2 + (WithLp.ofLp q).2 := by
      rw [hofLp_add]; rfl
    rw [h1, h2]
    exact IsH1Pair.add (I := I) (M := M) g hp hq
  zero_mem' := by
    change IsH1Pair (I := I) (M := M) g
      (WithLp.ofLp (0 : H1Bundle (I := I) (M := M) g)).1
      (WithLp.ofLp (0 : H1Bundle (I := I) (M := M) g)).2
    have hofLp_zero : WithLp.ofLp (0 : H1Bundle (I := I) (M := M) g) = 0 := by
      simp
    rw [hofLp_zero]
    exact IsH1Pair.zero (I := I) (M := M) g
  smul_mem' c p hp := by
    change IsH1Pair (I := I) (M := M) g (WithLp.ofLp (c • p)).1 (WithLp.ofLp (c • p)).2
    have hofLp_smul : WithLp.ofLp (c • p) = c • WithLp.ofLp p := by
      simp
    have h1 : (WithLp.ofLp (c • p)).1 = c • (WithLp.ofLp p).1 := by
      rw [hofLp_smul]; rfl
    have h2 : (WithLp.ofLp (c • p)).2 = c • (WithLp.ofLp p).2 := by
      rw [hofLp_smul]; rfl
    rw [h1, h2]
    exact IsH1Pair.const_smul (I := I) (M := M) g c hp

abbrev H1Intrinsic [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) : Type _ :=
  H1IntrinsicSubmodule (I := I) (M := M) g

namespace H1Intrinsic

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

def toLp (g : SmoothRiemannianMetric I M) :
    H1Intrinsic (I := I) (M := M) g →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) where
  toFun u := (WithLp.ofLp (u : H1Bundle (I := I) (M := M) g)).1
  map_add' u v := by
    change (WithLp.ofLp ((u + v : H1Intrinsic (I := I) (M := M) g) :
        H1Bundle (I := I) (M := M) g)).1 = _
    have h : (WithLp.ofLp ((u + v : H1Intrinsic (I := I) (M := M) g) :
          H1Bundle (I := I) (M := M) g)) =
        WithLp.ofLp ((u : H1Bundle (I := I) (M := M) g)) +
        WithLp.ofLp ((v : H1Bundle (I := I) (M := M) g)) := by
      simp
    rw [h]; rfl
  map_smul' c u := by
    change (WithLp.ofLp ((c • u : H1Intrinsic (I := I) (M := M) g) :
        H1Bundle (I := I) (M := M) g)).1 = _
    have h : (WithLp.ofLp ((c • u : H1Intrinsic (I := I) (M := M) g) :
          H1Bundle (I := I) (M := M) g)) =
        c • WithLp.ofLp ((u : H1Bundle (I := I) (M := M) g)) := by
      simp
    rw [h]; rfl

def gradL2 (g : SmoothRiemannianMetric I M) :
    H1Intrinsic (I := I) (M := M) g →ₗ[ℝ] Lp E 2 (riemannianVolumeMeasure I M g) where
  toFun u := (WithLp.ofLp (u : H1Bundle (I := I) (M := M) g)).2
  map_add' u v := by
    change (WithLp.ofLp ((u + v : H1Intrinsic (I := I) (M := M) g) :
        H1Bundle (I := I) (M := M) g)).2 = _
    have h : (WithLp.ofLp ((u + v : H1Intrinsic (I := I) (M := M) g) :
          H1Bundle (I := I) (M := M) g)) =
        WithLp.ofLp ((u : H1Bundle (I := I) (M := M) g)) +
        WithLp.ofLp ((v : H1Bundle (I := I) (M := M) g)) := by
      simp
    rw [h]; rfl
  map_smul' c u := by
    change (WithLp.ofLp ((c • u : H1Intrinsic (I := I) (M := M) g) :
        H1Bundle (I := I) (M := M) g)).2 = _
    have h : (WithLp.ofLp ((c • u : H1Intrinsic (I := I) (M := M) g) :
          H1Bundle (I := I) (M := M) g)) =
        c • WithLp.ofLp ((u : H1Bundle (I := I) (M := M) g)) := by
      simp
    rw [h]; rfl

@[simp] lemma toLp_apply (g : SmoothRiemannianMetric I M)
    (u : H1Intrinsic (I := I) (M := M) g) :
    toLp (I := I) (M := M) g u =
      (WithLp.ofLp (u : H1Bundle (I := I) (M := M) g)).1 := rfl

@[simp] lemma gradL2_apply (g : SmoothRiemannianMetric I M)
    (u : H1Intrinsic (I := I) (M := M) g) :
    gradL2 (I := I) (M := M) g u =
      (WithLp.ofLp (u : H1Bundle (I := I) (M := M) g)).2 := rfl

end H1Intrinsic

end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/H1Compl/Intrinsic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Operator/DirichletForm.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold Topology ContDiff ENNReal NNReal Matrix BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.IntrinsicH1Lp

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace H1Intrinsic

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

def dirichletForm (g : SmoothRiemannianMetric I M)
    (u v : H1Intrinsic (I := I) (M := M) g) : ℝ :=
  ∫ x : M,
    g.inner x ((gradL2 (I := I) (M := M) g u : M → E) x)
      ((gradL2 (I := I) (M := M) g v : M → E) x)
    ∂(riemannianVolumeMeasure I M g)

theorem dirichletForm_symm (g : SmoothRiemannianMetric I M)
    (u v : H1Intrinsic (I := I) (M := M) g) :
    dirichletForm (I := I) (M := M) g u v =
      dirichletForm (I := I) (M := M) g v u := by
  unfold dirichletForm
  refine integral_congr_ae ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  exact g.symm x _ _

theorem dirichletForm_self_nonneg (g : SmoothRiemannianMetric I M)
    (u : H1Intrinsic (I := I) (M := M) g) :
    0 ≤ dirichletForm (I := I) (M := M) g u u := by
  unfold dirichletForm
  apply integral_nonneg
  intro x
  change (0 : ℝ) ≤
    g.inner x ((gradL2 (I := I) (M := M) g u : M → E) x)
      ((gradL2 (I := I) (M := M) g u : M → E) x)
  rcases eq_or_ne ((gradL2 (I := I) (M := M) g u : M → E) x) 0 with h0 | h0
  · have h_zero : g.inner x ((gradL2 (I := I) (M := M) g u : M → E) x)
        ((gradL2 (I := I) (M := M) g u : M → E) x) = 0 := by
      rw [h0]
      change g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x) = 0
      rw [map_zero]
    linarith [h_zero]
  · exact (g.pos x _ h0).le

theorem dirichletForm_zero_left (g : SmoothRiemannianMetric I M)
    (u : H1Intrinsic (I := I) (M := M) g) :
    dirichletForm (I := I) (M := M) g 0 u = 0 := by
  unfold dirichletForm
  have h0 : (gradL2 (I := I) (M := M) g (0 : H1Intrinsic (I := I) (M := M) g) :
      Lp E 2 (riemannianVolumeMeasure I M g)) = 0 := by
    rw [(gradL2 (I := I) (M := M) g).map_zero]
  have h_ae : (fun x : M =>
        g.inner x ((gradL2 g (0 : H1Intrinsic g) : M → E) x)
          ((gradL2 g u : M → E) x)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun _ : M => (0 : ℝ)) := by
    have hzero_fn : (fun x : M => ((gradL2 g (0 : H1Intrinsic g) :
          Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : E)) := by
      rw [h0]
      filter_upwards [Lp.coeFn_zero (E := E) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))] with x hx
      exact hx
    filter_upwards [hzero_fn] with x hx
    rw [hx]
    let w : TangentSpace I x := (gradL2 g u : M → E) x
    let h : g.inner x (0 : TangentSpace I x) w = 0 := by
      rw [map_zero]
      rfl
    exact h
  rw [integral_congr_ae h_ae]
  simp

theorem dirichletForm_zero_right (g : SmoothRiemannianMetric I M)
    (u : H1Intrinsic (I := I) (M := M) g) :
    dirichletForm (I := I) (M := M) g u 0 = 0 := by
  rw [dirichletForm_symm (I := I) (M := M) g u 0]
  exact dirichletForm_zero_left (I := I) (M := M) g u

def shiftedForm (g : SmoothRiemannianMetric I M)
    (u v : H1Intrinsic (I := I) (M := M) g) : ℝ :=
  dirichletForm (I := I) (M := M) g u v +
    ∫ x : M, ((toLp (I := I) (M := M) g u : M → ℝ) x) *
      ((toLp (I := I) (M := M) g v : M → ℝ) x)
    ∂(riemannianVolumeMeasure I M g)

theorem shiftedForm_symm (g : SmoothRiemannianMetric I M)
    (u v : H1Intrinsic (I := I) (M := M) g) :
    shiftedForm (I := I) (M := M) g u v =
      shiftedForm (I := I) (M := M) g v u := by
  unfold shiftedForm
  rw [dirichletForm_symm (I := I) (M := M) g u v]
  congr 1
  refine integral_congr_ae ?_
  refine Filter.Eventually.of_forall (fun x => mul_comm _ _)

theorem shiftedForm_self_nonneg (g : SmoothRiemannianMetric I M)
    (u : H1Intrinsic (I := I) (M := M) g) :
    0 ≤ shiftedForm (I := I) (M := M) g u u := by
  unfold shiftedForm
  refine add_nonneg (dirichletForm_self_nonneg (I := I) (M := M) g u) ?_
  apply integral_nonneg
  intro x
  exact mul_self_nonneg _

theorem shiftedForm_zero_left (g : SmoothRiemannianMetric I M)
    (u : H1Intrinsic (I := I) (M := M) g) :
    shiftedForm (I := I) (M := M) g 0 u = 0 := by
  unfold shiftedForm
  rw [dirichletForm_zero_left (I := I) (M := M) g u]
  rw [zero_add]
  have hzero : (toLp (I := I) (M := M) g (0 : H1Intrinsic (I := I) (M := M) g) :
      Lp ℝ 2 (riemannianVolumeMeasure I M g)) = 0 := by
    rw [(toLp (I := I) (M := M) g).map_zero]
  have h_ae : (fun x : M => ((toLp g (0 : H1Intrinsic g) : M → ℝ) x) *
      ((toLp g u : M → ℝ) x)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun _ : M => (0 : ℝ)) := by
    have hzero_fn : (fun x : M => ((toLp g (0 : H1Intrinsic g) :
          Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : ℝ)) := by
      rw [hzero]
      filter_upwards [Lp.coeFn_zero (E := ℝ) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))] with x hx
      exact hx
    filter_upwards [hzero_fn] with x hx
    rw [hx, zero_mul]
  rw [integral_congr_ae h_ae]
  simp

theorem shiftedForm_zero_right (g : SmoothRiemannianMetric I M)
    (u : H1Intrinsic (I := I) (M := M) g) :
    shiftedForm (I := I) (M := M) g u 0 = 0 := by
  rw [shiftedForm_symm (I := I) (M := M) g u 0]
  exact shiftedForm_zero_left (I := I) (M := M) g u

private lemma dirichletForm_integrand_add_left
    (g : SmoothRiemannianMetric I M)
    (u₁ u₂ v : H1Intrinsic (I := I) (M := M) g) :
    (fun x : M => g.inner x ((gradL2 (I := I) (M := M) g (u₁ + u₂) : M → E) x)
        ((gradL2 (I := I) (M := M) g v : M → E) x))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => g.inner x ((gradL2 (I := I) (M := M) g u₁ : M → E) x)
        ((gradL2 (I := I) (M := M) g v : M → E) x) +
        g.inner x ((gradL2 (I := I) (M := M) g u₂ : M → E) x)
          ((gradL2 (I := I) (M := M) g v : M → E) x)) := by
  have hgrad_add : (gradL2 (I := I) (M := M) g (u₁ + u₂) :
        Lp E 2 (riemannianVolumeMeasure I M g)) =
      gradL2 (I := I) (M := M) g u₁ + gradL2 (I := I) (M := M) g u₂ :=
    map_add (gradL2 (I := I) (M := M) g) u₁ u₂
  have hfn_add : (fun x : M => ((gradL2 (I := I) (M := M) g (u₁ + u₂) :
        Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => ((gradL2 (I := I) (M := M) g u₁ :
        Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x +
        ((gradL2 (I := I) (M := M) g u₂ :
          Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x) := by
    rw [hgrad_add]
    filter_upwards [Lp.coeFn_add (gradL2 (I := I) (M := M) g u₁)
      (gradL2 (I := I) (M := M) g u₂)] with x hx
    exact hx
  filter_upwards [hfn_add] with x hx
  show g.inner x ((gradL2 (I := I) (M := M) g (u₁ + u₂) : M → E) x)
        ((gradL2 (I := I) (M := M) g v : M → E) x) = _
  calc g.inner x ((gradL2 g (u₁ + u₂) : M → E) x) ((gradL2 g v : M → E) x)
      = g.inner x ((gradL2 g u₁ : M → E) x + (gradL2 g u₂ : M → E) x)
          ((gradL2 g v : M → E) x) := by rw [hx]
    _ = (g.inner x ((gradL2 g u₁ : M → E) x) + g.inner x ((gradL2 g u₂ : M → E) x))
          ((gradL2 g v : M → E) x) := by
          congr 1
          exact map_add (g.inner x) _ _
    _ = g.inner x ((gradL2 g u₁ : M → E) x) ((gradL2 g v : M → E) x) +
          g.inner x ((gradL2 g u₂ : M → E) x) ((gradL2 g v : M → E) x) := by
          rfl

private lemma dirichletForm_integrand_smul_left
    (g : SmoothRiemannianMetric I M) (c : ℝ)
    (u v : H1Intrinsic (I := I) (M := M) g) :
    (fun x : M => g.inner x ((gradL2 (I := I) (M := M) g (c • u) : M → E) x)
        ((gradL2 (I := I) (M := M) g v : M → E) x))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => c * g.inner x ((gradL2 (I := I) (M := M) g u : M → E) x)
        ((gradL2 (I := I) (M := M) g v : M → E) x)) := by
  have hgrad_smul : (gradL2 (I := I) (M := M) g (c • u) :
        Lp E 2 (riemannianVolumeMeasure I M g)) =
      c • gradL2 (I := I) (M := M) g u :=
    map_smul (gradL2 (I := I) (M := M) g) c u
  have hfn_smul : (fun x : M => ((gradL2 (I := I) (M := M) g (c • u) :
        Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => c • ((gradL2 (I := I) (M := M) g u :
        Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x) := by
    rw [hgrad_smul]
    filter_upwards [Lp.coeFn_smul c (gradL2 (I := I) (M := M) g u)] with x hx
    exact hx
  filter_upwards [hfn_smul] with x hx
  show g.inner x ((gradL2 (I := I) (M := M) g (c • u) : M → E) x)
        ((gradL2 (I := I) (M := M) g v : M → E) x) = _
  calc g.inner x ((gradL2 g (c • u) : M → E) x) ((gradL2 g v : M → E) x)
      = g.inner x (c • (gradL2 g u : M → E) x) ((gradL2 g v : M → E) x) := by rw [hx]
    _ = (c • g.inner x ((gradL2 g u : M → E) x)) ((gradL2 g v : M → E) x) := by
          congr 1
          exact map_smul (g.inner x) c _
    _ = c * g.inner x ((gradL2 g u : M → E) x) ((gradL2 g v : M → E) x) := by
          rfl

theorem dirichletForm_add_left (g : SmoothRiemannianMetric I M)
    (u₁ u₂ v : H1Intrinsic (I := I) (M := M) g) :
    dirichletForm (I := I) (M := M) g (u₁ + u₂) v =
      dirichletForm (I := I) (M := M) g u₁ v +
        dirichletForm (I := I) (M := M) g u₂ v := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  unfold dirichletForm
  rw [integral_congr_ae (dirichletForm_integrand_add_left
    (I := I) (M := M) g u₁ u₂ v)]
  rw [integral_add ?_ ?_]
  · have hL2_u₁ := (u₁.2 : IsH1Pair (I := I) (M := M) g _ _).2.1
    have hL2_v := (v.2 : IsH1Pair (I := I) (M := M) g _ _).2.1
    refine MeasureTheory.Integrable.mono' (g := fun x =>
      Real.sqrt (g.inner x ((gradL2 g u₁ : M → E) x) ((gradL2 g u₁ : M → E) x)) *
        Real.sqrt (g.inner x ((gradL2 g v : M → E) x) ((gradL2 g v : M → E) x)))
      ?_ ?_ ?_
    · exact MemLp.integrable_mul hL2_u₁ hL2_v
    · have hpair_u₁ := (u₁.2 : IsH1Pair (I := I) (M := M) g _ _).2.2
      exact hpair_u₁ _ (Lp.aestronglyMeasurable (gradL2 g v))
    · refine Filter.Eventually.of_forall (fun x => ?_)
      have hCS := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M)
        g x ((gradL2 g u₁ : M → E) x) ((gradL2 g v : M → E) x)
      rwa [show ‖_‖ = |_| from Real.norm_eq_abs _]
  · have hL2_u₂ := (u₂.2 : IsH1Pair (I := I) (M := M) g _ _).2.1
    have hL2_v := (v.2 : IsH1Pair (I := I) (M := M) g _ _).2.1
    refine MeasureTheory.Integrable.mono' (g := fun x =>
      Real.sqrt (g.inner x ((gradL2 g u₂ : M → E) x) ((gradL2 g u₂ : M → E) x)) *
        Real.sqrt (g.inner x ((gradL2 g v : M → E) x) ((gradL2 g v : M → E) x)))
      ?_ ?_ ?_
    · exact MemLp.integrable_mul hL2_u₂ hL2_v
    · have hpair_u₂ := (u₂.2 : IsH1Pair (I := I) (M := M) g _ _).2.2
      exact hpair_u₂ _ (Lp.aestronglyMeasurable (gradL2 g v))
    · refine Filter.Eventually.of_forall (fun x => ?_)
      have hCS := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M)
        g x ((gradL2 g u₂ : M → E) x) ((gradL2 g v : M → E) x)
      rwa [show ‖_‖ = |_| from Real.norm_eq_abs _]

theorem dirichletForm_smul_left (g : SmoothRiemannianMetric I M) (c : ℝ)
    (u v : H1Intrinsic (I := I) (M := M) g) :
    dirichletForm (I := I) (M := M) g (c • u) v =
      c * dirichletForm (I := I) (M := M) g u v := by
  unfold dirichletForm
  rw [integral_congr_ae (dirichletForm_integrand_smul_left
    (I := I) (M := M) g c u v)]
  rw [integral_const_mul]

theorem dirichletForm_add_right (g : SmoothRiemannianMetric I M)
    (u v₁ v₂ : H1Intrinsic (I := I) (M := M) g) :
    dirichletForm (I := I) (M := M) g u (v₁ + v₂) =
      dirichletForm (I := I) (M := M) g u v₁ +
        dirichletForm (I := I) (M := M) g u v₂ := by
  rw [dirichletForm_symm (I := I) (M := M) g u (v₁ + v₂),
    dirichletForm_add_left (I := I) (M := M) g v₁ v₂ u]
  rw [dirichletForm_symm (I := I) (M := M) g v₁ u,
    dirichletForm_symm (I := I) (M := M) g v₂ u]

theorem dirichletForm_smul_right (g : SmoothRiemannianMetric I M) (c : ℝ)
    (u v : H1Intrinsic (I := I) (M := M) g) :
    dirichletForm (I := I) (M := M) g u (c • v) =
      c * dirichletForm (I := I) (M := M) g u v := by
  rw [dirichletForm_symm (I := I) (M := M) g u (c • v),
    dirichletForm_smul_left (I := I) (M := M) g c v u,
    dirichletForm_symm (I := I) (M := M) g v u]

def dirichletFormLM (g : SmoothRiemannianMetric I M) :
    H1Intrinsic (I := I) (M := M) g →ₗ[ℝ]
      H1Intrinsic (I := I) (M := M) g →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => dirichletForm (I := I) (M := M) g u v
      map_add' := fun v₁ v₂ => dirichletForm_add_right (I := I) (M := M) g u v₁ v₂
      map_smul' := fun c v => by
        change dirichletForm (I := I) (M := M) g u (c • v) = _
        rw [dirichletForm_smul_right (I := I) (M := M) g c u v]
        rfl }
  map_add' u₁ u₂ := by
    ext v
    change dirichletForm (I := I) (M := M) g (u₁ + u₂) v = _
    rw [dirichletForm_add_left (I := I) (M := M) g u₁ u₂ v]
    rfl
  map_smul' c u := by
    ext v
    change dirichletForm (I := I) (M := M) g (c • u) v = _
    rw [dirichletForm_smul_left (I := I) (M := M) g c u v]
    rfl

@[simp] lemma dirichletFormLM_apply (g : SmoothRiemannianMetric I M)
    (u v : H1Intrinsic (I := I) (M := M) g) :
    dirichletFormLM (I := I) (M := M) g u v =
      dirichletForm (I := I) (M := M) g u v := rfl

theorem shiftedForm_add_left (g : SmoothRiemannianMetric I M)
    (u₁ u₂ v : H1Intrinsic (I := I) (M := M) g) :
    shiftedForm (I := I) (M := M) g (u₁ + u₂) v =
      shiftedForm (I := I) (M := M) g u₁ v +
        shiftedForm (I := I) (M := M) g u₂ v := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  unfold shiftedForm
  rw [dirichletForm_add_left (I := I) (M := M) g u₁ u₂ v]
  have h_to_add : (toLp (I := I) (M := M) g (u₁ + u₂) :
        Lp ℝ 2 (riemannianVolumeMeasure I M g)) =
      toLp (I := I) (M := M) g u₁ + toLp (I := I) (M := M) g u₂ :=
    map_add (toLp (I := I) (M := M) g) u₁ u₂
  have h_fn_add : (fun x : M => ((toLp (I := I) (M := M) g (u₁ + u₂) :
        Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x)
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => ((toLp (I := I) (M := M) g u₁ :
        Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x +
        ((toLp (I := I) (M := M) g u₂ :
          Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x) := by
    rw [h_to_add]
    filter_upwards [Lp.coeFn_add (toLp (I := I) (M := M) g u₁)
      (toLp (I := I) (M := M) g u₂)] with x hx
    exact hx
  have h_int_eq : ∫ x : M, ((toLp (I := I) (M := M) g (u₁ + u₂) : M → ℝ) x) *
      ((toLp (I := I) (M := M) g v : M → ℝ) x)
      ∂(riemannianVolumeMeasure I M g) =
      ∫ x : M, ((toLp (I := I) (M := M) g u₁ : M → ℝ) x) *
        ((toLp (I := I) (M := M) g v : M → ℝ) x)
        ∂(riemannianVolumeMeasure I M g) +
      ∫ x : M, ((toLp (I := I) (M := M) g u₂ : M → ℝ) x) *
        ((toLp (I := I) (M := M) g v : M → ℝ) x)
        ∂(riemannianVolumeMeasure I M g) := by
    have h_ae : (fun x : M => ((toLp (I := I) (M := M) g (u₁ + u₂) : M → ℝ) x) *
        ((toLp (I := I) (M := M) g v : M → ℝ) x))
        =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => ((toLp (I := I) (M := M) g u₁ : M → ℝ) x) *
          ((toLp (I := I) (M := M) g v : M → ℝ) x) +
          ((toLp (I := I) (M := M) g u₂ : M → ℝ) x) *
            ((toLp (I := I) (M := M) g v : M → ℝ) x)) := by
      filter_upwards [h_fn_add] with x hx
      rw [hx, add_mul]
    rw [integral_congr_ae h_ae]
    refine integral_add ?_ ?_
    · exact (MemLp.integrable_mul (Lp.memLp _) (Lp.memLp _) :
        Integrable (fun x : M => ((toLp (I := I) (M := M) g u₁ : M → ℝ) x) *
            ((toLp (I := I) (M := M) g v : M → ℝ) x)) _)
    · exact (MemLp.integrable_mul (Lp.memLp _) (Lp.memLp _) :
        Integrable (fun x : M => ((toLp (I := I) (M := M) g u₂ : M → ℝ) x) *
            ((toLp (I := I) (M := M) g v : M → ℝ) x)) _)
  rw [h_int_eq]
  ring

theorem shiftedForm_smul_left (g : SmoothRiemannianMetric I M) (c : ℝ)
    (u v : H1Intrinsic (I := I) (M := M) g) :
    shiftedForm (I := I) (M := M) g (c • u) v =
      c * shiftedForm (I := I) (M := M) g u v := by
  unfold shiftedForm
  rw [dirichletForm_smul_left (I := I) (M := M) g c u v]
  have h_to_smul : (toLp (I := I) (M := M) g (c • u) :
        Lp ℝ 2 (riemannianVolumeMeasure I M g)) =
      c • toLp (I := I) (M := M) g u :=
    map_smul (toLp (I := I) (M := M) g) c u
  have h_fn_smul : (fun x : M => ((toLp (I := I) (M := M) g (c • u) :
        Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x)
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => c * ((toLp (I := I) (M := M) g u :
        Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x) := by
    rw [h_to_smul]
    filter_upwards [Lp.coeFn_smul c (toLp (I := I) (M := M) g u)] with x hx
    simpa using hx
  have h_int_eq : ∫ x : M, ((toLp (I := I) (M := M) g (c • u) : M → ℝ) x) *
      ((toLp (I := I) (M := M) g v : M → ℝ) x)
      ∂(riemannianVolumeMeasure I M g) =
      c * ∫ x : M, ((toLp (I := I) (M := M) g u : M → ℝ) x) *
        ((toLp (I := I) (M := M) g v : M → ℝ) x)
        ∂(riemannianVolumeMeasure I M g) := by
    have h_ae : (fun x : M => ((toLp (I := I) (M := M) g (c • u) : M → ℝ) x) *
        ((toLp (I := I) (M := M) g v : M → ℝ) x))
        =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c * (((toLp (I := I) (M := M) g u : M → ℝ) x) *
          ((toLp (I := I) (M := M) g v : M → ℝ) x))) := by
      filter_upwards [h_fn_smul] with x hx
      rw [hx]; ring
    rw [integral_congr_ae h_ae, integral_const_mul]
  rw [h_int_eq]; ring

theorem shiftedForm_add_right (g : SmoothRiemannianMetric I M)
    (u v₁ v₂ : H1Intrinsic (I := I) (M := M) g) :
    shiftedForm (I := I) (M := M) g u (v₁ + v₂) =
      shiftedForm (I := I) (M := M) g u v₁ +
        shiftedForm (I := I) (M := M) g u v₂ := by
  rw [shiftedForm_symm (I := I) (M := M) g u (v₁ + v₂),
    shiftedForm_add_left (I := I) (M := M) g v₁ v₂ u]
  rw [shiftedForm_symm (I := I) (M := M) g v₁ u,
    shiftedForm_symm (I := I) (M := M) g v₂ u]

theorem shiftedForm_smul_right (g : SmoothRiemannianMetric I M) (c : ℝ)
    (u v : H1Intrinsic (I := I) (M := M) g) :
    shiftedForm (I := I) (M := M) g u (c • v) =
      c * shiftedForm (I := I) (M := M) g u v := by
  rw [shiftedForm_symm (I := I) (M := M) g u (c • v),
    shiftedForm_smul_left (I := I) (M := M) g c v u,
    shiftedForm_symm (I := I) (M := M) g v u]

def shiftedFormLM (g : SmoothRiemannianMetric I M) :
    H1Intrinsic (I := I) (M := M) g →ₗ[ℝ]
      H1Intrinsic (I := I) (M := M) g →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => shiftedForm (I := I) (M := M) g u v
      map_add' := fun v₁ v₂ => shiftedForm_add_right (I := I) (M := M) g u v₁ v₂
      map_smul' := fun c v => by
        change shiftedForm (I := I) (M := M) g u (c • v) = _
        rw [shiftedForm_smul_right (I := I) (M := M) g c u v]
        rfl }
  map_add' u₁ u₂ := by
    ext v
    change shiftedForm (I := I) (M := M) g (u₁ + u₂) v = _
    rw [shiftedForm_add_left (I := I) (M := M) g u₁ u₂ v]
    rfl
  map_smul' c u := by
    ext v
    change shiftedForm (I := I) (M := M) g (c • u) v = _
    rw [shiftedForm_smul_left (I := I) (M := M) g c u v]
    rfl

@[simp] lemma shiftedFormLM_apply (g : SmoothRiemannianMetric I M)
    (u v : H1Intrinsic (I := I) (M := M) g) :
    shiftedFormLM (I := I) (M := M) g u v =
      shiftedForm (I := I) (M := M) g u v := rfl

end H1Intrinsic

end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Operator/DirichletForm.lean ======
