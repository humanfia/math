-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/AdaptedField/InnerProduct.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/AdaptedField.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/Trace.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.AdaptedField.Defs
import Submission.DG.Geometry.Curvature.Metric.LeviCivita
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Algebra
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/AdaptedField/InnerProduct.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Set
open scoped Manifold ContDiff

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem hasDerivAt_inner_of_isLAdaptedAt
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (alpha : Real → M)
    (V W : ∀ s, TangentSpace I (alpha s)) (s : Real)
    (ht : T - s ^ 2 ∈ D.regular)
    (halpha : MDifferentiableAt 𝓘(Real, Real) I alpha s)
    (hV : DifferentiableAt Real (chartRepAt (I := I) alpha V s) s)
    (hW : DifferentiableAt Real (chartRepAt (I := I) alpha W s) s)
    (hDV : IsLAdaptedAt S T alpha V s)
    (hDW : IsLAdaptedAt S T alpha W s) :
    HasDerivAt
      (fun r : Real ↦
        (S.base.metric (T - r ^ 2)).inner (alpha r) (V r) (W r)) 0 s := by
  have h := lRegularizedInner_deriv S hS T alpha V W s ht halpha hV hW
  apply h.congr_deriv
  rw [hDV, hDW]
  rw [map_smul, smul_apply]
  rw [((S.base.metric (T - s ^ 2)).inner (alpha s) (V s)).map_smul]
  simp only [smul_eq_mul]
  rw [inner_ricciSharp, inner_ricciSharp_right]
  change
    (-2 * s) * ricciTensor (I := I) (S.base.metric (T - s ^ 2)) (alpha s) (V s) (W s) +
        (-2 * s) * ricciTensor (I := I) (S.base.metric (T - s ^ 2)) (alpha s) (W s) (V s) +
      4 * s * metricRicciAt (I := I) (S.base.metric (T - s ^ 2)) (alpha s)
        (vec2 (V s) (W s)) = 0
  rw [metricRicciAt_apply_eq_ricciTensor, ricciTensor_symm]
  ring

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem metric_inner_eq_of_isLAdapted
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (T : Real) (alpha : Real → M)
    (V W : ∀ s, TangentSpace I (alpha s)) {a b : Real} (hab : a ≤ b)
    (ht : ∀ s ∈ Set.Icc a b, T - s ^ 2 ∈ D.regular)
    (halpha : ∀ s ∈ Set.Icc a b,
      MDifferentiableAt 𝓘(Real, Real) I alpha s)
    (hV : ∀ s ∈ Set.Icc a b,
      DifferentiableAt Real (chartRepAt (I := I) alpha V s) s)
    (hW : ∀ s ∈ Set.Icc a b,
      DifferentiableAt Real (chartRepAt (I := I) alpha W s) s)
    (hDV : IsLAdapted S T alpha V (Set.Icc a b))
    (hDW : IsLAdapted S T alpha W (Set.Icc a b)) :
    (S.base.metric (T - a ^ 2)).inner (alpha a) (V a) (W a) =
      (S.base.metric (T - b ^ 2)).inner (alpha b) (V b) (W b) := by
  let f : Real → Real := fun s ↦
    (S.base.metric (T - s ^ 2)).inner (alpha s) (V s) (W s)
  have hd : ∀ s ∈ Set.Icc a b, HasDerivAt f 0 s := by
    intro s hs
    exact hasDerivAt_inner_of_isLAdaptedAt S hS T alpha V W s
      (ht s hs) (halpha s hs) (hV s hs) (hW s hs) (hDV s hs) (hDW s hs)
  have hbound : ‖f b - f a‖ ≤ (0 : Real) * ‖b - a‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le (f := f) (s := Set.Icc a b)
      (fun s hs ↦ (hd s hs).differentiableAt)
      (fun s hs ↦ by rw [(hd s hs).deriv, norm_zero])
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  have hnorm : ‖f b - f a‖ ≤ 0 := by simpa only [zero_mul] using hbound
  have hsub : f b - f a = 0 :=
    norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
  exact (sub_eq_zero.mp hsub).symm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem IsLAdapted.eqOn_of_eq_at
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (α : ℝ → M) (P Q : ∀ s, TangentSpace I (α s))
    {K : Set ℝ} (hK : IsPreconnected K) {s₀ : ℝ} (hs₀ : s₀ ∈ K)
    (hreg : ∀ s ∈ K, T - s ^ 2 ∈ D.regular)
    (hα : ∀ s ∈ K, MDifferentiableAt 𝓘(ℝ, ℝ) I α s)
    (hP : ∀ s ∈ K, DifferentiableAt ℝ (chartRepAt (I := I) α P s) s)
    (hQ : ∀ s ∈ K, DifferentiableAt ℝ (chartRepAt (I := I) α Q s) s)
    (hDP : IsLAdapted S T α P K) (hDQ : IsLAdapted S T α Q K)
    (heq : P s₀ = Q s₀) :
    ∀ s ∈ K, P s = Q s := by
  let R : ∀ s, TangentSpace I (α s) := fun s => P s + (-1 : ℝ) • Q s
  have hR (s : ℝ) (hs : s ∈ K) : DifferentiableAt ℝ (chartRepAt (I := I) α R s) s := by
    change DifferentiableAt ℝ (chartRepAt (I := I) α (fun s => P s + (-1 : ℝ) • Q s) s) s
    rw [chartRepAt_add, chartRepAt_smul]
    exact (hP s hs).add ((hQ s hs).const_smul (-1))
  have hDR : IsLAdapted S T α R K := by
    intro s hs
    unfold IsLAdaptedAt
    dsimp only [R]
    rw [covDerivAlong_add _ _ _ _ s (hP s hs) (by
      rw [chartRepAt_smul]
      exact (hQ s hs).const_smul (-1)), covDerivAlong_smul,
      hDP s hs, hDQ s hs, map_add, map_smul, smul_add]
    module
  have hRzero : R s₀ = 0 := by simp only [R, heq, neg_one_smul, add_neg_cancel]
  have hnorm {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≤ b) :
      (S.base.metric (T - a ^ 2)).inner (α a) (R a) (R a) =
        (S.base.metric (T - b ^ 2)).inner (α b) (R b) (R b) := by
    have hsub : Icc a b ⊆ K := hK.ordConnected.out ha hb
    exact metric_inner_eq_of_isLAdapted S hS T α R R hab
      (fun s hs => hreg s (hsub hs)) (fun s hs => hα s (hsub hs))
      (fun s hs => hR s (hsub hs)) (fun s hs => hR s (hsub hs))
      (fun s hs => hDR s (hsub hs)) (fun s hs => hDR s (hsub hs))
  intro s hs
  have hz : (S.base.metric (T - s ^ 2)).inner (α s) (R s) (R s) = 0 := by
    have hh : (S.base.metric (T - s ^ 2)).inner (α s) (R s) (R s) =
        (S.base.metric (T - s₀ ^ 2)).inner (α s₀) (R s₀) (R s₀) := by
      rcases le_total s s₀ with h | h
      · exact hnorm hs hs₀ h
      · exact (hnorm hs₀ hs h).symm
    rw [hRzero, map_zero] at hh
    exact hh
  have hRs : R s = 0 := by
    by_contra hne
    have hp := (S.base.metric (T - s ^ 2)).pos (α s) (R s) hne
    rw [hz] at hp
    exact (lt_irrefl _ hp)
  simpa only [R, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] using hRs

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/AdaptedField/InnerProduct.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/AdaptedField.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] in
omit [SigmaCompactSpace M] in
theorem lRegularizedIndexIntegrand_smul_function_self_of_isLAdaptedAt
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (P : ∀ s, TangentSpace I (alpha s))
    (f : Real → Real) (s : Real)
    (hf : DifferentiableAt Real f s)
    (hP : DifferentiableAt Real (chartRepAt (I := I) alpha P s) s)
    (hDP : IsLAdaptedAt S T alpha P s) :
    lRegularizedIndexIntegrand S T alpha (fun r ↦ f r • P r)
        (fun r ↦ f r • P r) s =
      (f s) ^ 2 * lRegularizedIndexIntegrand S T alpha P P s +
        (1 / 2 : Real) * (deriv f s) ^ 2 *
          (S.base.metric (T - s ^ 2)).inner (alpha s) (P s) (P s) -
        2 * s * f s * deriv f s *
          S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s)) := by
  let g := S.base.metric (T - s ^ 2)
  let c : Real := f s
  let q : Real := deriv f s
  let W : ∀ r, TangentSpace I (alpha r) := fun r ↦ f r • P r
  let Q : ∀ r, TangentSpace I (alpha r) := fun r ↦ c • P r
  have hcovW : covDerivAlong (I := I) g alpha W s =
      q • P s + c • covDerivAlong (I := I) g alpha P s := by
    rw [covDerivAlong_smulFun (I := I) g alpha f P s hf hP]
  have hcovQ : covDerivAlong (I := I) g alpha Q s =
      c • covDerivAlong (I := I) g alpha P s := by
    exact covDerivAlong_smul (I := I) g alpha c P s
  have hQ : lRegularizedIndexIntegrand S T alpha Q Q s =
      c ^ 2 * lRegularizedIndexIntegrand S T alpha P P s := by
    calc
      lRegularizedIndexIntegrand S T alpha Q Q s =
          c * lRegularizedIndexIntegrand S T alpha P Q s :=
        lRegularizedIndexIntegrand_smul (I := I) S T c alpha P Q s
      _ = c * lRegularizedIndexIntegrand S T alpha Q P s := by
        rw [lRegularizedIndexIntegrand_symm (I := I) S T alpha P Q s]
      _ = c * (c * lRegularizedIndexIntegrand S T alpha P P s) := by
        rw [lRegularizedIndexIntegrand_smul (I := I) S T c alpha P P s]
      _ = c ^ 2 * lRegularizedIndexIntegrand S T alpha P P s := by ring
  have hWQ : lRegularizedIndexIntegrand S T alpha W W s =
      lRegularizedIndexIntegrand S T alpha Q Q s +
        (1 / 2 : Real) *
          (g.inner (alpha s)
              (q • P s + c • covDerivAlong (I := I) g alpha P s)
              (q • P s + c • covDerivAlong (I := I) g alpha P s) -
            g.inner (alpha s)
              (c • covDerivAlong (I := I) g alpha P s)
              (c • covDerivAlong (I := I) g alpha P s)) := by
    simp only [lRegularizedIndexIntegrand]
    rw [hcovW, hcovQ]
    have hWval : W s = Q s := by rfl
    rw [hWval]
    ring
  rw [hWQ, hQ, hDP]
  simp only [map_add, add_apply, map_smul,
    smul_apply, smul_eq_mul]
  rw [inner_ricciSharp, inner_ricciSharp_right]
  rw [← metricRicciAt_apply_eq_ricciTensor]
  dsimp only [c, q, g, W, Q, SolutionOn.ricciAt, SolutionFamily.ricciAt]
  ring

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] in
omit [SigmaCompactSpace M] in
theorem lRegularizedIndexIntegrand_linear_cutoff_self_of_isLAdaptedAt
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (P : ∀ s, TangentSpace I (alpha s))
    (b s : Real) (hb : b ≠ 0)
    (hP : DifferentiableAt Real (chartRepAt (I := I) alpha P s) s)
    (hDP : IsLAdaptedAt S T alpha P s) :
    lRegularizedIndexIntegrand S T alpha (fun r ↦ (r / b) • P r)
        (fun r ↦ (r / b) • P r) s =
      (s / b) ^ 2 * lRegularizedIndexIntegrand S T alpha P P s +
        (1 / (2 * b ^ 2)) *
          (S.base.metric (T - s ^ 2)).inner (alpha s) (P s) (P s) -
        (2 * s ^ 2 / b ^ 2) *
          S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s)) := by
  let g := S.base.metric (T - s ^ 2)
  let c : Real := s / b
  let q : Real := 1 / b
  let W : ∀ r, TangentSpace I (alpha r) := fun r ↦ (r / b) • P r
  let Q : ∀ r, TangentSpace I (alpha r) := fun r ↦ c • P r
  have hf : DifferentiableAt Real (fun r : Real ↦ r / b) s := by
    fun_prop
  have hderiv : deriv (fun r : Real ↦ r / b) s = q := by
    simpa only [id_eq, q] using (hasDerivAt_id s).div_const b |>.deriv
  have hcovW : covDerivAlong (I := I) g alpha W s =
      q • P s + c • covDerivAlong (I := I) g alpha P s := by
    rw [covDerivAlong_smulFun (I := I) g alpha (fun r : Real ↦ r / b) P s hf hP]
    rw [hderiv]
  have hcovQ : covDerivAlong (I := I) g alpha Q s =
      c • covDerivAlong (I := I) g alpha P s := by
    exact covDerivAlong_smul (I := I) g alpha c P s
  have hQ : lRegularizedIndexIntegrand S T alpha Q Q s =
      c ^ 2 * lRegularizedIndexIntegrand S T alpha P P s := by
    calc
      lRegularizedIndexIntegrand S T alpha Q Q s =
          c * lRegularizedIndexIntegrand S T alpha P Q s :=
        lRegularizedIndexIntegrand_smul (I := I) S T c alpha P Q s
      _ = c * lRegularizedIndexIntegrand S T alpha Q P s := by
        rw [lRegularizedIndexIntegrand_symm (I := I) S T alpha P Q s]
      _ = c * (c * lRegularizedIndexIntegrand S T alpha P P s) := by
        rw [lRegularizedIndexIntegrand_smul (I := I) S T c alpha P P s]
      _ = c ^ 2 * lRegularizedIndexIntegrand S T alpha P P s := by ring
  have hWQ : lRegularizedIndexIntegrand S T alpha W W s =
      lRegularizedIndexIntegrand S T alpha Q Q s +
        (1 / 2 : Real) *
          (g.inner (alpha s)
              (q • P s + c • covDerivAlong (I := I) g alpha P s)
              (q • P s + c • covDerivAlong (I := I) g alpha P s) -
            g.inner (alpha s)
              (c • covDerivAlong (I := I) g alpha P s)
              (c • covDerivAlong (I := I) g alpha P s)) := by
    simp only [lRegularizedIndexIntegrand]
    rw [hcovW, hcovQ]
    have hWval : W s = Q s := by rfl
    rw [hWval]
    ring
  rw [hWQ, hQ, hDP]
  simp only [map_add, add_apply, map_smul,
    smul_apply, smul_eq_mul]
  rw [inner_ricciSharp, inner_ricciSharp_right]
  rw [← metricRicciAt_apply_eq_ricciTensor]
  dsimp only [c, q, g, W, Q, SolutionOn.ricciAt, SolutionFamily.ricciAt]
  field_simp [hb]
  ring

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)] in
omit [SigmaCompactSpace M] in
theorem lRegularizedIndex_linear_cutoff_self_of_isLAdapted
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) (P : ∀ s, TangentSpace I (alpha s))
    (b : Real) (hb : 0 < b)
    (ht : ∀ s ∈ Set.Icc (0 : Real) b, T - s ^ 2 ∈ D.regular)
    (halpha : ∀ s ∈ Set.Icc (0 : Real) b,
      MDifferentiableAt 𝓘(Real, Real) I alpha s)
    (hP : ∀ s ∈ Set.Icc (0 : Real) b,
      DifferentiableAt Real (chartRepAt (I := I) alpha P s) s)
    (hDP : IsLAdapted S T alpha P (Set.Icc (0 : Real) b))
    (hIint : IntervalIntegrable
      (fun s : Real ↦ (s / b) ^ 2 * lRegularizedIndexIntegrand S T alpha P P s)
      MeasureTheory.volume 0 b)
    (hRint : IntervalIntegrable
      (fun s : Real ↦ (2 * s ^ 2 / b ^ 2) *
        S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s)))
      MeasureTheory.volume 0 b) :
    lRegularizedIndex S T alpha (fun s ↦ (s / b) • P s)
        (fun s ↦ (s / b) • P s) 0 b =
      (1 / (2 * b)) *
          (S.base.metric (T - b ^ 2)).inner (alpha b) (P b) (P b) +
        ∫ s in (0 : Real)..b,
          ((s / b) ^ 2 * lRegularizedIndexIntegrand S T alpha P P s -
            (2 * s ^ 2 / b ^ 2) *
              S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s))) := by
  let F : Real → Real := fun s ↦
    (s / b) ^ 2 * lRegularizedIndexIntegrand S T alpha P P s
  let N : Real → Real := fun s ↦
    (1 / (2 * b ^ 2)) *
      (S.base.metric (T - s ^ 2)).inner (alpha s) (P s) (P s)
  let R : Real → Real := fun s ↦
    (2 * s ^ 2 / b ^ 2) *
      S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P s) (P s))
  have hpt : ∀ s ∈ Set.uIcc (0 : Real) b,
      lRegularizedIndexIntegrand S T alpha (fun r ↦ (r / b) • P r)
          (fun r ↦ (r / b) • P r) s = F s + N s - R s := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : Real) b := by
      simpa only [Set.uIcc_of_le hb.le] using hs
    simpa only [F, N, R] using
      lRegularizedIndexIntegrand_linear_cutoff_self_of_isLAdaptedAt
        (I := I) S T alpha P b s hb.ne' (hP s hs') (hDP s hs')
  have hNconst : ∀ s ∈ Set.uIcc (0 : Real) b, N s = N b := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : Real) b := by
      simpa only [Set.uIcc_of_le hb.le] using hs
    have hpair := metric_inner_eq_of_isLAdapted (I := I) S hS T alpha P P hs'.2
      (fun r hr ↦ ht r ⟨le_trans hs'.1 hr.1, hr.2⟩)
      (fun r hr ↦ halpha r ⟨le_trans hs'.1 hr.1, hr.2⟩)
      (fun r hr ↦ hP r ⟨le_trans hs'.1 hr.1, hr.2⟩)
      (fun r hr ↦ hP r ⟨le_trans hs'.1 hr.1, hr.2⟩)
      (fun r hr ↦ hDP r ⟨le_trans hs'.1 hr.1, hr.2⟩)
      (fun r hr ↦ hDP r ⟨le_trans hs'.1 hr.1, hr.2⟩)
    dsimp only [N]
    rw [hpair]
  have hNint : IntervalIntegrable N MeasureTheory.volume 0 b := by
    rw [intervalIntegrable_congr (f := N) (g := fun _ : Real ↦ N b) (by
      intro s hs
      exact hNconst s (Set.uIoc_subset_uIcc hs))]
    exact intervalIntegrable_const
  have hNintegral :
      (∫ s in (0 : Real)..b, N s) =
        (1 / (2 * b)) *
          (S.base.metric (T - b ^ 2)).inner (alpha b) (P b) (P b) := by
    calc
      (∫ s in (0 : Real)..b, N s) = ∫ _s in (0 : Real)..b, N b :=
        intervalIntegral.integral_congr hNconst
      _ = (1 / (2 * b)) *
          (S.base.metric (T - b ^ 2)).inner (alpha b) (P b) (P b) := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, N]
        field_simp [hb.ne']
  unfold lRegularizedIndex
  rw [intervalIntegral.integral_congr hpt]
  rw [intervalIntegral.integral_sub (hIint.add hNint) hRint,
    intervalIntegral.integral_add hIint hNint,
    intervalIntegral.integral_sub hIint hRint, hNintegral]
  ring

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/AdaptedField.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/Trace.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem lRegularizedIndex_trace_linear_cutoff
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M)
    (P : Fin (Module.finrank Real E) → ∀ s, TangentSpace I (alpha s))
    (a b : Real) (hab : a < b)
    (ht : ∀ s ∈ Set.Icc a b, T - s ^ 2 ∈ D.regular)
    (halpha : ∀ s ∈ Set.Icc a b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s)
    (hP : ∀ i s, s ∈ Set.Icc a b →
      DifferentiableAt Real (chartRepAt (I := I) alpha (P i) s) s)
    (hDP : ∀ i, IsLAdapted S T alpha (P i) (Set.Icc a b))
    (hON : ∀ i j,
      (S.base.metric (T - b ^ 2)).inner (alpha b) (P i b) (P j b) =
        if i = j then 1 else 0)
    (hIint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ ((s - a) / (b - a)) ^ 2 *
        lRegularizedIndexIntegrand S T alpha (P i) (P i) s)
      MeasureTheory.volume a b)
    (hRint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (2 * s * (s - a) / (b - a) ^ 2) *
        S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P i s) (P i s)))
      MeasureTheory.volume a b) :
    ∑ i : Fin (Module.finrank Real E),
        lRegularizedIndex S T alpha (fun s ↦ ((s - a) / (b - a)) • P i s)
          (fun s ↦ ((s - a) / (b - a)) • P i s) a b =
      (Module.finrank Real E : Real) / (2 * (b - a)) +
        ∫ s in a..b,
          (((s - a) / (b - a)) ^ 2 *
              ∑ i : Fin (Module.finrank Real E),
                lRegularizedIndexIntegrand S T alpha (P i) (P i) s) -
            (2 * s * (s - a) / (b - a) ^ 2) *
              S.scalar (T - s ^ 2) (alpha s) := by
  classical
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hONs (s : Real) (hs : s ∈ Set.Icc a b)
      (i j : Fin (Module.finrank Real E)) :
      (S.base.metric (T - s ^ 2)).inner (alpha s) (P i s) (P j s) =
        if i = j then 1 else 0 := by
    rw [metric_inner_eq_of_isLAdapted (I := I) S hS T alpha (P i) (P j) hs.2
      (fun r hr ↦ ht r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ halpha r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ hP i r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ hP j r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ hDP i r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr ↦ hDP j r ⟨le_trans hs.1 hr.1, hr.2⟩)]
    exact hON i j
  have hRic (s : Real) (hs : s ∈ Set.Icc a b) :
      ∑ i : Fin (Module.finrank Real E),
          S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P i s) (P i s)) =
        S.scalar (T - s ^ 2) (alpha s) := by
    let g := S.base.metric (T - s ^ 2)
    let x := alpha s
    calc
      ∑ i : Fin (Module.finrank Real E),
          S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P i s) (P i s)) =
          ∑ i : Fin (Module.finrank Real E),
            ricciTensor (I := I) g x (P i s) (P i s) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact metricRicciAt_apply_eq_ricciTensor (I := I) g x (P i s) (P i s)
      _ = scalarCurv (I := I) g x :=
        (scalarCurv_eq_orthonormal_trace (I := I) g x (fun i ↦ P i s)
          (hONs s hs)).symm
      _ = metricScalarAt (I := I) g x :=
        (metricScalar_eq_scal (I := I) g x).symm
      _ = S.scalar (T - s ^ 2) (alpha s) := rfl
  have hidx (i : Fin (Module.finrank Real E)) :
      lRegularizedIndex S T alpha (fun s ↦ ((s - a) / (b - a)) • P i s)
          (fun s ↦ ((s - a) / (b - a)) • P i s) a b =
        (1 / (2 * (b - a))) *
            (S.base.metric (T - b ^ 2)).inner (alpha b) (P i b) (P i b) +
          ∫ s in a..b,
            (((s - a) / (b - a)) ^ 2 *
                lRegularizedIndexIntegrand S T alpha (P i) (P i) s -
              (2 * s * (s - a) / (b - a) ^ 2) *
                S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P i s) (P i s))) := by
    let f : Real → Real := fun s ↦ (s - a) / (b - a)
    let F : Real → Real := fun s ↦
      ((s - a) / (b - a)) ^ 2 * lRegularizedIndexIntegrand S T alpha (P i) (P i) s
    let N : Real → Real := fun s ↦
      (1 / (2 * (b - a) ^ 2)) *
        (S.base.metric (T - s ^ 2)).inner (alpha s) (P i s) (P i s)
    let R : Real → Real := fun s ↦
      (2 * s * (s - a) / (b - a) ^ 2) *
        S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P i s) (P i s))
    have hpt : ∀ s ∈ Set.uIcc a b,
        lRegularizedIndexIntegrand S T alpha (fun r ↦ f r • P i r)
            (fun r ↦ f r • P i r) s = F s + N s - R s := by
      intro s hs
      have hs' : s ∈ Set.Icc a b := by
        simpa only [Set.uIcc_of_le hab.le] using hs
      have hf : DifferentiableAt Real f s := by
        exact (((hasDerivAt_id s).sub_const a).div_const (b - a)).differentiableAt
      have hderiv : deriv f s = 1 / (b - a) := by
        exact (((hasDerivAt_id s).sub_const a).div_const (b - a)).deriv
      have hbase := lRegularizedIndexIntegrand_smul_function_self_of_isLAdaptedAt (I := I) S T alpha (P i) f s hf
        (hP i s hs') (hDP i s hs')
      rw [hbase, hderiv]
      dsimp only [f, F, N, R]
      field_simp [hba]
    have hNconst : ∀ s ∈ Set.uIcc a b, N s = N b := by
      intro s hs
      have hs' : s ∈ Set.Icc a b := by
        simpa only [Set.uIcc_of_le hab.le] using hs
      have hpair := metric_inner_eq_of_isLAdapted (I := I) S hS T alpha (P i) (P i) hs'.2
        (fun r hr ↦ ht r ⟨le_trans hs'.1 hr.1, hr.2⟩)
        (fun r hr ↦ halpha r ⟨le_trans hs'.1 hr.1, hr.2⟩)
        (fun r hr ↦ hP i r ⟨le_trans hs'.1 hr.1, hr.2⟩)
        (fun r hr ↦ hP i r ⟨le_trans hs'.1 hr.1, hr.2⟩)
        (fun r hr ↦ hDP i r ⟨le_trans hs'.1 hr.1, hr.2⟩)
        (fun r hr ↦ hDP i r ⟨le_trans hs'.1 hr.1, hr.2⟩)
      dsimp only [N]
      rw [hpair]
    have hNint : IntervalIntegrable N MeasureTheory.volume a b := by
      rw [intervalIntegrable_congr (f := N) (g := fun _ : Real ↦ N b) (by
        intro s hs
        exact hNconst s (Set.uIoc_subset_uIcc hs))]
      exact intervalIntegrable_const
    have hNintegral :
        (∫ s in a..b, N s) =
          (1 / (2 * (b - a))) *
            (S.base.metric (T - b ^ 2)).inner (alpha b) (P i b) (P i b) := by
      calc
        (∫ s in a..b, N s) = ∫ _s in a..b, N b :=
          intervalIntegral.integral_congr hNconst
        _ = (1 / (2 * (b - a))) *
            (S.base.metric (T - b ^ 2)).inner (alpha b) (P i b) (P i b) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul, N]
          field_simp [hba]
    unfold lRegularizedIndex
    change (∫ s in a..b,
      lRegularizedIndexIntegrand S T alpha (fun r ↦ f r • P i r)
        (fun r ↦ f r • P i r) s) = _
    rw [intervalIntegral.integral_congr hpt]
    rw [intervalIntegral.integral_sub ((hIint i).add hNint) (hRint i),
      intervalIntegral.integral_add (hIint i) hNint,
      intervalIntegral.integral_sub (hIint i) (hRint i), hNintegral]
    ring
  rw [Finset.sum_congr rfl (fun i _ ↦ hidx i)]
  rw [Finset.sum_add_distrib]
  have hint (i : Fin (Module.finrank Real E)) : IntervalIntegrable
      (fun s : Real ↦
        ((s - a) / (b - a)) ^ 2 * lRegularizedIndexIntegrand S T alpha (P i) (P i) s -
          (2 * s * (s - a) / (b - a) ^ 2) *
            S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P i s) (P i s)))
      MeasureTheory.volume a b :=
    (hIint i).sub (hRint i)
  rw [← intervalIntegral.integral_finsetSum
    (s := (Finset.univ : Finset (Fin (Module.finrank Real E))))
    (f := fun i s ↦
      ((s - a) / (b - a)) ^ 2 * lRegularizedIndexIntegrand S T alpha (P i) (P i) s -
        (2 * s * (s - a) / (b - a) ^ 2) *
          S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P i s) (P i s)))
    (fun i _ ↦ hint i)]
  apply congrArg₂ (· + ·)
  · simp_rw [hON, ite_eq_left]
    rw [Finset.sum_const, Finset.card_fin]
    simp only [nsmul_eq_mul]
    field_simp [hba]
  · apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc a b := by
      simpa only [Set.uIcc_of_le hab.le] using hs
    dsimp only
    calc
      ∑ i : Fin (Module.finrank Real E),
          (((s - a) / (b - a)) ^ 2 * lRegularizedIndexIntegrand S T alpha (P i) (P i) s -
            (2 * s * (s - a) / (b - a) ^ 2) *
              S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P i s) (P i s))) =
          ((s - a) / (b - a)) ^ 2 *
              ∑ i : Fin (Module.finrank Real E),
                lRegularizedIndexIntegrand S T alpha (P i) (P i) s -
            (2 * s * (s - a) / (b - a) ^ 2) *
              ∑ i : Fin (Module.finrank Real E),
                S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P i s) (P i s)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = ((s - a) / (b - a)) ^ 2 *
              ∑ i : Fin (Module.finrank Real E),
                lRegularizedIndexIntegrand S T alpha (P i) (P i) s -
            (2 * s * (s - a) / (b - a) ^ 2) *
              S.scalar (T - s ^ 2) (alpha s) := by
          rw [hRic s hs']

omit [InnerProductSpace Real E] in
omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem lRegularizedIndex_trace_linear_cutoff_zero
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M)
    (P : Fin (Module.finrank Real E) → ∀ s, TangentSpace I (alpha s))
    (b : Real) (hb : 0 < b)
    (ht : ∀ s ∈ Set.Icc (0 : Real) b, T - s ^ 2 ∈ D.regular)
    (halpha : ∀ s ∈ Set.Icc (0 : Real) b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s)
    (hP : ∀ i s, s ∈ Set.Icc (0 : Real) b →
      DifferentiableAt Real (chartRepAt (I := I) alpha (P i) s) s)
    (hDP : ∀ i, IsLAdapted S T alpha (P i) (Set.Icc (0 : Real) b))
    (hON : ∀ i j,
      (S.base.metric (T - b ^ 2)).inner (alpha b) (P i b) (P j b) =
        if i = j then 1 else 0)
    (hIint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (s / b) ^ 2 * lRegularizedIndexIntegrand S T alpha (P i) (P i) s)
      MeasureTheory.volume 0 b)
    (hRint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (2 * s ^ 2 / b ^ 2) *
        S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P i s) (P i s)))
      MeasureTheory.volume 0 b) :
    ∑ i : Fin (Module.finrank Real E),
        lRegularizedIndex S T alpha (fun s ↦ (s / b) • P i s)
          (fun s ↦ (s / b) • P i s) 0 b =
      (Module.finrank Real E : Real) / (2 * b) +
        ∫ s in (0 : Real)..b,
          ((s / b) ^ 2 *
              ∑ i : Fin (Module.finrank Real E),
                lRegularizedIndexIntegrand S T alpha (P i) (P i) s) -
            (2 * s ^ 2 / b ^ 2) * S.scalar (T - s ^ 2) (alpha s) := by
  have hIint' : ∀ i, IntervalIntegrable
      (fun s : Real ↦ ((s - 0) / (b - 0)) ^ 2 *
        lRegularizedIndexIntegrand S T alpha (P i) (P i) s)
      MeasureTheory.volume 0 b := by
    intro i
    simpa using hIint i
  have hRint' : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (2 * s * (s - 0) / (b - 0) ^ 2) *
        S.ricciAt (T - s ^ 2) (alpha s) (vec2 (P i s) (P i s)))
      MeasureTheory.volume 0 b := by
    intro i
    convert hRint i using 1
    funext s
    ring
  calc
    ∑ i : Fin (Module.finrank Real E),
          lRegularizedIndex S T alpha (fun s ↦ (s / b) • P i s)
            (fun s ↦ (s / b) • P i s) 0 b =
        (Module.finrank Real E : Real) / (2 * b) +
          ∫ s in (0 : Real)..b,
            ((s / b) ^ 2 *
                ∑ i : Fin (Module.finrank Real E),
                  lRegularizedIndexIntegrand S T alpha (P i) (P i) s) -
              (2 * s * s / b ^ 2) * S.scalar (T - s ^ 2) (alpha s) := by
        simpa only [sub_zero] using
          lRegularizedIndex_trace_linear_cutoff (I := I) S hS T alpha P 0 b hb ht halpha hP
            hDP hON hIint' hRint'
    _ = (Module.finrank Real E : Real) / (2 * b) +
          ∫ s in (0 : Real)..b,
            ((s / b) ^ 2 *
                ∑ i : Fin (Module.finrank Real E),
                  lRegularizedIndexIntegrand S T alpha (P i) (P i) s) -
              (2 * s ^ 2 / b ^ 2) * S.scalar (T - s ^ 2) (alpha s) := by
        apply congrArg ((Module.finrank Real E : Real) / (2 * b) + ·)
        apply intervalIntegral.integral_congr
        intro s _
        ring

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/Trace.lean ======
