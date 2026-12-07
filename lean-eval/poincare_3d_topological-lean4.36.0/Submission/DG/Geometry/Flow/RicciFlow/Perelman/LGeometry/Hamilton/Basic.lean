-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/LaplacianBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/TraceDensity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Hamilton/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.Trace
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Basic
import Submission.DG.Geometry.Curvature.CurvatureOperator.Derivatives.RicciEndomorphism
import Submission.DG.Analysis.Calculus.Derivative.Curve
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.SpeedBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/LaplacianBound.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : RealTimeInterval}

omit [FiniteDimensional Real E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
private theorem exists_basis_eq_gON
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∃ basis : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x),
      ∀ i, basis i = e i := by
  classical
  let cd : InnerProductSpace.Core Real (TangentSpace I x) :=
    g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun v : TangentSpace I x ↦ cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded Real
      {v : TangentSpace I x | RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace Real (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  have : Nonempty (Fin (Module.finrank Real E)) :=
    ⟨⟨0, NeZero.pos _⟩⟩
  have hinner : ∀ u v : TangentSpace I x,
      (inner Real u v : Real) = g.inner x u v := fun _ _ ↦ rfl
  have hon : Orthonormal Real e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner (e i) (e j)]
    exact hON i j
  have hcard : Fintype.card (Fin (Module.finrank Real E)) =
      Module.finrank Real (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  let basis : Module.Basis (Fin (Module.finrank Real E)) Real
      (TangentSpace I x) :=
    basisOfOrthonormalOfCardEqFinrank hon hcard
  refine ⟨basis, fun i ↦ ?_⟩
  exact congrFun (coe_basisOfOrthonormalOfCardEqFinrank hon hcard) i

theorem redLength_lap_le
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real) (x : M)
    {Z : TangentSpace I x} {tau : Real}
    (htau : 0 < tau) (hZ : Z ∈ lInjDomain S T x tau)
    (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve S T x Z s))
    {Ω : Set Real} (hΩ : IsOpen Ω)
    (hΩsegment : Set.Icc (0 : Real) (Real.sqrt tau) ⊆ Ω)
    (hW : ∀ i, ContMDiffOn (modelWithCornersSelf Real Real) I.tangent
      (8 : Nat)
      (fun s : Real ↦ (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _))
        (lRegularizedCurve S T x Z s) ((s / Real.sqrt tau) • P i s) :
          TangentBundle I M)) Ω)
    (hP : ∀ i s, s ∈ Set.Icc (0 : Real) (Real.sqrt tau) →
      DifferentiableAt Real
        (chartRepAt (I := I) (lRegularizedCurve S T x Z) (P i) s) s)
    (hDP : ∀ i s, s ∈ Set.Icc (0 : Real) (Real.sqrt tau) →
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2))
          (lRegularizedCurve S T x Z) (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.base.metric (T - s ^ 2))
          (lRegularizedCurve S T x Z s) (P i s))
    (hON : ∀ i j,
      (S.base.metric (T - tau)).inner (lExp S T x Z tau)
          (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) =
        if i = j then 1 else 0)
    (hIint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (s / Real.sqrt tau) ^ 2 *
        lRegularizedIndexIntegrand S T (lRegularizedCurve S T x Z) (P i) (P i) s)
      MeasureTheory.volume 0 (Real.sqrt tau))
    (hRint : ∀ i, IntervalIntegrable
      (fun s : Real ↦ (2 * s ^ 2 / (Real.sqrt tau) ^ 2) *
        S.ricciAt (T - s ^ 2) (lRegularizedCurve S T x Z s)
          (vec2 (P i s) (P i s)))
      MeasureTheory.volume 0 (Real.sqrt tau)) :
    laplacian (I := I) (LeviCivita (I := I)
        (S.base.metric (T - tau))) (S.base.metric (T - tau))
        (fun y : M ↦ redLength S T x y tau) (lExp S T x Z tau) ≤
      (Module.finrank Real E : Real) / (2 * tau) +
        (1 / Real.sqrt tau) *
          ∫ s in (0 : Real)..Real.sqrt tau,
            ((s / Real.sqrt tau) ^ 2 *
                ∑ i : Fin (Module.finrank Real E),
                  lRegularizedIndexIntegrand S T (lRegularizedCurve S T x Z) (P i) (P i) s) -
              (2 * s ^ 2 / (Real.sqrt tau) ^ 2) *
                S.scalar (T - s ^ 2) (lRegularizedCurve S T x Z s) := by
  classical
  let b : Real := Real.sqrt tau
  let alpha : Real → M := lRegularizedCurve S T x Z
  let y : M := lExp S T x Z tau
  let g : SmoothRiemannianMetric I M := S.base.metric (T - tau)
  rcases hZ with ⟨sigma, hsigma, hmin⟩
  have hZinj : Z ∈ lInjDomain S T x tau := ⟨sigma, hsigma, hmin⟩
  have hminTau : (Z, tau) ∈ lMinDomain S T x :=
    lMinDomain_down S hS T x Z hmin htau hsigma.le
  have hdom : (Z, tau) ∈ lExpPosDom S T x :=
    ((mem_lMinDomain S T x Z tau).1 hminTau).1
  have hb : 0 < b := by
    simpa only [b] using Real.sqrt_pos.2 htau
  have hbdom : b ∈ lRegularizedDomain S T x Z := by
    simpa only [b] using
      ((mem_lExpPosDom S T x Z tau).1 hdom).2.2
  have hgeo := lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb hbdom
  have ht : ∀ s ∈ Set.Icc (0 : Real) b, T - s ^ 2 ∈ D.regular := by
    intro s hs
    exact (hgeo.2.2 s (by
      simpa only [Set.uIcc_of_le hb.le] using hs)).1
  have halpha : ∀ s ∈ Set.Icc (0 : Real) b,
      MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s := by
    intro s hs
    exact (hgeo.2.2 s (by
      simpa only [Set.uIcc_of_le hb.le] using hs)).2.1
  have hb_sq : b ^ 2 = tau := by
    simpa only [b] using Real.sq_sqrt htau.le
  have hONb : ∀ i j,
      (S.base.metric (T - b ^ 2)).inner (alpha b) (P i b) (P j b) =
        if i = j then 1 else 0 := by
    intro i j
    rw [hb_sq]
    change (S.base.metric (T - tau)).inner (lExp S T x Z tau)
      (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) = _
    exact hON i j
  have hgb : g = S.base.metric (T - b ^ 2) := by
    dsimp only [g]
    rw [hb_sq]
  have hyb : y = alpha b := by
    rfl
  obtain ⟨basis, hbasis⟩ :=
    exists_basis_eq_gON (I := I) g y (fun i ↦ P i b) (by
      intro i j
      rw [hgb, hyb]
      exact hONb i j)
  have hONbasis : ∀ i j,
      g.inner y (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    rw [hbasis i, hbasis j]
    rw [hgb, hyb]
    exact hONb i j
  obtain ⟨U, hUopen, hyU, hsmooth⟩ :=
    redLength_smooth S hS T x htau hZinj
  have hlap :
      laplacian (I := I) (LeviCivita (I := I) g) g
          (fun q : M ↦ redLength S T x q tau) y =
        ∑ i : Fin (Module.finrank Real E),
          hessFun (I := I) g (fun q : M ↦ redLength S T x q tau) y
            (P i b) (P i b) := by
    have hlap0 := lap_eq_hess_on (I := I) g hUopen hsmooth hyU
    have htrace :
        metricTracePair0SAt (I := I) g
            (hessTensorAt (I := I) g
              (fun q : M ↦ redLength S T x q tau) y) =
          ∑ i : Fin (Module.finrank Real E),
            hessFun (I := I) g (fun q : M ↦ redLength S T x q tau) y
              (P i b) (P i b) := by
      rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis
        (fun i j ↦ if i = j then (1 : Real) else 0)
        (DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g basis hONbasis)
        (hessTensorAt (I := I) g
          (fun q : M ↦ redLength S T x q tau) y)]
      simp only [hessTensorAt_apply]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl, one_mul, hbasis i]
      · intro j _ hji
        rw [ite_eq_right (fun hij ↦ hji hij.symm), zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    exact hlap0.trans htrace
  have hfield (i : Fin (Module.finrank Real E)) :
      hessFun (I := I) g (fun q : M ↦ redLength S T x q tau) y
          (P i b) (P i b) ≤
        lRegularizedIndex S T alpha (fun s ↦ (s / b) • P i s)
            (fun s ↦ (s / b) • P i s) 0 b / b := by
    have hW0 : (fun s ↦ (s / b) • P i s) 0 = 0 := by
      simp only [zero_div, zero_smul]
    have hWb : (fun s ↦ (s / b) • P i s) b = P i b := by
      change (b / b) • P i b = P i b
      rw [div_self hb.ne', one_smul]
    simpa only [g, y, alpha, b] using
      redLength_hess_le S hS T x htau hZinj (P i b)
        (fun s ↦ (s / b) • P i s) hΩ
        (by simpa only [b] using hΩsegment)
        (by simpa only [alpha, b] using hW i) hW0 hWb
  have htrace := lRegularizedIndex_trace_linear_cutoff_zero (I := I) S hS T alpha P b hb
    (by simpa only [alpha] using ht)
    (by simpa only [alpha] using halpha)
    (by simpa only [alpha, b] using hP)
    (by simpa only [alpha, b, IsLAdapted, IsLAdaptedAt] using hDP) hONb
    (by simpa only [alpha, b] using hIint)
    (by simpa only [alpha, b] using hRint)
  rw [show S.base.metric (T - tau) = g from rfl,
    show lExp S T x Z tau = y from rfl, hlap]
  calc
    (∑ i : Fin (Module.finrank Real E),
        hessFun (I := I) g (fun q : M ↦ redLength S T x q tau) y
          (P i b) (P i b)) ≤
        ∑ i : Fin (Module.finrank Real E),
          lRegularizedIndex S T alpha (fun s ↦ (s / b) • P i s)
            (fun s ↦ (s / b) • P i s) 0 b / b :=
      Finset.sum_le_sum fun i _ ↦ hfield i
    _ = (∑ i : Fin (Module.finrank Real E),
          lRegularizedIndex S T alpha (fun s ↦ (s / b) • P i s)
            (fun s ↦ (s / b) • P i s) 0 b) / b := by
      rw [Finset.sum_div]
    _ = (Module.finrank Real E : Real) / (2 * tau) +
        (1 / Real.sqrt tau) *
          ∫ s in (0 : Real)..Real.sqrt tau,
            ((s / Real.sqrt tau) ^ 2 *
                ∑ i : Fin (Module.finrank Real E),
                  lRegularizedIndexIntegrand S T (lRegularizedCurve S T x Z) (P i) (P i) s) -
              (2 * s ^ 2 / (Real.sqrt tau) ^ 2) *
                S.scalar (T - s ^ 2) (lRegularizedCurve S T x Z s) := by
      rw [htrace]
      let A : Real :=
        ∫ s in (0 : Real)..b,
          ((s / b) ^ 2 *
              ∑ i : Fin (Module.finrank Real E),
                lRegularizedIndexIntegrand S T alpha (P i) (P i) s) -
            (2 * s ^ 2 / b ^ 2) * S.scalar (T - s ^ 2) (alpha s)
      change ((Module.finrank Real E : Real) / (2 * b) + A) / b =
        (Module.finrank Real E : Real) / (2 * tau) + (1 / b) * A
      rw [← hb_sq]
      field_simp [hb.ne']

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/ReducedLength/LaplacianBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/TraceDensity.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Bundle Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Tensor0SBundle

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

omit [FiniteDimensional Real E] [InnerProductSpace Real E]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem basis_eq_gON
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∃ basis : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x),
      ∀ i, basis i = e i := by
  classical
  let cd : InnerProductSpace.Core Real (TangentSpace I x) :=
    g.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun v : TangentSpace I x ↦ cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded Real
      {v : TangentSpace I x | RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded x
  let : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let : InnerProductSpace Real (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  have : Nonempty (Fin (Module.finrank Real E)) :=
    ⟨⟨0, NeZero.pos _⟩⟩
  have hon : Orthonormal Real e := by
    rw [orthonormal_iff_ite]
    intro i j
    change g.inner x (e i) (e j) = _
    exact hON i j
  have hcard : Fintype.card (Fin (Module.finrank Real E)) =
      Module.finrank Real (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  let basis : Module.Basis (Fin (Module.finrank Real E)) Real
      (TangentSpace I x) := basisOfOrthonormalOfCardEqFinrank hon hcard
  refine ⟨basis, fun i ↦ ?_⟩
  exact congrFun (coe_basisOfOrthonormalOfCardEqFinrank hon hcard) i

omit [InnerProductSpace Real E] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem sum_diag_eq_trace
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (B : Tensor0SSpace 2 I x) :
    ∑ i, B (vec2 (e i) (e i)) = metricTracePair0SAt (I := I) g B := by
  classical
  obtain ⟨basis, hbasis⟩ := basis_eq_gON (I := I) g x e hON
  have hONbasis : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    rw [hbasis i, hbasis j]
    exact hON i j
  have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g basis hONbasis
  rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis
    (identityInvMetric (Idx := Fin (Module.finrank Real E))) hinv]
  simp [identityInvMetric, diagonalInvMetric, hbasis]

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
private theorem sum_ricciSharp_sq
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∑ i, g.inner x (ricciSharp (I := I) g x (e i))
        (ricciSharp (I := I) g x (e i)) =
      normSq0S (I := I) g x 2 (metricRicci (I := I) (M := M) g x) := by
  classical
  obtain ⟨basis, hbasis⟩ := basis_eq_gON (I := I) g x e hON
  have hONbasis : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then 1 else 0 := by
    intro i j
    rw [hbasis i, hbasis j]
    exact hON i j
  have hinv := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g basis hONbasis
  rw [normSq0S_identity_eq_sum_sq (I := I) g x 2 basis hinv]
  rw [sum_fin_two_fun]
  apply Finset.sum_congr rfl
  intro i _
  rw [g_inner_eq_orthonormal_parseval_sum (I := I) g x
    (ricciSharp (I := I) g x (e i)) (ricciSharp (I := I) g x (e i)) e hON]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_ricciSharp (I := I) g x (e i) (e j),
    inner_ricciSharp_right (I := I) g x (e i) (e j)]
  simp only [component0S_apply, hbasis, metricRicci_apply]
  have hslots : (fun a : Fin 2 => e (if a = 0 then i else j)) =
      vec2 (e i) (e j) := by
    funext a
    fin_cases a <;> rfl
  rw [hslots, metricRicciAt_apply_eq_ricciTensor]
  ring

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
private theorem sum_rm04_diag
    (g : SmoothRiemannianMetric I M) (x : M) (A : TangentSpace I x)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∑ i, metricRm04 (I := I) (M := M) g x (vec4 (e i) A A (e i)) =
      metricRicci (I := I) (M := M) g x (vec2 A A) := by
  classical
  obtain ⟨Asec, hAsec⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A
  rw [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor]
  rw [ricciTensor_eq_orthonormal_trace (I := I) g x A A e hON]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨Esec, hEsec⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (e i)
  have hRm :=
    (metricCurvatureSections (I := I) (M := M) g).rm04Realizes Esec Asec Asec Esec x
  have hop := riemannOp_apply_smooth (cov := LeviCivita (I := I) g) (x := x)
    Esec.contMDiff Asec.contMDiff Asec.contMDiff
  rw [hEsec, hAsec] at hRm hop
  change (metricCurvatureSections (I := I) (M := M) g).rm04 x
      (vec4 (e i) A A (e i)) = _
  rw [hRm, hop]
  exact g.symm x _ _

omit [InnerProductSpace Real E] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem sum_hessian_diag
    (g : SmoothRiemannianMetric I M) (x : M) (f : M → Real)
    (hf : ContMDiff I (modelWithCornersSelf Real Real) ∞ f)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∑ i, hessianSec (I := I) (LeviCivita (I := I) g)
        (leviCivita_contMDiffCovariantDerivativeLocally (I := I) g)
        f hf x (vec2 (e i) (e i)) =
      laplacian (I := I) (LeviCivita (I := I) g) g f x := by
  have hmc : IsMetricCompatible (I := I) (LeviCivita (I := I) g) g := by
    simpa [LeviCivita] using
      (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g)
  have hreal := scalarLap_smooth (I := I) (M := M)
    (LeviCivita (I := I) g)
    (leviCivita_contMDiffCovariantDerivativeLocally (I := I) g)
    g hmc f hf (x := x)
  exact (sum_diag_eq_trace (I := I) g x e hON
    (hessianSec (I := I) (LeviCivita (I := I) g)
      (leviCivita_contMDiffCovariantDerivativeLocally (I := I) g) f hf x)).trans
    (ScalarLaplacianRealizesTraceAt.eq_trace
      (I := I) (LeviCivita (I := I) g) g f _ hreal).symm

omit [InnerProductSpace Real E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
private theorem totalNabla_ricci_apply
    (g : SmoothRiemannianMetric I M)
    (X V W : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) :
    totalNabla0SFun (𝕜 := Real) (I := I) 2 (LeviCivita (I := I) g)
        (metricRicci (I := I) (M := M) g) x (vec3 (X x) (V x) (W x)) =
      nablaRicci (I := I) g X V W x := by
  have htotal := totalNabla0SFun_apply_section (𝕜 := Real) (I := I) 2
    (LeviCivita (I := I) g) X (metricRicci (I := I) (M := M) g) x
    (vec2 (V x) (W x))
  have hslots : Fin.cons (X x) (vec2 (V x) (W x)) =
      vec3 (X x) (V x) (W x) := by
    funext i
    fin_cases i <;> rfl
  rw [← hslots, htotal]
  rw [nabla0S_two_apply (I := I) (LeviCivita (I := I) g) X V W
    (metricRicci (I := I) (M := M) g) x]
  unfold nablaRicci
  have hfun :
      (fun p : M => metricRicci (I := I) (M := M) g p
        (vec2 (V p) (W p))) =
      (fun p : M => ricciTensor (I := I) g p (V p) (W p)) := by
    funext p
    rw [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor]
  rw [hfun]
  simp only [metricRicci_apply, metricRicciAt_apply_eq_ricciTensor]

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
private theorem sum_nablaRicci_first
    (g : SmoothRiemannianMetric I M) (x : M) (A : TangentSpace I x)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∑ i, totalNabla0SFun (𝕜 := Real) (I := I) 2 (LeviCivita (I := I) g)
        (metricRicci (I := I) (M := M) g) x (vec3 A (e i) (e i)) =
      nablaScalar (I := I) g
        (ContMDiffSection.exists_eq_at
          (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose x := by
  classical
  let X := (ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose
  have hX : X x = A := (ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose_spec
  let dRic := totalNabla0SFun (𝕜 := Real) (I := I) 2 (LeviCivita (I := I) g)
    (metricRicci (I := I) (M := M) g) x
  let Q : Tensor0SSpace 2 I x := tensor0SCurry (I := I) 2 x dRic A
  let B : Fin (Module.finrank Real E) → TangentSpace I x :=
    fun i ↦ smoothOrthoFrame (I := I) g x i x
  have hBON : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0 :=
    fun i j ↦ smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have htrace := (sum_diag_eq_trace (I := I) g x e hON Q).trans
    (sum_diag_eq_trace (I := I) g x B hBON Q).symm
  have hQ (v : TangentSpace I x) : Q (vec2 v v) = dRic (vec3 A v v) := by
    change (tensor0SCurry (I := I) 2 x dRic A) (vec2 v v) = _
    rw [tensor0S_curry_apply_cons]
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [Finset.sum_congr rfl (fun i _ ↦ hQ (e i)),
    Finset.sum_congr rfl (fun i _ ↦ hQ (B i))] at htrace
  rw [htrace]
  rw [nablaScalar_eq_frame_trace_nablaRicci (I := I) g]
  apply Finset.sum_congr rfl
  intro i _
  let Bi : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨smoothOrthoFrame (I := I) g x i,
      smoothOrthoFrame_smooth (I := I) g x i⟩
  simpa only [hX, Bi, B, ContMDiffSection.coeFn_mk] using
    (totalNabla_ricci_apply (I := I) g X Bi Bi x)

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
private theorem sum_nablaRicci_div
    (g : SmoothRiemannianMetric I M) (x : M) (A : TangentSpace I x)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∑ i, totalNabla0SFun (𝕜 := Real) (I := I) 2 (LeviCivita (I := I) g)
        (metricRicci (I := I) (M := M) g) x (vec3 (e i) (e i) A) =
      (1 / 2 : Real) * nablaScalar (I := I) g
        (ContMDiffSection.exists_eq_at
          (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose x := by
  classical
  let X := (ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose
  have hX : X x = A := (ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose_spec
  let dRic := totalNabla0SFun (𝕜 := Real) (I := I) 2 (LeviCivita (I := I) g)
    (metricRicci (I := I) (M := M) g) x
  let dRic' : Tensor0SSpace 3 I x := dRic.domDomCongr (Equiv.swap 0 2)
  let Q : Tensor0SSpace 2 I x := tensor0SCurry (I := I) 2 x dRic' A
  let B : Fin (Module.finrank Real E) → TangentSpace I x :=
    fun i ↦ smoothOrthoFrame (I := I) g x i x
  have hBON : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0 :=
    fun i j ↦ smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have htrace := (sum_diag_eq_trace (I := I) g x e hON Q).trans
    (sum_diag_eq_trace (I := I) g x B hBON Q).symm
  have hQ (v : TangentSpace I x) : Q (vec2 v v) = dRic (vec3 v v A) := by
    change (tensor0SCurry (I := I) 2 x dRic' A) (vec2 v v) = _
    rw [tensor0S_curry_apply_cons]
    change dRic.domDomCongr (Equiv.swap 0 2) _ = _
    rw [Tensor0SSpace.domDomCongr_apply]
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [Finset.sum_congr rfl (fun i _ ↦ hQ (e i)),
    Finset.sum_congr rfl (fun i _ ↦ hQ (B i))] at htrace
  rw [htrace]
  rw [← contracted_second_bianchi (I := I) g X.contMDiff]
  apply Finset.sum_congr rfl
  intro i _
  let Bi : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨smoothOrthoFrame (I := I) g x i,
      smoothOrthoFrame_smooth (I := I) g x i⟩
  simpa only [hX, Bi, B, ContMDiffSection.coeFn_mk] using
    (totalNabla_ricci_apply (I := I) g Bi Bi X x)

omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lRegularizedIndexIntegrand_trace
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M)
    (P : Fin (Module.finrank Real E) → ∀ r, TangentSpace I (alpha r))
    (s : Real)
    (hDP : ∀ i,
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.base.metric (T - s ^ 2))
          (alpha s) (P i s))
    (hON : ∀ i j,
      (S.base.metric (T - s ^ 2)).inner (alpha s) (P i s) (P j s) =
        if i = j then 1 else 0) :
    ∑ i : Fin (Module.finrank Real E),
        lRegularizedIndexIntegrand S T alpha (P i) (P i) s =
      2 * s ^ 2 * ricciNorm (I := I) S (T - s ^ 2) (alpha s) -
        (1 / 2 : Real) * S.ricciAt (T - s ^ 2) (alpha s)
          (vec2 (lVelocity (I := I) alpha s) (lVelocity (I := I) alpha s)) +
        s ^ 2 * laplacian (I := I)
          (LeviCivita (I := I) (S.base.metric (T - s ^ 2)))
          (S.base.metric (T - s ^ 2)) (S.scalar (T - s ^ 2)) (alpha s) := by
  classical
  let t := T - s ^ 2
  let g := S.base.metric t
  let x := alpha s
  let A := lVelocity (I := I) alpha s
  let dRic := totalNabla0SFun (𝕜 := Real) (I := I) 2
    (S.base.connection t) (S.ricci t) x
  have hD :
      ∑ i, g.inner x
          (covDerivAlong (I := I) g alpha (P i) s)
          (covDerivAlong (I := I) g alpha (P i) s) =
        4 * s ^ 2 * ricciNorm (I := I) S t x := by
    simp_rw [g, t, x, hDP]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hsharp :
        ∑ i, (S.base.metric (T - s ^ 2)).inner (alpha s)
            (ricciSharp (I := I) (S.base.metric (T - s ^ 2)) (alpha s) (P i s))
            (ricciSharp (I := I) (S.base.metric (T - s ^ 2)) (alpha s) (P i s)) =
          ricciNorm (I := I) S (T - s ^ 2) (alpha s) := by
      simpa only [g, t, x, ricciNorm, SolutionOn.family, SolutionOn.ricci,
        SolutionFamily.ricci] using
        (sum_ricciSharp_sq (I := I) g x (fun i ↦ P i s) hON)
    rw [hsharp]
    ring
  have hRm :
      ∑ i, S.base.rm04 t x (vec4 (P i s) A A (P i s)) =
        S.ricciAt t x (vec2 A A) := by
    change ∑ i, metricRm04 (I := I) (M := M) g x
        (vec4 (P i s) A A (P i s)) =
      metricRicciAt (I := I) (M := M) g x (vec2 A A)
    simpa only [metricRicci_apply] using
      (sum_rm04_diag (I := I) g x A (fun i ↦ P i s) hON)
  have hHess :
      ∑ i, hessianSec (I := I) (S.base.connection t)
          (metricCov_smooth (I := I) g) (S.scalar t)
          (scalarSmoothOfSolution (I := I) S t) x (vec2 (P i s) (P i s)) =
        laplacian (I := I) (LeviCivita (I := I) g) g (S.scalar t) x := by
    change ∑ i, hessianSec (I := I) (LeviCivita (I := I) g)
        (leviCivita_contMDiffCovariantDerivativeLocally (I := I) g)
        (S.scalar t) (scalarSmoothOfSolution (I := I) S t) x
        (vec2 (P i s) (P i s)) =
      laplacian (I := I) (LeviCivita (I := I) g) g (S.scalar t) x
    exact sum_hessian_diag (I := I) g x (S.scalar t)
      (scalarSmoothOfSolution (I := I) S t) (fun i ↦ P i s) hON
  have hFirst :
      ∑ i, dRic (vec3 A (P i s) (P i s)) =
        nablaScalar (I := I) g
          (ContMDiffSection.exists_eq_at
            (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose x := by
    change ∑ i, totalNabla0SFun (𝕜 := Real) (I := I) 2
        (LeviCivita (I := I) g) (metricRicci (I := I) (M := M) g) x
        (vec3 A (P i s) (P i s)) = _
    exact sum_nablaRicci_first (I := I) g x A (fun i ↦ P i s) hON
  have hDiv :
      ∑ i, dRic (vec3 (P i s) (P i s) A) =
        (1 / 2 : Real) * nablaScalar (I := I) g
          (ContMDiffSection.exists_eq_at
            (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x A).choose x := by
    change ∑ i, totalNabla0SFun (𝕜 := Real) (I := I) 2
        (LeviCivita (I := I) g) (metricRicci (I := I) (M := M) g) x
        (vec3 (P i s) (P i s) A) = _
    exact sum_nablaRicci_div (I := I) g x A (fun i ↦ P i s) hON
  have hSymm (i : Fin (Module.finrank Real E)) :
      dRic (vec3 (P i s) A (P i s)) = dRic (vec3 (P i s) (P i s) A) := by
    change totalNabla0SFun (𝕜 := Real) (I := I) 2
        (LeviCivita (I := I) g) (metricRicci (I := I) (M := M) g) x
          (vec3 (P i s) A (P i s)) =
      totalNabla0SFun (𝕜 := Real) (I := I) 2
        (LeviCivita (I := I) g) (metricRicci (I := I) (M := M) g) x
          (vec3 (P i s) (P i s) A)
    exact metricNablaSymm (I := I) (M := M) g x (P i s) A (P i s)
  have hMid :
      (∑ i, dRic (vec3 (P i s) A (P i s))) =
        ∑ i, dRic (vec3 (P i s) (P i s) A) := by
    exact Finset.sum_congr rfl (fun i _ ↦ hSymm i)
  have hDeriv :
      (∑ i, dRic (vec3 A (P i s) (P i s))) -
          (∑ i, dRic (vec3 (P i s) A (P i s))) -
          (∑ i, dRic (vec3 (P i s) A (P i s))) = 0 := by
    rw [hMid]
    rw [hFirst, hDiv]
    ring
  change
    ∑ i, ((1 / 2 : Real) *
          (g.inner x (covDerivAlong (I := I) g alpha (P i) s)
              (covDerivAlong (I := I) g alpha (P i) s) -
            S.base.rm04 t x (vec4 (P i s) A A (P i s))) +
        s ^ 2 * hessianSec (I := I) (S.base.connection t)
          (metricCov_smooth (I := I) g) (S.scalar t)
          (scalarSmoothOfSolution (I := I) S t) x (vec2 (P i s) (P i s)) +
        s * (dRic (vec3 A (P i s) (P i s)) -
          dRic (vec3 (P i s) A (P i s)) -
          dRic (vec3 (P i s) A (P i s)))) =
      2 * s ^ 2 * ricciNorm (I := I) S t x -
        (1 / 2 : Real) * S.ricciAt t x (vec2 A A) +
        s ^ 2 * laplacian (I := I) (LeviCivita (I := I) g) g (S.scalar t) x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hD, hRm, hHess, hDeriv]
  ring

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Index/TraceDensity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Hamilton/Basic.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

section normedSpaceCompatibility

attribute [-instance] InnerProductSpace.toNormedSpace

open Bundle Set
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Tensor0SBundle
open MeasureTheory

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

noncomputable def lHamilton
    (S : SolutionOn (I := I) (M := M) D) (T tau : Real)
    (x : M) (X : TangentSpace I x) : Real :=
  let g := S.base.metric (T - tau)
  laplacian (I := I) (LeviCivita (I := I) g) g
      (S.scalar (T - tau)) x +
    2 * normSq0S (I := I) g x 2 (S.ricci (T - tau) x) -
    S.scalar (T - tau) x / tau -
    2 * g.inner x
      (gradientFun (I := I) g (S.scalar (T - tau)) x) X +
    2 * S.ricciAt (T - tau) x (vec2 X X)

omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lHamilton_eq
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T tau : Real)
    (ht : T - tau ∈ D.regular) (x : M) (X : TangentSpace I x) :
    lHamilton S T tau x X =
      -deriv (fun r : Real ↦ S.scalar (T - r) x) tau -
        S.scalar (T - tau) x / tau -
        2 * (S.base.metric (T - tau)).inner x
          (gradientFun (I := I) (S.base.metric (T - tau))
            (S.scalar (T - tau)) x) X +
        2 * S.ricciAt (T - tau) x (vec2 X X) := by
  let G := flowG (I := I) S
  have hbase :=
    (scalarEvolution_of_isSolution (I := I) S hS G
      (fun _ ↦ rfl) (fun _ ↦ rfl) ⟨T - tau, ht⟩ x).hasDerivAt
      (D.regular_mem_nhds ht)
  have hsub : HasDerivAt (fun r : Real ↦ T - r) (-1) tau := by
    have h :=
      (hasDerivAt_const (x := tau) (c := T)).sub (hasDerivAt_id (x := tau))
    have hfun : (fun _ : Real ↦ T) - id = fun r : Real ↦ T - r := by
      funext r
      rfl
    rw [hfun] at h
    simpa only [zero_sub] using h
  have hrev := hbase.comp tau hsub
  have hderiv :
      deriv (fun r : Real ↦ S.scalar (T - r) x) tau =
        -(laplacian (I := I) (LeviCivita (I := I)
              (S.base.metric (T - tau))) (S.base.metric (T - tau))
            (S.scalar (T - tau)) x +
          2 * normSq0S (I := I) (S.base.metric (T - tau)) x 2
            (S.ricci (T - tau) x)) := by
    have h :
        deriv (fun r : Real ↦ S.scalar (T - r) x) tau =
          (laplacian (I := I) (LeviCivita (I := I)
                (S.base.metric (T - tau))) (S.base.metric (T - tau))
              (S.scalar (T - tau)) x +
            2 * normSq0S (I := I) (S.base.metric (T - tau)) x 2
              (S.ricci (T - tau) x)) * (-1) := by
      have hr := hrev.deriv
      change deriv (fun r : Real ↦ S.scalar (T - r) x) tau = _ at hr
      simpa only [G, laplacianAt, flowG, SolutionOn.family,
        SolutionFamily.connection, LeviCivita] using hr
    calc
      deriv (fun r : Real ↦ S.scalar (T - r) x) tau = _ := h
      _ = _ := by ring
  rw [hderiv]
  unfold lHamilton
  ring

noncomputable def lHamSq
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (s : Real) : Real :=
  let t := T - s ^ 2
  let x := alpha s
  let g := S.base.metric t
  let A := lVelocity (I := I) alpha s
  s ^ 4 *
      (laplacian (I := I) (LeviCivita (I := I) g) g (S.scalar t) x +
        2 * normSq0S (I := I) g x 2 (S.ricci t x)) -
    s ^ 2 * S.scalar t x -
    s ^ 3 * g.inner x (gradientFun (I := I) g (S.scalar t) x) A +
    (s ^ 2 / 2) * S.ricciAt t x (vec2 A A)

omit [InnerProductSpace Real E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem lHamSq_eq
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (s : Real) (X : TangentSpace I (alpha s))
    (hA : lVelocity (I := I) alpha s = (2 * s) • X) :
    lHamSq S T alpha s =
      s ^ 4 * lHamilton S T (s ^ 2) (alpha s) X := by
  by_cases hs : s = 0
  · subst s
    simp [lHamSq, lHamilton]
  let t := T - s ^ 2
  let x := alpha s
  let g := S.base.metric t
  have hinner :
      g.inner x (gradientFun (I := I) g (S.scalar t) x) ((2 * s) • X) =
        (2 * s) * g.inner x
          (gradientFun (I := I) g (S.scalar t) x) X := by
    rw [(g.inner x (gradientFun (I := I) g (S.scalar t) x)).map_smul]
    rfl
  have hfun :
      vec2 (I := I) ((2 * s) • X) ((2 * s) • X) =
        fun i : Fin 2 ↦ (2 * s) • vec2 (I := I) X X i := by
    funext i
    fin_cases i <;> simp [vec2]
  have hric :
      S.ricciAt t x (vec2 (I := I) ((2 * s) • X) ((2 * s) • X)) =
        (2 * s) ^ 2 * S.ricciAt t x (vec2 (I := I) X X) := by
    rw [hfun]
    have hmap := (S.ricciAt t x).map_smul_univ
      (fun _ : Fin 2 ↦ 2 * s) (vec2 (I := I) X X)
    simpa [Fin.prod_univ_two, pow_two, smul_eq_mul] using hmap
  simp only [lHamSq, lHamilton]
  rw [hA, show T - s ^ 2 = t from rfl,
    show alpha s = x from rfl, hinner, hric]
  field_simp [hs]
  ring

omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lScalar_path_deriv
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M) {s : Real}
    (ht : T - s ^ 2 ∈ D.regular)
    (halpha : MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s) :
    HasDerivAt (fun r : Real ↦ S.scalar (T - r ^ 2) (alpha r))
      (-2 * s *
          (laplacian (I := I) (LeviCivita (I := I)
              (S.base.metric (T - s ^ 2))) (S.base.metric (T - s ^ 2))
              (S.scalar (T - s ^ 2)) (alpha s) +
            2 * normSq0S (I := I) (S.base.metric (T - s ^ 2))
              (alpha s) 2 (S.ricci (T - s ^ 2) (alpha s))) +
        (S.base.metric (T - s ^ 2)).inner (alpha s)
          (gradientFun (I := I) (S.base.metric (T - s ^ 2))
            (S.scalar (T - s ^ 2)) (alpha s))
          (lVelocity (I := I) alpha s)) s := by
  let time : Real → Real := fun r ↦ T - r ^ 2
  let F : Real × M → Real := fun p ↦ S.scalar p.1 p.2
  let J : Real → Real × M := fun r ↦ (time r, alpha r)
  have hFmd : MDifferentiableAt
      ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) F (J s) := by
    have hnh : D.regular ×ˢ (Set.univ : Set M) ∈ nhds (J s) := by
      apply (IsOpen.prod D.regular_isOpen isOpen_univ).mem_nhds
      exact ⟨by simpa only [J, time] using ht, Set.mem_univ _⟩
    exact ((scalar_joint (I := I) S hS).contMDiffAt hnh).mdifferentiableAt
      (by simp)
  have htimeC : ContMDiff (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) ∞ time := by
    exact contMDiff_const.sub (contMDiff_id.pow 2)
  have htimeM : MDifferentiableAt (modelWithCornersSelf Real Real)
      (modelWithCornersSelf Real Real) time s :=
    htimeC.mdifferentiableAt (x := s) (by simp)
  have hJmd : MDifferentiableAt (modelWithCornersSelf Real Real)
      ((modelWithCornersSelf Real Real).prod I) J s := by
    exact htimeM.prodMk halpha
  have hcurve :=
    DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along
      ((modelWithCornersSelf Real Real).prod I) F J s hFmd hJmd
  have htime : HasDerivAt time (-2 * s) s := by
    change HasDerivAt (fun r : Real ↦ T - r ^ 2) (-2 * s) s
    have h := (hasDerivAt_const (x := s) (c := T)).sub
      ((hasDerivAt_id (x := s)).pow 2)
    have hfun : (fun _ : Real ↦ T) - id ^ (2 : Nat) =
        fun r : Real ↦ T - r ^ 2 := by
      funext r
      rfl
    rw [hfun] at h
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hJderiv :
      (mfderiv (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod I) J s) 1 =
        ((-2 * s : Real), lVelocity (I := I) alpha s) := by
    have hJhas : HasMFDerivAt (modelWithCornersSelf Real Real)
        ((modelWithCornersSelf Real Real).prod I) J s
        ((mfderiv (modelWithCornersSelf Real Real)
            (modelWithCornersSelf Real Real) time s).prod
          (mfderiv (modelWithCornersSelf Real Real) I alpha s)) :=
      HasMFDerivAt.prodMk htimeM.hasMFDerivAt halpha.hasMFDerivAt
    rw [hJhas.mfderiv]
    change
      ((mfderiv (modelWithCornersSelf Real Real)
          (modelWithCornersSelf Real Real) time s) 1,
        (mfderiv (modelWithCornersSelf Real Real) I alpha s) 1) =
        ((-2 * s : Real), lVelocity (I := I) alpha s)
    congr 1
    rw [mfderiv_eq_fderiv]
    change (fderiv Real time s) 1 = -2 * s
    rw [fderiv_apply_one_eq_deriv, htime.deriv]
  have hbase :=
    (scalarEvolution_of_isSolution (I := I) S hS (flowG (I := I) S)
      (fun _ ↦ rfl) (fun _ ↦ rfl) ⟨T - s ^ 2, ht⟩ (alpha s)).hasDerivAt
      (D.regular_mem_nhds ht)
  apply hcurve.congr_deriv
  change NormedSpace.fromTangentSpace (F (J s))
      ((mfderiv ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) F (J s))
        ((mfderiv (modelWithCornersSelf Real Real)
          ((modelWithCornersSelf Real Real).prod I) J s) 1)) = _
  rw [hJderiv]
  have hsplit := mfderiv_prod_eq_add_apply
    (I := modelWithCornersSelf Real Real) (I' := I)
    (I'' := modelWithCornersSelf Real Real) (f := F)
    (p := J s)
    (v := ((-2 * s : Real), lVelocity (I := I) alpha s)) hFmd
  have hlin :
      NormedSpace.fromTangentSpace (F (J s))
          (mfderiv (modelWithCornersSelf Real Real)
              (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
              (T - s ^ 2) (-2 * s) +
            mfderiv I (modelWithCornersSelf Real Real)
              (fun x : M ↦ F (T - s ^ 2, x)) (alpha s)
              (lVelocity (I := I) alpha s)) =
        NormedSpace.fromTangentSpace (F (J s))
            (mfderiv (modelWithCornersSelf Real Real)
              (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
              (T - s ^ 2) (-2 * s)) +
          NormedSpace.fromTangentSpace (F (J s))
            (mfderiv I (modelWithCornersSelf Real Real)
              (fun x : M ↦ F (T - s ^ 2, x)) (alpha s)
              (lVelocity (I := I) alpha s)) := by
    simp [NormedSpace.fromTangentSpace, map_add]
  have hsplit0 :
      mfderiv ((modelWithCornersSelf Real Real).prod I)
          (modelWithCornersSelf Real Real) F (J s)
          ((-2 * s : Real), lVelocity (I := I) alpha s) =
        mfderiv (modelWithCornersSelf Real Real)
            (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
            (T - s ^ 2) (-2 * s) +
          mfderiv I (modelWithCornersSelf Real Real)
            (fun x : M ↦ F (T - s ^ 2, x)) (alpha s)
            (lVelocity (I := I) alpha s) := by
    exact hsplit
  have hsplitF := congrArg
    (NormedSpace.fromTangentSpace (F (J s))) hsplit0
  refine hsplitF.trans (hlin.trans ?_)
  congr 1
  · have hd :
        deriv (fun r : Real ↦ F (r, alpha s)) (T - s ^ 2) =
          NormedSpace.fromTangentSpace (F (J s))
            (mfderiv (modelWithCornersSelf Real Real)
              (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
              (T - s ^ 2) 1) := by
      rw [mfderiv_eq_fderiv]
      change deriv (fun r : Real ↦ F (r, alpha s)) (T - s ^ 2) =
        (fderiv Real (fun r : Real ↦ F (r, alpha s)) (T - s ^ 2)) 1
      rw [fderiv_apply_one_eq_deriv]
    calc
      NormedSpace.fromTangentSpace (F (J s))
          (mfderiv (modelWithCornersSelf Real Real)
            (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
            (T - s ^ 2) (-2 * s)) =
          (-2 * s) * NormedSpace.fromTangentSpace (F (J s))
            (mfderiv (modelWithCornersSelf Real Real)
              (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
              (T - s ^ 2) 1) := by
        have harg :
            mfderiv (modelWithCornersSelf Real Real)
                (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                (T - s ^ 2) (-2 * s) =
              (-2 * s) •
                mfderiv (modelWithCornersSelf Real Real)
                  (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                  (T - s ^ 2) 1 := by
          calc
            mfderiv (modelWithCornersSelf Real Real)
                (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                (T - s ^ 2) (-2 * s) =
              mfderiv (modelWithCornersSelf Real Real)
                (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                (T - s ^ 2) ((-2 * s) • (1 : Real)) := by
              exact congrArg
                (mfderiv (modelWithCornersSelf Real Real)
                  (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                  (T - s ^ 2))
                (show (-2 * s : Real) = (-2 * s) • (1 : Real) by simp)
            _ = (-2 * s) •
                mfderiv (modelWithCornersSelf Real Real)
                  (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                  (T - s ^ 2) 1 :=
              (mfderiv (modelWithCornersSelf Real Real)
                (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                (T - s ^ 2)).map_smul (-2 * s) (1 : Real)
        calc
          NormedSpace.fromTangentSpace (F (J s))
              (mfderiv (modelWithCornersSelf Real Real)
                (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                (T - s ^ 2) (-2 * s)) =
              NormedSpace.fromTangentSpace (F (J s))
                ((-2 * s) •
                  mfderiv (modelWithCornersSelf Real Real)
                    (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                    (T - s ^ 2) 1) :=
            congrArg (NormedSpace.fromTangentSpace (F (J s))) harg
          _ = (-2 * s) * NormedSpace.fromTangentSpace (F (J s))
              (mfderiv (modelWithCornersSelf Real Real)
                (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                (T - s ^ 2) 1) := by
            simpa only [smul_eq_mul] using
              (NormedSpace.fromTangentSpace (F (J s))).map_smul
                (-2 * s)
                ((mfderiv (modelWithCornersSelf Real Real)
                  (modelWithCornersSelf Real Real) (fun r ↦ F (r, alpha s))
                  (T - s ^ 2)) 1)
      _ = -2 * s *
          (laplacian (I := I) (LeviCivita (I := I)
              (S.base.metric (T - s ^ 2))) (S.base.metric (T - s ^ 2))
              (S.scalar (T - s ^ 2)) (alpha s) +
            2 * normSq0S (I := I) (S.base.metric (T - s ^ 2))
              (alpha s) 2 (S.ricci (T - s ^ 2) (alpha s))) := by
        rw [← hd]
        simpa only [F, laplacianAt, flowG, SolutionOn.family,
          SolutionFamily.connection, LeviCivita] using
          congrArg (fun q : Real ↦ (-2 * s) * q) hbase.deriv
  · have hinner := inner_gradientFun (I := I)
        (S.base.metric (T - s ^ 2)) (S.scalar (T - s ^ 2)) (alpha s)
        (lVelocity (I := I) alpha s)
    symm
    rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv] at hinner
    simpa only [F, J, time] using hinner

omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lTrace_deriv
    [NeZero (Module.finrank Real E)]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (alpha : Real → M)
    (P : Fin (Module.finrank Real E) → ∀ r, TangentSpace I (alpha r))
    (s : Real)
    (ht : T - s ^ 2 ∈ D.regular)
    (halpha : MDifferentiableAt (modelWithCornersSelf Real Real) I alpha s)
    (hDP : ∀ i,
      covDerivAlong (I := I) (S.base.metric (T - s ^ 2)) alpha (P i) s =
        (-2 * s) • ricciSharp (I := I) (S.base.metric (T - s ^ 2))
          (alpha s) (P i s))
    (hON : ∀ i j,
      (S.base.metric (T - s ^ 2)).inner (alpha s) (P i s) (P j s) =
        if i = j then 1 else 0) :
    HasDerivAt
      (fun r : Real ↦ r ^ 3 * S.scalar (T - r ^ 2) (alpha r))
      (-lHamSq S T alpha s -
        (s ^ 2 * ∑ i : Fin (Module.finrank Real E),
            lRegularizedIndexIntegrand S T alpha (P i) (P i) s -
          2 * s ^ 2 * S.scalar (T - s ^ 2) (alpha s))) s := by
  have hR := lScalar_path_deriv S hS T alpha ht halpha
  have hF := (hasDerivAt_pow 3 s).mul hR
  have htrace := lRegularizedIndexIntegrand_trace S T alpha P s hDP hON
  apply hF.congr_deriv
  rw [htrace]
  simp only [lHamSq, ricciNorm, SolutionOn.family_metric]
  ring

noncomputable def lK
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (alpha : Real → M) (b : Real) : Real :=
  2 * ∫ s in (0 : Real)..b, lHamSq S T alpha s

omit [InnerProductSpace Real E] [I.Boundaryless] [SigmaCompactSpace M] in
theorem lK_sq
    (S : SolutionOn (I := I) (M := M) D) (T : Real)
    (gamma : Real → M) (b : Real) (hb : 0 ≤ b) :
    lK S T (squareReparametrization gamma) b =
      ∫ rho in (0 : Real)..b ^ 2,
        rho * Real.sqrt rho *
          lHamilton S T rho (gamma rho) (lVelocity (I := I) gamma rho) := by
  let k : Real → Real := fun rho ↦
    rho * Real.sqrt rho *
      lHamilton S T rho (gamma rho) (lVelocity (I := I) gamma rho)
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := k) (f := fun s : Real ↦ s ^ 2)
      (f' := fun s : Real ↦ 2 * s) (a := (0 : Real)) (b := b)
      (continuous_id.fun_pow 2).continuousOn
      (by
        intro s _hs
        simpa using hasDerivAt_pow 2 s)
      (by
        intro s hs
        rw [min_eq_left hb, max_eq_right hb] at hs
        exact mul_nonneg (by norm_num) hs.1.le)
  have hpoint : ∀ s ∈ Set.uIcc (0 : Real) b,
      2 * lHamSq S T (squareReparametrization gamma) s =
        (k ∘ fun r : Real ↦ r ^ 2) s * (2 * s) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst s
      simp [lHamSq, k]
    · have hsI : s ∈ Set.Icc (0 : Real) b := by
        simpa only [Set.uIcc_of_le hb] using hs
      have hspos : 0 < s := lt_of_le_of_ne hsI.1 (Ne.symm hs0)
      rw [lHamSq_eq S T (squareReparametrization gamma) s
        (lVelocity (I := I) gamma (s ^ 2))
        (lVelocity_squareReparametrization_of_pos (I := I) gamma s hspos)]
      simp only [k, Function.comp_apply, squareReparametrization, Real.sqrt_sq hspos.le]
      ring
  rw [lK, ← intervalIntegral.integral_const_mul]
  calc
    (∫ s in (0 : Real)..b, 2 * lHamSq S T (squareReparametrization gamma) s) =
        ∫ s in (0 : Real)..b, (k ∘ fun r : Real ↦ r ^ 2) s * (2 * s) := by
      exact intervalIntegral.integral_congr hpoint
    _ = ∫ rho in (0 : Real)..b ^ 2, k rho := by
      simpa [k] using hsub

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lLagMul_deriv
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    {alpha : Real → M} {J : Set Real} {x : M}
    {Z : TangentSpace I x}
    (halpha : IsLRegularizedCurveOn S T alpha J x Z)
    {s : Real} (hs : s ∈ J) :
    HasDerivAt (fun r ↦ r * lRegularizedLagrangian S T alpha r)
      (lRegularizedLagrangian S T alpha s - 4 * lHamSq S T alpha s) s := by
  let R : Real → Real := fun r ↦ S.scalar (T - r ^ 2) (alpha r)
  let U : Real → Real := lRegularizedSpeedSq S T alpha
  let F : Real → Real := fun r ↦ r ^ 3 * R r + (r / 4) * U r
  have hR := lScalar_path_deriv S hS T alpha
    (halpha.2.2 s hs).1 (halpha.2.2 s hs).2.1
  have hU := hasDerivAt_lRegularizedSpeedSq (I := I) S hS T halpha hs
  have hF : HasDerivAt F (lRegularizedLagrangian S T alpha s / 2 -
      2 * lHamSq S T alpha s) s := by
    have hout := ((hasDerivAt_pow 3 s).mul hR).add
      (((hasDerivAt_id s).div_const 4).mul hU)
    apply hout.congr_deriv
    simp only [id_eq, lRegularizedLagrangian, lRegularizedSpeedSq, lHamSq]
    ring
  have hscaled := hF.const_mul 2
  have hfun : (fun r ↦ 2 * F r) =
      fun r ↦ r * lRegularizedLagrangian S T alpha r := by
    funext r
    simp only [F, R, U, lRegularizedLagrangian, lRegularizedSpeedSq]
    ring
  rw [hfun] at hscaled
  apply hscaled.congr_deriv
  ring

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lK_energy_eq
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    {alpha : Real → M} {x : M} {Z : TangentSpace I x}
    (b : Real)
    (halpha : IsLRegularizedCurveOn S T alpha (Set.uIcc (0 : Real) b) x Z)
    (hLag : IntervalIntegrable (lRegularizedLagrangian S T alpha)
      MeasureTheory.volume 0 b)
    (hHam : IntervalIntegrable (lHamSq S T alpha)
      MeasureTheory.volume 0 b) :
    lK S T alpha b =
      (lRegularizedAction S T alpha 0 b - b * lRegularizedLagrangian S T alpha b) / 2 := by
  have hdiff : IntervalIntegrable
      (fun s ↦ lRegularizedLagrangian S T alpha s - 4 * lHamSq S T alpha s)
      MeasureTheory.volume 0 b := hLag.sub (hHam.const_mul 4)
  have hFTC :
      (∫ s in (0 : Real)..b,
          (lRegularizedLagrangian S T alpha s - 4 * lHamSq S T alpha s)) =
        b * lRegularizedLagrangian S T alpha b := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ lLagMul_deriv S hS T halpha hs) hdiff
      |>.trans (by ring)
  rw [intervalIntegral.integral_sub hLag (hHam.const_mul 4),
    intervalIntegral.integral_const_mul] at hFTC
  rw [lRegularizedAction, lK]
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
theorem lRayLag_int
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (x : M) (Z : TangentSpace I x) {b : Real}
    (hb : 0 < b) (hbdom : b ∈ lRegularizedDomain S T x Z) :
    IntervalIntegrable
      (lRegularizedLagrangian S T (lRegularizedCurve S T x Z)) MeasureTheory.volume 0 b := by
  let U : Set Real := lRegularizedDomain S T x Z
  let alpha : Real → M := lRegularizedCurve S T x Z
  let z : E := Z
  have hpair : ContDiff Real ∞ (fun s : Real ↦ (z, s)) :=
    contDiff_const.prodMk contDiff_id
  have hlag : ContDiffOn Real ∞ (lRegularizedLagrangian S T alpha) U := by
    change ContDiffOn Real ∞
      ((fun q : E × Real ↦
        lRegularizedLagrangian S T (fun s ↦ lRegularizedCurve S T x q.1 s) q.2) ∘
          fun s : Real ↦ (z, s)) U
    exact (contDiffOn_lRegularizedLagrangian_lRegularizedCurve S hS T x).comp hpair.contDiffOn
      (fun s (hs : s ∈ U) ↦ by
        change s ∈ lRegularizedDomain S T x z
        change s ∈ lRegularizedDomain S T x Z at hs
        exact hs)
  have hseg : Set.Icc (0 : Real) b ⊆ U := by
    intro s hs
    simpa only [U] using lRegularizedDomain_segment S T x Z hbdom hs.1 hs.2
  exact (hlag.continuousOn.mono hseg).intervalIntegrable_of_Icc hb.le

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lRayHam_int
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (x : M) (Z : TangentSpace I x) {b : Real}
    (hb : 0 < b) (hbdom : b ∈ lRegularizedDomain S T x Z) :
    IntervalIntegrable
      (lHamSq S T (lRegularizedCurve S T x Z)) MeasureTheory.volume 0 b := by
  let U : Set Real := lRegularizedDomain S T x Z
  let alpha : Real → M := lRegularizedCurve S T x Z
  let z : E := Z
  let F : Real → Real := fun s ↦ s * lRegularizedLagrangian S T alpha s
  have hpair : ContDiff Real ∞ (fun s : Real ↦ (z, s)) :=
    contDiff_const.prodMk contDiff_id
  have hlag : ContDiffOn Real ∞ (lRegularizedLagrangian S T alpha) U := by
    change ContDiffOn Real ∞
      ((fun q : E × Real ↦
        lRegularizedLagrangian S T (fun s ↦ lRegularizedCurve S T x q.1 s) q.2) ∘
          fun s : Real ↦ (z, s)) U
    exact (contDiffOn_lRegularizedLagrangian_lRegularizedCurve S hS T x).comp hpair.contDiffOn
      (fun s (hs : s ∈ U) ↦ by
        change s ∈ lRegularizedDomain S T x z
        change s ∈ lRegularizedDomain S T x Z at hs
        exact hs)
  have hF : ContDiffOn Real ∞ F U := by
    simpa only [F, id_eq] using contDiff_id.contDiffOn.mul hlag
  have hUopen : IsOpen U := by
    simpa only [U] using lRegularizedDomain_isOpen S T x Z
  have hseg : Set.Icc (0 : Real) b ⊆ U := by
    intro s hs
    simpa only [U] using lRegularizedDomain_segment S T x Z hbdom hs.1 hs.2
  have hFdcont : ContinuousOn (deriv F) (Set.Icc (0 : Real) b) :=
    (hF.continuousOn_deriv_of_isOpen hUopen (by simp)).mono hseg
  have hFdint : IntervalIntegrable (deriv F)
      MeasureTheory.volume 0 b :=
    hFdcont.intervalIntegrable_of_Icc hb.le
  have hLagInt : IntervalIntegrable (lRegularizedLagrangian S T alpha)
      MeasureTheory.volume 0 b := by
    simpa only [alpha] using lRayLag_int S hS T x Z hb hbdom
  have hright : IntervalIntegrable
      (fun s ↦ (lRegularizedLagrangian S T alpha s - deriv F s) / 4)
      MeasureTheory.volume 0 b := (hLagInt.sub hFdint).div_const 4
  have hgeo := lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb hbdom
  refine hright.congr ?_
  intro s hs
  have hs' : s ∈ Set.Ioc (0 : Real) b := by
    simpa only [Set.uIoc_of_le hb.le] using hs
  have hsIcc : s ∈ Set.Icc (0 : Real) b := ⟨hs'.1.le, hs'.2⟩
  have hpoint := (lLagMul_deriv S hS T hgeo
    (by simpa only [Set.uIcc_of_le hb.le] using hsIcc)).deriv
  have hpoint' : deriv F s =
      lRegularizedLagrangian S T alpha s - 4 * lHamSq S T alpha s := by
    simpa only [F, alpha] using hpoint
  change (lRegularizedLagrangian S T alpha s - deriv F s) / 4 =
    lHamSq S T alpha s
  rw [hpoint']
  ring

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [InnerProductSpace Real E] in
omit [SigmaCompactSpace M] in
theorem lK_ray_energy
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : Real)
    (x : M) (Z : TangentSpace I x) {b : Real}
    (hb : 0 < b) (hbdom : b ∈ lRegularizedDomain S T x Z) :
    lK S T (lRegularizedCurve S T x Z) b =
      (lRegularizedAction S T (lRegularizedCurve S T x Z) 0 b -
        b * lRegularizedLagrangian S T (lRegularizedCurve S T x Z) b) / 2 := by
  exact lK_energy_eq S hS T b
    (lRegularizedCurve_isLRegularizedCurveOn (I := I) S hS T x Z hb hbdom)
    (lRayLag_int S hS T x Z hb hbdom)
    (lRayHam_int S hS T x Z hb hbdom)

end normedSpaceCompatibility

end DifferentialGeometry.PDE.RicciFlow.Perelman

noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem integral_lHamSq_eq_boundary_of_geodesic
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (α : ℝ → M) {a b : ℝ} (hab : a ≤ b)
    (hgeo : IsLRegularizedGeodesicOn S T α (Ioo a b))
    (hcont : ContinuousOn (lRegularizedLagrangian S T α) (Icc a b))
    (hHam : IntervalIntegrable (lHamSq S T α) volume a b) :
    4 * ∫ r in a..b, lHamSq S T α r =
      lRegularizedAction S T α a b -
        (b * lRegularizedLagrangian S T α b - a * lRegularizedLagrangian S T α a) := by
  have hLag : IntervalIntegrable (lRegularizedLagrangian S T α) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hcurve : IsLRegularizedCurveOn S T α (Ioo a b) (α 0)
      ((1 / 2 : ℝ) • lVelocity (I := I) α 0) := by
    refine ⟨rfl, ?_, hgeo⟩
    rw [two_smul, ← add_smul]
    norm_num
  have hderiv (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun s : ℝ => s * lRegularizedLagrangian S T α s)
        (lRegularizedLagrangian S T α r - 4 * lHamSq S T α r) r :=
    lLagMul_deriv S hS T hcurve hr
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuousOn_id.mul hcont) hderiv (hLag.sub (hHam.const_mul 4))
  rw [intervalIntegral.integral_sub hLag (hHam.const_mul 4),
    intervalIntegral.integral_const_mul] at hFTC
  simp only [Pi.mul_apply, id_eq] at hFTC
  dsimp only [lRegularizedAction]
  linarith only [hFTC]

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Hamilton/Basic.lean ======
