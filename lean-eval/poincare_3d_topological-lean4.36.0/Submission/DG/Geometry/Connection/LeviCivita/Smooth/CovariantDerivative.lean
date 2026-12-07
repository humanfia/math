-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/LeviCivita/Characterization/Uniqueness.lean, DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/MetricFlatBasis.lean, DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/CovariantDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Submission.DG.Geometry.Connection.LeviCivita.Koszul.Formula
import Submission.DG.Geometry.Connection.MetricCompatibility.Defs
import Submission.DG.Geometry.Connection.LeviCivita.Characterization.Torsion
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Submission.DG.Geometry.Connection.LocalFrameRegularity
import Submission.DG.Tensor.RSTensor.Coordinates.BundleBasis
import Submission.DG.Geometry.Connection.TensorNabla.Connection.Smooth

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Characterization/Uniqueness.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Connection

open Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

def LeviCivitaConnectionUniqueOnSmooth
    (g : SmoothRiemannianMetric I M) : Prop :=
  forall cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _),
    CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ->
      CovariantDerivative.ContMDiffCovariantDerivative cov' ∞ ->
        IsLeviCivita (I := I) cov g ->
          IsLeviCivita (I := I) cov' g ->
            forall {x : M} (Y : (p : M) -> TangentSpace I p),
              MDiffAt (T% Y) x ->
                forall v : TangentSpace I x,
                  cov Y x v = cov' Y x v


omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivita_inner_eq_half_koszul
    {cov : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {g : SmoothRiemannianMetric I M}
    (hlc : IsLeviCivita (I := I) cov g)
    {X Y Z : (p : M) -> TangentSpace I p} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hZ : MDiffAt (T% Z) x) :
    g.inner x (cov Y x (X x)) (Z x) =
      (1 / 2 : Real) * koszulScalar (I := I) g X Y Z x := by
  have hmc := metricCompatible_of_isLeviCivita (I := I) hlc
  have htf := torsionFree_of_isLeviCivita (I := I) hlc
  have hXYZ := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
    (I := I) hmc (X x) hY hZ
  have hYZX := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
    (I := I) hmc (Y x) hZ hX
  have hZXY := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
    (I := I) hmc (Z x) hX hY
  have htYZ := torsion_free_apply (I := I) htf (X := Y) (Y := Z) hY hZ
  have htZX := torsion_free_apply (I := I) htf (X := Z) (Y := X) hZ hX
  have htXY := torsion_free_apply (I := I) htf (X := X) (Y := Y) hX hY
  change directionalDerivAlong (I := I) X
      (fun y : M => g.inner y (Y y) (Z y)) x =
    g.inner x (cov Y x (X x)) (Z x) +
      g.inner x (Y x) (cov Z x (X x)) at hXYZ
  change directionalDerivAlong (I := I) Y
      (fun y : M => g.inner y (Z y) (X y)) x =
    g.inner x (cov Z x (Y x)) (X x) +
      g.inner x (Z x) (cov X x (Y x)) at hYZX
  change directionalDerivAlong (I := I) Z
      (fun y : M => g.inner y (X y) (Y y)) x =
    g.inner x (cov X x (Z x)) (Y x) +
      g.inner x (X x) (cov Y x (Z x)) at hZXY
  unfold koszulScalar
  rw [hXYZ, hYZX, hZXY, ← htYZ, ← htZX, ← htXY]
  simp only [map_sub]
  rw [g.symm x (cov Z x (Y x)) (X x)]
  rw [g.symm x (Z x) (cov X x (Y x))]
  rw [g.symm x (cov X x (Z x)) (Y x)]
  rw [g.symm x (X x) (cov Y x (Z x))]
  rw [g.symm x (Y x) (cov Z x (X x))]
  rw [← g.symm x (cov Y x (X x)) (Z x)]
  ring

omit [SigmaCompactSpace M] [T2Space M] in
theorem coordinateFrame_christoffel_formula_point_of_isLeviCivita
    {cov : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    (g : SmoothRiemannianMetric I M)
    (hLC : IsLeviCivita (I := I) cov g)
    (x0 : M) {x : M} (hx : x ∈ coordinateFrameSet (I := I) x0)
    (gInv : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real)
    (hinv : MetricInverseInBasis (I := I) g x
      (coordinateFrameAtBasis (I := I) x0 hx) gInv)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    christoffelSymbolInFrame cov
        (coordinateFrameAt (I := I) x0)
        (coordinateFrameAt_isLocalFrame_one (I := I) x0) x i j k =
      (1 / 2 : Real) *
        ∑ l : CoordinateIdx (𝕜 := Real) E,
          gInv k l *
            (directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x0 i)
                (fun y : M =>
                  g.inner y (coordinateFrameAt (I := I) x0 j y)
                    (coordinateFrameAt (I := I) x0 l y)) x +
              directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x0 j)
                (fun y : M =>
                  g.inner y (coordinateFrameAt (I := I) x0 i y)
                    (coordinateFrameAt (I := I) x0 l y)) x -
              directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x0 l)
                (fun y : M =>
                  g.inner y (coordinateFrameAt (I := I) x0 i y)
                    (coordinateFrameAt (I := I) x0 j y)) x) := by
  classical
  let frame := coordinateFrameAt (I := I) x0
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x0
  let basis := coordinateFrameAtBasis (I := I) x0 hx
  let A : TangentSpace I x := (cov (frame j) x) (frame i x)
  have hdiff :
      ∀ a : CoordinateIdx (𝕜 := Real) E, MDiffAt (T% (frame a)) x := by
    intro a
    exact (((coordinateFrameAt_isLocalFrame (I := I) x0).contMDiffAt
      (coordinateFrameSet_open (I := I) x0) hx a).mdifferentiableAt
        (by simp))
  have hcoeff :
      christoffelSymbolInFrame cov frame hframe x i j k = basis.coord k A := by
    unfold christoffelSymbolInFrame A
    have hbasis :
        hframe.toBasisAt hx = basis := by
      ext a
      rw [IsLocalFrameOn.toBasisAt_coe]
      rw [coordinateFrameAt_basis_apply]
    unfold IsLocalFrameOn.coeff
    rw [dite_eq_left hx, hbasis]
  have hcoord :
      basis.coord k A =
        ∑ l : CoordinateIdx (𝕜 := Real) E, gInv k l * g.inner x (basis l) A :=
    coordinate_basis_coord_eq_sum_inv_metric_inner
      (I := I) g basis gInv hinv k A
  have hinner :
      ∀ l : CoordinateIdx (𝕜 := Real) E,
        g.inner x (basis l) A =
          (1 / 2 : Real) *
            koszulScalar (I := I) g (frame i) (frame j) (frame l) x := by
    intro l
    have hKos := leviCivita_inner_eq_half_koszul
      (I := I) (cov := cov) (g := g) hLC
      (X := frame i) (Y := frame j) (Z := frame l)
      (x := x) (hdiff i) (hdiff j) (hdiff l)
    calc
      g.inner x (basis l) A = g.inner x A (basis l) := by
        exact g.symm x (basis l) A
      _ = (1 / 2 : Real) *
            koszulScalar (I := I) g (frame i) (frame j) (frame l) x := by
        simpa [A, basis, frame] using hKos
  rw [hcoeff, hcoord]
  calc
    (∑ l : CoordinateIdx (𝕜 := Real) E, gInv k l * g.inner x (basis l) A)
        = ∑ l : CoordinateIdx (𝕜 := Real) E,
            gInv k l * ((1 / 2 : Real) *
              koszulScalar (I := I) g (frame i) (frame j) (frame l) x) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hinner l]
    _ = (1 / 2 : Real) *
        ∑ l : CoordinateIdx (𝕜 := Real) E,
          gInv k l * koszulScalar (I := I) g (frame i) (frame j) (frame l) x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
    _ = (1 / 2 : Real) *
        ∑ l : CoordinateIdx (𝕜 := Real) E,
          gInv k l *
            (directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x0 i)
                (fun y : M =>
                  g.inner y (coordinateFrameAt (I := I) x0 j y)
                    (coordinateFrameAt (I := I) x0 l y)) x +
              directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x0 j)
                (fun y : M =>
                  g.inner y (coordinateFrameAt (I := I) x0 i y)
                    (coordinateFrameAt (I := I) x0 l y)) x -
              directionalDerivAlong (I := I) (coordinateFrameAt (I := I) x0 l)
                (fun y : M =>
                  g.inner y (coordinateFrameAt (I := I) x0 i y)
                    (coordinateFrameAt (I := I) x0 j y)) x) := by
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [koszulScalar_coordinateFrame_eq_metric_derivs_of_mem
            (I := I) g x0 hx i j l]

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivita_apply_eq_of_smooth
    {cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {g : SmoothRiemannianMetric I M}
    (hcov : IsLeviCivita (I := I) cov g)
    (hcov' : IsLeviCivita (I := I) cov' g)
    {X Y : (p : M) -> TangentSpace I p} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov Y x (X x) = cov' Y x (X x) := by
  apply metricFlatLinear_injective (I := I) g x
  ext v
  simp only [metricFlatLinear_apply]
  let Z : (p : M) -> TangentSpace I p := tangentConstAt (I := I) x v
  have hZ : MDiffAt (T% Z) x :=
    mdifferentiableAt_tangentConstAt_self (I := I) x v
  have hleft := leviCivita_inner_eq_half_koszul
    (I := I) (cov := cov) (g := g) hcov
    (X := X) (Y := Y) (Z := Z) hX hY hZ
  have hright := leviCivita_inner_eq_half_koszul
    (I := I) (cov := cov') (g := g) hcov'
    (X := X) (Y := Y) (Z := Z) hX hY hZ
  have hZx : Z x = v := by
    change tangentConstAt (I := I) x v x = v
    rw [tangentConstAt_self]
  rw [hZx] at hleft hright
  exact hleft.trans hright.symm


omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivita_apply_eq_of_smooth_direction
    {cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _)}
    {g : SmoothRiemannianMetric I M}
    (hcov : IsLeviCivita (I := I) cov g)
    (hcov' : IsLeviCivita (I := I) cov' g)
    {x : M} (Y : (p : M) -> TangentSpace I p)
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    cov Y x v = cov' Y x v := by
  let X : (p : M) -> TangentSpace I p := tangentConstAt (I := I) x v
  have hX : MDiffAt (T% X) x :=
    mdifferentiableAt_tangentConstAt_self (I := I) x v
  have h := leviCivita_apply_eq_of_smooth
    (I := I) (cov := cov) (cov' := cov') (g := g)
    hcov hcov' (X := X) (Y := Y) hX hY
  have hXx : X x = v := by
    change tangentConstAt (I := I) x v x = v
    rw [tangentConstAt_self]
  rw [hXx] at h
  exact h


omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnectionUniqueOnSmooth
    (g : SmoothRiemannianMetric I M) :
    LeviCivitaConnectionUniqueOnSmooth (I := I) g := by
  intro cov cov' _hcovSmooth _hcov'Smooth hcov hcov' x Y hY v
  exact leviCivita_apply_eq_of_smooth_direction
    (I := I) (cov := cov) (cov' := cov') (g := g)
    hcov hcov' (x := x) Y hY v

end DifferentialGeometry.Geometry.Connection
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Characterization/Uniqueness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/MetricFlatBasis.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section


namespace DifferentialGeometry.Geometry.Connection

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnectionOfMetric_isLeviCivita_smoothFile
    (g : SmoothRiemannianMetric I M) :
    IsLeviCivita (I := I) (leviCivitaConnectionOfMetric (I := I) g) g :=
  leviCivitaConnectionOfMetric_isLeviCivita (I := I) g

private def localMetricCoeff
    {ι : Type*}
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E) (g : SmoothRiemannianMetric I M)
    (i j : ι) (y : M) : Real :=
  g.inner y (e.localFrame b i y) (e.localFrame b j y)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem localFrame_contMDiffAt
    {ι : Type*}
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    {x : M} (hx : x ∈ e.baseSet) (i : ι) :
    ContMDiffAt I (I.prod 𝓘(Real, E)) ∞ (T% (e.localFrame b i)) x :=
  (e.isLocalFrameOn_localFrame_baseSet I ∞ b).contMDiffAt
    e.open_baseSet hx i

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem localMetricCoeff_contMDiffAt
    {ι : Type*}
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet)
    (i j : ι) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y : M => localMetricCoeff (I := I) e b g i j y) x := by
  have hg :
      ContMDiffAt I
        (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) ∞
        (fun y : M =>
          (⟨y, g.inner y⟩ :
            TotalSpace (E →L[Real] E →L[Real] Real)
              (fun y : M =>
                TangentSpace I y →L[Real] TangentSpace I y →L[Real] Real)))
        x :=
    (g.contMDiff.contMDiffAt (x := x)).of_le (by simp)
  have hi := localFrame_contMDiffAt (I := I) e b hx i
  have hj := localFrame_contMDiffAt (I := I) e b hx j
  have htotal :
      ContMDiffAt I (I.prod 𝓘(Real, Real)) ∞
        (fun y : M =>
          (⟨y, localMetricCoeff (I := I) e b g i j y⟩ :
            TotalSpace Real (Bundle.Trivial M Real))) x := by
    simpa [localMetricCoeff] using
      ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) hg hi hj
  rw [contMDiffAt_totalSpace] at htotal
  exact htotal.2

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem localMetricCoeff_deriv_contMDiffAt
    {ι : Type*}
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet)
    (a i j : ι) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y : M =>
        mvfderiv (I := I)
          (fun q : M => localMetricCoeff (I := I) e b g i j q)
          y (e.localFrame b a y)) x := by
  exact mvfderiv_apply_contMDiffAt_of_section
    (I := I)
    (f := fun q : M => localMetricCoeff (I := I) e b g i j q)
    (X := e.localFrame b a)
    (localMetricCoeff_contMDiffAt (I := I) e b g hx i j)
    (localFrame_contMDiffAt (I := I) e b hx a)

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] in
private theorem localMetricBracket_contMDiffAt
    {ι : Type*}
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet)
    (i j k : ι) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y : M =>
        g.inner y (e.localFrame b i y)
          (VectorField.mlieBracket I (e.localFrame b j) (e.localFrame b k) y)) x := by
  have : IsManifold I (minSmoothness Real 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (inferInstance : IsManifold I 2 M)
  have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M := by
    change IsManifold I ∞ M
    infer_instance
  have hi := localFrame_contMDiffAt (I := I) e b hx i
  have hj := localFrame_contMDiffAt (I := I) e b hx j
  have hk := localFrame_contMDiffAt (I := I) e b hx k
  have hbr :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
        (T% (VectorField.mlieBracket I (e.localFrame b j) (e.localFrame b k))) x := by
    simpa using
      (ContMDiffAt.mlieBracket_vectorField
        (I := I) (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞))
        hj hk (by simp))
  have hg :
      ContMDiffAt I
        (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) ∞
        (fun y : M =>
          (⟨y, g.inner y⟩ :
            TotalSpace (E →L[Real] E →L[Real] Real)
              (fun y : M =>
                TangentSpace I y →L[Real] TangentSpace I y →L[Real] Real)))
        x :=
    (g.contMDiff.contMDiffAt (x := x)).of_le (by simp)
  have htotal :
      ContMDiffAt I (I.prod 𝓘(Real, Real)) ∞
        (fun y : M =>
          (⟨y,
            g.inner y (e.localFrame b i y)
              (VectorField.mlieBracket I (e.localFrame b j) (e.localFrame b k) y)⟩ :
            TotalSpace Real (Bundle.Trivial M Real))) x := by
    exact ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) hg hi hbr
  rw [contMDiffAt_totalSpace] at htotal
  exact htotal.2

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] in
private theorem koszulScalar_localFrame_contMDiffAt
    {ι : Type*}
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet)
    (i j k : ι) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y : M =>
        koszulScalar (I := I) g (e.localFrame b i) (e.localFrame b j)
          (e.localFrame b k) y) x := by
  have h1 := localMetricCoeff_deriv_contMDiffAt (I := I) e b g hx i j k
  have h2 := localMetricCoeff_deriv_contMDiffAt (I := I) e b g hx j k i
  have h3 := localMetricCoeff_deriv_contMDiffAt (I := I) e b g hx k i j
  have h4 := localMetricBracket_contMDiffAt (I := I) e b g hx i j k
  have h5 := localMetricBracket_contMDiffAt (I := I) e b g hx j k i
  have h6 := localMetricBracket_contMDiffAt (I := I) e b g hx k i j
  have hsum := (((h1.add h2).sub h3).sub h4).add h5 |>.add h6
  simp only [localMetricCoeff] at hsum
  unfold koszulScalar directionalDerivAlong
  refine hsum.congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun _ => rfl


private noncomputable def coordCLM {ι : Type*} (b : Module.Basis ι Real E) (i : ι) :
    E →L[Real] Real :=
  LinearMap.toContinuousLinearMap (b.coord i)


private noncomputable def basisBilin {ι : Type*} (b : Module.Basis ι Real E) (i j : ι) :
    E →L[Real] E →L[Real] Real :=
  (coordCLM (E := E) b i).smulRight (coordCLM (E := E) b j)

omit [CompleteSpace E] in
private theorem basisBilin_apply {ι : Type*} (b : Module.Basis ι Real E) (i j : ι)
    (v w : E) :
    basisBilin (E := E) b i j v w = b.coord i v * b.coord j w := by
  simp [basisBilin, coordCLM]

noncomputable def localMetricFlatBasis {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) (y : M) :
    E →L[Real] E →L[Real] Real :=
  ∑ i : ι, ∑ j : ι,
    localMetricCoeff (I := I) e b g i j y • basisBilin (E := E) b i j

omit [SigmaCompactSpace M] [T2Space M] in
omit [CompleteSpace E] in
private theorem localMetricFlatBasis_apply {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) (y : M) (v w : E) :
    localMetricFlatBasis (I := I) e b g y v w =
      ∑ i : ι, ∑ j : ι,
        localMetricCoeff (I := I) e b g i j y * b.coord i v * b.coord j w := by
  simp [localMetricFlatBasis, basisBilin_apply, mul_assoc]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem localFrame_sum_coord_smul
    {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    {x : M} (hx : x ∈ e.baseSet) (v : E) :
    (∑ i : ι, b.coord i v • e.localFrame b i x) = e.symmL Real x v := by
  calc
    (∑ i : ι, b.coord i v • e.localFrame b i x)
        = ∑ i : ι, b.coord i v • e.symmL Real x (b i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [e.localFrame_apply_of_mem_baseSet (b := b) hx]
          exact congrArg ((b.coord i v) • ·) (e.symmL_apply hx (b i)).symm
    _ = e.symmL Real x (∑ i : ι, b.coord i v • b i) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp [map_smul]
    _ = e.symmL Real x v := by
          have hsum : (∑ i : ι, b.coord i v • b i) = v := by
            simp [b.sum_repr v]
          rw [hsum]

omit [SigmaCompactSpace M] [T2Space M] in
omit [CompleteSpace E] in
theorem localMetricFlatBasis_eq_inner {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet) (v w : E) :
    localMetricFlatBasis (I := I) e b g x v w =
      g.inner x (e.symmL Real x v) (e.symmL Real x w) := by
  have hv := localFrame_sum_coord_smul (I := I) e b hx v
  have hw := localFrame_sum_coord_smul (I := I) e b hx w
  calc
    localMetricFlatBasis (I := I) e b g x v w
        = g.inner x
            (∑ i : ι, b.coord i v • e.localFrame b i x)
            (∑ j : ι, b.coord j w • e.localFrame b j x) := by
          suffices h :
              ∑ i, ∑ j, (b.repr v) i *
                  ((b.repr w) j * ((g.inner x) (e.localFrame b i x)) (e.localFrame b j x)) =
                ∑ i, ∑ j, (b.repr v) j *
                  ((b.repr w) i * ((g.inner x) (e.localFrame b j x)) (e.localFrame b i x)) by
            simpa [localMetricFlatBasis_apply, localMetricCoeff, map_sum, map_smul,
              smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_comm] using h
          conv_rhs => rw [Finset.sum_comm]
    _ = g.inner x (e.symmL Real x v) (e.symmL Real x w) := by
          rw [hv, hw]

omit [SigmaCompactSpace M] [T2Space M] in
omit [CompleteSpace E] in
theorem localMetricFlatBasis_isInvertible {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet) :
    (localMetricFlatBasis (I := I) e b g x).IsInvertible := by
  have : CompleteSpace (E →L[Real] Real) := inferInstance
  let A : E →ₗ[Real] (E →L[Real] Real) :=
    (localMetricFlatBasis (I := I) e b g x).toLinearMap
  have hker : LinearMap.ker A = ⊥ := by
    ext v
    constructor
    · intro hv
      change A v = 0 at hv
      have hself :
          localMetricFlatBasis (I := I) e b g x v v = 0 := by
        exact congrArg (fun L : E →L[Real] Real => L v) hv
      have hinner :
          g.inner x (e.symmL Real x v) (e.symmL Real x v) = 0 := by
        simpa [localMetricFlatBasis_eq_inner (I := I) e b g hx v v] using hself
      by_contra hvne
      have hsymm_ne : e.symmL Real x v ≠ 0 := by
        intro hzero
        have hmap := congrArg (e.continuousLinearMapAt Real x) hzero
        have hcancel :
            e.continuousLinearMapAt Real x (e.symmL Real x v) = v :=
          e.continuousLinearMapAt_symmL (R := Real) hx v
        rw [hcancel] at hmap
        exact hvne (by simpa using hmap)
      exact False.elim ((ne_of_gt (g.pos x (e.symmL Real x v) hsymm_ne)) hinner)
    · intro hv
      have hv0 : v = 0 := by simpa using hv
      simp [A, hv0]
  have hdim :
      Module.finrank Real E = Module.finrank Real (E →L[Real] Real) := by
    calc
      Module.finrank Real E = Module.finrank Real (Module.Dual Real E) :=
        Subspace.dual_finrank_eq.symm
      _ = Module.finrank Real (E →L[Real] Real) :=
        (LinearMap.toContinuousLinearMap :
          (E →ₗ[Real] Real) ≃ₗ[Real] (E →L[Real] Real)).finrank_eq
  let Aequiv : E ≃ₗ[Real] (E →L[Real] Real) :=
    A.linearEquivOfInjective (LinearMap.ker_eq_bot.mp hker) hdim
  let Acle : E ≃L[Real] (E →L[Real] Real) :=
    Aequiv.toContinuousLinearEquiv
  have hA : (Acle : E →L[Real] E →L[Real] Real) =
      localMetricFlatBasis (I := I) e b g x := by
    ext v w
    change Aequiv v w = localMetricFlatBasis (I := I) e b g x v w
    rw [LinearMap.linearEquivOfInjective_apply]
    rfl
  rw [← hA]
  exact ContinuousLinearMap.isInvertible_equiv

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem localMetricFlatBasis_contMDiffAt {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet) :
    ContMDiffAt I 𝓘(Real, E →L[Real] E →L[Real] Real) ∞
      (fun y => localMetricFlatBasis (I := I) e b g y) x := by
  unfold localMetricFlatBasis
  refine ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => ?_
  exact (localMetricCoeff_contMDiffAt (I := I) e b g hx i j).smul contMDiffAt_const

private noncomputable def localInvMetricCoeff {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) (k l : ι) (y : M) : Real :=
  b.coord k
    ((ContinuousLinearMap.inverse (localMetricFlatBasis (I := I) e b g y))
      (coordCLM (E := E) b l))

omit [CompleteSpace E] in
omit [SigmaCompactSpace M] [T2Space M] in
private theorem localInvMetricCoeff_contMDiffAt_of_isInvertible {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet)
    (hInv : (localMetricFlatBasis (I := I) e b g x).IsInvertible) (k l : ι) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y : M => localInvMetricCoeff (I := I) e b g k l y) x := by
  have : CompleteSpace E := FiniteDimensional.complete Real E
  let εl : E →L[Real] Real := coordCLM (E := E) b l
  let εk : E →L[Real] Real := coordCLM (E := E) b k
  have hflat :=
    localMetricFlatBasis_contMDiffAt (I := I) e b g hx
  have hinv :
      ContMDiffAt I 𝓘(Real, (E →L[Real] Real) →L[Real] E) ∞
        (fun y : M =>
          ContinuousLinearMap.inverse (localMetricFlatBasis (I := I) e b g y)) x := by
    simpa [Function.comp_def] using
      (hInv.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp x hflat
  have happ :
      ContMDiffAt I 𝓘(Real, E) ∞
        (fun y : M =>
          ContinuousLinearMap.inverse (localMetricFlatBasis (I := I) e b g y) εl) x := by
    simpa [εl] using hinv.clm_apply contMDiffAt_const
  simpa [localInvMetricCoeff, εk, εl, coordCLM] using
    (contMDiffAt_const (c := εk)).clm_apply happ

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem localInvMetricCoeff_contMDiffAt {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet) (k l : ι) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y : M => localInvMetricCoeff (I := I) e b g k l y) x :=
  localInvMetricCoeff_contMDiffAt_of_isInvertible (I := I) e b g hx
    (localMetricFlatBasis_isInvertible (I := I) e b g hx) k l

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem coordGInvMdiff
    (g : SmoothRiemannianMetric I M) (x₀ : M) {x : M}
    (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (k l : CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M =>
        inverseMetricFlatModelInChartComponent (I := I) g x₀ k l
          (extChartAt I x₀ y)) x := by
  let e := coordinateTrivializationAt (I := I) x₀
  let b := Module.finBasis Real E
  have hxE : x ∈ e.baseSet := by
    simpa [e, coordinateFrameSet, coordinateTrivializationAt] using hx
  have hlocal :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => localInvMetricCoeff (I := I) e b g k l y) x :=
    (localInvMetricCoeff_contMDiffAt (I := I) e b g hxE k l).mdifferentiableAt
      (by simp)
  have heq :
      (fun y : M =>
        inverseMetricFlatModelInChartComponent (I := I) g x₀ k l
          (extChartAt I x₀ y))
        =ᶠ[nhds x]
      fun y : M => localInvMetricCoeff (I := I) e b g k l y := by
    filter_upwards [e.open_baseSet.mem_nhds hxE] with y hy
    have hyCoord : y ∈ coordinateFrameSet (I := I) x₀ := by
      simpa [e, coordinateFrameSet, coordinateTrivializationAt] using hy
    have hflat :
        metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ y) =
          localMetricFlatBasis (I := I) e b g y := by
      ext v w
      rw [flatChart_apply (I := I) g x₀ hyCoord v w]
      rw [localMetricFlatBasis_eq_inner (I := I) e b g hy v w]
    unfold inverseMetricFlatModelInChartComponent localInvMetricCoeff
    rw [hflat]
    simp [e, b, coordCLM]
  exact hlocal.congr_of_eventuallyEq heq

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem localMetricFlatBasis_eq_dual_sum {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) (x : M) (v : E) :
    localMetricFlatBasis (I := I) e b g x v =
      ∑ l : ι,
        localMetricFlatBasis (I := I) e b g x v (b l) • coordCLM (E := E) b l := by
  ext w
  calc
    localMetricFlatBasis (I := I) e b g x v w
        = localMetricFlatBasis (I := I) e b g x v
            (∑ l : ι, b.coord l w • b l) := by
          rw [show (∑ l : ι, b.coord l w • b l) = w by
            exact b.sum_repr w]
    _ = ∑ l : ι,
          localMetricFlatBasis (I := I) e b g x v (b l) *
            b.coord l w := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro l _
          simp [smul_eq_mul, mul_comm]
    _ = (∑ l : ι,
        localMetricFlatBasis (I := I) e b g x v (b l) • coordCLM (E := E) b l) w := by
          simp [coordCLM, smul_eq_mul]

omit [SigmaCompactSpace M] [T2Space M] in
omit [CompleteSpace E] in
private theorem basis_coord_eq_sum_localInvMetric_flat {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet)
    (k : ι) (v : E) :
    b.coord k v =
      ∑ l : ι,
        localInvMetricCoeff (I := I) e b g k l x *
          localMetricFlatBasis (I := I) e b g x v (b l) := by
  let A := localMetricFlatBasis (I := I) e b g x
  have hInv := localMetricFlatBasis_isInvertible (I := I) e b g hx
  calc
    b.coord k v = b.coord k (A.inverse (A v)) := by
      rw [hInv.inverse_apply_self]
    _ = b.coord k
        (A.inverse
          (∑ l : ι, A v (b l) • coordCLM (E := E) b l)) := by
          rw [← localMetricFlatBasis_eq_dual_sum (I := I) e b g x v]
    _ = ∑ l : ι, A v (b l) *
          b.coord k (A.inverse (coordCLM (E := E) b l)) := by
          simp [map_sum, map_smul, smul_eq_mul]
    _ = ∑ l : ι,
        localInvMetricCoeff (I := I) e b g k l x *
          localMetricFlatBasis (I := I) e b g x v (b l) := by
          apply Finset.sum_congr rfl
          intro l _
          simp [A, localInvMetricCoeff, mul_comm]

omit [SigmaCompactSpace M] [T2Space M] in
omit [CompleteSpace E] in
private theorem localFrame_coeff_eq_sum_localInvMetric_inner {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet)
    (k : ι) (V : TangentSpace I x) :
    e.localFrameCoeff I b k x V =
      ∑ l : ι,
        localInvMetricCoeff (I := I) e b g k l x *
          g.inner x (e.localFrame b l x) V := by
  let v : E := e.continuousLinearMapAt Real x V
  have hcoeff :
      e.localFrameCoeff I b k x V = b.coord k v := by
    classical
    let σ : (y : M) → TangentSpace I y := fun y => if h : x = y then h ▸ V else 0
    have hσx : σ x = V := by
      simp [σ]
    have hσ := Bundle.Trivialization.localFrameCoeff_apply_of_mem_baseSet
      (𝕜 := Real) (F := E) (V := (TangentSpace I : M → Type _)) (I := I)
      (e := e) (b := b) hx σ k
    rw [hσx] at hσ
    rw [hσ]
    simp [v, Bundle.Trivialization.basisAt, Bundle.Trivialization.continuousLinearMapAt_apply,
      e.coe_linearMapAt_of_mem hx]
  have hflat :
      ∀ l : ι,
        localMetricFlatBasis (I := I) e b g x v (b l) =
          g.inner x V (e.localFrame b l x) := by
    intro l
    have hv : e.symmL Real x v = V := by
      exact e.symmL_continuousLinearMapAt (R := Real) hx V
    have hl : e.symmL Real x (b l) = e.localFrame b l x := by
      rw [e.localFrame_apply_of_mem_baseSet (b := b) hx]
      exact e.symmL_apply hx (b l)
    rw [localMetricFlatBasis_eq_inner (I := I) e b g hx v (b l), hv, hl]
  rw [hcoeff, basis_coord_eq_sum_localInvMetric_flat (I := I) e b g hx]
  apply Finset.sum_congr rfl
  intro l _
  rw [hflat l, g.symm x V (e.localFrame b l x)]

omit [SigmaCompactSpace M] [T2Space M] in
private theorem lc_christoffel_eq_koszul_sum {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet)
    (i j k : ι) :
    e.localFrameCoeff I b k x
        ((leviCivitaConnectionOfMetric (I := I) g (e.localFrame b j) x)
          (e.localFrame b i x)) =
      (1 / 2 : Real) *
        ∑ l : ι,
          localInvMetricCoeff (I := I) e b g k l x *
            koszulScalar (I := I) g (e.localFrame b i) (e.localFrame b j)
              (e.localFrame b l) x := by
  let A : TangentSpace I x :=
    (leviCivitaConnectionOfMetric (I := I) g (e.localFrame b j) x)
      (e.localFrame b i x)
  have hcoeff := localFrame_coeff_eq_sum_localInvMetric_inner
    (I := I) e b g hx k A
  have hinner :
      ∀ l : ι,
        g.inner x (e.localFrame b l x) A =
          (1 / 2 : Real) *
            koszulScalar (I := I) g (e.localFrame b i) (e.localFrame b j)
              (e.localFrame b l) x := by
    intro l
    have hi := (localFrame_contMDiffAt (I := I) e b hx i).mdifferentiableAt (by simp)
    have hj := (localFrame_contMDiffAt (I := I) e b hx j).mdifferentiableAt (by simp)
    have hl := (localFrame_contMDiffAt (I := I) e b hx l).mdifferentiableAt (by simp)
    have hKos := leviCivitaConnectionOfMetric_inner_eq_koszulScalar
      (I := I) g (e.localFrame b i) (e.localFrame b j)
      (e.localFrame b l) x hi hj hl
    calc
      g.inner x (e.localFrame b l x) A = g.inner x A (e.localFrame b l x) := by
        exact g.symm x (e.localFrame b l x) A
      _ = (1 / 2 : Real) *
          koszulScalar (I := I) g (e.localFrame b i) (e.localFrame b j)
            (e.localFrame b l) x := by
          simpa [A] using hKos
  rw [hcoeff]
  calc
    (∑ l : ι,
        localInvMetricCoeff (I := I) e b g k l x * g.inner x (e.localFrame b l x) A)
        = ∑ l : ι,
            localInvMetricCoeff (I := I) e b g k l x *
              ((1 / 2 : Real) *
                koszulScalar (I := I) g (e.localFrame b i) (e.localFrame b j)
                  (e.localFrame b l) x) := by
          apply Finset.sum_congr rfl
          intro l _
          rw [hinner l]
    _ = (1 / 2 : Real) *
        ∑ l : ι,
          localInvMetricCoeff (I := I) e b g k l x *
            koszulScalar (I := I) g (e.localFrame b i) (e.localFrame b j)
              (e.localFrame b l) x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          ring

omit [SigmaCompactSpace M] [T2Space M] in
theorem lc_christoffel_contMDiffAt {ι : Type*} [Finite ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ e.baseSet)
    (i j k : ι) :
    ContMDiffAt I 𝓘(Real, Real) ∞
      (fun y : M =>
        e.localFrameCoeff I b k y
          ((leviCivitaConnectionOfMetric (I := I) g (e.localFrame b j) y)
            (e.localFrame b i y))) x := by
  have hRhs :
      ContMDiffAt I 𝓘(Real, Real) ∞
        (fun y : M =>
          (1 / 2 : Real) *
            ∑ l : ι,
              localInvMetricCoeff (I := I) e b g k l y *
                koszulScalar (I := I) g (e.localFrame b i) (e.localFrame b j)
                  (e.localFrame b l) y) x := by
    refine contMDiffAt_const.mul (ContMDiffAt.sum fun l _ => ?_)
    exact (localInvMetricCoeff_contMDiffAt (I := I) e b g hx k l).mul
      (koszulScalar_localFrame_contMDiffAt (I := I) e b g hx i j l)
  have heq :
      (fun y : M =>
        e.localFrameCoeff I b k y
          ((leviCivitaConnectionOfMetric (I := I) g (e.localFrame b j) y)
            (e.localFrame b i y))) =ᶠ[𝓝 x]
      fun y : M =>
        (1 / 2 : Real) *
          ∑ l : ι,
            localInvMetricCoeff (I := I) e b g k l y *
              koszulScalar (I := I) g (e.localFrame b i) (e.localFrame b j)
                (e.localFrame b l) y := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact lc_christoffel_eq_koszul_sum (I := I) e b g hy i j k
  exact hRhs.congr_of_eventuallyEq heq

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/MetricFlatBasis.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/CovariantDerivative.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnectionOfMetric_homSection_contMDiffAt
    {ι : Type*} [Finite ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M)
    {σ : (x : M) → TangentSpace I x} {x : M}
    (hx : x ∈ e.baseSet)
    (hσdiff : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y)
    (hσ : ContMDiffAt I (I.prod 𝓘(Real, E)) ∞ (T% σ) x) :
    ContMDiffAt I (I.prod 𝓘(Real, E →L[Real] E)) ∞
      (fun y : M =>
        (⟨y, leviCivitaConnectionOfMetric (I := I) g σ y⟩ :
          TotalSpace (E →L[Real] E)
            (fun y : M => TangentSpace I y →L[Real] TangentSpace I y))) x :=
  covariantDerivative_homSection_contMDiffAt_of_coeff
    (I := I) (leviCivitaConnectionOfMetric (I := I) g) e b hx hσdiff hσ
    (fun i k j => lc_christoffel_contMDiffAt (I := I) e b g hx i j k)

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnectionOfMetric_homSection_contMDiffAt_one
    {ι : Type*} [Finite ι]
    (e : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e] (b : Module.Basis ι Real E)
    (g : SmoothRiemannianMetric I M)
    {σ : (x : M) → TangentSpace I x} {x : M}
    (hx : x ∈ e.baseSet)
    (hσdiff : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y)
    (hσ : ContMDiffAt I (I.prod 𝓘(Real, E)) (2 : WithTop ℕ∞) (T% σ) x) :
    ContMDiffAt I (I.prod 𝓘(Real, E →L[Real] E)) (1 : WithTop ℕ∞)
      (fun y : M =>
        (⟨y, leviCivitaConnectionOfMetric (I := I) g σ y⟩ :
          TotalSpace (E →L[Real] E)
            (fun y : M => TangentSpace I y →L[Real] TangentSpace I y))) x := by
  exact covariantDerivative_homSection_contMDiffAt_of_coeff_one
    (I := I) (leviCivitaConnectionOfMetric (I := I) g) e b hx hσdiff hσ
    (fun i k j => lc_christoffel_contMDiffAt (I := I) e b g hx i j k)

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
    (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (I := I) (E := E) (M := M)
      (leviCivitaConnectionOfMetric (I := I) g) ∞ := by
  intro u hu
  refine ⟨?_⟩
  intro σ hσ x hx
  let e : Trivialization E
      (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M) :=
    trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis Real E
  have hxBase : x ∈ e.baseSet := by
    simp [e]
  have hσAtTop :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ((∞ : WithTop ℕ∞) + 1) (T% σ) x :=
    hσ.contMDiffAt (hu.mem_nhds hx)
  have hσAt :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ∞ (T% σ) x :=
    hσAtTop.of_le (by simp)
  have hσdiff : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y := by
    filter_upwards [hu.mem_nhds hx] with y hy
    have hyTop :
        ContMDiffAt I (I.prod 𝓘(Real, E)) ((∞ : WithTop ℕ∞) + 1) (T% σ) y :=
      hσ.contMDiffAt (hu.mem_nhds hy)
    have hyOne :
        ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞) (T% σ) y :=
      hyTop.of_le (by simp)
    exact hyOne.mdifferentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  exact
    (leviCivitaConnectionOfMetric_homSection_contMDiffAt
      (I := I) e b g hxBase hσdiff hσAt).contMDiffWithinAt

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnectionOfMetric_contMDiffCovariantDerivative
    (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnectionOfMetric (I := I) g) ∞ :=
  ⟨leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally (I := I) g
    isOpen_univ⟩

omit [SigmaCompactSpace M] [T2Space M] in
theorem leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally_one
    (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (I := I) (E := E) (M := M)
      (leviCivitaConnectionOfMetric (I := I) g) (1 : WithTop ℕ∞) := by
  intro u hu
  refine ⟨?_⟩
  intro σ hσ x hx
  let e : Trivialization E
      (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M) :=
    trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis Real E
  have hxBase : x ∈ e.baseSet := by
    simp [e]
  have hσAtTwo :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ((1 : WithTop ℕ∞) + 1) (T% σ) x :=
    hσ.contMDiffAt (hu.mem_nhds hx)
  have hσAt :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (2 : WithTop ℕ∞) (T% σ) x := by
    norm_num at hσAtTwo
    exact hσAtTwo
  have hσdiff : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y := by
    filter_upwards [hu.mem_nhds hx] with y hy
    have hyTwo :
        ContMDiffAt I (I.prod 𝓘(Real, E)) ((1 : WithTop ℕ∞) + 1) (T% σ) y :=
      hσ.contMDiffAt (hu.mem_nhds hy)
    have hyOne :
        ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞) (T% σ) y :=
      hyTwo.of_le (by simp : (1 : WithTop ℕ∞) ≤ ((1 : WithTop ℕ∞) + 1))
    exact hyOne.mdifferentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  exact
    (leviCivitaConnectionOfMetric_homSection_contMDiffAt_one
      (I := I) e b g hxBase hσdiff hσAt).contMDiffWithinAt
end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Smooth/CovariantDerivative.lean ======
