-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Convergence/Compactness/Components.lean, DifferentialGeometry/Geometry/Metric/Convergence/Compactness/Diagonal.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Convergence.Compactness.Precompactness
import Submission.DG.Analysis.Calculus.MapConvergence.Derivative
import Submission.DG.Geometry.Metric.Construction.SmoothMetricFromCoefficients

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/Compactness/Components.lean ======
section



open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff Topology BigOperators

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorLieDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]

omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem chartRep_towerScalar_contDiffOn
    (gRef : SmoothRiemannianMetric I M)
    (A0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (p : ℕ)
    (V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x₀ : M) :
    ContDiffOn Real (∞ : WithTop ℕ∞)
      (writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0 p) w (fun a => V a w)))
      (extChartAt I x₀).target := by
  intro z hz
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target hz
  have hzeq : extChartAt I x₀ ((extChartAt I x₀).symm z) = z :=
    (extChartAt I x₀).right_inv hz
  have hcd := contDiffAt_chartRep (I := I)
    (fun w : M => (covDerivOfField (I := I) gRef A0 p) w (fun a => V a w))
    (covDerivOfField_eval_contMDiff (I := I) gRef A0 p V) x₀ hy
  rw [hzeq] at hcd
  exact hcd.contDiffWithinAt

omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem bumpTowerScalar_contDiff
    (gRef : SmoothRiemannianMetric I M)
    (A0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (p : ℕ)
    (V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x₀ : M) {χ : E → Real} (hχ : ContDiff Real (∞ : WithTop ℕ∞) χ)
    (htsupp : tsupport χ ⊆ (extChartAt I x₀).target) :
    ContDiff Real (∞ : WithTop ℕ∞)
      (fun z : E => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0 p) w (fun a => V a w)) z) :=
  bumpMul_contDiff (isOpen_extChartAt_target (I := I) x₀) hχ htsupp
    (chartRep_towerScalar_contDiffOn (I := I) gRef A0 p V x₀)

omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem bumpFderiv_eq_chartTowerStep
    (gRef : SmoothRiemannianMetric I M)
    (A0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (p : ℕ)
    (V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x₀ : M) (v : E)
    (σ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    {Kc : Set M}
    (hσ : ∀ᶠ x in 𝓝ˢ Kc, σ x = tangentConstInChart (𝕜 := Real) (I := I) x₀ v x)
    (hKchart : Kc ⊆ (chartAt H x₀).source)
    {χ : E → Real} {U : Set E} (hU : IsOpen U) (hχU : Set.EqOn χ 1 U)
    (hUKc : ∀ z ∈ U, (extChartAt I x₀).symm z ∈ Kc)
    (hUtarget : U ⊆ (extChartAt I x₀).target)
    {z : E} (hz : z ∈ U) :
    fderiv Real (fun z' : E => χ z' * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0 p) w (fun a => V a w)) z') z v
      = χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (towerStep (I := I) gRef A0 p V σ) z := by
  set f : E → Real := writtenInExtChartAt I 𝓘(Real, Real) x₀
    (fun w : M => (covDerivOfField (I := I) gRef A0 p) w (fun a => V a w)) with hf
  have hztarget : z ∈ (extChartAt I x₀).target := hUtarget hz
  have hsymm : extChartAt I x₀ ((extChartAt I x₀).symm z) = z :=
    (extChartAt I x₀).right_inv hztarget
  have hbumpeq : (fun z' : E => χ z' * f z') =ᶠ[nhds z] f := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [hχU hw]; simp
  have hfd : fderiv Real (fun z' : E => χ z' * f z') z = fderiv Real f z :=
    hbumpeq.fderiv_eq
  have hgerm := fderiv_chartRep_eq_towerStep (I := I) gRef A0 p V x₀ v σ hσ hKchart
    (hUKc z hz)
  rw [hsymm] at hgerm
  have hval : fderiv Real f z v =
      writtenInExtChartAt I 𝓘(Real, Real) x₀ (towerStep (I := I) gRef A0 p V σ) z :=
    hgerm.eq_of_nhds
  rw [show fderiv Real (fun z' : E => χ z' * f z') z v = fderiv Real f z v from by rw [hfd]]
  rw [hval, hχU hz]
  simp

omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem bumpTowerStep_chartConvergence
    (gRef : SmoothRiemannianMetric I M)
    (A0Seq : ℕ → Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (A0inf : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (p : ℕ)
    (V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x₀ : M) (v : E)
    (σ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    {Kc : Set M}
    (hσ : ∀ᶠ x in 𝓝ˢ Kc, σ x = tangentConstInChart (𝕜 := Real) (I := I) x₀ v x)
    (hKchart : Kc ⊆ (chartAt H x₀).source)
    {χ : E → Real} (hχ : ContDiff Real (∞ : WithTop ℕ∞) χ)
    (htsupp : tsupport χ ⊆ (extChartAt I x₀).target)
    {U : Set E} (hU : IsOpen U) (hχU : Set.EqOn χ 1 U)
    (hUKc : ∀ z ∈ U, (extChartAt I x₀).symm z ∈ Kc)
    (hUtarget : U ⊆ (extChartAt I x₀).target)
    (hconv : MapCInfConvergenceOnCompacts U
      (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) p) w (fun a => V a w)) z)
      (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0inf p) w (fun a => V a w)) z)) :
    MapCInfConvergenceOnCompacts U
      (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (towerStep (I := I) gRef (A0Seq k) p V σ) z)
      (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (towerStep (I := I) gRef A0inf p V σ) z) := by
  have hB2 := hconv.fderivApply
    (fun k => bumpTowerScalar_contDiff (I := I) gRef (A0Seq k) p V x₀ hχ htsupp)
    (bumpTowerScalar_contDiff (I := I) gRef A0inf p V x₀ hχ htsupp) v
  refine hB2.congr hU (fun k z hz => ?_) (fun z hz => ?_)
  · exact (bumpFderiv_eq_chartTowerStep (I := I) gRef (A0Seq k) p V x₀ v σ hσ hKchart
      hU hχU hUKc hUtarget hz).symm
  · exact (bumpFderiv_eq_chartTowerStep (I := I) gRef A0inf p V x₀ v σ hσ hKchart
      hU hχU hUKc hUtarget hz).symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [IsManifold I 1 M] [IsManifold I 2 M] in
theorem chartRep_contDiffOn (f : M → Real) (x₀ : M)
    (hf : ContMDiffOn I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f (chartAt H x₀).source) :
    ContDiffOn Real (∞ : WithTop ℕ∞)
      (writtenInExtChartAt I 𝓘(Real, Real) x₀ f) (extChartAt I x₀).target := by
  have hsymm : ContMDiffOn 𝓘(Real, E) I (∞ : WithTop ℕ∞)
      (extChartAt I x₀).symm (extChartAt I x₀).target := contMDiffOn_extChartAt_symm x₀
  have hmaps : Set.MapsTo (extChartAt I x₀).symm (extChartAt I x₀).target
      (chartAt H x₀).source := by
    intro z hz
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target hz
  have hcomp : ContMDiffOn 𝓘(Real, E) 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target := hf.comp hsymm hmaps
  have hcd : ContDiffOn Real (∞ : WithTop ℕ∞)
      (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
    contMDiffOn_iff_contDiffOn.mp hcomp
  have hwrite : writtenInExtChartAt I 𝓘(Real, Real) x₀ f
      = f ∘ (extChartAt I x₀).symm := by
    funext z
    simp [writtenInExtChartAt, chartAt_self_eq]
  rw [hwrite]; exact hcd

omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem bumpTower_slotExpand_convergence
    (gRef : SmoothRiemannianMetric I M)
    (A0Seq : ℕ → Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (A0inf : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (p : ℕ) (x₀ : M)
    {χ : E → Real} (hχ : ContDiff Real (∞ : WithTop ℕ∞) χ)
    (htsupp : tsupport χ ⊆ (extChartAt I x₀).target)
    {U : Set E} (hU : IsOpen U) (hχU : Set.EqOn χ 1 U)
    {ι : Type*} (s : Finset ι)
    (frame : ι → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (c : ι → M → Real)
    (hc : ∀ i, ContMDiffOn I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (c i)
      (chartAt H x₀).source)
    (V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (j : Fin (p + 2))
    {S : Set M} (hUS : ∀ z ∈ U, (extChartAt I x₀).symm z ∈ S)
    (hexpand : ∀ w ∈ S, (V j) w = ∑ i ∈ s, c i w • frame i w)
    (hconv : ∀ i, MapCInfConvergenceOnCompacts U
      (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) p) w
          (fun a => (Function.update V j (frame i)) a w)) z)
      (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0inf p) w
          (fun a => (Function.update V j (frame i)) a w)) z)) :
    MapCInfConvergenceOnCompacts U
      (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) p) w (fun a => V a w)) z)
      (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0inf p) w (fun a => V a w)) z) := by
  classical
  have hg : ∀ i, ContDiff Real (∞ : WithTop ℕ∞)
      (fun z : E => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀ (c i) z) :=
    fun i => bumpMul_contDiff (isOpen_extChartAt_target (I := I) x₀) hχ htsupp
      (chartRep_contDiffOn (I := I) (c i) x₀ (hc i))
  have hcarrSeq : ∀ (i : ι) (k : ℕ), ContDiff Real (∞ : WithTop ℕ∞)
      (fun z : E => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) p) w
          (fun a => (Function.update V j (frame i)) a w)) z) :=
    fun i k => bumpTowerScalar_contDiff (I := I) gRef (A0Seq k) p
      (Function.update V j (frame i)) x₀ hχ htsupp
  have hcarrInf : ∀ i : ι, ContDiff Real (∞ : WithTop ℕ∞)
      (fun z : E => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0inf p) w
          (fun a => (Function.update V j (frame i)) a w)) z) :=
    fun i => bumpTowerScalar_contDiff (I := I) gRef A0inf p
      (Function.update V j (frame i)) x₀ hχ htsupp
  have hsum := MapCInfConvergenceOnCompacts.sum s
    (fun i => (hconv i).mulLeft (hg i) (fun k => hcarrSeq i k) (hcarrInf i))
    (fun i k => (hg i).mul (hcarrSeq i k)) (fun i => (hg i).mul (hcarrInf i))
  have hmulti : ∀ (A0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
      ∀ q ∈ S,
      (covDerivOfField (I := I) gRef A0 p) q (fun a => V a q)
        = ∑ i ∈ s, c i q •
            (covDerivOfField (I := I) gRef A0 p) q
              (fun a => (Function.update V j (frame i)) a q) := by
    intro A0 q hq
    have hupd : ∀ i : ι,
        Function.update (fun a => V a q) j (frame i q)
          = fun a => (Function.update V j (frame i)) a q := by
      intro i
      funext a
      by_cases h : a = j
      · subst h; simp
      · simp [Function.update_of_ne h]
    have hstep1 : (fun a => V a q)
        = Function.update (fun a => V a q) j (∑ i ∈ s, c i q • frame i q) := by
      rw [← hexpand q hq]
      exact (Function.update_eq_self j (fun a => V a q)).symm
    calc
      (covDerivOfField (I := I) gRef A0 p) q (fun a => V a q)
          = (covDerivOfField (I := I) gRef A0 p) q
              (Function.update (fun a => V a q) j (∑ i ∈ s, c i q • frame i q)) := by
            rw [← hstep1]
      _ = ∑ i ∈ s, c i q * (covDerivOfField (I := I) gRef A0 p) q
              (Function.update (fun a => V a q) j (frame i q)) := by
            change ((covDerivOfField (I := I) gRef A0 p) q).toMultilinearMap
                (Function.update (fun a => V a q) j (∑ i ∈ s, c i q • frame i q)) =
              ∑ i ∈ s, c i q *
                ((covDerivOfField (I := I) gRef A0 p) q).toMultilinearMap
                  (Function.update (fun a => V a q) j (frame i q))
            rw [((covDerivOfField (I := I) gRef A0 p) q).toMultilinearMap.map_update_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [MultilinearMap.map_update_smul, smul_eq_mul, RingHom.id_apply]
      _ = ∑ i ∈ s, c i q • (covDerivOfField (I := I) gRef A0 p) q
              (fun a => (Function.update V j (frame i)) a q) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [smul_eq_mul, hupd i]
  refine hsum.congr hU (fun k z hz => ?_) (fun z hz => ?_)
  · have hχz : χ z = 1 := (hχU hz).trans (Pi.one_apply z)
    simp only [writtenInExtChartAt_real_apply, hχz, one_mul]
    rw [hmulti (A0Seq k) ((extChartAt I x₀).symm z) (hUS z hz)]
    simp only [smul_eq_mul]
  · have hχz : χ z = 1 := (hχU hz).trans (Pi.one_apply z)
    simp only [writtenInExtChartAt_real_apply, hχz, one_mul]
    rw [hmulti A0inf ((extChartAt I x₀).symm z) (hUS z hz)]
    simp only [smul_eq_mul]

omit [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem bumpTowerStep_split
    (gRef : SmoothRiemannianMetric I M)
    (A0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (p : ℕ)
    (V' : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (σ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x₀ : M) (χ : E → Real) (z : E) :
    χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0 (p + 1)) w
          (Fin.cons (σ w) (fun a : Fin (p + 2) => V' a w))) z
      = χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (towerStep (I := I) gRef A0 p V' σ) z
        - ∑ a : Fin (p + 2), χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef A0 p) w
              (fun b => (Function.update V' a
                (covSection (I := I) (leviCivitaConnectionOfMetric (I := I) gRef)
                  (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative
                    (I := I) gRef) σ (V' a))) b w)) z := by
  simp only [writtenInExtChartAt_real_apply, towerStep]
  set q : M := (extChartAt I x₀).symm z with hq
  have hupd : ∀ a : Fin (p + 2),
      (fun b : Fin (p + 2) =>
          (Function.update V' a
            (covSection (I := I) (leviCivitaConnectionOfMetric (I := I) gRef)
              (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative
                (I := I) gRef) σ (V' a))) b q)
        = Function.update (fun b : Fin (p + 2) => V' b q) a
            (((leviCivitaConnectionOfMetric (I := I) gRef)
              (fun r : M => V' a r) q) (σ q)) := by
    intro a
    funext b
    by_cases h : b = a
    · subst h; simp [covSection_apply]
    · simp [Function.update_of_ne h]
  simp only [hupd]
  rw [mul_add, Finset.mul_sum]
  ring

omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem bumpTowerStepScalar_contDiff
    (gRef : SmoothRiemannianMetric I M)
    (A0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (p : ℕ)
    (V' : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (σ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (x₀ : M) {χ : E → Real} (hχ : ContDiff Real (∞ : WithTop ℕ∞) χ)
    (htsupp : tsupport χ ⊆ (extChartAt I x₀).target) :
    ContDiff Real (∞ : WithTop ℕ∞)
      (fun z : E => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (towerStep (I := I) gRef A0 p V' σ) z) := by
  have heq : (fun z : E => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (towerStep (I := I) gRef A0 p V' σ) z)
      = (fun z : E =>
          (χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef A0 (p + 1)) w
              (Fin.cons (σ w) (fun a : Fin (p + 2) => V' a w))) z)
          + ∑ a : Fin (p + 2), χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
              (fun w : M => (covDerivOfField (I := I) gRef A0 p) w
                (fun b => (Function.update V' a
                  (covSection (I := I) (leviCivitaConnectionOfMetric (I := I) gRef)
                    (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative
                      (I := I) gRef) σ (V' a))) b w)) z) := by
    funext z
    have h := bumpTowerStep_split (I := I) gRef A0 p V' σ x₀ χ z
    linarith [h]
  rw [heq]
  have hcons :
      (fun w : M => (covDerivOfField (I := I) gRef A0 (p + 1)) w
          (Fin.cons (σ w) (fun a : Fin (p + 2) => V' a w)))
        = (fun w : M => (covDerivOfField (I := I) gRef A0 (p + 1)) w
            (fun a : Fin (p + 3) =>
              (Fin.cons σ V' : Fin (p + 3) → ContMDiffSection I E (∞ : WithTop ℕ∞)
                (TangentSpace I : M → Type _)) a w)) := by
    funext w
    congr 1
    funext a
    refine Fin.cases ?_ (fun j => ?_) a <;> simp
  refine ContDiff.add ?_ (ContDiff.sum fun a _ => ?_)
  · rw [hcons]
    exact bumpTowerScalar_contDiff (I := I) gRef A0 (p + 1) (Fin.cons σ V') x₀ hχ htsupp
  · exact bumpTowerScalar_contDiff (I := I) gRef A0 p
      (Function.update V' a
        (covSection (I := I) (leviCivitaConnectionOfMetric (I := I) gRef)
          (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative (I := I) gRef)
          σ (V' a))) x₀ hχ htsupp

omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem bumpTowerCons_convergence
    (gRef : SmoothRiemannianMetric I M)
    (A0Seq : ℕ → Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (A0inf : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (p : ℕ) (x₀ : M)
    {χ : E → Real} (hχ : ContDiff Real (∞ : WithTop ℕ∞) χ)
    (htsupp : tsupport χ ⊆ (extChartAt I x₀).target)
    {U : Set E} (hU : IsOpen U) (hχU : Set.EqOn χ 1 U)
    (hUtarget : U ⊆ (extChartAt I x₀).target)
    {Kc : Set M} (hKchart : Kc ⊆ (chartAt H x₀).source)
    (hUKc : ∀ z ∈ U, (extChartAt I x₀).symm z ∈ Kc)
    (v : E) (σ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (hσ : ∀ᶠ x in 𝓝ˢ Kc, σ x = tangentConstInChart (𝕜 := Real) (I := I) x₀ v x)
    (V' : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (IH : ∀ (V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _)),
        MapCInfConvergenceOnCompacts U
          (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) p) w (fun a => V a w)) z)
          (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef A0inf p) w (fun a => V a w)) z)) :
    MapCInfConvergenceOnCompacts U
      (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) (p + 1)) w
          (Fin.cons (σ w) (fun a : Fin (p + 2) => V' a w))) z)
      (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0inf (p + 1)) w
          (Fin.cons (σ w) (fun a : Fin (p + 2) => V' a w))) z) := by
  classical
  set correctionSec : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    fun a => covSection (I := I) (leviCivitaConnectionOfMetric (I := I) gRef)
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative (I := I) gRef)
      σ (V' a) with hcorrSec
  have hTS := bumpTowerStep_chartConvergence (I := I) gRef A0Seq A0inf p V' x₀ v σ hσ hKchart
    hχ htsupp hU hχU hUKc hUtarget (IH V')
  have hSumCorrection := MapCInfConvergenceOnCompacts.sum (Finset.univ : Finset (Fin (p + 2)))
    (fun a => IH (Function.update V' a (correctionSec a)))
    (fun a k => bumpTowerScalar_contDiff (I := I) gRef (A0Seq k) p
      (Function.update V' a (correctionSec a)) x₀ hχ htsupp)
    (fun a => bumpTowerScalar_contDiff (I := I) gRef A0inf p
      (Function.update V' a (correctionSec a)) x₀ hχ htsupp)
  have hsub := hTS.sub hSumCorrection
    (fun k => bumpTowerStepScalar_contDiff (I := I) gRef (A0Seq k) p V' σ x₀ hχ htsupp)
    (bumpTowerStepScalar_contDiff (I := I) gRef A0inf p V' σ x₀ hχ htsupp)
    (fun k => ContDiff.sum fun a _ => bumpTowerScalar_contDiff (I := I) gRef (A0Seq k) p
      (Function.update V' a (correctionSec a)) x₀ hχ htsupp)
    (ContDiff.sum fun a _ => bumpTowerScalar_contDiff (I := I) gRef A0inf p
      (Function.update V' a (correctionSec a)) x₀ hχ htsupp)
  have hfeq_seq : (fun (k : ℕ) (z : E) => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) (p + 1)) w
          (Fin.cons (σ w) (fun a : Fin (p + 2) => V' a w))) z)
      = fun (k : ℕ) (z : E) => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (towerStep (I := I) gRef (A0Seq k) p V' σ) z
          - ∑ a : Fin (p + 2), χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
              (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) p) w
                (fun b => (Function.update V' a (correctionSec a)) b w)) z := by
    funext k z
    exact bumpTowerStep_split (I := I) gRef (A0Seq k) p V' σ x₀ χ z
  have hfeq_inf : (fun (z : E) => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0inf (p + 1)) w
          (Fin.cons (σ w) (fun a : Fin (p + 2) => V' a w))) z)
      = fun (z : E) => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (towerStep (I := I) gRef A0inf p V' σ) z
          - ∑ a : Fin (p + 2), χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
              (fun w : M => (covDerivOfField (I := I) gRef A0inf p) w
                (fun b => (Function.update V' a (correctionSec a)) b w)) z := by
    funext z
    exact bumpTowerStep_split (I := I) gRef A0inf p V' σ x₀ χ z
  rw [hfeq_seq, hfeq_inf]
  exact hsub

omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem bumpTowerCarrier_step
    (gRef : SmoothRiemannianMetric I M)
    (A0Seq : ℕ → Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (A0inf : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (p : ℕ) (x₀ : M)
    {χ : E → Real} (hχ : ContDiff Real (∞ : WithTop ℕ∞) χ)
    (htsupp : tsupport χ ⊆ (extChartAt I x₀).target)
    {U : Set E} (hU : IsOpen U) (hχU : Set.EqOn χ 1 U)
    (hUtarget : U ⊆ (extChartAt I x₀).target)
    {Kc : Set M} (hKchart : Kc ⊆ (chartAt H x₀).source)
    (hUKc : ∀ z ∈ U, (extChartAt I x₀).symm z ∈ Kc)
    {ι : Type*} (s : Finset ι)
    (frame : ι → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (vbasis : ι → E)
    (hframeσ : ∀ i, ∀ᶠ x in 𝓝ˢ Kc,
      frame i x = tangentConstInChart (𝕜 := Real) (I := I) x₀ (vbasis i) x)
    (hspan : ∀ (W0 : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _)),
        ∃ c : ι → M → Real,
          (∀ i, ContMDiffOn I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (c i)
            (chartAt H x₀).source)
          ∧ ∀ w ∈ Kc, W0 w = ∑ i ∈ s, c i w • frame i w)
    (IH : ∀ (V : Fin (p + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _)),
        MapCInfConvergenceOnCompacts U
          (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) p) w (fun a => V a w)) z)
          (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef A0inf p) w (fun a => V a w)) z))
    (W : Fin (p + 3) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    MapCInfConvergenceOnCompacts U
      (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) (p + 1)) w (fun a => W a w)) z)
      (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0inf (p + 1)) w (fun a => W a w)) z) := by
  classical
  obtain ⟨c, hc, hexpand⟩ := hspan (W 0)
  refine bumpTower_slotExpand_convergence (I := I) gRef A0Seq A0inf (p + 1) x₀ hχ htsupp
    hU hχU s frame c hc W 0 hUKc hexpand ?_
  intro i
  have hslot : ∀ (A0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
      (fun w : M => (covDerivOfField (I := I) gRef A0 (p + 1)) w
          (fun a => (Function.update W 0 (frame i)) a w))
        = (fun w : M => (covDerivOfField (I := I) gRef A0 (p + 1)) w
            (Fin.cons (frame i w) (fun a : Fin (p + 2) => (Fin.tail W) a w))) := by
    intro A0
    funext w
    congr 1
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp
    · simp [Fin.tail]
  have hbr_seq : (fun (k : ℕ) (z : E) => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) (p + 1)) w
          (fun a => (Function.update W 0 (frame i)) a w)) z)
      = fun (k : ℕ) (z : E) => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) (p + 1)) w
            (Fin.cons (frame i w) (fun a : Fin (p + 2) => (Fin.tail W) a w))) z := by
    funext k z
    rw [hslot (A0Seq k)]
  have hbr_inf : (fun (z : E) => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0inf (p + 1)) w
          (fun a => (Function.update W 0 (frame i)) a w)) z)
      = fun (z : E) => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (covDerivOfField (I := I) gRef A0inf (p + 1)) w
            (Fin.cons (frame i w) (fun a : Fin (p + 2) => (Fin.tail W) a w))) z := by
    funext z
    rw [hslot A0inf]
  rw [hbr_seq, hbr_inf]
  exact bumpTowerCons_convergence (I := I) gRef A0Seq A0inf p x₀ hχ htsupp hU hχU hUtarget
    hKchart hUKc (vbasis i) (frame i) (hframeσ i) (Fin.tail W) IH

omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem bumpTowerCarrier_all
    (gRef : SmoothRiemannianMetric I M)
    (A0Seq : ℕ → Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (A0inf : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (x₀ : M)
    {χ : E → Real} (hχ : ContDiff Real (∞ : WithTop ℕ∞) χ)
    (htsupp : tsupport χ ⊆ (extChartAt I x₀).target)
    {U : Set E} (hU : IsOpen U) (hχU : Set.EqOn χ 1 U)
    (hUtarget : U ⊆ (extChartAt I x₀).target)
    {Kc : Set M} (hKchart : Kc ⊆ (chartAt H x₀).source)
    (hUKc : ∀ z ∈ U, (extChartAt I x₀).symm z ∈ Kc)
    {ι : Type*} (s : Finset ι)
    (frame : ι → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (vbasis : ι → E)
    (hframeσ : ∀ i, ∀ᶠ x in 𝓝ˢ Kc,
      frame i x = tangentConstInChart (𝕜 := Real) (I := I) x₀ (vbasis i) x)
    (hspan : ∀ (W0 : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _)),
        ∃ c : ι → M → Real,
          (∀ i, ContMDiffOn I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (c i)
            (chartAt H x₀).source)
          ∧ ∀ w ∈ Kc, W0 w = ∑ i ∈ s, c i w • frame i w)
    (hbase : ∀ (V : Fin (0 + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _)),
        MapCInfConvergenceOnCompacts U
          (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) 0) w (fun a => V a w)) z)
          (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef A0inf 0) w (fun a => V a w)) z)) :
    ∀ (a : ℕ) (V : Fin (a + 2) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _)),
        MapCInfConvergenceOnCompacts U
          (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) a) w (fun a => V a w)) z)
          (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef A0inf a) w (fun a => V a w)) z) := by
  intro a
  induction a with
  | zero => exact hbase
  | succ p IH =>
    exact bumpTowerCarrier_step (I := I) gRef A0Seq A0inf p x₀ hχ htsupp hU hχU hUtarget
      hKchart hUKc s frame vbasis hframeσ hspan IH

omit [CompleteSpace E] [I.Boundaryless] in
theorem exists_local_smooth_frame_spanning_on_compact (x₀ : M) {Kc : Set M} (hKc : IsCompact Kc)
    (hKchart : Kc ⊆ (chartAt H x₀).source) :
    ∃ (frame : Fin (Module.finrank Real E) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _))
      (vbasis : Fin (Module.finrank Real E) → E),
      (∀ i, ∀ᶠ x in 𝓝ˢ Kc,
        frame i x = tangentConstInChart (𝕜 := Real) (I := I) x₀ (vbasis i) x)
      ∧ ∀ (W0 : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
          ∃ c : Fin (Module.finrank Real E) → M → Real,
            (∀ i, ContMDiffOn I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (c i)
              (chartAt H x₀).source)
            ∧ ∀ w ∈ Kc, W0 w = ∑ i : Fin (Module.finrank Real E), c i w • frame i w := by
  classical
  set e := trivializationAt E (TangentSpace I : M → Type _) x₀ with he
  set b := Module.finBasis Real E with hb
  have hbase : e.baseSet = (chartAt H x₀).source :=
    TangentBundle.trivializationAt_baseSet (𝕜 := Real) (I := I) x₀
  have hσex : ∀ i : Fin (Module.finrank Real E),
      ∃ σ : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _),
        ∀ᶠ x in 𝓝ˢ Kc, σ x = tangentConstInChart (𝕜 := Real) (I := I) x₀ (b i) x :=
    fun i => exists_section_eqOn_compact (I := I) x₀ (b i) hKc hKchart
  choose frame hframeσ using hσex
  refine ⟨frame, b, hframeσ, fun W0 => ⟨fun i w => e.localFrameCoeff I b i w (W0 w), ?_, ?_⟩⟩
  · intro i
    rw [← hbase]
    exact contMDiffOn_baseSet_localFrameCoeff b W0.contMDiff.contMDiffOn i
  · intro w hw
    have hwbase : w ∈ e.baseSet := by rw [hbase]; exact hKchart hw
    have hexp := e.eq_sum_localFrameCoeff_smul (I := I) (b := b)
      (s := (W0 : ∀ x : M, TangentSpace I x)) hwbase
    rw [hexp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hframe_eq : frame i w = tangentConstInChart (𝕜 := Real) (I := I) x₀ (b i) w :=
      (hframeσ i).self_of_nhdsSet w hw
    have hlf_eq : e.localFrame b i w = tangentConstInChart (𝕜 := Real) (I := I) x₀ (b i) w := by
      rw [e.localFrame_apply_of_mem_baseSet b hwbase]
      exact (e.symmL_apply hwbase (b i)).symm
    change e.localFrameCoeff I b i w (W0 w) • e.localFrame b i w
        = e.localFrameCoeff I b i w (W0 w) • frame i w
    rw [hlf_eq, hframe_eq]

omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem hbase_of_framePairs
    (gRef : SmoothRiemannianMetric I M)
    (A0Seq : ℕ → Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (A0inf : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (x₀ : M)
    {χ : E → Real} (hχ : ContDiff Real (∞ : WithTop ℕ∞) χ)
    (htsupp : tsupport χ ⊆ (extChartAt I x₀).target)
    {U : Set E} (hU : IsOpen U) (hχU : Set.EqOn χ 1 U)
    {Kc : Set M} (hUKc : ∀ z ∈ U, (extChartAt I x₀).symm z ∈ Kc)
    {ι : Type*} (s : Finset ι)
    (frame : ι → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (hspan : ∀ (W0 : ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _)),
        ∃ c : ι → M → Real,
          (∀ i, ContMDiffOn I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (c i)
            (chartAt H x₀).source)
          ∧ ∀ w ∈ Kc, W0 w = ∑ i ∈ s, c i w • frame i w)
    (hpairs : ∀ (i j : ι), MapCInfConvergenceOnCompacts U
      (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) 0) w
          (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z)
      (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0inf 0) w
          (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z))
    (V : Fin 2 → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    MapCInfConvergenceOnCompacts U
      (fun k z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) 0) w (fun a => V a w)) z)
      (fun z => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0inf 0) w (fun a => V a w)) z) := by
  classical
  obtain ⟨c0, hc0, hexp0⟩ := hspan (V 0)
  refine bumpTower_slotExpand_convergence (I := I) gRef A0Seq A0inf 0 x₀ hχ htsupp
    hU hχU s frame c0 hc0 V 0 hUKc hexp0 ?_
  intro i
  obtain ⟨c1, hc1, hexp1⟩ := hspan (V 1)
  have hexp1' : ∀ w ∈ Kc, (Function.update V 0 (frame i)) 1 w = ∑ j ∈ s, c1 j w • frame j w := by
    intro w hw
    rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    exact hexp1 w hw
  refine bumpTower_slotExpand_convergence (I := I) gRef A0Seq A0inf 0 x₀ hχ htsupp
    hU hχU s frame c1 hc1 (Function.update V 0 (frame i)) 1 hUKc hexp1' ?_
  intro j
  have hbridge : ∀ (A0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2),
      (fun w : M => (covDerivOfField (I := I) gRef A0 0) w
          (fun a => (Function.update (Function.update V 0 (frame i)) 1 (frame j)) a w))
        = (fun w : M => (covDerivOfField (I := I) gRef A0 0) w
            (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) := by
    intro A0
    funext w
    congr 1
    funext a
    fin_cases a <;>
      simp [Function.update_of_ne, Function.update_self]
  have hbr_seq : (fun (k : ℕ) (z : E) => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) 0) w
          (fun a => (Function.update (Function.update V 0 (frame i)) 1 (frame j)) a w)) z)
      = fun (k : ℕ) (z : E) => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (covDerivOfField (I := I) gRef (A0Seq k) 0) w
            (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z := by
    funext k z; rw [hbridge (A0Seq k)]
  have hbr_inf : (fun (z : E) => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef A0inf 0) w
          (fun a => (Function.update (Function.update V 0 (frame i)) 1 (frame j)) a w)) z)
      = fun (z : E) => χ z * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (covDerivOfField (I := I) gRef A0inf 0) w
            (fun a => (Function.update (fun _ : Fin 2 => frame i) 1 (frame j)) a w)) z := by
    funext z; rw [hbridge A0inf]
  rw [hbr_seq, hbr_inf]
  exact hpairs i j

omit [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
private theorem chart_component_precompactness_family
    (gRef : SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (x₀ : M)
    {ι : Type*}
    (Vfam : ι → Fin 2 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (hcomp : ∀ (p : ι) (r : ℕ) {Kc : Set M}, IsCompact Kc →
      Kc ⊆ (chartAt H x₀).source →
      ∃ Mr : Real, 0 ≤ Mr ∧ ∀ k : ℕ, ∀ y ∈ Kc,
        ‖iteratedFDeriv Real r (writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef
              (Tensor0SBundle.metricTensorField (I := I) (gSeq k)) 0) w
                (fun a => Vfam p a w))) (extChartAt I x₀ y)‖ ≤ Mr)
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source) :
    ∃ (χ : E → Real),
      ContDiff Real (∞ : WithTop ℕ∞) χ ∧
      tsupport χ ⊆ (extChartAt I x₀).target ∧
      (∀ y ∈ K₀, χ (extChartAt I x₀ y) = 1) ∧
      ∀ p : ι,
        (∀ k : ℕ, ContDiff Real (∞ : WithTop ℕ∞)
          (fun x : E => χ x * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef
              (Tensor0SBundle.metricTensorField (I := I) (gSeq k)) 0) w
                (fun a => Vfam p a w)) x)) ∧
        (∀ r : ℕ, ∃ Mr : Real, ∀ k : ℕ, ∀ x : E,
          ‖iteratedFDeriv Real r (fun x : E => χ x * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef
              (Tensor0SBundle.metricTensorField (I := I) (gSeq k)) 0) w
                (fun a => Vfam p a w)) x) x‖ ≤ Mr) := by
  classical
  have : NormalSpace E := inferInstance
  have : LocallyCompactSpace E := inferInstance
  set target := (extChartAt I x₀).target with htgt
  have htgt_open : IsOpen target := isOpen_extChartAt_target (I := I) x₀
  set EK₀ : Set E := extChartAt I x₀ '' K₀ with hEK₀
  have hEK₀compact : IsCompact EK₀ :=
    hK₀.image_of_continuousOn ((continuousOn_extChartAt (I := I) x₀).mono
      (by rw [extChartAt_source]; exact hK₀chart))
  have hEK₀target : EK₀ ⊆ target := by
    rintro z ⟨y, hy, rfl⟩
    exact (extChartAt I x₀).map_source (by rw [extChartAt_source]; exact hK₀chart hy)
  obtain ⟨L, hLcpt, hEK₀L, hLt⟩ := exists_compact_between hEK₀compact htgt_open hEK₀target
  obtain ⟨χM, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(Real, E)) (M := E)
      (n := (⊤ : ℕ∞)) hEK₀compact.isClosed hEK₀L
  set χ : E → Real := (χM : E → Real) with hχdef
  have hχcd : ContDiff Real (∞ : WithTop ℕ∞) χ :=
    contMDiff_iff_contDiff.mp (χM.contMDiff.of_le (by exact_mod_cast le_top))
  have hχLsub : tsupport χ ⊆ L :=
    closure_minimal (fun x hx => by by_contra hxL; exact hx (hχ0 x hxL)) hLcpt.isClosed
  have hχcompact : IsCompact (tsupport χ) :=
    hLcpt.of_isClosed_subset (isClosed_tsupport χ) hχLsub
  have hχtsupp : tsupport χ ⊆ target := subset_trans hχLsub hLt
  obtain ⟨V₂, hV₂o, htsχV₂, hV₂t⟩ :=
    normal_exists_closure_subset (isClosed_tsupport χ) htgt_open hχtsupp
  obtain ⟨χ1M, hχ1one, hχ1zero, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(Real, E)) (M := E)
      (n := (⊤ : ℕ∞)) (isClosed_tsupport χ) (by rw [hV₂o.interior_eq]; exact htsχV₂)
  set χ1 : E → Real := (χ1M : E → Real) with hχ1def
  have hχ1cd : ContDiff Real (∞ : WithTop ℕ∞) χ1 :=
    contMDiff_iff_contDiff.mp (χ1M.contMDiff.of_le (by exact_mod_cast le_top))
  have hχ1tsupp : tsupport χ1 ⊆ target := by
    refine subset_trans (closure_mono ?_) hV₂t
    intro x hx; by_contra hxV; exact hx (hχ1zero x hxV)
  set Kc : Set M := (extChartAt I x₀).symm '' (tsupport χ) with hKcdef
  have hKccpt : IsCompact Kc :=
    hχcompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) x₀).mono hχtsupp)
  have hKcsrc : Kc ⊆ (chartAt H x₀).source := by
    rintro w ⟨z, hz, rfl⟩
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target (hχtsupp hz)
  refine ⟨χ, hχcd, hχtsupp, fun y hy => hχ1.self_of_nhdsSet _ ⟨y, hy, rfl⟩, fun p => ?_⟩
  set cr : ℕ → E → Real := fun k =>
    writtenInExtChartAt I 𝓘(Real, Real) x₀
      (fun w : M => (covDerivOfField (I := I) gRef
        (Tensor0SBundle.metricTensorField (I := I) (gSeq k)) 0) w (fun a => Vfam p a w))
    with hcr
  have hcrOn : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (cr k) target := by
    intro k z hz
    have hzsrc : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
      rw [← extChartAt_source (I := I)]; exact (extChartAt I x₀).map_target hz
    have := contDiffAt_chartRep (I := I) _
      (covDerivOfField_eval_contMDiff (I := I) gRef
        (Tensor0SBundle.metricTensorField (I := I) (gSeq k)) 0 (Vfam p)) x₀ hzsrc
    rw [(extChartAt I x₀).right_inv hz] at this
    exact this.contDiffWithinAt
  refine ⟨fun k => bumpMul_contDiff htgt_open hχcd hχtsupp (hcrOn k), fun r => ?_⟩
  obtain ⟨Bχ, hBχ0, hBχ⟩ : ∃ Bχ : Real, 0 ≤ Bχ ∧ ∀ x ∈ tsupport χ, ∀ i : ℕ, i ≤ r →
      ‖iteratedFDeriv Real i χ x‖ ≤ Bχ := by
    have hbd : ∀ i : ℕ, ∃ Bi : Real, ∀ x ∈ tsupport χ,
        ‖iteratedFDeriv Real i χ x‖ ≤ Bi := by
      intro i
      obtain ⟨Bi, hBi⟩ := hχcompact.bddAbove_image
        ((hχcd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).continuousOn
      exact ⟨Bi, fun x hx => hBi ⟨x, hx, rfl⟩⟩
    choose Bi hBi using hbd
    refine ⟨∑ i ∈ Finset.range (r + 1), max (Bi i) 0,
      Finset.sum_nonneg (fun i _ => le_max_right _ _), fun x hx i hir => ?_⟩
    exact le_trans (le_trans (hBi i x hx) (le_max_left _ _))
      (Finset.single_le_sum (fun ii _ => le_max_right _ _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hir)))
  choose Mr hMr0 hMrb using fun j => hcomp p j hKccpt hKcsrc
  refine ⟨2 ^ r * Bχ * ∑ j ∈ Finset.range (r + 1), Mr j, fun k x => ?_⟩
  set ggk : E → Real := fun x => χ1 x * cr k x with hggk
  have hggcd : ContDiff Real (∞ : WithTop ℕ∞) ggk :=
    bumpMul_contDiff htgt_open hχ1cd hχ1tsupp (hcrOn k)
  have hΦeq : (fun x : E => χ x * cr k x) = fun x : E => χ x * ggk x := by
    funext z
    by_cases hz : χ z = 0
    · simp [hz]
    · have hzts : z ∈ tsupport χ := subset_tsupport _ hz
      have hχ1z : χ1 z = 1 := hχ1one.self_of_nhdsSet z hzts
      simp [ggk, hχ1z]
  have hgbd : ∀ z ∈ tsupport χ, ∀ j : ℕ, j ≤ r →
      ‖iteratedFDeriv Real j ggk z‖ ≤ ∑ j ∈ Finset.range (r + 1), Mr j := by
    intro z hz j hjr
    have hgerm : ggk =ᶠ[nhds z] cr k := by
      filter_upwards [hχ1one.filter_mono (nhds_le_nhdsSet hz)] with w hw
      simp [ggk, hw]
    rw [(hgerm.iteratedFDeriv Real j).eq_of_nhds]
    have hbnd := hMrb j k ((extChartAt I x₀).symm z) ⟨z, hz, rfl⟩
    rw [(extChartAt I x₀).right_inv (hχtsupp hz)] at hbnd
    exact le_trans hbnd
      (Finset.single_le_sum (fun jj _ => hMr0 jj)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hjr)))
  change ‖iteratedFDeriv Real r (fun x : E => χ x * cr k x) x‖ ≤ _
  simp only [hΦeq]
  exact norm_iteratedFDeriv_bumpMul_le (χ := χ) (gg := ggk) r hχcd hggcd
    hBχ0 (Finset.sum_nonneg (fun j _ => hMr0 j)) hBχ hgbd x

theorem exists_chart_component_precompactness_family_of_indexed_sections
    (gRef : SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (x₀ : M)
    {ι : Type*}
    (Vfam : ι → Fin 2 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source) :
    ∃ (χ : E → Real),
      ContDiff Real (∞ : WithTop ℕ∞) χ ∧
      tsupport χ ⊆ (extChartAt I x₀).target ∧
      (∀ y ∈ K₀, χ (extChartAt I x₀ y) = 1) ∧
      ∀ p : ι,
        (∀ k : ℕ, ContDiff Real (∞ : WithTop ℕ∞)
          (fun x : E => χ x * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef
              (Tensor0SBundle.metricTensorField (I := I) (gSeq k)) 0) w
                (fun a => Vfam p a w)) x)) ∧
        (∀ r : ℕ, ∃ Mr : Real, ∀ k : ℕ, ∀ x : E,
          ‖iteratedFDeriv Real r (fun x : E => χ x * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gRef
              (Tensor0SBundle.metricTensorField (I := I) (gSeq k)) 0) w
                (fun a => Vfam p a w)) x) x‖ ≤ Mr) := by
  apply chart_component_precompactness_family gRef gSeq x₀ Vfam ?_ hK₀ hK₀chart
  intro p r Kc hKc hKchart
  exact metricComp_iteratedFDeriv_le (I := I) gRef gSeq hbdd x₀ hKc hKchart (Vfam p) r

theorem exists_chart_component_precompactness_family_of_reference_sequence
    (gBase : SmoothRiemannianMetric I M)
    (gRef : ℕ → SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K, metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C)
    (x₀ : M)
    {ι : Type*}
    (Vfam : ι → Fin 2 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source) :
    ∃ (χ : E → Real),
      ContDiff Real (∞ : WithTop ℕ∞) χ ∧
      tsupport χ ⊆ (extChartAt I x₀).target ∧
      (∀ y ∈ K₀, χ (extChartAt I x₀ y) = 1) ∧
      ∀ p : ι,
        (∀ k : ℕ, ContDiff Real (∞ : WithTop ℕ∞)
          (fun x : E => χ x * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gBase
              (Tensor0SBundle.metricTensorField (I := I) (gSeq k)) 0) w
                (fun a => Vfam p a w)) x)) ∧
        (∀ r : ℕ, ∃ Mr : Real, ∀ k : ℕ, ∀ x : E,
          ‖iteratedFDeriv Real r (fun x : E => χ x * writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gBase
              (Tensor0SBundle.metricTensorField (I := I) (gSeq k)) 0) w
                (fun a => Vfam p a w)) x) x‖ ≤ Mr) := by
  apply chart_component_precompactness_family gBase gSeq x₀ Vfam ?_ hK₀ hK₀chart
  intro p r Kc hKc hKchart
  obtain ⟨Mr, hMr0, hMr⟩ :=
    metricComp_iter_refs (I := I) gRef gSeq hbdd x₀ hKc hKchart (Vfam p) r
  refine ⟨Mr, hMr0, fun k y hy => ?_⟩
  exact hMr k y hy

theorem exists_chart_refs
    (gBase : SmoothRiemannianMetric I M)
    (gRef : ℕ → SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K, metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C)
    (x₀ : M)
    (V : Fin 2 → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source) :
    ∃ (φ : ℕ → ℕ) (Φinf : E → Real) (χ : E → Real),
      StrictMono φ ∧ ContDiff Real (∞ : WithTop ℕ∞) Φinf ∧
      (∀ y ∈ K₀, χ (extChartAt I x₀ y) = 1) ∧
      MapCInfConvergenceOnCompacts Set.univ
        (fun k => fun x : E => χ x *
          writtenInExtChartAt I 𝓘(Real, Real) x₀
            (fun w : M => (covDerivOfField (I := I) gBase
              (Tensor0SBundle.metricTensorField (I := I) (gSeq (φ k))) 0) w
                (fun a => V a w)) x) Φinf := by
  let Vfam : Unit → Fin 2 →
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) := fun _ => V
  obtain ⟨χ, _hχcd, _hχsupport, hχ1, hfamily⟩ :=
    exists_chart_component_precompactness_family_of_reference_sequence (I := I) gBase gRef gSeq hbdd x₀ Vfam hK₀ hK₀chart
  obtain ⟨hΦcd, hΦbd⟩ := hfamily ()
  let Φ : ℕ → E → Real := fun k x => χ x * writtenInExtChartAt I 𝓘(Real, Real) x₀
    (fun w : M => (covDerivOfField (I := I) gBase
      (Tensor0SBundle.metricTensorField (I := I) (gSeq k)) 0) w (fun a => V a w)) x
  obtain ⟨φ, Φinf, hφ, hΦinf, hconv⟩ :=
    exists_cInf_subseq Φ hΦcd
      (fun r K _ => by obtain ⟨C, hC⟩ := hΦbd r; exact ⟨C, fun k x _ => hC k x⟩)
  refine ⟨φ, Φinf, χ, hφ, hΦinf, hχ1, ?_⟩
  change MapCInfConvergenceOnCompacts Set.univ (fun k => Φ (φ k)) Φinf
  exact hconv

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/Compactness/Components.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/Compactness/Diagonal.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

theorem exists_diag_subseq
    (P : ℕ → (ℕ → ℕ) → Prop)
    (hstep : ∀ n : ℕ, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P n (φ ∘ ψ))
    (hsub : ∀ n : ℕ, ∀ φ ψ : ℕ → ℕ, StrictMono ψ → P n φ → P n (φ ∘ ψ))
    (hextend : ∀ n : ℕ, ∀ φ : ℕ → ℕ, ∀ m : ℕ,
      P n (fun k => φ (k + m)) → P n φ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, P n φ := by
  classical
  let G : ℕ → {φ : ℕ → ℕ // StrictMono φ} := fun n =>
    Nat.rec ⟨id, strictMono_id⟩
      (fun m Gm => ⟨Gm.1 ∘ (hstep m Gm.1 Gm.2).choose,
        Gm.2.comp (hstep m Gm.1 Gm.2).choose_spec.1⟩) n
  set Gf : ℕ → (ℕ → ℕ) := fun n => (G n).1 with hGfdef
  have hGmono : ∀ n, StrictMono (Gf n) := fun n => (G n).2
  set ρ : ℕ → (ℕ → ℕ) := fun n => (hstep n (Gf n) (hGmono n)).choose with hρdef
  have hρmono : ∀ n, StrictMono (ρ n) := fun n => (hstep n (Gf n) (hGmono n)).choose_spec.1
  have hGstep : ∀ n, Gf (n + 1) = Gf n ∘ ρ n := fun n => rfl
  have hGP : ∀ n, P n (Gf (n + 1)) := fun n => by
    rw [hGstep]; exact (hstep n (Gf n) (hGmono n)).choose_spec.2
  set φ : ℕ → ℕ := fun n => Gf (n + 1) n with hφdef
  refine ⟨φ, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    have h1 : φ (n + 1) = Gf (n + 1) (ρ (n + 1) (n + 1)) := by
      change Gf (n + 2) (n + 1) = Gf (n + 1) (ρ (n + 1) (n + 1))
      rw [hGstep (n + 1)]; rfl
    change φ n < φ (n + 1)
    rw [h1]
    exact hGmono (n + 1) ((Nat.lt_succ_self n).trans_le (hρmono (n + 1)).le_apply)
  · intro n
    let Q : ℕ → (ℕ → ℕ) := fun m =>
      Nat.rec id (fun j Qj => Qj ∘ ρ (n + 1 + j)) m
    have hQstep : ∀ m, Q (m + 1) = Q m ∘ ρ (n + 1 + m) := fun m => rfl
    have hQmono : ∀ m, StrictMono (Q m) := by
      intro m
      induction m with
      | zero => exact strictMono_id
      | succ j ih => exact ih.comp (hρmono (n + 1 + j))
    have hGcomp : ∀ m, Gf (n + 1 + m) = Gf (n + 1) ∘ Q m := by
      intro m
      induction m with
      | zero => rfl
      | succ j ih =>
        change Gf (n + 1 + j) ∘ ρ (n + 1 + j) = Gf (n + 1) ∘ Q (j + 1)
        rw [ih, hQstep]
        rfl
    set τ : ℕ → ℕ := fun m => Q m (n + m) with hτdef
    have hτmono : StrictMono τ := by
      apply strictMono_nat_of_lt_succ
      intro m
      change Q m (n + m) < Q (m + 1) (n + (m + 1))
      rw [hQstep]
      change Q m (n + m) < Q m (ρ (n + 1 + m) (n + (m + 1)))
      apply hQmono m
      exact (Nat.lt_succ_self (n + m)).trans_le
        (by rw [show n + (m + 1) = (n + m) + 1 from by ring]; exact (hρmono (n + 1 + m)).le_apply)
    have htail : (fun m => φ (n + m)) = Gf (n + 1) ∘ τ := by
      funext m
      change φ (n + m) = Gf (n + 1) (Q m (n + m))
      change Gf (n + m + 1) (n + m) = Gf (n + 1) (Q m (n + m))
      rw [show n + m + 1 = n + 1 + m from by ring, hGcomp m]
      rfl
    have hPtail : P n (fun m => φ (n + m)) := by
      rw [htail]; exact hsub n (Gf (n + 1)) τ hτmono (hGP n)
    refine hextend n φ n ?_
    have hcomm : (fun k => φ (k + n)) = (fun m => φ (n + m)) := by
      funext k; rw [Nat.add_comm]
    rw [hcomm]; exact hPtail

section Realization

open scoped Manifold ContDiff Topology
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorLieDeriv

open DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
lemma frameVec_eq_tangentConst (x₀ : M) (i : Fin (Module.finrank Real E)) :
    Geometry.frameVec (I := I) x₀ i
      = tangentConstInChart (𝕜 := Real) (I := I) x₀ (Module.finBasis Real E i) := rfl

lemma exists_tendsto_clm_of_basis_eval {W : Type*} [NormedAddCommGroup W] [NormedSpace Real W]
    [FiniteDimensional Real W] {n : ℕ} (b : Module.Basis (Fin n) Real W)
    (L : ℕ → (W →L[Real] W →L[Real] Real))
    (h : ∀ i j : Fin n, ∃ cij : Real,
      Filter.Tendsto (fun k => L k (b i) (b j)) Filter.atTop (nhds cij)) :
    ∃ Linf : W →L[Real] W →L[Real] Real, Filter.Tendsto L Filter.atTop (nhds Linf) := by
  classical
  choose cval hcval using h
  set ev : (W →L[Real] W →L[Real] Real) →ₗ[Real] (Fin n × Fin n → Real) :=
    { toFun := fun φ p => φ (b p.1) (b p.2)
      map_add' := by intro φ ψ; funext p; simp
      map_smul' := by intro c φ; funext p; simp } with hevdef
  have hker : LinearMap.ker ev = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro φ hφ
    have hzero : ∀ i j, φ (b i) (b j) = 0 := by
      intro i j; have := congrFun hφ (i, j); simpa [ev] using this
    have hcoe : φ.toLinearMap = 0 := by
      apply Module.Basis.ext b
      intro i
      have hrow : (φ (b i)).toLinearMap = 0 := by
        apply Module.Basis.ext b
        intro j
        simpa using hzero i j
      have : φ (b i) = 0 := by
        ext w; have := LinearMap.congr_fun hrow w; simpa using this
      simpa using this
    ext v w
    have hv : φ v = 0 := by
      have := LinearMap.congr_fun hcoe v
      simpa using this
    rw [hv]; simp
  let _ : NormedAddCommGroup (W →L[Real] W →L[Real] Real) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have hcemb : Topology.IsClosedEmbedding ev :=
    LinearMap.isClosedEmbedding_of_injective
      (𝕜 := Real) (E := W →L[Real] W →L[Real] Real) (F := Fin n × Fin n → Real)
      (f := ev) hker
  have htpi : Filter.Tendsto (fun k => ev (L k)) Filter.atTop (nhds (fun p => cval p.1 p.2)) := by
    rw [tendsto_pi_nhds]; rintro ⟨i, j⟩; exact hcval i j
  have hmem : (fun p => cval p.1 p.2) ∈ Set.range ev :=
    hcemb.isClosed_range.mem_of_tendsto htpi
      (Filter.Eventually.of_forall fun k => ⟨L k, rfl⟩)
  obtain ⟨Linf, hLinf⟩ := hmem
  refine ⟨Linf, ?_⟩
  rw [hcemb.isEmbedding.tendsto_nhds_iff, hLinf]
  exact htpi

include I in
omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [IsManifold I 1 M]
    [IsManifold I 2 M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
lemma exists_chart_cover (hne : Nonempty M) :
    ∃ (c : ℕ → M) (K : ℕ → Set M),
      (∀ k, IsCompact (K k)) ∧ (∀ k, K k ⊆ (chartAt H (c k)).source) ∧
      (∀ x : M, ∃ k, x ∈ K k) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hcov : ∀ x : M, ∃ S, IsCompact S ∧ x ∈ interior S ∧ S ⊆ (chartAt H x).source :=
    fun x => exists_compact_subset (chartAt H x).open_source (mem_chart_source H x)
  choose Kf hKc hKint hKsub using hcov
  obtain ⟨s, hscount, hscov⟩ :=
    (isLindelof_univ (X := M)).elim_countable_subcover (fun x => interior (Kf x))
      (fun _ => isOpen_interior) (fun x _ => Set.mem_iUnion.2 ⟨x, hKint x⟩)
  have hsne : s.Nonempty := by
    obtain ⟨x0⟩ := hne
    obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.1 (hscov (Set.mem_univ x0))
    exact ⟨y, hy⟩
  obtain ⟨c, hcrange⟩ := hscount.exists_eq_range hsne
  refine ⟨c, fun k => Kf (c k), fun k => hKc (c k), fun k => hKsub (c k), ?_⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hscov (Set.mem_univ x))
  rw [hcrange] at hy
  obtain ⟨k, rfl⟩ := hy
  exact ⟨k, interior_subset hxy⟩

include I in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [IsManifold I 1 M] [IsManifold I 2 M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private lemma exists_gm_symm_pos_of_eventual_lower
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M) (φ : ℕ → ℕ)
    (hconv : ∀ x : M, ∃ Lx : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real,
      Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop (nhds Lx))
    (hlow : ∀ x : M, ∃ c : Real, 0 < c ∧
      ∀ᶠ m in Filter.atTop, ∀ v : TangentSpace I x,
        c * gRef.inner x v v ≤ (gSeq (φ m)).inner x v v) :
    ∃ gm : Π x : M, TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real,
      (∀ x, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop (nhds (gm x))) ∧
      (∀ (x : M) (v w : TangentSpace I x), gm x v w = gm x w v) ∧
      (∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < gm x v v) := by
  classical
  set gm : Π x : M, TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real :=
    fun x => (hconv x).choose with hgmdef
  have hgm : ∀ x, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop (nhds (gm x)) :=
    fun x => (hconv x).choose_spec
  have hev : ∀ (x : M) (a b : TangentSpace I x),
      Filter.Tendsto (fun m => (gSeq (φ m)).inner x a b) Filter.atTop (nhds (gm x a b)) := by
    intro x a b
    have hcont : Continuous
        (fun ψ : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real => ψ a b) :=
      ((ContinuousLinearMap.apply Real Real b).comp
        (ContinuousLinearMap.apply Real (TangentSpace I x →L[Real] Real) a)).continuous
    exact (hcont.tendsto (gm x)).comp (hgm x)
  refine ⟨gm, hgm, ?_, ?_⟩
  · intro x v w
    have h1 := hev x v w
    have h2 := hev x w v
    have heq : (fun m => (gSeq (φ m)).inner x v w) = (fun m => (gSeq (φ m)).inner x w v) := by
      funext m; exact (gSeq (φ m)).symm x v w
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  · intro x v hv
    obtain ⟨c, hc, hcle⟩ := hlow x
    have hle : c * gRef.inner x v v ≤ gm x v v :=
      ge_of_tendsto (hev x v v) (hcle.mono fun _ hm => hm v)
    exact lt_of_lt_of_le (mul_pos hc (gRef.pos x v hv)) hle

include I in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [IsManifold I 1 M] [IsManifold I 2 M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
lemma exists_gm_symm_pos
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M) (φ : ℕ → ℕ)
    (hconv : ∀ x : M, ∃ Lx : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real,
      Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop (nhds Lx))
    (hlow : ∃ c : Real, 0 < c ∧ ∀ (k : ℕ) (x : M) (v : TangentSpace I x),
      c * gRef.inner x v v ≤ (gSeq k).inner x v v) :
    ∃ gm : Π x : M, TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real,
      (∀ x, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop (nhds (gm x))) ∧
      (∀ (x : M) (v w : TangentSpace I x), gm x v w = gm x w v) ∧
      (∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < gm x v v) := by
  apply exists_gm_symm_pos_of_eventual_lower (I := I) gRef gSeq φ hconv
  intro x
  obtain ⟨c, hc, hcle⟩ := hlow
  exact ⟨c, hc, Filter.Eventually.of_forall fun m v => hcle (φ m) x v⟩

omit [I.Boundaryless] [IsManifold I 2 M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
lemma covDerivOfField_zero (gRef : SmoothRiemannianMetric I M)
    (A0 : Tensor0SBundle.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2) :
    covDerivOfField (I := I) gRef A0 0 = A0 := rfl

include I in
omit [IsManifold I 2 M] in
lemma exists_frame_component_limit_subsequence
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (i j : Fin (Module.finrank Real E)) (φ : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (Φinf : E → Real), StrictMono ψ ∧ ContDiff Real (∞ : WithTop ℕ∞) Φinf ∧
      ∀ x ∈ K₀, Filter.Tendsto (fun m => (gSeq (φ (ψ m))).inner x
        (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x))
        Filter.atTop (nhds (Φinf (extChartAt I x₀ x))) := by
  obtain ⟨σi, hσi⟩ :=
    exists_section_eqOn_compact (I := I) x₀ (Module.finBasis Real E i) hK₀ hK₀chart
  obtain ⟨σj, hσj⟩ :=
    exists_section_eqOn_compact (I := I) x₀ (Module.finBasis Real E j) hK₀ hK₀chart
  have hbdd' : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q ((gSeq ∘ φ) k) gRef z ≤ C := by
    intro q K hK; obtain ⟨C, hC⟩ := hbdd q K hK; exact ⟨C, fun k z hz => hC (φ k) z hz⟩
  obtain ⟨ψ, Φinf, χ, hψ, hΦinf, hχ1, hconv⟩ :=
    exists_chart_cInfConvergence (I := I) gRef (gSeq ∘ φ) hbdd' x₀ ![σi, σj] hK₀ hK₀chart
  refine ⟨ψ, Φinf, hψ, hΦinf, fun x hx => ?_⟩
  have htend := tendsto_of_cInf hconv (Set.mem_univ (extChartAt I x₀ x))
  have hxsrc : x ∈ (extChartAt I x₀).source := by
    rw [extChartAt_source]; exact hK₀chart hx
  have hxi : σi x = Geometry.frameVec (I := I) x₀ i x :=
    (hσi.self_of_nhdsSet x hx).trans (congrFun (frameVec_eq_tangentConst (I := I) x₀ i).symm x)
  have hxj : σj x = Geometry.frameVec (I := I) x₀ j x :=
    (hσj.self_of_nhdsSet x hx).trans (congrFun (frameVec_eq_tangentConst (I := I) x₀ j).symm x)
  have hfun : (fun m => χ (extChartAt I x₀ x) * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gRef
          (Tensor0SBundle.metricTensorField (I := I) ((gSeq ∘ φ) (ψ m))) 0) w
            (fun a => (![σi, σj] : Fin 2 → _) a w)) (extChartAt I x₀ x))
      = (fun m => (gSeq (φ (ψ m))).inner x
          (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x)) := by
    funext m
    rw [hχ1 x hx, one_mul, writtenInExtChartAt_real_apply,
      PartialEquiv.left_inv _ hxsrc, covDerivOfField_zero,
      Tensor0SBundle.metricTensorField_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply]
    rw [hxi, hxj]
  rw [hfun] at htend
  exact htend

include I in
omit [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
lemma exists_frame_refs
    (gBase : SmoothRiemannianMetric I M)
    (gRef : ℕ → SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K, metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C)
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (i j : Fin (Module.finrank Real E)) (φ : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (Φinf : E → Real), StrictMono ψ ∧ ContDiff Real (∞ : WithTop ℕ∞) Φinf ∧
      ∀ x ∈ K₀, Filter.Tendsto (fun m => (gSeq (φ (ψ m))).inner x
        (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x))
        Filter.atTop (nhds (Φinf (extChartAt I x₀ x))) := by
  obtain ⟨σi, hσi⟩ :=
    exists_section_eqOn_compact (I := I) x₀ (Module.finBasis Real E i) hK₀ hK₀chart
  obtain ⟨σj, hσj⟩ :=
    exists_section_eqOn_compact (I := I) x₀ (Module.finBasis Real E j) hK₀ hK₀chart
  have hbdd' : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K,
        metricCovDerivNorm (I := I) q ((gSeq ∘ φ) k) (gRef r) z ≤ C := by
    intro r q hqr K hK
    obtain ⟨C, hC⟩ := hbdd r q hqr K hK
    exact ⟨C, fun k z hz => hC (φ k) z hz⟩
  obtain ⟨ψ, Φinf, χ, hψ, hΦinf, hχ1, hconv⟩ :=
    exists_chart_refs (I := I) gBase gRef (gSeq ∘ φ) hbdd' x₀ ![σi, σj] hK₀ hK₀chart
  refine ⟨ψ, Φinf, hψ, hΦinf, fun x hx => ?_⟩
  have htend := tendsto_of_cInf hconv (Set.mem_univ (extChartAt I x₀ x))
  have hxsrc : x ∈ (extChartAt I x₀).source := by
    rw [extChartAt_source]
    exact hK₀chart hx
  have hxi : σi x = Geometry.frameVec (I := I) x₀ i x :=
    (hσi.self_of_nhdsSet x hx).trans
      (congrFun (frameVec_eq_tangentConst (I := I) x₀ i).symm x)
  have hxj : σj x = Geometry.frameVec (I := I) x₀ j x :=
    (hσj.self_of_nhdsSet x hx).trans
      (congrFun (frameVec_eq_tangentConst (I := I) x₀ j).symm x)
  have hfun : (fun m => χ (extChartAt I x₀ x) * writtenInExtChartAt I 𝓘(Real, Real) x₀
        (fun w : M => (covDerivOfField (I := I) gBase
          (Tensor0SBundle.metricTensorField (I := I) ((gSeq ∘ φ) (ψ m))) 0) w
            (fun a => (![σi, σj] : Fin 2 → _) a w)) (extChartAt I x₀ x))
      = (fun m => (gSeq (φ (ψ m))).inner x
          (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x)) := by
    funext m
    rw [hχ1 x hx, one_mul, writtenInExtChartAt_real_apply,
      PartialEquiv.left_inv _ hxsrc, covDerivOfField_zero,
      Tensor0SBundle.metricTensorField_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply]
    rw [hxi, hxj]
  rw [hfun] at htend
  exact htend

include I in
omit [IsManifold I 2 M] in
lemma exists_smooth_frame_component_limit_subsequence
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (i j : Fin (Module.finrank Real E)) (φ : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (Φinf χ : E → Real)
      (σi σj : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
      StrictMono ψ ∧ ContDiff Real (∞ : WithTop ℕ∞) Φinf ∧
      (∀ x ∈ K₀, σi x = Geometry.frameVec (I := I) x₀ i x) ∧
      (∀ x ∈ K₀, σj x = Geometry.frameVec (I := I) x₀ j x) ∧
      (∀ x ∈ K₀, χ (extChartAt I x₀ x) = 1) ∧
      MapCInfConvergenceOnCompacts (Set.univ : Set E)
        (fun k => fun x : E => χ x * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (gSeq (φ (ψ k))).inner w (σi w) (σj w)) x) Φinf := by
  obtain ⟨σi, hσi⟩ :=
    exists_section_eqOn_compact (I := I) x₀ (Module.finBasis Real E i) hK₀ hK₀chart
  obtain ⟨σj, hσj⟩ :=
    exists_section_eqOn_compact (I := I) x₀ (Module.finBasis Real E j) hK₀ hK₀chart
  have hbdd' : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q ((gSeq ∘ φ) k) gRef z ≤ C := by
    intro q K hK; obtain ⟨C, hC⟩ := hbdd q K hK; exact ⟨C, fun k z hz => hC (φ k) z hz⟩
  obtain ⟨ψ, Φinf, χ, hψ, hΦinf, hχ1, hconv⟩ :=
    exists_chart_cInfConvergence (I := I) gRef (gSeq ∘ φ) hbdd' x₀ ![σi, σj] hK₀ hK₀chart
  have hxi : ∀ x ∈ K₀, σi x = Geometry.frameVec (I := I) x₀ i x := fun x hx =>
    (hσi.self_of_nhdsSet x hx).trans (congrFun (frameVec_eq_tangentConst (I := I) x₀ i).symm x)
  have hxj : ∀ x ∈ K₀, σj x = Geometry.frameVec (I := I) x₀ j x := fun x hx =>
    (hσj.self_of_nhdsSet x hx).trans (congrFun (frameVec_eq_tangentConst (I := I) x₀ j).symm x)
  have hinner : ∀ (g : SmoothRiemannianMetric I M) (w : M),
      (covDerivOfField (I := I) gRef (Tensor0SBundle.metricTensorField (I := I) g) 0) w
          (fun a => (![σi, σj] : Fin 2 → _) a w)
        = g.inner w (σi w) (σj w) := by
    intro g w
    rw [covDerivOfField_zero, Tensor0SBundle.metricTensorField_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [hinner, Function.comp_apply] at hconv
  exact ⟨ψ, Φinf, χ, σi, σj, hψ, hΦinf, hxi, hxj, hχ1, hconv⟩

include I in
omit [IsManifold I 2 M] in
lemma exists_smooth_frame_component_limit_subsequence_eq_metric_limit
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (φ : ℕ → ℕ)
    (gm : Π x : M, TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real)
    (hgm : ∀ x, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop (nhds (gm x)))
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (i j : Fin (Module.finrank Real E)) :
    ∃ (ψ : ℕ → ℕ) (Φinf χ : E → Real)
      (σi σj : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)),
      StrictMono ψ ∧ ContDiff Real (∞ : WithTop ℕ∞) Φinf ∧
      (∀ x ∈ K₀, σi x = Geometry.frameVec (I := I) x₀ i x) ∧
      (∀ x ∈ K₀, σj x = Geometry.frameVec (I := I) x₀ j x) ∧
      (∀ x ∈ K₀, χ (extChartAt I x₀ x) = 1) ∧
      (∀ x ∈ K₀, Φinf (extChartAt I x₀ x)
        = gm x (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x)) ∧
      MapCInfConvergenceOnCompacts (Set.univ : Set E)
        (fun k => fun x : E => χ x * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (gSeq (φ (ψ k))).inner w (σi w) (σj w)) x) Φinf := by
  obtain ⟨ψ, Φinf, χ, σi, σj, hψ, hΦinf, hxi, hxj, hχ1, hconv⟩ :=
    exists_smooth_frame_component_limit_subsequence (I := I) gRef gSeq hbdd x₀ hK₀ hK₀chart i j φ
  refine ⟨ψ, Φinf, χ, σi, σj, hψ, hΦinf, hxi, hxj, hχ1, fun x hx => ?_, hconv⟩
  have hxsrc : x ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hK₀chart hx
  have hA : Filter.Tendsto (fun k => (gSeq (φ (ψ k))).inner x
      (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x))
      Filter.atTop (nhds (Φinf (extChartAt I x₀ x))) := by
    have htend := tendsto_of_cInf hconv (Set.mem_univ (extChartAt I x₀ x))
    have hfun : (fun k => χ (extChartAt I x₀ x) * writtenInExtChartAt I 𝓘(Real, Real) x₀
          (fun w : M => (gSeq (φ (ψ k))).inner w (σi w) (σj w)) (extChartAt I x₀ x))
        = (fun k => (gSeq (φ (ψ k))).inner x
            (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x)) := by
      funext k
      rw [hχ1 x hx, one_mul, writtenInExtChartAt_real_apply, PartialEquiv.left_inv _ hxsrc,
        hxi x hx, hxj x hx]
    rw [hfun] at htend; exact htend
  have hcont : Continuous (fun η : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real =>
      η (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x)) :=
    ((ContinuousLinearMap.apply Real Real (Geometry.frameVec (I := I) x₀ j x)).comp
      (ContinuousLinearMap.apply Real (TangentSpace I x →L[Real] Real)
        (Geometry.frameVec (I := I) x₀ i x))).continuous
  have hB := ((hcont.tendsto (gm x)).comp (hgm x)).comp hψ.tendsto_atTop
  exact (tendsto_nhds_unique hB hA).symm

include I in
omit [IsManifold I 2 M] in
lemma exists_refine_componentConvergence
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (i j : Fin (Module.finrank Real E)) (φ : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ x ∈ K₀, ∃ L : Real,
      Filter.Tendsto (fun m => (gSeq (φ (ψ m))).inner x
        (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x))
        Filter.atTop (nhds L) := by
  obtain ⟨ψ, Φinf, hψ, _, hconv⟩ :=
    exists_frame_component_limit_subsequence (I := I) gRef gSeq hbdd x₀ hK₀ hK₀chart i j φ
  exact ⟨ψ, hψ, fun x hx => ⟨Φinf (extChartAt I x₀ x), hconv x hx⟩⟩

include I in
omit [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
lemma exists_comp_refs
    (gBase : SmoothRiemannianMetric I M)
    (gRef : ℕ → SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K, metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C)
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (i j : Fin (Module.finrank Real E)) (φ : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ x ∈ K₀, ∃ L : Real,
      Filter.Tendsto (fun m => (gSeq (φ (ψ m))).inner x
        (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x))
        Filter.atTop (nhds L) := by
  obtain ⟨ψ, Φinf, hψ, _, hconv⟩ :=
    exists_frame_refs (I := I) gBase gRef gSeq hbdd x₀ hK₀ hK₀chart i j φ
  exact ⟨ψ, hψ, fun x hx => ⟨Φinf (extChartAt I x₀ x), hconv x hx⟩⟩

include I in
omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [IsManifold I 2 M]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
lemma exists_frameVec_basis (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet) :
    ∃ b : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x),
      ∀ i, b i = Geometry.frameVec (I := I) x₀ i x := by
  refine ⟨(Module.finBasis Real E).map
    ((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearEquivAt Real x
      hx).symm.toLinearEquiv, fun i => ?_⟩
  rw [Module.Basis.map_apply]
  exact ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL_apply hx
    (Module.finBasis Real E i)).symm

include I in
omit [IsManifold I 2 M] in
lemma exists_refine_allComponents
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (φ : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i j : Fin (Module.finrank Real E), ∀ x ∈ K₀,
      ∃ L : Real, Filter.Tendsto (fun m => (gSeq (φ (ψ m))).inner x
        (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x))
        Filter.atTop (nhds L) := by
  have key : ∀ s : Finset (Fin (Module.finrank Real E) × Fin (Module.finrank Real E)),
      ∀ φ' : ℕ → ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ p ∈ s, ∀ x ∈ K₀, ∃ L : Real,
        Filter.Tendsto (fun m => (gSeq (φ' (ψ m))).inner x
          (Geometry.frameVec (I := I) x₀ p.1 x) (Geometry.frameVec (I := I) x₀ p.2 x))
          Filter.atTop (nhds L) := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun φ' => ⟨id, strictMono_id, by simp⟩
    | @insert p s hps ih =>
      intro φ'
      obtain ⟨ψ₀, hψ₀, hs⟩ := ih φ'
      obtain ⟨ψ₁, hψ₁, hp⟩ :=
        exists_refine_componentConvergence (I := I) gRef gSeq hbdd x₀ hK₀ hK₀chart p.1 p.2 (φ' ∘ ψ₀)
      refine ⟨ψ₀ ∘ ψ₁, hψ₀.comp hψ₁, fun q hq x hx => ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hqs
      · obtain ⟨L, hL⟩ := hp x hx
        exact ⟨L, by simpa [Function.comp] using hL⟩
      · obtain ⟨L, hL⟩ := hs q hqs x hx
        exact ⟨L, hL.comp hψ₁.tendsto_atTop⟩
  obtain ⟨ψ, hψ, hψspec⟩ := key Finset.univ φ
  exact ⟨ψ, hψ, fun i j x hx => hψspec (i, j) (Finset.mem_univ _) x hx⟩

include I in
omit [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
lemma exists_allcomp_refs
    (gBase : SmoothRiemannianMetric I M)
    (gRef : ℕ → SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K, metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C)
    (x₀ : M) {K₀ : Set M} (hK₀ : IsCompact K₀) (hK₀chart : K₀ ⊆ (chartAt H x₀).source)
    (φ : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i j : Fin (Module.finrank Real E), ∀ x ∈ K₀,
      ∃ L : Real, Filter.Tendsto (fun m => (gSeq (φ (ψ m))).inner x
        (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x))
        Filter.atTop (nhds L) := by
  have key : ∀ s : Finset (Fin (Module.finrank Real E) × Fin (Module.finrank Real E)),
      ∀ φ' : ℕ → ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ p ∈ s, ∀ x ∈ K₀, ∃ L : Real,
        Filter.Tendsto (fun m => (gSeq (φ' (ψ m))).inner x
          (Geometry.frameVec (I := I) x₀ p.1 x) (Geometry.frameVec (I := I) x₀ p.2 x))
          Filter.atTop (nhds L) := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun φ' => ⟨id, strictMono_id, by simp⟩
    | @insert p s hps ih =>
      intro φ'
      obtain ⟨ψ₀, hψ₀, hs⟩ := ih φ'
      obtain ⟨ψ₁, hψ₁, hp⟩ :=
        exists_comp_refs (I := I) gBase gRef gSeq hbdd x₀ hK₀ hK₀chart
          p.1 p.2 (φ' ∘ ψ₀)
      refine ⟨ψ₀ ∘ ψ₁, hψ₀.comp hψ₁, fun q hq x hx => ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hqs
      · obtain ⟨L, hL⟩ := hp x hx
        exact ⟨L, by simpa [Function.comp] using hL⟩
      · obtain ⟨L, hL⟩ := hs q hqs x hx
        exact ⟨L, hL.comp hψ₁.tendsto_atTop⟩
  obtain ⟨ψ, hψ, hψspec⟩ := key Finset.univ φ
  exact ⟨ψ, hψ, fun i j x hx => hψspec (i, j) (Finset.mem_univ _) x hx⟩

include I in
omit [IsManifold I 2 M] in
lemma exists_limit_gm_of_eventual_pointwise_lower (hne : Nonempty M)
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (hlow : ∀ x : M, ∃ c : Real, 0 < c ∧
      ∀ᶠ k in Filter.atTop, ∀ v : TangentSpace I x,
        c * gRef.inner x v v ≤ (gSeq k).inner x v v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ gm : Π x : M, TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real,
        (∀ x, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop (nhds (gm x))) ∧
        (∀ (x : M) (v w : TangentSpace I x), gm x v w = gm x w v) ∧
        (∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < gm x v v) := by
  obtain ⟨c, K, hKc, hKchart, hcover⟩ := exists_chart_cover (I := I) (M := M) hne
  set P : ℕ → (ℕ → ℕ) → Prop := fun k ξ => ∀ i j : Fin (Module.finrank Real E), ∀ x ∈ K k,
    ∃ L : Real, Filter.Tendsto (fun m => (gSeq (ξ m)).inner x
      (Geometry.frameVec (I := I) (c k) i x) (Geometry.frameVec (I := I) (c k) j x))
      Filter.atTop (nhds L) with hPdef
  obtain ⟨φ, hφmono, hφP⟩ := exists_diag_subseq P
    (fun k φ' _ => by
      obtain ⟨ψ, hψ, hspec⟩ :=
        exists_refine_allComponents (I := I) gRef gSeq hbdd (c k) (hKc k) (hKchart k) φ'
      exact ⟨ψ, hψ, hspec⟩)
    (fun k φ' ψ hψ hP i j x hx => by
      obtain ⟨L, hL⟩ := hP i j x hx
      exact ⟨L, hL.comp hψ.tendsto_atTop⟩)
    (fun k φ' a hP i j x hx => by
      obtain ⟨L, hL⟩ := hP i j x hx
      exact ⟨L, (Filter.tendsto_add_atTop_iff_nat a).mp hL⟩)
  have hconv : ∀ x : M, ∃ Lx : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real,
      Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop (nhds Lx) := by
    intro x
    obtain ⟨k, hxK⟩ := hcover x
    have hxbase : x ∈ (trivializationAt E (TangentSpace I : M → Type _) (c k)).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]; exact hKchart k hxK
    obtain ⟨b, hb⟩ := exists_frameVec_basis (I := I) (c k) hxbase
    refine exists_tendsto_clm_of_basis_eval b (fun m => (gSeq (φ m)).inner x) ?_
    intro i j
    obtain ⟨L, hL⟩ := hφP k i j x hxK
    refine ⟨L, ?_⟩
    rw [hb i, hb j]; exact hL
  have hlow' : ∀ x : M, ∃ c : Real, 0 < c ∧
      ∀ᶠ m in Filter.atTop, ∀ v : TangentSpace I x,
        c * gRef.inner x v v ≤ (gSeq (φ m)).inner x v v := by
    intro x
    obtain ⟨c, hc, hcle⟩ := hlow x
    exact ⟨c, hc, hφmono.tendsto_atTop.eventually hcle⟩
  obtain ⟨gm, hgm, hsymm, hpos⟩ :=
    exists_gm_symm_pos_of_eventual_lower (I := I) gRef gSeq φ hconv hlow'
  exact ⟨φ, hφmono, gm, hgm, hsymm, hpos⟩

include I in
omit [IsManifold I 2 M] in
lemma exists_limit_gm (hne : Nonempty M)
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (hlow : ∃ c : Real, 0 < c ∧ ∀ (k : ℕ) (x : M) (v : TangentSpace I x),
      c * gRef.inner x v v ≤ (gSeq k).inner x v v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ gm : Π x : M, TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real,
        (∀ x, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop (nhds (gm x))) ∧
        (∀ (x : M) (v w : TangentSpace I x), gm x v w = gm x w v) ∧
        (∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < gm x v v) := by
  apply exists_limit_gm_of_eventual_pointwise_lower (I := I) hne gRef gSeq hbdd
  intro x
  obtain ⟨c, hc, hcle⟩ := hlow
  exact ⟨c, hc, Filter.Eventually.of_forall fun k v => hcle k x v⟩

include I in
omit [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
lemma exists_limit_refs (hne : Nonempty M)
    (gBase : SmoothRiemannianMetric I M)
    (gRef : ℕ → SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K, metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C)
    (hlow : ∃ c : Real, 0 < c ∧ ∀ (k : ℕ) (x : M) (v : TangentSpace I x),
      c * gBase.inner x v v ≤ (gSeq k).inner x v v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ gm : Π x : M, TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real,
        (∀ x, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop (nhds (gm x))) ∧
        (∀ (x : M) (v w : TangentSpace I x), gm x v w = gm x w v) ∧
        (∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < gm x v v) := by
  obtain ⟨c, K, hKc, hKchart, hcover⟩ := exists_chart_cover (I := I) (M := M) hne
  set P : ℕ → (ℕ → ℕ) → Prop := fun k ξ => ∀ i j : Fin (Module.finrank Real E), ∀ x ∈ K k,
    ∃ L : Real, Filter.Tendsto (fun m => (gSeq (ξ m)).inner x
      (Geometry.frameVec (I := I) (c k) i x) (Geometry.frameVec (I := I) (c k) j x))
      Filter.atTop (nhds L) with hPdef
  obtain ⟨φ, hφmono, hφP⟩ := exists_diag_subseq P
    (fun k φ' _ => by
      obtain ⟨ψ, hψ, hspec⟩ :=
        exists_allcomp_refs (I := I) gBase gRef gSeq hbdd
          (c k) (hKc k) (hKchart k) φ'
      exact ⟨ψ, hψ, hspec⟩)
    (fun k φ' ψ hψ hP i j x hx => by
      obtain ⟨L, hL⟩ := hP i j x hx
      exact ⟨L, hL.comp hψ.tendsto_atTop⟩)
    (fun k φ' a hP i j x hx => by
      obtain ⟨L, hL⟩ := hP i j x hx
      exact ⟨L, (Filter.tendsto_add_atTop_iff_nat a).mp hL⟩)
  have hconv : ∀ x : M, ∃ Lx : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real,
      Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop (nhds Lx) := by
    intro x
    obtain ⟨k, hxK⟩ := hcover x
    have hxbase : x ∈ (trivializationAt E (TangentSpace I : M → Type _) (c k)).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hKchart k hxK
    obtain ⟨b, hb⟩ := exists_frameVec_basis (I := I) (c k) hxbase
    refine exists_tendsto_clm_of_basis_eval b (fun m => (gSeq (φ m)).inner x) ?_
    intro i j
    obtain ⟨L, hL⟩ := hφP k i j x hxK
    refine ⟨L, ?_⟩
    rw [hb i, hb j]
    exact hL
  obtain ⟨gm, hgm, hsymm, hpos⟩ :=
    exists_gm_symm_pos (I := I) gBase gSeq φ hconv hlow
  exact ⟨φ, hφmono, gm, hgm, hsymm, hpos⟩

include I in
omit [IsManifold I 2 M] in
lemma frameComp_contMDiffOn
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (φ : ℕ → ℕ)
    (gm : Π x : M, TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real)
    (hgm : ∀ x, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop (nhds (gm x)))
    (x₀ : M) (i j : Fin (Module.finrank Real E)) :
    ContMDiffOn I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun x => gm x (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x))
      (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  intro z hz
  have hzsrc : z ∈ (chartAt H x₀).source := by
    have hz' := hz; rwa [TangentBundle.trivializationAt_baseSet] at hz'
  obtain ⟨K₀, hK₀c, hzint, hK₀sub⟩ := exists_compact_subset (chartAt H x₀).open_source hzsrc
  obtain ⟨ψ, Φinf, hψ, hΦcd, heng⟩ :=
    exists_frame_component_limit_subsequence (I := I) gRef gSeq hbdd x₀ hK₀c hK₀sub i j φ
  have hid : ∀ x ∈ K₀, gm x (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x)
      = Φinf (extChartAt I x₀ x) := by
    intro x hx
    have hcont : Continuous (fun η : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real =>
        η (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x)) :=
      ((ContinuousLinearMap.apply Real Real (Geometry.frameVec (I := I) x₀ j x)).comp
        (ContinuousLinearMap.apply Real (TangentSpace I x →L[Real] Real)
          (Geometry.frameVec (I := I) x₀ i x))).continuous
    have hB := ((hcont.tendsto (gm x)).comp (hgm x)).comp hψ.tendsto_atTop
    exact tendsto_nhds_unique hB (heng x hx)
  have hsmooth : ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun x => Φinf (extChartAt I x₀ x)) z :=
    (contMDiff_iff_contDiff.mpr hΦcd).contMDiffAt.comp z (contMDiffAt_extChartAt' hzsrc)
  have hK₀nhds : K₀ ∈ nhds z :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hzint) interior_subset
  have heq : (fun x => gm x (Geometry.frameVec (I := I) x₀ i x)
        (Geometry.frameVec (I := I) x₀ j x)) =ᶠ[nhds z] (fun x => Φinf (extChartAt I x₀ x)) := by
    filter_upwards [hK₀nhds] with x hx using hid x hx
  exact (hsmooth.congr_of_eventuallyEq heq).contMDiffWithinAt

include I in
omit [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
lemma frame_smooth_refs
    (gBase : SmoothRiemannianMetric I M)
    (gRef : ℕ → SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K, metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C)
    (φ : ℕ → ℕ)
    (gm : Π x : M, TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real)
    (hgm : ∀ x, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop (nhds (gm x)))
    (x₀ : M) (i j : Fin (Module.finrank Real E)) :
    ContMDiffOn I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun x => gm x (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x))
      (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  intro z hz
  have hzsrc : z ∈ (chartAt H x₀).source := by
    have hz' := hz
    rwa [TangentBundle.trivializationAt_baseSet] at hz'
  obtain ⟨K₀, hK₀c, hzint, hK₀sub⟩ :=
    exists_compact_subset (chartAt H x₀).open_source hzsrc
  obtain ⟨ψ, Φinf, hψ, hΦcd, heng⟩ :=
    exists_frame_refs (I := I) gBase gRef gSeq hbdd x₀ hK₀c hK₀sub i j φ
  have hid : ∀ x ∈ K₀,
      gm x (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x)
        = Φinf (extChartAt I x₀ x) := by
    intro x hx
    have hcont : Continuous
        (fun η : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real =>
          η (Geometry.frameVec (I := I) x₀ i x) (Geometry.frameVec (I := I) x₀ j x)) :=
      ((ContinuousLinearMap.apply Real Real (Geometry.frameVec (I := I) x₀ j x)).comp
        (ContinuousLinearMap.apply Real (TangentSpace I x →L[Real] Real)
          (Geometry.frameVec (I := I) x₀ i x))).continuous
    have hB := ((hcont.tendsto (gm x)).comp (hgm x)).comp hψ.tendsto_atTop
    exact tendsto_nhds_unique hB (heng x hx)
  have hsmooth : ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun x => Φinf (extChartAt I x₀ x)) z :=
    (contMDiff_iff_contDiff.mpr hΦcd).contMDiffAt.comp z (contMDiffAt_extChartAt' hzsrc)
  have hK₀nhds : K₀ ∈ nhds z :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hzint) interior_subset
  have heq : (fun x => gm x (Geometry.frameVec (I := I) x₀ i x)
        (Geometry.frameVec (I := I) x₀ j x)) =ᶠ[nhds z]
      (fun x => Φinf (extChartAt I x₀ x)) := by
    filter_upwards [hK₀nhds] with x hx using hid x hx
  exact (hsmooth.congr_of_eventuallyEq heq).contMDiffWithinAt

include I in
omit [IsManifold I 2 M] in
theorem metricPreconv_gInf_of_eventual_pointwise_lower (hne : Nonempty M)
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (hlower : ∀ x : M, ∃ c : Real, 0 < c ∧
      ∀ᶠ k in Filter.atTop, ∀ v : TangentSpace I x,
        c * gRef.inner x v v ≤ (gSeq k).inner x v v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ gInf : SmoothRiemannianMetric I M,
      ∀ x : M, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop
        (nhds (gInf.inner x)) := by
  obtain ⟨φ, hφ, gm, hgm, hsymm, hpos⟩ :=
    exists_limit_gm_of_eventual_pointwise_lower (I := I) hne gRef gSeq hbdd hlower
  obtain ⟨gInf, hgInf⟩ :=
    Geometry.smoothMetric_of_localCoeff gm hsymm hpos
      (fun x₀ i j => frameComp_contMDiffOn (I := I) gRef gSeq hbdd φ gm hgm x₀ i j)
  refine ⟨φ, hφ, gInf, fun x => ?_⟩
  have hx : gInf.inner x = gm x := by ext v w; exact hgInf x v w
  rw [hx]; exact hgm x

include I in
omit [IsManifold I 2 M] in
theorem metricPreconv_gInf (hne : Nonempty M)
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ q : ℕ, ∀ K : Set M, IsCompact K → ∃ C : Real, ∀ k : ℕ, ∀ z ∈ K,
      metricCovDerivNorm (I := I) q (gSeq k) gRef z ≤ C)
    (hlow : ∃ c : Real, 0 < c ∧ ∀ (k : ℕ) (x : M) (v : TangentSpace I x),
      c * gRef.inner x v v ≤ (gSeq k).inner x v v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ gInf : SmoothRiemannianMetric I M,
      ∀ x : M, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop
        (nhds (gInf.inner x)) := by
  apply metricPreconv_gInf_of_eventual_pointwise_lower (I := I) hne gRef gSeq hbdd
  intro x
  obtain ⟨c, hc, hcle⟩ := hlow
  exact ⟨c, hc, Filter.Eventually.of_forall fun k v => hcle k x v⟩

include I in
omit [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
theorem metricPreconv_refs (hne : Nonempty M)
    (gBase : SmoothRiemannianMetric I M)
    (gRef : ℕ → SmoothRiemannianMetric I M)
    (gSeq : ℕ → SmoothRiemannianMetric I M)
    (hbdd : ∀ r q : ℕ, q ≤ r → ∀ K : Set M, IsCompact K → ∃ C : Real,
      ∀ k : ℕ, ∀ z ∈ K, metricCovDerivNorm (I := I) q (gSeq k) (gRef r) z ≤ C)
    (hlow : ∃ c : Real, 0 < c ∧ ∀ (k : ℕ) (x : M) (v : TangentSpace I x),
      c * gBase.inner x v v ≤ (gSeq k).inner x v v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ gInf : SmoothRiemannianMetric I M,
      ∀ x : M, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop
        (nhds (gInf.inner x)) := by
  obtain ⟨φ, hφ, gm, hgm, hsymm, hpos⟩ :=
    exists_limit_refs (I := I) hne gBase gRef gSeq hbdd hlow
  obtain ⟨gInf, hgInf⟩ :=
    Geometry.smoothMetric_of_localCoeff gm hsymm hpos
      (fun x₀ i j => frame_smooth_refs (I := I) gBase gRef gSeq hbdd φ gm hgm x₀ i j)
  refine ⟨φ, hφ, gInf, fun x => ?_⟩
  have hx : gInf.inner x = gm x := by
    ext v w
    exact hgInf x v w
  rw [hx]
  exact hgm x

include I in
omit [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
lemma componentConvergence_covDeriv_zero
    (gRef : SmoothRiemannianMetric I M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (φ : ℕ → ℕ) (gInf : SmoothRiemannianMetric I M)
    (hconv : ∀ x : M, Filter.Tendsto (fun m => (gSeq (φ m)).inner x) Filter.atTop
      (nhds (gInf.inner x)))
    (x : M) (b : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x))
    (I0 : Fin 2 → Fin (Module.finrank Real E)) :
    Filter.Tendsto (fun m => Tensor0SBundle.component0S (I := I) b
        (metricCovDeriv (I := I) (gSeq (φ m)) gRef 0 x) I0) Filter.atTop
      (nhds (Tensor0SBundle.component0S (I := I) b
        (metricCovDeriv (I := I) gInf gRef 0 x) I0)) := by
  have hkey : ∀ g : SmoothRiemannianMetric I M,
      Tensor0SBundle.component0S (I := I) b (metricCovDeriv (I := I) g gRef 0 x) I0
        = g.inner x (b (I0 0)) (b (I0 1)) := by
    intro g
    simp only [Tensor0SBundle.component0S_apply, metricCovDeriv_eq_covDerivOfField,
      covDerivOfField_zero]
    rw [Tensor0SBundle.metricTensorField_apply]
  simp only [hkey]
  have hcont : Continuous (fun η : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real =>
      η (b (I0 0)) (b (I0 1))) :=
    ((ContinuousLinearMap.apply Real Real (b (I0 1))).comp
      (ContinuousLinearMap.apply Real (TangentSpace I x →L[Real] Real) (b (I0 0)))).continuous
  exact (hcont.tendsto (gInf.inner x)).comp (hconv x)

end Realization

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/Compactness/Diagonal.lean ======
