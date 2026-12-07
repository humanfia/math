import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorChartJets
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorRetraction
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Germ
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LinAlg

/-! Positive smooth principal matrices from the global coefficient extension. -/

open Bundle Set
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace SystemGeometry.SmoothSpanningFrame

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {κ : Type} [Fintype κ] {d : ℕ}
  (F : SmoothSpanningFrame (I := I) (M := M) κ)
  (e : E ≃L[ℝ] Sys.Rn d) (x₀ : M) (basis : Module.Basis (Fin d) ℝ E)
  (r : M → (κ → κ → ℝ) → (κ → κ → ℝ))

noncomputable local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)

noncomputable local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

noncomputable def extendedCoordinateMatrix (z : Sys.Rn d) (U : κ → κ → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => TensorJet.decode0 (F.chartCoefficients e x₀ basis z)
    (symmetrize (r ((euclideanChart (I := I) e x₀).symm z) U)) i j

lemma extendedCoordinateMatrix_posDef
    (hpos : ∀ x U, F.Positive x (r x U)) {z : Sys.Rn d}
    (hz : z ∈ (euclideanChart (I := I) e x₀).target) (U : κ → κ → ℝ) :
    (F.extendedCoordinateMatrix e x₀ basis r z U).PosDef := by
  let q := (euclideanChart (I := I) e x₀).symm z
  have hq : q ∈ (chartAt H x₀).source := by
    simpa [q] using (euclideanChart (I := I) e x₀).map_target hz
  have hp : ∀ v : TangentSpace I q, v ≠ 0 →
      0 < F.decode q (symmetrize (r q U)) v v := by
    intro v hv
    rw [F.decode_symmetrize]
    have hh := hpos q U v hv
    linarith
  have hh := gram_posDef (frameBasis (I := I) basis x₀ q hq)
    (F.decode q (symmetrize (r q U))) (F.decode_symm q (symmetrize_symm _)) hp
  convert hh using 1
  ext i j
  simp only [Matrix.of_apply, frameBasis_apply]
  exact (F.decodeInChart_eq e x₀ basis
    (fun y => symmetrize (r ((euclideanChart (I := I) e x₀).symm y) U)) i j z).symm

lemma extendedCoordinateMatrix_contDiffOn
    (hr : ContMDiff (I.prod 𝓘(ℝ, κ → κ → ℝ)) 𝓘(ℝ, κ → κ → ℝ) ∞ (Function.uncurry r))
    (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun p : Sys.Rn d × (κ → κ → ℝ) =>
      F.extendedCoordinateMatrix e x₀ basis r p.1 p.2 i j)
      ((euclideanChart (I := I) e x₀).target ×ˢ univ) := by
  let c := euclideanChart (I := I) e x₀
  have harg : ContMDiffOn 𝓘(ℝ, Sys.Rn d × (κ → κ → ℝ))
      (I.prod 𝓘(ℝ, κ → κ → ℝ)) ∞
      (fun p : Sys.Rn d × (κ → κ → ℝ) => (c.symm p.1, p.2)) (c.target ×ˢ univ) := by
    apply ContMDiffOn.prodMk
    · intro p hp
      exact (euclideanChart_symm_contMDiffAt e x₀ hp.1).comp_contMDiffWithinAt p
        contDiff_fst.contMDiff.contMDiffAt.contMDiffWithinAt
    · exact contDiff_snd.contMDiff.contMDiffOn
  have hR : ContDiffOn ℝ ∞ (fun p : Sys.Rn d × (κ → κ → ℝ) => r (c.symm p.1) p.2)
      (c.target ×ˢ univ) :=
    contMDiffOn_iff_contDiffOn.mp (hr.comp_contMDiffOn harg)
  have hV (a b : κ) : ContDiffOn ℝ ∞
      (fun p : Sys.Rn d × (κ → κ → ℝ) => symmetrize (r (c.symm p.1) p.2) a b)
      (c.target ×ˢ univ) :=
    (((contDiffOn_pi.mp (contDiffOn_pi.mp hR a)) b).add
      ((contDiffOn_pi.mp (contDiffOn_pi.mp hR b)) a)).div_const 2
  have hS (a : κ) (k : Fin d) : ContDiffOn ℝ ∞
      (fun p : Sys.Rn d × (κ → κ → ℝ) => F.chartCoefficients e x₀ basis p.1 a k)
      (c.target ×ˢ univ) :=
    (F.chartCoefficients_contDiffOn e x₀ basis a k).comp contDiffOn_fst (fun _ hp => hp.1)
  exact ScalarJet.smooth_sum _ (fun a => ScalarJet.smooth_sum _
    (fun b => ((hS a i).mul (hV a b)).mul (hS b j)))

lemma extendedInverseMatrix_contDiffOn
    (hr : ContMDiff (I.prod 𝓘(ℝ, κ → κ → ℝ)) 𝓘(ℝ, κ → κ → ℝ) ∞ (Function.uncurry r))
    (hpos : ∀ x U, F.Positive x (r x U)) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun p : Sys.Rn d × (κ → κ → ℝ) =>
      (F.extendedCoordinateMatrix e x₀ basis r p.1 p.2)⁻¹ i j)
      ((euclideanChart (I := I) e x₀).target ×ˢ univ) := by
  exact LocAlg.invMat_contDiffOn_of
    (fun a b => F.extendedCoordinateMatrix_contDiffOn e x₀ basis r hr a b)
    (fun p hp => (F.extendedCoordinateMatrix_posDef e x₀ basis r hpos hp.1 p.2).det_pos.ne') i j

lemma extendedInverseMatrix_symm
    (hpos : ∀ x U, F.Positive x (r x U)) {z : Sys.Rn d}
    (hz : z ∈ (euclideanChart (I := I) e x₀).target) (U : κ → κ → ℝ) (i j : Fin d) :
    (F.extendedCoordinateMatrix e x₀ basis r z U)⁻¹ i j =
      (F.extendedCoordinateMatrix e x₀ basis r z U)⁻¹ j i := by
  simpa only [star_trivial] using
    (F.extendedCoordinateMatrix_posDef e x₀ basis r hpos hz U).inv.isHermitian.apply j i

/-- The exact positivity convention used by the scalar system interface. -/
lemma extendedInverseMatrix_pos
    (hpos : ∀ x U, F.Positive x (r x U)) {z : Sys.Rn d}
    (hz : z ∈ (euclideanChart (I := I) e x₀).target) (U : κ → κ → ℝ)
    (ξ : Fin d → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ j, (F.extendedCoordinateMatrix e x₀ basis r z U)⁻¹ i j * ξ i * ξ j := by
  have hh := (F.extendedCoordinateMatrix_posDef e x₀ basis r hpos hz U).inv.dotProduct_mulVec_pos hξ
  convert hh using 1
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end SystemGeometry.SmoothSpanningFrame
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
