-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Morse/RelativePerturbationPositive.lean, DifferentialGeometry/Topology/Morse/RelativePerturbationMorse.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Morse.RelativePerturbationManifold
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Submission.DG.Topology.Morse.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Morse/RelativePerturbationPositive.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Morse
variable {M : Type*} [TopologicalSpace M] {n : ℕ}


theorem continuous_joint_finitePerturbation {f : M → ℝ} {φ : Fin n → M → ℝ}
    (hf : Continuous f) (hφ : ∀ i, Continuous (φ i)) :
    Continuous (fun q : (Fin n → ℝ) × M => finitePerturbation f φ q.1 q.2) := by
  apply (hf.comp continuous_snd).add
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((hφ i).comp continuous_snd)


theorem exists_pos_radius_finitePerturbation {f : M → ℝ} {φ : Fin n → M → ℝ} {S : Set M}
    (hf : Continuous f) (hφ : ∀ i, Continuous (φ i))
    (hc : ∀ i, HasCompactSupport (φ i)) (hs : ∀ i, tsupport (φ i) ⊆ S)
    (hpos : ∀ x ∈ S, 0 < f x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin n → ℝ, ‖p‖ < ε → ∀ x ∈ S,
      0 < finitePerturbation f φ p x := by
  let C : Set M := ⋃ i, tsupport (φ i)
  have hC : IsCompact C := isCompact_iUnion hc
  have hCS : C ⊆ S := iUnion_subset hs
  have hJ := continuous_joint_finitePerturbation hf hφ
  have hnear : ∀ᶠ p : Fin n → ℝ in 𝓝 0, ∀ x ∈ C, 0 < finitePerturbation f φ p x := by
    apply hC.eventually_forall_of_forall_eventually
    intro x hx
    apply (isOpen_lt continuous_const hJ).mem_nhds
    change 0 < finitePerturbation f φ 0 x
    rw [finitePerturbation_zero]
    exact hpos x (hCS hx)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨ε,hε,fun p hp x hx => ?_⟩
  by_cases hxC : x ∈ C
  · exact hball (show p ∈ Metric.ball 0 ε by simpa only [Metric.mem_ball,dist_zero_right] using hp) x hxC
  · have hz : ∀ i, φ i x = 0 := fun i => image_eq_zero_of_notMem_tsupport
      (fun hi => hxC (mem_iUnion.mpr ⟨i,hi⟩))
    simpa [finitePerturbation,hz] using hpos x hx

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]


theorem exists_positive_relative_nondegenerate_perturbation {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {K U S : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hKI : ∀ x ∈ K, I.IsInteriorPoint x)
    (hUS : U ⊆ S) (hpos : ∀ x ∈ S, 0 < f x) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧
      (∃ N : Set M, IsOpen N ∧ Uᶜ ⊆ N ∧ EqOn g f N) ∧
      (∀ x ∈ S, 0 < g x) ∧ ∀ x ∈ K, mfderiv I 𝓘(ℝ, ℝ) g x = 0 →
        Bijective (fderiv ℝ (fderiv ℝ (fun z => g ((extChartAt I x).symm z))) (extChartAt I x x)) := by
  obtain ⟨n,φ,hφ,hfix,hsmall⟩ :=
    exists_arbitrarily_small_relative_nondegenerate_manifold_finitePerturbation hf hK hU hKU hKI
  obtain ⟨ε,hε,hposε⟩ := exists_pos_radius_finitePerturbation hf.continuous
    (fun i => (hφ i).1.continuous) (fun i => (hφ i).2.1) (fun i => (hφ i).2.2.trans hUS) hpos
  obtain ⟨p,hp,hcrit⟩ := hsmall ε hε
  obtain ⟨N,hN,hUN,heq⟩ := hfix
  exact ⟨finitePerturbation f φ p,contMDiff_finitePerturbation hf (fun i => (hφ i).1) p,
    ⟨N,hN,hUN,heq p⟩,hposε p hp,hcrit⟩

end DifferentialGeometry.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Morse/RelativePerturbationPositive.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RelativePerturbationMorse.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Morse
namespace DifferentialGeometry.Morse
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


theorem associated_chartHessianAt_eq {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    QuadraticMap.associated (R := ℝ) (chartHessianAt g x) = chartHessianBilinAt g x := by
  apply QuadraticMap.associated_left_inverse
  intro v w
  exact hg.isSymmSndFDerivAt (by norm_num) v w


theorem separatingLeft_chartHessianAt_iff {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    (QuadraticMap.associated (R := ℝ) (chartHessianAt g x)).SeparatingLeft ↔
      Injective (fderiv ℝ (fderiv ℝ g) x) := by
  rw [associated_chartHessianAt_eq hg]
  constructor
  · intro h v w hvw
    apply sub_eq_zero.mp
    apply h
    intro z
    change (fderiv ℝ (fderiv ℝ g) x) (v - w) z = 0
    rw [map_sub, hvw, sub_self, zero_apply]
  · intro h v hv
    apply h
    apply ContinuousLinearMap.ext
    intro w
    have hw : (fderiv ℝ (fderiv ℝ g) x) v w = 0 := hv w
    simpa only [map_zero, zero_apply] using hw

variable {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]


theorem isNondegenerateCriticalPointAt_of_bijective_hessian {f : M → ℝ} {x : M}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hx : I.IsInteriorPoint x)
    (hcrit : mfderiv I 𝓘(ℝ, ℝ) f x = 0)
    (hess : Bijective (fderiv ℝ (fderiv ℝ (fun z => f ((extChartAt I x).symm z)))
      (extChartAt I x x))) : IsNondegenerateCriticalPointAt I f x := by
  refine ⟨hcrit,?_⟩
  apply (separatingLeft_chartHessianAt_iff _).mpr hess.1
  let c := DifferentialGeometry.Manifold.interiorChart I ∞ x
  have hc : x ∈ c.source := (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ x).mpr hx
  exact (((hf.comp_contMDiffOn c.symm.contMDiffOn).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hc))).contDiffAt).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)

variable [FiniteDimensional ℝ E] [T2Space M]


theorem exists_positive_relative_morse_on_isCompact {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {K U S : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hKI : ∀ x ∈ K, I.IsInteriorPoint x)
    (hUS : U ⊆ S) (hpos : ∀ x ∈ S, 0 < f x) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧
      (∃ N : Set M, IsOpen N ∧ Uᶜ ⊆ N ∧ EqOn g f N) ∧
      (∀ x ∈ S, 0 < g x) ∧ ∀ x ∈ K, IsCriticalPointAt I g x →
        IsNondegenerateCriticalPointAt I g x := by
  obtain ⟨g,hg,hfix,hpositive,hreg⟩ :=
    exists_positive_relative_nondegenerate_perturbation hf hK hU hKU hKI hUS hpos
  exact ⟨g,hg,hfix,hpositive,fun x hx hc =>
    isNondegenerateCriticalPointAt_of_bijective_hessian hg (hKI x hx) hc (hreg x hx hc)⟩

end DifferentialGeometry.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Morse/RelativePerturbationMorse.lean ======
