import Submission.Obl.hs304_escape_cutoff_decay.SmallKernel
import Submission.Obl.hs304_escape_cutoff_decay.RestrictedKernel
import Submission.Obl.hs304_escape_cutoff_decay.TrialDensity
import Submission.Obl.hs304_escape_cutoff_decay.KernelOptimizer
import Submission.Obl.hs304_escape_cutoff_decay.VariationalRealization

/-!
# Existence of the nonlinear convolution kernel

The concrete Haar operator, normalized positive trial, variational maximizer
and recentering give a compactly supported continuous positive-part solution
inside any prescribed identity neighbourhood.
-/

namespace Submission.Obl.hs304_escape_cutoff_decay

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Pointwise InnerProductSpace ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

theorem exists_positive_part_kernel (μ : Measure G) [IsHaarMeasure μ]
    (K : Set G) (hK : K ∈ nhds (1 : G)) :
    ∃ (u v : G → ℝ) (η c : ℝ),
      Continuous u ∧ HasCompactSupport u ∧ Continuous v ∧ HasCompactSupport v ∧
      (∀ z : G, |v z| ≤ 1) ∧
      (∀ a b : G, u a ≠ 0 → v b ≠ 0 → a * b ∈ K) ∧
      0 < η ∧ 0 < c ∧
      (∀ t : G, u t = max 0 (kernelConvolution μ u v t - c) / η) ∧ 0 < u 1 := by
  classical
  obtain ⟨S, v, hSc, hSn, hSinv, hsmall, hv, hvc, hvone, hvinv, hv0, hv1, hvS⟩ :=
    exists_small_symmetric_kernel K hK
  have hvabs : ∀ t : G, |v t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (hv0 t)]
    exact hv1 t
  let B : Set G := S * S
  have hBc : IsCompact B := hSc.mul hSc
  have hBm : MeasurableSet B := hBc.measurableSet
  let ν : Measure G := μ.restrict B
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hBc.measure_ne_top
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hBc
  letI : IsFiniteMeasure (μ.comap ((↑) : B → G)) := isFiniteMeasure_subtype μ B hBm
  let k : C(G × G, ℝ) := ⟨fun p => v (p.2⁻¹ * p.1),
    hv.comp (continuous_snd.inv.mul continuous_fst)⟩
  let T : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν := restrictedKernelOperator μ B hBm k
  have hTc : IsCompactOperator T := restrictedKernelOperator_compact μ B hBm k
  have hk : ∀ x y : G, k (x, y) = k (y, x) := by
    intro x y
    change v (y⁻¹ * x) = v (x⁻¹ * y)
    simpa only [mul_inv_rev, inv_inv] using (hvinv (y⁻¹ * x)).symm
  have hTs : ∀ u w : Lp ℝ 2 ν, ⟪u, T w⟫_ℝ = ⟪T u, w⟫_ℝ := by
    intro u w
    exact (restrictedKernelOperator_isSymmetric μ B hBm k hk u w).symm
  have hTf : ∀ u : Lp ℝ 2 ν, T u =ᵐ[ν] fun x => ∫ t, u t * v (t⁻¹ * x) ∂ν := by
    intro u
    filter_upwards [restrictedKernelOperator_ae μ B hBm k u] with x hx
    refine hx.trans ?_
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by change v (t⁻¹ * x) * u t = u t * v (t⁻¹ * x); ring)
  obtain ⟨W, hWc, hWn, hWS, hWpeak, hWpos⟩ :=
    exists_kernel_trial_set μ hSc hSn hv hvone
  have h1S : (1 : G) ∈ S := mem_of_mem_nhds hSn
  have hWB : W ⊆ B := fun x hx => ⟨x, hWS hx, 1, h1S, by simp⟩
  have hWm : MeasurableSet W := hWc.measurableSet
  have hWfin : ν W < ∞ := measure_lt_top ν W
  have hWreal : ν.real W = μ.real W := by
    change (μ.restrict B W).toReal = (μ W).toReal
    rw [Measure.restrict_apply hWm, Set.inter_eq_left.mpr hWB]
  have hWposν : 0 < ν.real W := by rw [hWreal]; exact hWpos
  let w : Lp ℝ 2 ν := trialDensityLp ν W hWm hWfin
  have hwprob : w ∈ probabilityDensities ν :=
    ⟨trialDensityLp_nonneg ν W hWm hWfin,
      trialDensityLp_integral ν W hWm hWfin hWposν⟩
  have hrow : ∀ x ∈ W, MemLp (fun t : G => v (t⁻¹ * x)) 2 ν := by
    intro x _
    apply MemLp.of_bound (hv.comp (continuous_inv.mul_const x)).aestronglyMeasurable 1
    exact ae_of_all _ (fun t => by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using hvabs (t⁻¹ * x))
  have hlower : ∀ x ∈ W, ∀ t ∈ W, (3 / 4 : ℝ) ≤ v (t⁻¹ * x) :=
    fun x hx t ht => (hWpeak t ht x hx).le
  have hwformula : ∀ᵐ x ∂ν, (T w) x =
      ∫ t, trialDensity ν W t * v (t⁻¹ * x) ∂ν := by
    filter_upwards [hTf w] with x hx
    refine hx.trans ?_
    apply integral_congr_ae
    filter_upwards [trialDensityLp_coeFn ν W hWm hWfin] with t ht
    rw [show w t = trialDensity ν W t from ht]
  obtain ⟨hη, htrial⟩ := trialDensityLp_positive_energy ν W hWm hWfin hWposν T
    (fun x t => v (t⁻¹ * x)) hrow hlower hwformula
  let η : ℝ := ν.real W / 8
  have htrialE : 1 / 2 < kernelEnergy T η w := by
    rw [kernelEnergy_eq_norm_sq]
    exact htrial
  obtain ⟨u, hu, hc, hmax, -⟩ := exists_convolution_kernel_optimizer ν v hv hvabs T hTc
    hTs hTf η hη ⟨w, hwprob, htrialE⟩
  obtain ⟨uStar, huStar, hcuStar, huS, heq, huone⟩ :=
    positive_part_solution_of_L2_maximizer μ hSc hSinv (Subset.refl (S * S)) hBc
      hv hv0 hv1 hvS T hTs hTf hη u hu hmax hc
  refine ⟨uStar, v, η, kernelEnergy T η u, huStar, hcuStar, hv, hvc, hvabs,
    ?_, hη, by linarith, heq, huone⟩
  intro a b ha hb
  have hsmall' : (S * S) * S ⊆ K := by simpa only [hSinv] using hsmall
  exact hsmall' ⟨a, huS a ha, b, hvS hb, rfl⟩

end Submission.Obl.hs304_escape_cutoff_decay
