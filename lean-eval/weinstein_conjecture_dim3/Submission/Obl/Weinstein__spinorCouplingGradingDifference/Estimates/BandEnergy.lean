-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/BandEnergy.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianCoercivity

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.SpectralBands

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open HessianGradient Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

theorem frameTerm_add (f : Frame I M) (x : M) (v w : Variation) :
    hessianFrameTerm f x (v+w) = hessianFrameTerm f x v + hessianFrameTerm f x w := by
  apply Prod.ext
  · funext j
    simp [hessianFrameTerm,mul_add,Finset.sum_add_distrib,add_comm]
  · apply Prod.ext
    · exact (diracCorrection f x).map_add _ _
    · simp [hessianFrameTerm,mul_add,Finset.sum_add_distrib,add_comm]

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (r : ℝ) (u : Configuration I M) (t : ℝ)

theorem hessian_add {v w : M → Variation}
    (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (hw : ContMDiff I 𝓘(ℝ,Variation) ∞ w) :
    hessian g r u t (v+w) = hessian g r u t v + hessian g r u t w := by
  funext x
  have hd (i : Fin 3) : g.frame.deriv i (v+w) x = _ := frame_deriv_add g.frame hv hw i x
  simp only [Pi.add_apply,hessian_principal_expansion g r u t (hv.add hw),hessian_principal_expansion g r u t hv,
    hessian_principal_expansion g r u t hw,principal,nabla_expansion g.frame _ (hv.add hw),
    nabla_expansion g.frame _ hv,nabla_expansion g.frame _ hw,hd,Pi.add_apply,frameTerm_add,map_add,
    smul_add,Finset.sum_add_distrib]
  abel

theorem hessian_smul (k : ℝ) {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) :
    hessian g r u t (k•v) = k•hessian g r u t v := by
  funext x
  have hkv : ContMDiff I 𝓘(ℝ,Variation) ∞ (k•v) := (contMDiff_const (I' := 𝓘(ℝ,ℝ)) (c := k)).smul hv
  have hd (i : Fin 3) : g.frame.deriv i (k•v) x = k • g.frame.deriv i v x :=
    frame_deriv_linear g.frame (k • ContinuousLinearMap.id ℝ Variation) hv i x
  simp only [hessian_principal_expansion g r u t hkv,hessian_principal_expansion g r u t hv,
    principal,nabla_expansion g.frame _ hkv,nabla_expansion g.frame _ hv,hd,Pi.smul_apply,
    frameTerm_smul,map_add,map_smul,smul_add,Finset.smul_sum,Finset.sum_add_distrib]
  simp only [smul_comm _ k]

theorem hessian_zero : hessian g r u t 0 = 0 := by
  simpa only [zero_smul] using hessian_smul g r u t 0 (v := (0 : M → Variation)) contMDiff_const

/-- Smooth eigensections of the extended Hessian at one real eigenvalue. -/
def eigenSpace (e : ℝ) : Submodule ℝ (M → Variation) where
  carrier := {v | Eigen g r u t e v}
  zero_mem' := ⟨contMDiff_const,fun x => by rw [hessian_zero]; simp⟩
  add_mem' := by
    intro v w hv hw
    refine ⟨hv.1.add hw.1,fun x => ?_⟩
    rw [hessian_add g r u t hv.1 hw.1]
    simp only [Pi.add_apply,hv.2 x,hw.2 x,smul_add]
  smul_mem' := by
    intro k v hv
    refine ⟨(contMDiff_const (I' := 𝓘(ℝ,ℝ)) (c := k)).smul hv.1,fun x => ?_⟩
    rw [hessian_smul g r u t k hv.1]
    simp only [Pi.smul_apply,hv.2 x,smul_comm k e]

theorem band_eq_iSup (J : Set ℝ) : band g r u t J = ⨆ e : J, eigenSpace g r u t e := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro v ⟨e,he,hv⟩
    exact Submodule.mem_iSup_of_mem (⟨e,he⟩ : J) (show v ∈ eigenSpace g r u t e from hv)
  · exact iSup_le fun e v hv => Submodule.subset_span ⟨e,e.property,hv⟩

theorem band_smooth {J : Set ℝ} {v : M → Variation} (hv : v ∈ band g r u t J) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ v := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨_,_,h⟩ := hv; exact h.1
  | zero => exact contMDiff_const
  | add v w _ _ hv hw => exact hv.add hw
  | smul k v _ hv => exact (contMDiff_const (I' := 𝓘(ℝ,ℝ)) (c := k)).smul hv

theorem hessian_preserves_band {J : Set ℝ} {v : M → Variation} (hv : v ∈ band g r u t J) :
    hessian g r u t v ∈ band g r u t J := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e,he,h⟩ := hv
    rw [show hessian g r u t v = e • v from funext h.2]
    exact (band g r u t J).smul_mem e (Submodule.subset_span ⟨e,he,h⟩)
  | zero => rw [hessian_zero]; exact Submodule.zero_mem _
  | add v w hv hw ih₁ ih₂ =>
    rw [hessian_add g r u t (band_smooth g r u t hv) (band_smooth g r u t hw)]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul k v hv ih =>
    rw [hessian_smul g r u t k (band_smooth g r u t hv)]
    exact Submodule.smul_mem _ k ih

theorem hessian_sum {ι : Type*} (s : Finset ι) (v : ι → M → Variation)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ,Variation) ∞ (v i)) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ (∑ i ∈ s, v i) ∧
      hessian g r u t (∑ i ∈ s, v i) = ∑ i ∈ s, hessian g r u t (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contMDiff_const,hessian_zero g r u t⟩
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using And.intro ((hv i).add ih.1)
      ((hessian_add g r u t (hv i) ih.1).trans (congrArg _ ih.2))

theorem l2Pair_smul_both (k l : ℝ) (v w : M → Variation) :
    l2Pair g (k•v) (l•w) = k*l*l2Pair g v w := by
  simp only [l2Pair,Pi.smul_apply,map_smul,smul_apply,smul_eq_mul,integral_const_mul,mul_assoc,mul_left_comm]

variable [CompactSpace M] [BorelSpace M] [BackgroundData g]

theorem l2Pair_sum_left {ι : Type*} (s : Finset ι) (v : ι → M → Variation)
    (hv : ∀ i, Continuous (v i)) {w : M → Variation} (hw : Continuous w) :
    l2Pair g (∑ i ∈ s, v i) w = ∑ i ∈ s, l2Pair g (v i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2Pair]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,l2Pair_add_left g (hv i) _ hw,ih]
    change Continuous fun x => (∑ i ∈ s, v i) x
    simpa only [Finset.sum_apply] using continuous_finsetSum s (fun j _ => hv j)

theorem l2Pair_sum_right {ι : Type*} (s : Finset ι) (w : ι → M → Variation)
    (hw : ∀ i, Continuous (w i)) {v : M → Variation} (hv : Continuous v) :
    l2Pair g v (∑ i ∈ s, w i) = ∑ i ∈ s, l2Pair g v (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2Pair]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,l2Pair_add_right g hv (hw i) _,ih]
    change Continuous fun x => (∑ i ∈ s, w i) x
    simpa only [Finset.sum_apply] using continuous_finsetSum s (fun j _ => hw j)

variable [FiniteDimensional ℝ E] [T2Space M]

theorem eigen_sum_square {J : Set ℝ} (s : Finset J) (v : J → M → Variation)
    (hv : ∀ e : J, Eigen g r u t e (v e)) (k : J → ℝ) :
    l2Pair g (∑ i ∈ s, k i • v i) (∑ i ∈ s, k i • v i) = ∑ i ∈ s, (k i)^2*l2Pair g (v i) (v i) := by
  classical
  have hc (i : J) : Continuous (k i • v i) := continuous_const.smul (hv i).1.continuous
  have hcs : Continuous (∑ i ∈ s, k i • v i) := by
    change Continuous fun x => (∑ i ∈ s, k i • v i) x
    simpa only [Finset.sum_apply] using continuous_finsetSum s (fun i _ => hc i)
  rw [l2Pair_sum_left g s _ hc hcs]
  apply Finset.sum_congr rfl
  intro i hi
  rw [l2Pair_sum_right g s _ hc (hc i),Finset.sum_eq_single_of_mem i hi]
  · rw [l2Pair_smul_both,pow_two]
  · intro j _ hji
    rw [l2Pair_smul_both,eigen_orthogonal g (hv i) (hv j) (fun he => hji (Subtype.ext he.symm)),mul_zero]

/-- On an algebraic band contained in [-Λ, Λ], the full Hessian has L² operator norm at most Λ. -/
theorem band_energy_bound {J : Set ℝ} {Λ : ℝ} (hJ : ∀ e ∈ J, |e| ≤ Λ) {v : M → Variation}
    (hv : v ∈ band g r u t J) : l2Pair g (hessian g r u t v) (hessian g r u t v) ≤ Λ^2*l2Pair g v v := by
  classical
  rw [band_eq_iSup] at hv
  obtain ⟨z,hz,he⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hv
  have hEig (i : J) : Eigen g r u t i (z i) := hz i
  change ∑ i ∈ z.support, z i = v at he
  rw [← he,(hessian_sum g r u t z.support z (fun i => (hEig i).1)).2]
  have heq (i : J) : hessian g r u t (z i) = (i:ℝ) • z i := funext (hEig i).2
  simp_rw [heq]
  rw [eigen_sum_square g r u t _ _ hEig Subtype.val]
  have hbase := eigen_sum_square g r u t z.support z hEig (fun _ => 1)
  simp only [one_smul,one_pow,one_mul] at hbase
  rw [hbase,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun x => fiberPair_nonneg (z i x)))
  exact sq_le_sq.mpr ((hJ i i.property).trans (le_abs_self _))

/-- Uniform gradient control on the whole low-energy band at the monopole scale. -/
theorem band_gradient_bound [I.Boundaryless] (h : OneForm I (M := M)) (L K : ℝ) (hL : 1 ≤ L) :
    ∃ C ≥ (1:ℝ), ∀ r (u : Configuration I M) t, 1 ≤ r → t ∈ Icc (0:ℝ) 1 →
      Solves g h r u → Pointwise g L r u → ∀ (J : Set ℝ), (∀ e ∈ J, |e| ≤ K*Real.sqrt r) →
      ∀ v ∈ band g r u t J, (∫ x, gradientSquare (fun i => nabla g.frame (t•u.potential) i v x) ∂g.vol) ≤
        C*r*l2Pair g v v := by
  obtain ⟨C,hC,hbound⟩ := hessian_energy_estimate g h L hL
  refine ⟨C*(K^2+1),?_,?_⟩
  · nlinarith only [hC,mul_nonneg (zero_le_one.trans hC) (sq_nonneg K)]
  intro r u t hr ht hu hp J hJ v hv
  have hb := band_energy_bound g r u t hJ hv
  rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hr)] at hb
  calc
    _ ≤ _ := hbound r u t hr ht hu hp v (band_smooth g r u t hv)
    _ ≤ C*(K^2*r*l2Pair g v v+r*l2Pair g v v) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hb _) (zero_le_one.trans hC)
    _ = _ := by ring

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.SpectralBands
