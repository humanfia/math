-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/FiniteSum.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/CoefficientDerivative.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/Differentiation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import Submission.DG.Analysis.Calculus.IteratedDerivative.ProductDifferenceBounds
import Submission.DG.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.Multiply
import Submission.DG.Analysis.Elliptic.Euclidean.WeakFormulation
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Commutation
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Divergence
import Submission.DG.External.DeGiorgi.WeakFormulation.ExistenceTheory

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/FiniteSum.lean ======
section


noncomputable section

open MeasureTheory Set

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem HasWeakPartialDeriv.finset_sum
    {i : Fin d} {Omega : Set E} {ι : Type*} (s : Finset ι)
    {f g : ι → E → ℝ}
    (hf : ∀ j ∈ s, LocallyIntegrable (f j) (volume.restrict Omega))
    (hg : ∀ j ∈ s, LocallyIntegrable (g j) (volume.restrict Omega))
    (hparts : ∀ j ∈ s, HasWeakPartialDeriv i (g j) (f j) Omega) :
    HasWeakPartialDeriv i (fun x => ∑ j ∈ s, g j x)
      (fun x => ∑ j ∈ s, f j x) Omega := by
  classical
  induction s using Finset.induction with
  | empty =>
      intro phi hphi hphi_cpt hphi_sub
      simp
  | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hparts j (Finset.mem_insert_self _ _)).add
        (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
          (fun k hk => hg k (Finset.mem_insert_of_mem hk))
          (fun k hk => hparts k (Finset.mem_insert_of_mem hk)))
        (hf j (Finset.mem_insert_self _ _))
        (locallyIntegrable_finsetSum s (fun k hk => hf k (Finset.mem_insert_of_mem hk)))
        (hg j (Finset.mem_insert_self _ _))
        (locallyIntegrable_finsetSum s (fun k hk => hg k (Finset.mem_insert_of_mem hk)))

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/FiniteSum.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/CoefficientDerivative.lean ======
section


noncomputable section

open MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

def coefficientDerivativeField (p : ℝ≥0∞) (a : E → Matrix (Fin d) (Fin d) ℝ)
    (u : E → ℝ) (Omega : Set E) (l : Fin d) : E → E :=
  fun x => WithLp.toLp 2 fun i => ∑ j : Fin d,
    (fderiv ℝ (fun y => a y i j) x) (EuclideanSpace.single l 1) *
      chosenWeakPartialOrZero p j u Omega x

def coefficientDerivativeSource (p : ℝ≥0∞) (a : E → Matrix (Fin d) (Fin d) ℝ)
    (u : E → ℝ) (Omega : Set E) (l : Fin d) : E → ℝ :=
  fun x => ∑ i : Fin d, ∑ j : Fin d, (
    (fderiv ℝ (fun y => (fderiv ℝ (fun z => a z i j) y)
      (EuclideanSpace.single l 1)) x) (EuclideanSpace.single i 1) *
        chosenWeakPartialOrZero p j u Omega x +
      (fderiv ℝ (fun y => a y i j) x) (EuclideanSpace.single l 1) *
        chosenWeakPartialOrZero p i (chosenWeakPartialOrZero p j u Omega) Omega x)

theorem locallyIntegrable_coefficientDerivativeField_apply
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E}
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ 1 (fun x => a x i j))
    {u : E → ℝ} (hu : MemW1p p u Omega) (l i : Fin d) :
    LocallyIntegrable (fun x => coefficientDerivativeField p a u Omega l x i)
      (volume.restrict Omega) := by
  simp only [coefficientDerivativeField, PiLp.toLp_apply]
  exact locallyIntegrable_finsetSum Finset.univ (fun j _ =>
    ((chosenWeakPartialOrZero_memLp_of_mem hu j).locallyIntegrable hp).continuous_mul
      (((ha i j).continuous_fderiv one_ne_zero).clm_apply continuous_const))

theorem locallyIntegrable_coefficientDerivativeSource
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E}
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ 2 (fun x => a x i j))
    {u : E → ℝ} (hu : MemWkp 2 p u Omega) (l : Fin d) :
    LocallyIntegrable (coefficientDerivativeSource p a u Omega l) (volume.restrict Omega) := by
  apply locallyIntegrable_finsetSum Finset.univ
  intro i _
  apply locallyIntegrable_finsetSum Finset.univ
  intro j _
  have hw : MemW1p p (chosenWeakPartialOrZero p j u Omega) Omega :=
    MemWkp.one_iff_memW1p.mp (hu.chosenWeakPartial_mem j)
  have hda : ContDiff ℝ 1
      (fun x => (fderiv ℝ (fun y => a y i j) x) (EuclideanSpace.single l 1)) :=
    ((ha i j).fderiv_right (by norm_num)).clm_apply contDiff_const
  exact (((chosenWeakPartialOrZero_memLp_of_mem hu.memW1p j).locallyIntegrable hp).continuous_mul
    ((hda.continuous_fderiv one_ne_zero).clm_apply continuous_const)).add
    (((chosenWeakPartialOrZero_memLp_of_mem hw i).locallyIntegrable hp).continuous_mul
      hda.continuous)

private theorem memLp_continuous_mul
    {Omega : Set E} (hOmega : MeasurableSet Omega)
    (hcompact : IsCompact (closure Omega))
    {p : ℝ≥0∞} {a f : E → ℝ} (ha : Continuous a)
    (hf : MemLp f p (volume.restrict Omega)) :
    MemLp (fun x => a x * f x) p (volume.restrict Omega) := by
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn ha.continuousOn
  have ha_top : MemLp a ⊤ (volume.restrict Omega) := by
    refine memLp_top_of_bound ha.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hOmega] with x hx
    exact hC x (subset_closure hx)
  exact ha_top.fun_mul hf

theorem memLp_coefficientDerivativeField
    {Omega : Set E} (hOmega : MeasurableSet Omega)
    (hcompact : IsCompact (closure Omega))
    {p : ℝ≥0∞} {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {u : E → ℝ} (hu : MemW1p p u Omega) (l : Fin d) :
    MemLp (coefficientDerivativeField p a u Omega l) p (volume.restrict Omega) := by
  refine MemLp.of_eval_piLp ?_
  intro i
  simpa only [coefficientDerivativeField, PiLp.toLp_apply] using
    memLp_finsetSum Finset.univ (fun j _ =>
      memLp_continuous_mul hOmega hcompact (contDiff_partial_eta (ha i j) l).continuous
        (chosenWeakPartialOrZero_memLp_of_mem hu j))

theorem memLp_coefficientDerivativeSource
    {Omega : Set E} (hOmega : MeasurableSet Omega)
    (hcompact : IsCompact (closure Omega))
    {p : ℝ≥0∞} {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {u : E → ℝ} (hu : MemWkp 2 p u Omega) (l : Fin d) :
    MemLp (coefficientDerivativeSource p a u Omega l) p (volume.restrict Omega) := by
  apply memLp_finsetSum Finset.univ
  intro i _
  apply memLp_finsetSum Finset.univ
  intro j _
  have hdu : MemW1p p (chosenWeakPartialOrZero p j u Omega) Omega :=
    (MemWkp.one_iff_memW1p).mp (hu.chosenWeakPartial_mem j)
  exact (memLp_continuous_mul hOmega hcompact
    (contDiff_partial_eta (contDiff_partial_eta (ha i j) l) i).continuous
    (chosenWeakPartialOrZero_memLp_of_mem hu.memW1p j)).add
    (memLp_continuous_mul hOmega hcompact (contDiff_partial_eta (ha i j) l).continuous
      (chosenWeakPartialOrZero_memLp_of_mem hdu i))

private theorem memWkp_smooth_mul
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E} (hOmega : IsOpen Omega)
    (hcompact : IsCompact (closure Omega))
    {a f : E → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hf : MemWkp m p f Omega) :
    MemWkp m p (fun x => a x * f x) Omega := by
  obtain ⟨C, _, hC⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_uniform_iteratedFDerivWithin_bound_of_contDiffOn
      isOpen_univ ha.contDiffOn hcompact (subset_univ _) m
  exact MemWkp.smul_smooth_bounded m hp hOmega ha
    (fun j hj x hx => by
      simpa only [iteratedFDerivWithin_univ] using hC x (subset_closure hx) j hj) hf

theorem memWkp_coefficientDerivativeSource
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E} (hOmega : IsOpen Omega)
    (hcompact : IsCompact (closure Omega))
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {u : E → ℝ} (hu : MemWkp (m + 2) p u Omega) (l : Fin d) :
    MemWkp m p (coefficientDerivativeSource p a u Omega l) Omega := by
  apply MemWkp.finset_sum hp hOmega Finset.univ
  intro i _
  apply MemWkp.finset_sum hp hOmega Finset.univ
  intro j _
  exact MemWkp.add hp hOmega
    (memWkp_smooth_mul m hp hOmega hcompact
      (contDiff_partial_eta (contDiff_partial_eta (ha i j) l) i)
      ((hu.chosenWeakPartial_mem j).le_of_le (Nat.le_succ m)))
    (memWkp_smooth_mul m hp hOmega hcompact (contDiff_partial_eta (ha i j) l)
      ((hu.chosenWeakPartial_mem j).chosenWeakPartial_mem i))

theorem hasWeakDiv_coefficientDerivativeField
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E} (hOmega : IsOpen Omega)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {u : E → ℝ} (hu : MemWkp 2 p u Omega) (l : Fin d) :
    HasWeakDiv (coefficientDerivativeSource p a u Omega l)
      (coefficientDerivativeField p a u Omega l) Omega := by
  let c : Fin d → Fin d → E → ℝ :=
    fun i j x => (fderiv ℝ (fun y => a y i j) x) (EuclideanSpace.single l 1)
  let w : Fin d → E → ℝ := fun j => chosenWeakPartialOrZero p j u Omega
  let v : Fin d → Fin d → E → ℝ :=
    fun i j => chosenWeakPartialOrZero p i (w j) Omega
  let g : Fin d → Fin d → E → ℝ := fun i j x =>
    (fderiv ℝ (c i j) x) (EuclideanSpace.single i 1) * w j x + c i j x * v i j x
  have hc : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (c i j) :=
    fun i j => contDiff_partial_eta (ha i j) l
  have hw : ∀ j, MemW1p p (w j) Omega := fun j =>
    MemWkp.one_iff_memW1p.mp (hu.chosenWeakPartial_mem j)
  have hwloc : ∀ j, LocallyIntegrable (w j) (volume.restrict Omega) :=
    fun j => (hw j).1.locallyIntegrable hp
  have hvloc : ∀ i j, LocallyIntegrable (v i j) (volume.restrict Omega) :=
    fun i j => (chosenWeakPartialOrZero_memLp_of_mem (hw j) i).locallyIntegrable hp
  have hfloc : ∀ i j, LocallyIntegrable (fun x => c i j x * w j x)
      (volume.restrict Omega) :=
    fun i j => (hwloc j).continuous_mul (hc i j).continuous
  have hgloc : ∀ i j, LocallyIntegrable (g i j) (volume.restrict Omega) := fun i j =>
    ((hwloc j).continuous_mul (contDiff_partial_eta (hc i j) i).continuous).add
      ((hvloc i j).continuous_mul (hc i j).continuous)
  have hparts : ∀ i j, HasWeakPartialDeriv i (g i j)
      (fun x => c i j x * w j x) Omega := by
    intro i j
    have hprod := (chosenWeakPartialOrZero_isWeakPartial_of_mem (hw j) i).mul_smooth
      hOmega (hc i j) (hwloc j) (hvloc i j)
    simpa only [g, v, add_comm] using hprod
  have hsum := hasWeakDiv_sum_of_hasWeakPartialDeriv
    (F := coefficientDerivativeField p a u Omega l)
    (G := fun i x => ∑ j, g i j x)
    (locallyIntegrable_coefficientDerivativeField_apply hp
      (fun i j => (ha i j).of_le (by norm_cast)) hu.memW1p l)
    (fun i => locallyIntegrable_finsetSum Finset.univ (fun j _ => hgloc i j))
    (fun i => by
      simpa only [coefficientDerivativeField, PiLp.toLp_apply, c, w] using
        HasWeakPartialDeriv.finset_sum Finset.univ (fun j _ => hfloc i j)
          (fun j _ => hgloc i j) (fun j _ => hparts i j))
  simpa only [coefficientDerivativeSource, c, w, v, g] using! hsum

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/CoefficientDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/Differentiation.lean ======
section


noncomputable section

open MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem weakGrad_apply_ae_eq_chosen
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E} (hOmega : IsOpen Omega)
    {u : E → ℝ} (hu : MemW1pWitness p u Omega) (i : Fin d) :
    (fun x => hu.weakGrad x i) =ᵐ[volume.restrict Omega]
      chosenWeakPartialOrZero p i u Omega :=
  HasWeakPartialDeriv.ae_eq hOmega (hu.isWeakGrad i)
    (chosenWeakPartialOrZero_isWeakPartial_of_mem hu.memW1p i)
    ((hu.weakGrad_component_memLp i).locallyIntegrable hp)
    ((chosenWeakPartialOrZero_memLp_of_mem hu.memW1p i).locallyIntegrable hp)

theorem hasWeakDiv_matMulE_chosenWeakPartialOrZero
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hweak : ∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, f x * v x)
    (hf : MemW1p 2 f Omega)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {rho : ℝ} (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * a x i j)
    (hu2 : MemWkp 2 2 u Omega) (l : Fin d)
    (hw : MemW1pWitness 2 (chosenWeakPartialOrZero 2 l u Omega) Omega) :
    HasWeakDiv (fun x => -(chosenWeakPartialOrZero 2 l f Omega x +
      rho * coefficientDerivativeSource 2 a u Omega l x))
      (fun x => matMulE (A.a x) (hw.weakGrad x)) Omega := by
  let F : E → E := fun x => matMulE (A.a x) (hu.weakGrad x)
  let D : E → E := fun x => matMulE (A.a x) (hw.weakGrad x)
  let C : E → E := coefficientDerivativeField 2 a u Omega l
  let G : E → E := fun x => D x + rho • C x
  let df : E → ℝ := chosenWeakPartialOrZero 2 l f Omega
  let g : E → ℝ := coefficientDerivativeSource 2 a u Omega l
  let w : Fin d → E → ℝ := fun j => chosenWeakPartialOrZero 2 j u Omega
  let z : Fin d → E → ℝ := fun j => chosenWeakPartialOrZero 2 l (w j) Omega
  have hF : MemLp F 2 (volume.restrict Omega) := A.memLp_matMulE hu.weakGrad_memLp
  have hD : MemLp D 2 (volume.restrict Omega) := A.memLp_matMulE hw.weakGrad_memLp
  have hdf : MemLp df 2 (volume.restrict Omega) := chosenWeakPartialOrZero_memLp_of_mem hf l
  have hw_mem : ∀ j, MemW1p 2 (w j) Omega :=
    fun j => MemWkp.one_iff_memW1p.mp (hu2.chosenWeakPartial_mem j)
  have hw_loc : ∀ j, LocallyIntegrable (w j) (volume.restrict Omega) :=
    fun j => (chosenWeakPartialOrZero_memLp_of_mem hu2.memW1p j).locallyIntegrable (by norm_num)
  have hz_loc : ∀ j, LocallyIntegrable (z j) (volume.restrict Omega) :=
    fun j => (chosenWeakPartialOrZero_memLp_of_mem (hw_mem j) l).locallyIntegrable (by norm_num)
  have hC_loc : ∀ i : Fin d, LocallyIntegrable (fun x => C x i) (volume.restrict Omega) :=
    locallyIntegrable_coefficientDerivativeField_apply (by norm_num)
      (fun i j => (ha i j).of_le (by norm_cast)) hu2.memW1p l
  have hG_loc : ∀ i : Fin d, LocallyIntegrable (fun x => G x i) (volume.restrict Omega) :=
    fun i => ((hD.continuousLinearMap_comp
      (EuclideanSpace.proj i : E →L[ℝ] ℝ)).locallyIntegrable (by norm_num)).add
      ((hC_loc i).continuous_mul continuous_const)
  have hg_loc : LocallyIntegrable g (volume.restrict Omega) :=
    locallyIntegrable_coefficientDerivativeSource (by norm_num)
      (fun i j => (ha i j).of_le (by norm_cast)) hu2 l
  have hgrad_u := ae_all_iff.mpr
    (fun i => weakGrad_apply_ae_eq_chosen (by norm_num) hOmega hu i)
  have hgrad_w := ae_all_iff.mpr
    (fun i => weakGrad_apply_ae_eq_chosen (by norm_num) hOmega hw i)
  have hcomm := ae_all_iff.mpr
    (fun j => chosenWeakPartialOrZero_comm (by norm_num) hOmega hu2 j l)
  have hda : ∀ i j x,
      (fderiv ℝ (fun y => rho * a y i j) x) (EuclideanSpace.single l 1) =
        rho * (fderiv ℝ (fun y => a y i j) x) (EuclideanSpace.single l 1) := by
    intro i j x
    rw [fderiv_const_mul ((ha i j).differentiable (by simp) x) rho]
    rfl
  have hparts : ∀ i : Fin d,
      HasWeakPartialDeriv l (fun x => G x i) (fun x => F x i) Omega := by
    intro i
    have hsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => rho * a x i j) :=
      fun j => contDiff_const.mul (ha i j)
    have hprod : ∀ j, HasWeakPartialDeriv l
        (fun x => (rho * a x i j) * z j x +
          (fderiv ℝ (fun y => rho * a y i j) x) (EuclideanSpace.single l 1) * w j x)
        (fun x => (rho * a x i j) * w j x) Omega := fun j =>
      (chosenWeakPartialOrZero_isWeakPartial_of_mem (hw_mem j) l).mul_smooth hOmega
        (hsmooth j) (hw_loc j) (hz_loc j)
    have hsum := HasWeakPartialDeriv.finset_sum Finset.univ
      (fun j _ => (hw_loc j).continuous_mul (hsmooth j).continuous)
      (fun j _ => ((hz_loc j).continuous_mul (hsmooth j).continuous).add
        ((hw_loc j).continuous_mul (contDiff_partial_eta (hsmooth j) l).continuous))
      (fun j _ => hprod j)
    apply hsum.congr_ae
    · filter_upwards [hgrad_u, ae_restrict_mem hOmega.measurableSet] with x hx hxO
      simp only [F, matMulE_apply, Matrix.mulVec, dotProduct, hcoeff x hxO, hx, w]
    · filter_upwards [hgrad_w, hcomm, ae_restrict_mem hOmega.measurableSet] with x hx hm hxO
      simp only [G, D, C, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, matMulE_apply,
        Matrix.mulVec, dotProduct, coefficientDerivativeField,
        hcoeff x hxO, hx, z, w, hm, hda, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hdivF : HasWeakDiv (fun x => -f x) F Omega :=
    (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv hOmega hu hf.1).mp hweak
  have hpartial : HasWeakPartialDeriv l (fun x => -df x) (fun x => -f x) Omega := by
    simpa only [neg_one_mul, smul_eq_mul] using
      (chosenWeakPartialOrZero_isWeakPartial_of_mem hf l).const_smul (-1)
  have hdivG := hdivF.comm hpartial hparts
    (fun i => (hF.continuousLinearMap_comp
      (EuclideanSpace.proj i : E →L[ℝ] ℝ)).locallyIntegrable (by norm_num)) hG_loc
  have hdivC : HasWeakDiv g C Omega :=
    hasWeakDiv_coefficientDerivativeField (by norm_num) hOmega ha hu2 l
  have hdivD : HasWeakDiv (fun x => -(df x + rho * g x)) D Omega := by
    have hsum := hdivG.add (hdivC.const_smul (-rho))
      hG_loc (fun i => (hC_loc i).continuous_mul continuous_const)
      (hdf.neg.locallyIntegrable (by norm_num))
      (hg_loc.continuous_mul continuous_const)
    apply hsum.congr_ae
    · filter_upwards with x
      dsimp only [Pi.add_apply]
      ring
    · filter_upwards with x
      dsimp only [Pi.add_apply, G]
      rw [neg_smul, add_neg_cancel_right]
  exact hdivD

theorem bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral_of_isSmoothTestOn
    {Omega : Set E} (hOmega : IsOpen Omega)
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hweak : ∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, f x * v x)
    (hf : MemW1p 2 f Omega)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {rho : ℝ} (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * a x i j)
    (hu2 : MemWkp 2 2 u Omega) (l : Fin d)
    (hw : MemW1pWitness 2 (chosenWeakPartialOrZero 2 l u Omega) Omega)
    {phi : E → ℝ} (hphi : IsSmoothTestOn Omega phi) :
    bilinFormOfCoeff A hw (smoothTestWitness hOmega hphi) =
      ∫ x in Omega, (chosenWeakPartialOrZero 2 l f Omega x +
        rho * coefficientDerivativeSource 2 a u Omega l x) * phi x := by
  have h := hasWeakDiv_matMulE_chosenWeakPartialOrZero hOmega hu hweak hf ha hcoeff hu2 l hw
    phi hphi.1 hphi.2.1 hphi.2.2
  simp only [neg_mul, integral_neg, neg_neg] at h
  simpa [bilinFormOfCoeff, bilinFormIntegrandOfCoeff, PiLp.inner_apply,
    smoothTestWitness, smoothGradField, mul_comm] using! h

theorem bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral
    {Omega : Set E} (hOmega : IsOpen Omega) (hcompact : IsCompact (closure Omega))
    {A : EllipticCoeff d Omega} {u f : E → ℝ}
    (hu : MemW1pWitness 2 u Omega)
    (hweak : ∀ v, MemH01 v Omega → ∀ hv : MemW1pWitness 2 v Omega,
      bilinFormOfCoeff A hu hv = ∫ x in Omega, f x * v x)
    (hf : MemW1p 2 f Omega)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {rho : ℝ} (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * a x i j)
    (hu2 : MemWkp 2 2 u Omega) (l : Fin d)
    (hw : MemW1pWitness 2 (chosenWeakPartialOrZero 2 l u Omega) Omega)
    (v : E → ℝ) (hv0 : MemH01 v Omega) (hv : MemW1pWitness 2 v Omega) :
    bilinFormOfCoeff A hw hv =
      ∫ x in Omega, (chosenWeakPartialOrZero 2 l f Omega x +
        rho * coefficientDerivativeSource 2 a u Omega l x) * v x :=
  (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv hOmega hw
    ((chosenWeakPartialOrZero_memLp_of_mem hf l).add
      ((memLp_coefficientDerivativeSource hOmega.measurableSet hcompact ha hu2 l).const_mul rho))).mpr
    (hasWeakDiv_matMulE_chosenWeakPartialOrZero hOmega hu hweak hf ha hcoeff hu2 l hw) v hv0 hv

theorem IsSolution.bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral
    {Omega : Set E} (hOmega : IsOpen Omega) (hcompact : IsCompact (closure Omega))
    {A : EllipticCoeff d Omega} {u : E → ℝ} (hsol : IsSolution A u)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {rho : ℝ} (hcoeff : ∀ x ∈ Omega, ∀ i j : Fin d, A.a x i j = rho * a x i j)
    (hu2 : MemWkp 2 2 u Omega) (l : Fin d)
    (hw : MemW1pWitness 2 (chosenWeakPartialOrZero 2 l u Omega) Omega)
    (v : E → ℝ) (hv0 : MemH01 v Omega) (hv : MemW1pWitness 2 v Omega) :
    bilinFormOfCoeff A hw hv =
      ∫ x in Omega, (rho * coefficientDerivativeSource 2 a u Omega l x) * v x := by
  let hu := MemW1p.someWitness hu2.memW1p
  have hweak : ∀ z, MemH01 z Omega → ∀ hz : MemW1pWitness 2 z Omega,
      bilinFormOfCoeff A hu hz = ∫ x in Omega, (0 : ℝ) * z x := by
    intro z hz0 hz
    simpa only [zero_mul, integral_zero] using hsol.bilinFormOfCoeff_eq_zero hOmega hu hz0 hz
  rw [DeGiorgi.bilinFormOfCoeff_chosenWeakPartialOrZero_eq_integral hOmega hcompact hu hweak
    (MemWkp_zero_fun (k := 1) (by norm_num) hOmega).memW1p ha hcoeff hu2 l hw v hv0 hv]
  apply integral_congr_ae
  filter_upwards [chosenWeakPartialOrZero_ae_zero_of_ae_zero (p := 2) (by norm_num) hOmega
    (Eventually.of_forall fun _ => rfl) l] with x hx
  rw [hx, zero_add]

end DeGiorgi
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Regularity/Differentiation.lean ======
