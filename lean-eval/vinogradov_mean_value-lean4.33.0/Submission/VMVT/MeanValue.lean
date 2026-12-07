import Submission.VMVT.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti

noncomputable section

open scoped ComplexConjugate ENNReal
open Set MeasureTheory

namespace Submission.VMVT

noncomputable def torusHaarMeasure (k : ℕ) : Measure (UnitAddTorus (Fin k)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

end Submission.VMVT

section HaarMeasure

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Submission.VMVT

def monomialFreq (k x : ℕ) : Fin k → ℤ := fun j => (x ^ (j.1 + 1) : ℕ)

noncomputable def weylSum (k X : ℕ) : C(UnitAddTorus (Fin k), ℂ) :=
  ∑ x : Finset.Icc 1 X, UnitAddTorus.mFourier (monomialFreq k x.1)

lemma norm_mFourier_apply (k : ℕ) (n : Fin k → ℤ) (α : UnitAddTorus (Fin k)) :
    ‖UnitAddTorus.mFourier n α‖ = 1 := by
  simp [UnitAddTorus.mFourier, fourier_apply, Circle.norm_coe]

theorem norm_weylSum_le (k X : ℕ) (α : UnitAddTorus (Fin k)) :
    ‖weylSum k X α‖ ≤ X := by
  calc
    ‖weylSum k X α‖ ≤ ∑ x : Finset.Icc 1 X,
        ‖UnitAddTorus.mFourier (monomialFreq k x.1) α‖ := by
      simpa only [weylSum, ContinuousMap.sum_apply] using
        norm_sum_le Finset.univ (fun x : Finset.Icc 1 X =>
          UnitAddTorus.mFourier (monomialFreq k x.1) α)
    _ = Fintype.card (Finset.Icc 1 X) := by simp [norm_mFourier_apply k]
    _ = X := by simp [Nat.card_Icc]

theorem integrable_weylMoment_haar (s k X : ℕ) :
    Integrable (fun α : UnitAddTorus (Fin k) => ‖weylSum k X α‖ ^ (2 * s))
      (torusHaarMeasure k) := by
  change Integrable (fun α : UnitAddTorus (Fin k) => ‖weylSum k X α‖ ^ (2 * s))
  apply Continuous.integrable_of_hasCompactSupport
  · exact (weylSum k X).continuous.norm.pow _
  · rw [HasCompactSupport]
    exact isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)

theorem integral_mFourier_haar (k : ℕ) (n : Fin k → ℤ) :
    ∫ α : UnitAddTorus (Fin k), UnitAddTorus.mFourier n α ∂torusHaarMeasure k =
      if n = 0 then 1 else 0 := by
  change (∫ α : UnitAddTorus (Fin k), UnitAddTorus.mFourier n α) = _
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin k))) 0 n
  rw [ContinuousMap.inner_toLp] at h
  simpa [UnitAddTorus.mFourier_zero, eq_comm] using h

def tupleFreq (k : ℕ) {s X : ℕ} (x : Fin s → Finset.Icc 1 X) : Fin k → ℤ :=
  ∑ i, monomialFreq k (x i).1

lemma mFourier_sum (s k : ℕ) (f : Fin s → Fin k → ℤ)
    (α : UnitAddTorus (Fin k)) :
    UnitAddTorus.mFourier (∑ i, f i) α = ∏ i, UnitAddTorus.mFourier (f i) α := by
  classical
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simp [UnitAddTorus.mFourier_zero]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, UnitAddTorus.mFourier_add, ih]

lemma weylSum_pow (s k X : ℕ) (α : UnitAddTorus (Fin k)) :
    weylSum k X α ^ s =
      ∑ x : Fin s → Finset.Icc 1 X, UnitAddTorus.mFourier (tupleFreq k x) α := by
  rw [weylSum, ContinuousMap.sum_apply, Fintype.sum_pow]
  apply Fintype.sum_congr
  intro x
  exact (mFourier_sum s k (fun i => monomialFreq k (x i).1) α).symm

lemma conj_weylSum (k X : ℕ) (α : UnitAddTorus (Fin k)) :
    conj (weylSum k X α) =
      ∑ x : Finset.Icc 1 X, UnitAddTorus.mFourier (-monomialFreq k x.1) α := by
  rw [weylSum, ContinuousMap.sum_apply, map_sum]
  apply Fintype.sum_congr
  intro x
  exact UnitAddTorus.mFourier_neg.symm

lemma conj_weylSum_pow (s k X : ℕ) (α : UnitAddTorus (Fin k)) :
    conj (weylSum k X α) ^ s =
      ∑ x : Fin s → Finset.Icc 1 X, UnitAddTorus.mFourier (-tupleFreq k x) α := by
  rw [conj_weylSum, Fintype.sum_pow]
  apply Fintype.sum_congr
  intro x
  rw [← mFourier_sum s k (fun i => -monomialFreq k (x i).1) α]
  apply congrArg (fun n : Fin k → ℤ => UnitAddTorus.mFourier n α)
  ext j
  simp [tupleFreq]

lemma complex_weylMoment_expand (s k X : ℕ) (α : UnitAddTorus (Fin k)) :
    weylSum k X α ^ s * conj (weylSum k X α) ^ s =
      ∑ x : Fin s → Finset.Icc 1 X, ∑ y : Fin s → Finset.Icc 1 X,
        UnitAddTorus.mFourier (tupleFreq k x - tupleFreq k y) α := by
  rw [weylSum_pow, conj_weylSum_pow, Fintype.sum_mul_sum]
  apply Fintype.sum_congr
  intro x
  apply Fintype.sum_congr
  intro y
  simpa [sub_eq_add_neg] using
    (UnitAddTorus.mFourier_add (m := tupleFreq k x) (n := -tupleFreq k y)
      (x := α)).symm


lemma integrable_mFourier_haar (k : ℕ) (n : Fin k → ℤ) :
    Integrable (fun α : UnitAddTorus (Fin k) => UnitAddTorus.mFourier n α)
      (torusHaarMeasure k) := by
  change Integrable (fun α : UnitAddTorus (Fin k) => UnitAddTorus.mFourier n α)
  apply Continuous.integrable_of_hasCompactSupport
  · exact (UnitAddTorus.mFourier n).continuous
  · rw [HasCompactSupport]
    exact isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)

def frequencySolutionCount (s k X : ℕ) : ℕ :=
  Finset.card {(x, y) : (Fin s → Finset.Icc 1 X) × (Fin s → Finset.Icc 1 X) |
    tupleFreq k x = tupleFreq k y}

theorem integral_complex_weylMoment_haar (s k X : ℕ) :
    ∫ α : UnitAddTorus (Fin k),
        weylSum k X α ^ s * conj (weylSum k X α) ^ s ∂torusHaarMeasure k =
      frequencySolutionCount s k X := by
  calc
    _ = ∫ α : UnitAddTorus (Fin k),
        ∑ x : Fin s → Finset.Icc 1 X, ∑ y : Fin s → Finset.Icc 1 X,
          UnitAddTorus.mFourier (tupleFreq k x - tupleFreq k y) α ∂torusHaarMeasure k := by
      apply integral_congr_ae
      filter_upwards [] with α
      exact complex_weylMoment_expand s k X α
    _ = ∑ x : Fin s → Finset.Icc 1 X, ∑ y : Fin s → Finset.Icc 1 X,
        ∫ α : UnitAddTorus (Fin k),
          UnitAddTorus.mFourier (tupleFreq k x - tupleFreq k y) α ∂torusHaarMeasure k := by
      rw [MeasureTheory.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro x _
        rw [MeasureTheory.integral_finsetSum]
        intro y _
        exact integrable_mFourier_haar k _
      · intro x _
        apply MeasureTheory.integrable_finsetSum
        intro y _
        exact integrable_mFourier_haar k _
    _ = ∑ x : Fin s → Finset.Icc 1 X, ∑ y : Fin s → Finset.Icc 1 X,
        if tupleFreq k x = tupleFreq k y then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [integral_mFourier_haar k]
      simp only [sub_eq_zero]
    _ = frequencySolutionCount s k X := by
      rw [frequencySolutionCount, Finset.card_filter]
      exact_mod_cast (Fintype.sum_prod_type
        (fun pair : (Fin s → Finset.Icc 1 X) × (Fin s → Finset.Icc 1 X) =>
          if tupleFreq k pair.1 = tupleFreq k pair.2 then (1 : ℕ) else 0)).symm


lemma tupleFreq_eq_iff (s k X : ℕ) (x y : Fin s → Finset.Icc 1 X) :
    tupleFreq k x = tupleFreq k y ↔
      ∀ j ≤ k, ∑ i, (x i).1 ^ j = ∑ i, (y i).1 ^ j := by
  constructor
  · intro h j hj
    by_cases hj0 : j = 0
    · subst j
      simp
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      let q : Fin k := ⟨j - 1, by omega⟩
      have hq := congrFun h q
      have hqInt : ∑ i, ((x i).1 : ℤ) ^ j = ∑ i, ((y i).1 : ℤ) ^ j := by
        simpa [tupleFreq, monomialFreq, q, Nat.sub_add_cancel hjpos] using hq
      exact_mod_cast hqInt
  · intro h
    funext j
    have hj := h (j.1 + 1) (by omega)
    have hjInt : ∑ i, ((x i).1 : ℤ) ^ (j.1 + 1) =
        ∑ i, ((y i).1 : ℤ) ^ (j.1 + 1) := by
      exact_mod_cast hj
    simpa [tupleFreq, monomialFreq] using hjInt

theorem frequencySolutionCount_eq_solutionCount (s k X : ℕ) :
    frequencySolutionCount s k X = solutionCount s k X := by
  unfold frequencySolutionCount solutionCount
  apply congrArg Finset.card
  ext pair
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact tupleFreq_eq_iff s k X pair.1 pair.2

lemma ofReal_norm_even_pow (z : ℂ) (s : ℕ) :
    ((‖z‖ ^ (2 * s) : ℝ) : ℂ) = z ^ s * conj z ^ s := by
  have normSq : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
  rw [pow_mul, Complex.ofReal_pow, normSq, mul_pow]

lemma ofReal_weylMoment_expand (s k X : ℕ) (α : UnitAddTorus (Fin k)) :
    ((‖weylSum k X α‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ x : Fin s → Finset.Icc 1 X, ∑ y : Fin s → Finset.Icc 1 X,
        UnitAddTorus.mFourier (tupleFreq k x - tupleFreq k y) α := by
  rw [ofReal_norm_even_pow, complex_weylMoment_expand]

theorem integral_weylMoment_haar (s k X : ℕ) :
    ∫ α : UnitAddTorus (Fin k), ‖weylSum k X α‖ ^ (2 * s) ∂torusHaarMeasure k =
      (solutionCount s k X : ℝ) := by
  apply Complex.ofReal_injective
  change Complex.ofRealCLM (∫ α : UnitAddTorus (Fin k),
    ‖weylSum k X α‖ ^ (2 * s) ∂torusHaarMeasure k) = _
  rw [← Complex.ofRealCLM.integral_comp_comm (integrable_weylMoment_haar s k X)]
  calc
    ∫ α : UnitAddTorus (Fin k),
        ((‖weylSum k X α‖ ^ (2 * s) : ℝ) : ℂ) ∂torusHaarMeasure k =
        ∫ α : UnitAddTorus (Fin k),
          weylSum k X α ^ s * conj (weylSum k X α) ^ s ∂torusHaarMeasure k := by
      apply integral_congr_ae
      filter_upwards [] with α
      exact ofReal_norm_even_pow (weylSum k X α) s
    _ = frequencySolutionCount s k X := integral_complex_weylMoment_haar s k X
    _ = solutionCount s k X := by
      exact_mod_cast frequencySolutionCount_eq_solutionCount s k X

end Submission.VMVT

end HaarMeasure

namespace Submission.VMVT

theorem volume_eq_torusHaarMeasure (k : ℕ) :
    (volume : Measure (UnitAddTorus (Fin k))) = torusHaarMeasure k := by
  have hbase : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  change Measure.pi (fun _ : Fin k => (volume : Measure UnitAddCircle)) =
    Measure.pi (fun _ : Fin k => AddCircle.haarAddCircle)
  rw [hbase]

theorem integrable_weylMoment (s k X : ℕ) :
    Integrable (fun α : UnitAddTorus (Fin k) => ‖weylSum k X α‖ ^ (2 * s)) := by
  rw [volume_eq_torusHaarMeasure k]
  exact integrable_weylMoment_haar s k X

theorem integral_mFourier (k : ℕ) (n : Fin k → ℤ) :
    ∫ α : UnitAddTorus (Fin k), UnitAddTorus.mFourier n α = if n = 0 then 1 else 0 := by
  rw [volume_eq_torusHaarMeasure k]
  exact integral_mFourier_haar k n

lemma integrable_mFourier (k : ℕ) (n : Fin k → ℤ) :
    Integrable (fun α : UnitAddTorus (Fin k) => UnitAddTorus.mFourier n α) := by
  rw [volume_eq_torusHaarMeasure k]
  exact integrable_mFourier_haar k n

theorem integral_complex_weylMoment (s k X : ℕ) :
    ∫ α : UnitAddTorus (Fin k),
        weylSum k X α ^ s * conj (weylSum k X α) ^ s = frequencySolutionCount s k X := by
  rw [volume_eq_torusHaarMeasure k]
  exact integral_complex_weylMoment_haar s k X

theorem integral_weylMoment (s k X : ℕ) :
    ∫ α : UnitAddTorus (Fin k), ‖weylSum k X α‖ ^ (2 * s) =
      (solutionCount s k X : ℝ) := by
  rw [volume_eq_torusHaarMeasure k]
  exact integral_weylMoment_haar s k X

end Submission.VMVT
