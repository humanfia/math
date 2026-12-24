/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Baptiste Tristan
-/

import SampCert.Samplers.LaplaceGen.Code
import SampCert.Samplers.Laplace.Basic
import SampCert.Util.Shift

noncomputable section

open Classical PMF Nat Real

namespace SLang

@[simp]
theorem DiscreteLaplaceGenSample_apply (num : PNat) (den : PNat) (μ x : ℤ) :
  (DiscreteLaplaceGenSample num den μ) x =
  ENNReal.ofReal (((exp (1/((num : NNReal) / (den : NNReal))) - 1) / (exp (1/((num : NNReal) / (den : NNReal))) + 1)) * (exp (- (abs (x - μ) / ((num : NNReal) / (den : NNReal)))))) := by
  simp [DiscreteLaplaceGenSample]
  rw [tsum_eq_single (x - μ) (by aesop)]
  simp

theorem DiscreteLaplaceGenSample_periodic (num : PNat) (den : PNat) (μ x : ℤ) :
  (DiscreteLaplaceGenSample num den μ) x =
    (DiscreteLaplaceSample num den) (x - μ) := by
  simp [DiscreteLaplaceGenSample]
  rw [tsum_eq_single (x - μ) (by aesop)]
  simp


/--
Discrete Laplace has sum 1
-/
theorem DiscreteLaplaceGenSample_sum (num : PNat) (den : PNat) (μ : ℤ) : HasSum (DiscreteLaplaceGenSample num den μ) 1 := by
  rw [Summable.hasSum_iff ENNReal.summable]
  conv =>
    enter [1, 1, b]
    rw [DiscreteLaplaceGenSample_periodic]
  rw [← DiscreteLaplaceSample_normalizes num den]
  refine tsum_eq_tsum_of_ne_zero_bij
    (f := fun x : ℤ => (DiscreteLaplaceSample num den) (x - μ))
    (g := fun x : ℤ => (DiscreteLaplaceSample num den) x)
    (fun w => (w : ℤ) + μ) ?_ ?_ ?_
  · intro x y h
    apply Subtype.ext
    have h' : (x : ℤ) + μ = (y : ℤ) + μ := h
    omega
  · intro z hz
    refine ⟨⟨z - μ, ?_⟩, ?_⟩
    · exact hz
    · simp
  · intro w
    simp

/--
Discrete Laplace as a PMF
-/
def DiscreteLaplaceGenSamplePMF (num : PNat) (den : PNat) (μ : ℤ) : PMF ℤ :=
  ⟨ DiscreteLaplaceGenSample num den μ , DiscreteLaplaceGenSample_sum num den μ ⟩

end SLang
