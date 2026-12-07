import Submission.VMVT.MainEstimate
import Submission.VMVT.MeanValue

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Submission.VMVT

open LeanEval.NumberTheory.VinogradovMeanValue

local instance unitAddCircleVolumeProbability :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  constructor
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

lemma weylMoment_rpow (s K k X : ℕ) (hK : 0 < K)
    (α : UnitAddTorus (Fin k)) :
    (‖weylSum k X α‖ ^ (2 * K)) ^ ((s : ℝ) / K) =
      ‖weylSum k X α‖ ^ (2 * s) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg (weylSum k X α))]
  congr 1
  push_cast
  field_simp

lemma subcritical_moment_le (s k X : ℕ) (hs : 0 < s)
    (hsk : s ≤ criticalIndex k) :
    J s k X ≤ J (criticalIndex k) k X ^
      ((s : ℝ) / criticalIndex k) := by
  let K := criticalIndex k
  have hK : 0 < K := lt_of_lt_of_le hs hsk
  have hratioNonneg : (0 : ℝ) ≤ (s : ℝ) / K := by positivity
  have hratioLe : (s : ℝ) / K ≤ 1 := by
    exact (div_le_one (by exact_mod_cast hK)).mpr (by exact_mod_cast hsk)
  have hconcave : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ ((s : ℝ) / K)) :=
    Real.concaveOn_rpow hratioNonneg hratioLe
  have hcontinuous : ContinuousOn (fun x : ℝ => x ^ ((s : ℝ) / K)) (Set.Ici 0) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    exact Real.continuousAt_rpow_const x ((s : ℝ) / K) (Or.inr hratioNonneg)
  have hmap := hconcave.le_map_integral hcontinuous isClosed_Ici
    (ae_of_all _ fun α => Set.mem_Ici.mpr (by positivity))
    (integrable_weylMoment K k X) (by
      convert integrable_weylMoment s k X using 1
      funext α
      exact weylMoment_rpow s K k X hK α)
  simp_rw [weylMoment_rpow s K k X hK] at hmap
  rw [integral_weylMoment s k X, integral_weylMoment K k X] at hmap
  rw [solutionCount_cast s k X, solutionCount_cast K k X] at hmap
  simpa only [K] using hmap

theorem quantitative_subcritical (s k : ℕ) (ε : ℝ) (hs : 0 < s)
    (hsk : s ≤ criticalIndex k) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      J s k X ≤ C * (X : ℝ) ^ ((s : ℝ) + ε) := by
  let K := criticalIndex k
  have hK : 0 < K := lt_of_lt_of_le hs hsk
  have hk : 0 < k := by
    by_contra hk
    have hkzero : k = 0 := Nat.eq_zero_of_not_pos hk
    subst k
    simp [K, criticalIndex] at hK
  let εcritical : ℝ := (K : ℝ) * ε / s
  have hεcritical : 0 < εcritical := by
    dsimp [εcritical]
    positivity
  obtain ⟨C, hC, hcritical⟩ := critical_estimate k εcritical hk hεcritical
  let ratio : ℝ := (s : ℝ) / K
  have hratioNonneg : 0 ≤ ratio := by
    dsimp [ratio]
    positivity
  have hexponent : ((K : ℝ) + εcritical) * ratio = (s : ℝ) + ε := by
    dsimp [εcritical, ratio]
    field_simp
  refine ⟨C ^ ratio, Real.rpow_nonneg hC ratio, ?_⟩
  intro X hX
  have hcriticalX := hcritical X hX
  have hcriticalPow := Real.rpow_le_rpow (Submission.Helpers.J_nonneg K k X)
    hcriticalX hratioNonneg
  calc
    J s k X ≤ J K k X ^ ratio := by
      simpa only [K, ratio] using subcritical_moment_le s k X hs hsk
    _ ≤ (C * (X : ℝ) ^ ((K : ℝ) + εcritical)) ^ ratio := hcriticalPow
    _ = C ^ ratio * (X : ℝ) ^ ((s : ℝ) + ε) := by
      rw [Real.mul_rpow hC (by positivity),
        ← Real.rpow_mul (by positivity), hexponent]

lemma supercritical_integrand_le (s k X : ℕ)
    (hks : criticalIndex k ≤ s) (α : UnitAddTorus (Fin k)) :
    ‖weylSum k X α‖ ^ (2 * s) ≤
      (X : ℝ) ^ (2 * (s - criticalIndex k)) *
        ‖weylSum k X α‖ ^ (2 * criticalIndex k) := by
  rw [show 2 * s = 2 * (s - criticalIndex k) + 2 * criticalIndex k by omega,
    pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_weylSum_le k X α) _) (by positivity)

theorem quantitative_supercritical (s k : ℕ) (ε : ℝ) (hk : 0 < k)
    (hks : criticalIndex k ≤ s) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      J s k X ≤ C * (X : ℝ) ^
        ((2 * s : ℝ) - (criticalIndex k : ℝ) + ε) := by
  let K := criticalIndex k
  have hKs : K ≤ s := by simpa only [K] using hks
  obtain ⟨C, hC, hcritical⟩ := critical_estimate k ε hk hε
  refine ⟨C, hC, ?_⟩
  intro X hX
  have hmoment : J s k X ≤
      (X : ℝ) ^ (2 * (s - K)) * J K k X := by
    have hintegral := MeasureTheory.integral_mono
      (integrable_weylMoment s k X)
      ((integrable_weylMoment K k X).const_mul ((X : ℝ) ^ (2 * (s - K))))
      (fun α => by
        simpa only [K] using supercritical_integrand_le s k X hks α)
    rw [integral_weylMoment s k X, MeasureTheory.integral_const_mul,
      integral_weylMoment K k X] at hintegral
    rw [solutionCount_cast s k X, solutionCount_cast K k X] at hintegral
    exact hintegral
  have hcriticalX := hcritical X hX
  have hexponent : ((2 * (s - K) : ℕ) : ℝ) + ((K : ℝ) + ε) =
      (2 * s : ℝ) - (K : ℝ) + ε := by
    rw [Nat.cast_mul, Nat.cast_sub hKs]
    push_cast
    ring
  calc
    J s k X ≤ (X : ℝ) ^ (2 * (s - K)) * J K k X := hmoment
    _ ≤ (X : ℝ) ^ (2 * (s - K)) *
        (C * (X : ℝ) ^ ((K : ℝ) + ε)) :=
      mul_le_mul_of_nonneg_left hcriticalX (by positivity)
    _ = C * (X : ℝ) ^ ((2 * s : ℝ) - (K : ℝ) + ε) := by
      rw [← Real.rpow_natCast]
      calc
        (X : ℝ) ^ ((2 * (s - K) : ℕ) : ℝ) *
            (C * (X : ℝ) ^ ((K : ℝ) + ε)) =
            C * ((X : ℝ) ^ ((2 * (s - K) : ℕ) : ℝ) *
              (X : ℝ) ^ ((K : ℝ) + ε)) := by ring
        _ = C * (X : ℝ) ^ ((2 * s : ℝ) - (K : ℝ) + ε) := by
          rw [← Real.rpow_add (by positivity), hexponent]

theorem quantitative_positive (s k : ℕ) (ε : ℝ) (hs : 0 < s)
    (hk : 0 < k) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      J s k X ≤ C * Submission.Helpers.comparison s k ε X := by
  by_cases hsk : s ≤ criticalIndex k
  · obtain ⟨C, hC, hbound⟩ := quantitative_subcritical s k ε hs hsk hε
    refine ⟨C, hC, ?_⟩
    intro X hX
    change J s k X ≤ C * ((X : ℝ) ^ ((s : ℝ) + ε) +
      (X : ℝ) ^ ((2 * s : ℝ) - (k : ℝ) * (k + 1) / 2 + ε))
    calc
      J s k X ≤ C * (X : ℝ) ^ ((s : ℝ) + ε) := hbound X hX
      _ ≤ C * ((X : ℝ) ^ ((s : ℝ) + ε) +
          (X : ℝ) ^ ((2 * s : ℝ) - (k : ℝ) * (k + 1) / 2 + ε)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC
  · have hKs : criticalIndex k ≤ s := by omega
    obtain ⟨C, hC, hbound⟩ := quantitative_supercritical s k ε hk hKs hε
    refine ⟨C, hC, ?_⟩
    intro X hX
    have hbound' : J s k X ≤ C * (X : ℝ) ^
        ((2 * s : ℝ) - (k : ℝ) * (k + 1) / 2 + ε) := by
      simpa only [criticalIndex_cast] using hbound X hX
    change J s k X ≤ C * ((X : ℝ) ^ ((s : ℝ) + ε) +
      (X : ℝ) ^ ((2 * s : ℝ) - (k : ℝ) * (k + 1) / 2 + ε))
    calc
      J s k X ≤ C * (X : ℝ) ^
          ((2 * s : ℝ) - (k : ℝ) * (k + 1) / 2 + ε) := hbound'
      _ ≤ C * ((X : ℝ) ^ ((s : ℝ) + ε) +
          (X : ℝ) ^ ((2 * s : ℝ) - (k : ℝ) * (k + 1) / 2 + ε)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC

theorem quantitative_vmvt (s k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      J s k X ≤ C * Submission.Helpers.comparison s k ε X := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact quantitative_zero_moment k ε hε
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact quantitative_zero_degree s ε hε
  exact quantitative_positive s k ε hs hk hε

end Submission.VMVT
