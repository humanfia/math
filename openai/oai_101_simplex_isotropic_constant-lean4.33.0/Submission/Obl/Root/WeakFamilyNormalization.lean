import Submission.Obl.Root.WeakAffineFamily
import Submission.Obl.Root.SymmetricNormalization
import Submission.Obl.Root.GaussianHomotopyLaw
import Submission.Obl.Root.HomotopyCovarianceBounds
import Submission.Obl.Root.WeakTransportNormalizationBounds
import Submission.Obl.Root.SubtypeContinuation

/-! Existence of a normalization zero for weak affine transport families. -/

open Set MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakAffineTransportFamily

open Submission.Lib.GaussianTransport Submission.Lib.EntropyTools
open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments
open HomotopyPotential DensityLone NormalizationBounds

variable {m : ℕ} {V : EuclideanSpace ℝ (Fin m) → ℝ} (S : WeakAffineTransportFamily V)
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

/-- One common constant bounds both maps and their a.e. spectra on compact sets. -/
theorem compact_bounds (K : Set (NormalizationParameters m)) (hK : IsCompact K) :
    ∃ a : ℝ, ∃ B : NNReal, 0<a ∧ ∀ p ∈ K,
      LipschitzWith B (gradient (S.potential p)) ∧
      ∀ᵐ x ∂γ, (coordinateJacobian (gradient (S.potential p)) x).PosDef ∧
        spectrum ℝ (coordinateJacobian (gradient (S.potential p)) x) ⊆ Icc a (B:ℝ) := by
  obtain ⟨a,B,ha,hs⟩ := S.compact_spectral_bounds K hK
  obtain ⟨M,_,hnorm⟩ :=
    (hK.image (continuous_subtype_val.comp continuous_snd)).isBounded.exists_pos_norm_le
  let C : NNReal := max B (Real.toNNReal (S.upperConstant*M))
  refine ⟨a,C,ha,?_⟩
  intro p hp
  constructor
  · apply (S.lipschitz p).weaken
    exact (Real.toNNReal_mono (mul_le_mul_of_nonneg_left
      (hnorm _ ⟨p,hp,rfl⟩) S.upper_nonneg)).trans (le_max_right _ _)
  · filter_upwards [S.positive p,hs p hp] with x hx hsx
    refine ⟨hx,fun z hz => ⟨(hsx hz).1,(hsx hz).2.trans ?_⟩⟩
    exact NNReal.coe_le_coe.mpr (le_max_left _ _)

lemma spectral_bounds (p : NormalizationParameters m) :
    ∃ a : ℝ, ∃ B : NNReal, 0<a ∧ ∀ᵐ x ∂γ,
      (coordinateJacobian (gradient (S.potential p)) x).PosDef ∧
        spectrum ℝ (coordinateJacobian (gradient (S.potential p)) x) ⊆ Icc a (B:ℝ) := by
  obtain ⟨a,B,ha,hs⟩ := S.compact_bounds {p} isCompact_singleton
  exact ⟨a,B,ha,(hs p (mem_singleton p)).2⟩

/-- Joint continuity of the weak normalization map. -/
theorem continuous_normalization (hV : Regular V) :
    Continuous (fun p => symmetricNormalization (S.potential p)) := by
  apply continuous_symmetricNormalization
  exact WeakAffineNormalization.continuous_expectation hV
    (continuous_subtype_val.comp continuous_fst) (fun p => p.1.property)
    (continuous_positiveMatrixEquiv_clm.comp continuous_snd) continuous_const
    S.contDiff S.convex S.compact_bounds S.law

/-- The Gaussian initial transport has the exact inverse-hazard normalization. -/
theorem normalization_initial (P : PositiveMatrix (Fin m)) :
    symmetricNormalization (S.potential (⟨0,by simp⟩,P)) =
      selfAdjointCFC inverseGaussianHazard P.val := by
  apply symmetricNormalization_gaussian_linear_law (S.contDiff _) (S.convex _)
    (S.lipschitz _) P.val P.property
  have hh := (S.law (⟨0,by simp⟩,P)).trans (gaussian_affine_homotopy_law V (positiveMatrixEquiv P)).symm
  rw [← positiveMatrixEquiv_clm]
  convert! hh using 1

/-- Every zero lies in a common compact region of positive matrices. -/
theorem zero_bounds [Nonempty (Fin m)] (hV : Regular V) :
    ∃ l u : ℝ, 0<l ∧ ∀ p : NormalizationParameters m,
      symmetricNormalization (S.potential p)=0 →
        l • (1:Mat) ≤ (p.2.val:Mat) ∧ ‖p.2.val‖ ≤ u := by
  obtain ⟨c,C,hc,hC,hcov⟩ := homotopy_covariance_bounds hV
  let l := gaussianHazard 0/Real.sqrt C
  let a := inverseGaussianHazard (S.lowerConstant*l)
  let u := (S.upperConstant*((m:ℝ)*gaussianGap a))/c
  refine ⟨l,u,div_pos (gaussianHazard_pos 0) (Real.sqrt_pos.mpr hC),?_⟩
  intro p hz
  obtain ⟨a₀,B,ha₀,hs⟩ := S.spectral_bounds p
  have hr := InterpolationEntropy.regular_normalizedPotential hV p.1.property
  have hp (x : E) : 0≤density (normalizedPotential V p.1) x := (Real.exp_pos _).le
  have hh := WeakTransportNormalizationBounds.zero_bounds
    (affineDensity_nonneg (positiveMatrixEquiv p.2) 0 hp)
    (integrable_affineDensity (positiveMatrixEquiv p.2) 0 hr.2.1)
    (integrable_second_affineDensity (positiveMatrixEquiv p.2) 0 hp hr.2.1 hr.2.2.2.1)
    (S.lipschitz p) (S.law p) (J := coordinateJacobian (gradient (S.potential p)))
    (Filter.Eventually.of_forall fun _ _ _ => rfl) ha₀ hs
    ((symmetricNormalization_eq_zero_iff _).mp hz) p.2.property
    (covariance_positive_affine_homotopy hV p.1 p.2) hc hC S.lower_pos S.upper_nonneg
    (hcov p.1 p.1.property).1 (hcov p.1 p.1.property).2
    (fun r hr hP => S.lower p hr hP) (S.upper p)
  exact ⟨hh.1,hh.2.1⟩

/-- Finite-dimensional continuation produces a normalized weak transport. -/
theorem exists_normalization_zero [Nonempty (Fin m)] (hV : Regular V) :
    ∃ P, symmetricNormalization (S.potential (⟨1,by simp⟩,P))=0 := by
  obtain ⟨l,u,hl,hb⟩ := S.zero_bounds hV
  apply exists_zero_positive_homotopy (fun p => symmetricNormalization (S.potential p))
    (S.continuous_normalization hV) S.normalization_initial
    (isCompact_positiveMatrix_lift (normalizationRegion_isCompact l u)
      (fun P hP => posDef_of_pos_scalar_le hl hP.1))
  intro t P hz
  exact hb (t,P) hz

end Submission.Obl.Root.WeakAffineTransportFamily
