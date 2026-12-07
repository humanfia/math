import Submission.Obl.Root.NormalizedWeakTransport
import Submission.Obl.Root.WeakCenteredTransports
import Submission.Obl.Root.Reduction
import Submission.Obl.Entropy__smooth_approximation
import Submission.Lib.EntropyTools.Remainder

/-! Reduction of the entropy theorem to the normalized weak remainder estimate. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakEntropyBridge

open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments
open Submission.Lib.EntropyTools

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

noncomputable def coefficients (A : E → Mat) (r : Fin m) : Mat :=
  fun i j => ∫ x, x r*A x i j ∂γ

noncomputable def gram (A : E → Mat) : Mat :=
  ∑ r, coefficients A r*coefficients A r

noncomputable def residualEnergy (A : E → Mat) : ℝ :=
  ∫ x, ∑ i, ∑ j, (A x i j-∑ r, x r*coefficients A r i j)^2 ∂γ

lemma residualEnergy_nonneg (A : E → Mat) : 0≤residualEnergy A :=
  integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

/-- The only analytic input to the direct entropy reduction. -/
def HasNormalizedRemainder (m : ℕ) : Prop :=
  ∀ V : EuclideanSpace ℝ (Fin m) → ℝ, Regular V → ∀ T : NormalizedWeakTransport V,
    ∃ hB : (gram T.parameter).PosSemidef,
      residualEnergy T.parameter/500+
        (∑ i, rigidityWeight (hB.isHermitian.eigenvalues i))/1000 ≤
          2*densityEntropy (density V)-2*(m:ℝ)-Real.log (densityCov (density V)).det

/-- Affine invariance transfers the normalized estimate back to every regular target. -/
theorem regular_lower_bound [Nonempty (Fin m)] (hrem : HasNormalizedRemainder m)
    {V : E → ℝ} (hV : Regular V) :
    (m:ℝ)+Real.log (densityCov (density V)).det/2≤densityEntropy (density V) := by
  obtain ⟨L,⟨T⟩⟩ := exists_normalized_weak_transport hV
  have hW := AffinePotential.regular_transform hV L 0
  obtain ⟨hB,hR⟩ := hrem _ hW T
  have hh := entropy_lower_bound_of_strict_remainder (residualEnergy_nonneg T.parameter)
    (fun i => hB.eigenvalues_nonneg i) hR
  have he := entropy_deficit_affineDensity L 0 (fun x => (Real.exp_pos (-V x)).le)
    hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2
  change densityEntropy (affineDensity L 0 (density V))-
      Real.log (densityCov (affineDensity L 0 (density V))).det/2 =
    densityEntropy (density V)-Real.log (densityCov (density V)).det/2 at he
  rw [AffinePotential.density_transform] at hh
  linarith

/-- Accepted smooth approximation completes the lower bound from the weak
normalized remainder, including nonsmooth log-concave densities. -/
theorem lower_bound (hm : 1 ≤ m) (hrem : HasNormalizedRemainder m)
    {f : E → ℝ} (hf0 : ∀ x, 0≤f x) (hu : UpperSemicontinuous f)
    (hc : ConcaveOn ℝ {x | 0<f x} (fun x => Real.log (f x)))
    (hf : Integrable f volume) (hmass : (∫ x, f x)=1)
    (hf2 : Integrable (fun x => f x*‖x‖^2) volume)
    (hent : Integrable (fun x => f x*Real.log (f x)) volume) :
    (m:ℝ)+Real.log (densityCov f).det/2≤densityEntropy f := by
  letI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨V,hV,hH,hC,_,_⟩ := Submission.Entropy.smooth_approximation
    m hm f hf0 hu hc hf hmass hf2 hent
  have hreg (n : ℕ) : Regular (V n) := by
    obtain ⟨hs,hb,hi,hn,h2,he⟩ := hV n
    exact ⟨⟨hs,hb⟩,hi,hn,h2,he⟩
  exact entropy_lower_bound_of_tendsto hC hH
    (densityCovariance_posDef hf0 hf hmass hf2 _).det_pos.ne'
    (Eventually.of_forall fun n => regular_lower_bound hrem (hreg n))

end Submission.Obl.Root.WeakEntropyBridge
