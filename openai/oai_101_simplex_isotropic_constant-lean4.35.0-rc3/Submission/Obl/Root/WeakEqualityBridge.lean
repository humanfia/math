import Submission.Obl.Root.WeakEntropyBridge
import Submission.Obl.Root.WeakLinearTransportLimit
import Submission.Obl.Root.FrobeniusFunctionalCalculus
import Submission.Obl.Entropy__linear_jacobian_rigidity
import Submission.Obl.Entropy__affine_limit_density

/-! Equality reduction from the weak normalized remainder to the accepted
linear-Jacobian rigidity and affine limiting-law theorems. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.Root.WeakEqualityBridge

open WeakEntropyBridge
open Submission.Lib.GaussianTransport Submission.Lib.EntropyTools
open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments
open Submission.Obl.Entropy__centered_slack_transports
open Submission.Obl.Entropy__affine_limit_density

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

lemma affine_deficit {V : E → ℝ} (hV : Regular V) (L : E ≃L[ℝ] E) :
    2*densityEntropy (density (AffinePotential.transform V L 0))-2*(m:ℝ)-
      Real.log (densityCov (density (AffinePotential.transform V L 0))).det =
    2*densityEntropy (density V)-2*(m:ℝ)-Real.log (densityCov (density V)).det := by
  have hh := entropy_deficit_affineDensity L 0 (fun x => (Real.exp_pos (-V x)).le)
    hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2
  change densityEntropy (affineDensity L 0 (density V))-
      Real.log (densityCov (affineDensity L 0 (density V))).det/2 =
    densityEntropy (density V)-Real.log (densityCov (density V)).det/2 at hh
  rw [AffinePotential.density_transform]
  linarith

set_option synthInstance.maxHeartbeats 200000 in
/-- Equality forces an affine product of exponentials. All approximating
transport maps may be merely Lipschitz. -/
theorem equality_implies_product (hm : 1 ≤ m) (hrem : HasNormalizedRemainder m)
    {f : E → ℝ} (hf0 : ∀ x, 0≤f x) (hu : UpperSemicontinuous f)
    (hc : ConcaveOn ℝ {x | 0<f x} (fun x => Real.log (f x)))
    (hf : Integrable f volume) (hmass : (∫ x, f x)=1)
    (hf2 : Integrable (fun x => f x*‖x‖^2) volume)
    (hent : Integrable (fun x => f x*Real.log (f x)) volume)
    (heq : densityEntropy f=(m:ℝ)+Real.log (densityCov f).det/2) :
    ∃ L : E ≃ₗ[ℝ] E, ∃ a : E, ∀ᵐ x ∂volume,
      f x=|LinearMap.det L.toLinearMap|⁻¹ *
        (if ∀ i : Fin m, 0≤L.symm (x-a) i then
          Real.exp (-∑ i, L.symm (x-a) i) else 0) := by
  letI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨V,hV,hH,hC,hmean,hL1⟩ := Submission.Entropy.smooth_approximation
    m hm f hf0 hu hc hf hmass hf2 hent
  have hreg (n : ℕ) : Regular (V n) := by
    obtain ⟨hs,hb,hi,hn,h2,he⟩ := hV n
    exact ⟨⟨hs,hb⟩,hi,hn,h2,he⟩
  choose L hS using fun n => exists_normalized_weak_transport (hreg n)
  let S (n : ℕ) : NormalizedWeakTransport (AffinePotential.transform (V n) (L n) 0) :=
    Classical.choice (hS n)
  let A (n : ℕ) := (S n).parameter
  let X (n : ℕ) := coefficients (A n)
  let B (n : ℕ) := gram (A n)
  let δ (n : ℕ) := 2*densityEntropy (density (V n))-2*(m:ℝ)-
    Real.log (densityCov (density (V n))).det
  choose hB hbound using fun n => hrem _ (AffinePotential.regular_transform (hreg n) (L n) 0) (S n)
  have hR (n : ℕ) : residualEnergy (A n)/500+
      (∑ i, rigidityWeight ((hB n).isHermitian.eigenvalues i))/1000≤δ n := by
    dsimp only [δ]
    rw [← affine_deficit (hreg n) (L n)]
    exact hbound n
  have hCmat : Tendsto (fun n => densityCov (density (V n))) atTop (𝓝 (densityCov f)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hC i)
  have hCpos : (densityCov f).PosDef := densityCovariance_posDef hf0 hf hmass hf2 _
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hd := ((continuous_id.matrix_det.tendsto (densityCov f)).comp hCmat).log hCpos.det_pos.ne'
    have hh := ((hH.const_mul 2).sub_const (2*(m:ℝ))).sub hd
    have hz : 2*densityEntropy f-2*(m:ℝ)-Real.log (densityCov f).det=0 := by linarith
    change Tendsto δ atTop (𝓝 (2*densityEntropy f-2*(m:ℝ)-Real.log (densityCov f).det)) at hh
    simpa only [hz] using hh
  obtain ⟨hXh,henergy,hBlim⟩ := WeakCenteredTransports.slack_limits
    (fun n => (S n).hermitian) X (fun _ _ => rfl) B (fun _ => rfl) hB
    (fun n => residualEnergy_nonneg (A n)) hδ hR
  have hGlip (n : ℕ) : ∃ K : NNReal, LipschitzWith K (gradient (S n).potential) := by
    obtain ⟨K,_,hK,_⟩ := (S n).bilipschitz
    rw [(S n).transport_eq] at hK
    exact ⟨K,hK⟩
  choose K hG using hGlip
  have hLaw (n : ℕ) : Measure.map (gradient (S n).potential) γ=
      Measure.map (L n).toLinearEquiv
        (volume.withDensity (fun x => ENNReal.ofReal (density (V n) x))) := by
    rw [(S n).law,AffinePotential.density_transform,map_linear_density]
    simp only [affineDensity,sub_zero]
    rfl
  choose F hFlip hFmem hFmean hFlaw hFD using fun n => WeakCenteredTransports.center_transport
    (fun x => (Real.exp_pos (-V n x)).le) (hreg n).2.1 (hreg n).2.2.2.1
    (L n).toLinearEquiv (hG n) (hLaw n)
  have hAlp (n : ℕ) (i j : Fin m) : MemLp (fun x => A n x i j) 2 γ :=
    WeakCenteredTransports.field_memLp (S n).measurable (S n).bounded i j
  have hD (n : ℕ) : ∀ᵐ x ∂γ, ∀ v i,
      (fderiv ℝ (F n) x v) i=∑ j, cfc gaussianHazard (A n x) i j*v j := by
    filter_upwards [(S n).derivative] with x hx v i
    rw [hFD n x,hx.fderiv]
    rfl
  obtain ⟨σ,hσ,G,Y,hGc,hGmem,hGmean,hYh,hYnorm,hDG,hGlim⟩ :=
    WeakLinearTransportLimit.linear_transport_limit FrobeniusFunctionalCalculus.gaussianHazard_nonexpansive
      hFlip hFmean (fun n => ⟨(S n).hermitian,hAlp n⟩) hXh hD henergy hBlim
  obtain ⟨hprod,hGcov⟩ := Submission.Entropy.linear_jacobian_rigidity
    m hm G hGc hGmem hGmean Y hYh hYnorm hDG
  obtain ⟨P,hP⟩ := exists_affine_limit_law hf0 hf
    (fun n x => (Real.exp_pos (-V (σ n) x)).le) (fun n => (hreg (σ n)).2.1)
    (fun n => (hreg (σ n)).2.2.2.1) (hmean.comp hσ.tendsto_atTop)
    (fun _ => rfl) hCpos (hCmat.comp hσ.tendsto_atTop)
    (fun n => hFmem (σ n)) hGmem hGlim (hL1.comp hσ.tendsto_atTop)
    (fun n => hFlaw (σ n)) hGcov
  obtain ⟨P0,a0,hprod⟩ := hprod
  exact exists_affine_exponential_of_map_eq hf0 hf P (densityMean f) P0 a0 (hP.symm.trans hprod)

end Submission.Obl.Root.WeakEqualityBridge
