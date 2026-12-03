import Submission.Obl.Root.GaussianWeakConvexNormalization
import Submission.Obl.Root.HomotopyMean

/-! Joint continuity of weak affine Gaussian transport normalization. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakAffineNormalization

open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments
open HomotopyPotential InterpolationEntropy DensityLone

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

/-- Normalization continuity along the affine Gaussian-to-target homotopy uses
only C1 convex potentials and a common elliptic Lipschitz bound. -/
theorem expectation_tendsto {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {V : E → ℝ} (hV : Regular V)
    {θn : α → ℝ} {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (hθn : ∀ n, θn n ∈ Icc (0:ℝ) 1) (hθlim : Tendsto θn l (𝓝 θ))
    {Ln : α → E ≃L[ℝ] E} {L : E ≃L[ℝ] E}
    (hL : Tendsto (fun n => (Ln n : E →L[ℝ] E)) l (𝓝 (L : E →L[ℝ] E)))
    {bn : α → E} {b₀ : E} (hb₀ : Tendsto bn l (𝓝 b₀))
    {φ : α → E → ℝ} {ψ : E → ℝ} {K : NNReal} {M a b : ℝ}
    (hφ : ∀ n, ContDiff ℝ 1 (φ n)) (hψ : ContDiff ℝ 1 ψ)
    (hcφ : ∀ n, ConvexOn ℝ univ (φ n)) (hcψ : ConvexOn ℝ univ ψ)
    (hF : ∀ n, LipschitzWith K (gradient (φ n))) (hG : LipschitzWith K (gradient ψ))
    (hmean : ∀ n, ‖∫ x, gradient (φ n) x ∂γ‖ ≤ M) (ha : 0<a) (hb : 0≤b)
    (hJ : ∀ n, ∀ᵐ x ∂γ, (coordinateJacobian (gradient (φ n)) x).PosDef ∧
      spectrum ℝ (coordinateJacobian (gradient (φ n)) x) ⊆ Icc a b)
    (hA : ∀ᵐ x ∂γ, (coordinateJacobian (gradient ψ) x).PosDef ∧
      spectrum ℝ (coordinateJacobian (gradient ψ) x) ⊆ Icc a b)
    (hmap : Measure.map (gradient ψ) γ=volume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-affinePotential V θ L b₀ x))))
    (hmapn : ∀ n, Measure.map (gradient (φ n)) γ=volume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-affinePotential V (θn n) (Ln n) (bn n) x)))) :
    Tendsto (fun n => ∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard
      (coordinateJacobian (gradient (φ n)) x) ∂γ) l
      (𝓝 (∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard
        (coordinateJacobian (gradient ψ) x) ∂γ)) := by
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (e : E ≃L[ℝ] E) (b' : E) :
      Integrable (fun x => Real.exp (-affinePotential V t e b' x)) volume := by
    have hh := integrable_affineDensity e b' (regular_normalizedPotential hV ht).2.1
    change Integrable (fun x => affineDensity e b' (density (normalizedPotential V t)) x) volume at hh
    simpa only [affineDensity_eq_exp_potential,affinePotential] using hh
  have hcont (t : ℝ) (e : E ≃L[ℝ] E) (b' : E) : Continuous (affinePotential V t e b') := by
    have hv := hV.1.1.continuous
    unfold affinePotential normalizedPotential potential
    fun_prop
  have hL1 := tendsto_affine_normalizedPotential_l1 hV hθ hθn hθlim hL hb₀
  simp only [affineDensity_eq_exp_potential] at hL1
  exact GaussianWeakConvexNormalization.normalization_tendsto_of_convex_transports
    hφ hψ hcφ hcψ hF hG hmean ha hb hJ hA
    (fun n => (hcont (θn n) (Ln n) (bn n)).measurable) (hcont θ L b₀)
    (tendstoLocallyUniformly_affinePotential hV.1.1.continuous hV.2.1 hθ hθn hθlim hL hb₀)
    (hi θ hθ L b₀) (fun n => hi (θn n) (hθn n) (Ln n) (bn n)) hL1 hmap hmapn

/-- Bounds on compact parameter sets give joint continuity of the normalization
expectation for the whole weak affine transport family. -/
theorem continuous_expectation {T : Type*} [TopologicalSpace T] [SequentialSpace T]
    {V : E → ℝ} (hV : Regular V)
    {θ : T → ℝ} (hθ : Continuous θ) (hθmem : ∀ p, θ p ∈ Icc (0:ℝ) 1)
    {L : T → E ≃L[ℝ] E} (hL : Continuous (fun p => (L p : E →L[ℝ] E)))
    {b : T → E} (hb : Continuous b)
    {φ : T → E → ℝ} (hφ : ∀ p, ContDiff ℝ 1 (φ p)) (hcφ : ∀ p, ConvexOn ℝ univ (φ p))
    (hbound : ∀ K : Set T, IsCompact K → ∃ a : ℝ, ∃ B : NNReal, 0<a ∧
      ∀ p ∈ K, LipschitzWith B (gradient (φ p)) ∧
        ∀ᵐ x ∂γ, (coordinateJacobian (gradient (φ p)) x).PosDef ∧
          spectrum ℝ (coordinateJacobian (gradient (φ p)) x) ⊆ Icc a (B:ℝ))
    (hmap : ∀ p, Measure.map (gradient (φ p)) γ=volume.withDensity
      (fun x => ENNReal.ofReal (affineDensity (L p) (b p) (density (normalizedPotential V (θ p))) x))) :
    Continuous (fun p => ∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard
      (coordinateJacobian (gradient (φ p)) x) ∂γ) := by
  apply continuous_iff_seqContinuous.2
  intro pn p hpn
  obtain ⟨a,B,ha,hs⟩ := hbound (insert p (range pn)) hpn.isCompact_insert_range
  have hp : p ∈ insert p (range pn) := mem_insert _ _
  have hpnmem (n : ℕ) : pn n ∈ insert p (range pn) := mem_insert_of_mem _ (mem_range_self n)
  have hLn := (hL.tendsto p).comp hpn
  have hbn := (hb.tendsto p).comp hpn
  obtain ⟨C,_,hC⟩ := (Metric.isBounded_range_of_tendsto _ hLn).exists_pos_norm_le
  obtain ⟨D,_,hD⟩ := (Metric.isBounded_range_of_tendsto _ hbn).exists_pos_norm_le
  obtain ⟨M,hM,hmean⟩ := HomotopyMean.uniform_affine_transport_mean_bound hV
  have hm (n) : ‖∫ x, gradient (φ (pn n)) x ∂γ‖ ≤ C*M+D :=
    (hmean _ (hθmem (pn n)) (L (pn n)) (b (pn n)) _
      (hs _ (hpnmem n)).1.continuous (hmap (pn n))).trans
        (add_le_add (mul_le_mul_of_nonneg_right (hC _ (mem_range_self n)) hM)
          (hD _ (mem_range_self n)))
  have hlaw (q : T) : Measure.map (gradient (φ q)) γ=volume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-affinePotential V (θ q) (L q) (b q) x))) := by
    simpa only [affineDensity_eq_exp_potential,affinePotential] using hmap q
  exact expectation_tendsto hV (hθmem p) (fun n => hθmem (pn n))
    ((hθ.tendsto p).comp hpn) hLn hbn (fun n => hφ (pn n)) (hφ p)
    (fun n => hcφ (pn n)) (hcφ p) (fun n => (hs _ (hpnmem n)).1) (hs p hp).1
    hm ha B.coe_nonneg (fun n => (hs _ (hpnmem n)).2) (hs p hp).2
    (hlaw p) (fun n => hlaw (pn n))

end Submission.Obl.Root.WeakAffineNormalization
