import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.RulingRoots
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.SpatialBandMass

/-!
The original atlas class and original deep packet supply the ACTUAL two
polynomial bands and hidden derivative ceilings for the slab kernel. No root
replacement, selected prior, or derivative transfer is used.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

noncomputable section

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {gain : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s gain Mf Df 2 α e H)

include hp ha in
/-- Both literal original counted conditions, with their original hidden
units, imply all four value/hidden-derivative band inequalities. -/
theorem original_class_packet_bands
    (v : Fin a.n) (b : Fin p.C) (hworld : p.world (a.original v) = p.world b)
    (z : Incidence) (hzv : z ∈ a.counted v) (hzb : z ∈ p.counted b)
    {width : ℝ} (hw : 0 < width) (g : ℤ) (hcode : a.interceptCode v width z.1 = g) :
    |eval (point z.1 z.2) (a.groupResidual v width g)| ≤
        Nk ^ α * delta Nk (p.r a.level + e *
          (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) + width / 2 ∧
      |eval (point z.1 z.2) (p.test b)| ≤ p.κ * delta Nk (p.r (p.lev b)) ∧
      |eval (point z.1 z.2) (pderiv 3 (a.groupResidual v width g))| ≤
        Nk ^ α * B (p.world b) ∧
      |eval (point z.1 z.2) (pderiv 3 (p.test b))| ≤ p.κ * B (p.world b) := by
  have hbc := hp.counted_support b z hzb
  have hbwhole := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hbc.2.1).2.2 z.2 hbc.2.2.1
  have hav := (ha.2.2.2.2.2.2.2.2.1 v).2.1
  have hasource := hav.2.2.2.2.2.2.2.2.2.2.1 z hzv
  have hawhole := (hav.2.2.2.2.2.2.2.2.2.1 z.1 hasource.2.1).2.2 z.2 hasource.2.2.1
  have hder : pderiv (3 : Fin 4) (a.groupResidual v width g) =
      pderiv 3 (p.test (a.original v)) :=
    Submission.Lib.K4ContactNormalization.pderiv_baseCalibratedTest _ _
  refine ⟨ha.groupResidual_counted_fit v z hzv hw g hcode, hbwhole.2.1, ?_, hbwhole.2.2.1⟩
  rw [hder, ← hworld]
  exact hawhole.2.2.1

include hp ha in
/-- The ACTUAL original class/packet intersection obeys the polynomial slab
bound. Its remaining geometric cutoff is precisely the local relative
Jacobian, with no global oscillation substituted for that derivative. -/
theorem original_class_packet_slab
    {X : Type} [MeasurableSpace X] (μ : Measure X)
    (base direction : X → Fin 4 → ℝ)
    (v : Fin a.n) (b : Fin p.C) (hworld : p.world (a.original v) = p.world b)
    (S : Set (X × ℝ)) (A : Set X) (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hsub : S ⊆ A ×ˢ univ) (hNk : 0 ≤ Nk) (hB : 0 ≤ B (p.world b))
    {width : ℝ} (hw : 0 < width) (g : ℤ) (G : ℝ) (hG : 0 ≤ G)
    (hpoints : ∀ z ∈ S, ∃ q : Incidence, q ∈ a.counted v ∧ q ∈ p.counted b ∧
      a.interceptCode v width q.1 = g ∧ ∃ w : ℝ,
      point q.1 q.2 = spatialPlanePoint (base z.1) (direction z.1) z.2 w ∧
      G ≤ |directionalRelativeJacobian (a.groupResidual v width g) (p.test b)
        (point q.1 q.2) (direction z.1)|) :
    ENNReal.ofReal G * (μ.prod volume) S ≤
      (ENNReal.ofReal (Nk ^ α * B (p.world b)) *
          ((spatialBandMultiplicity 2 : ENNReal) *
            ENNReal.ofReal (2 * (p.κ * delta Nk (p.r (p.lev b))))) +
        ENNReal.ofReal (p.κ * B (p.world b)) *
          ((spatialBandMultiplicity 2 : ENNReal) *
            ENNReal.ofReal (2 * (Nk ^ α * delta Nk (p.r a.level + e *
              (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) + width / 2)))) * μ A := by
  have hκ : 0 ≤ p.κ := zero_le_one.trans hp.one_le_slack
  have hpow : 0 ≤ Nk ^ α := Real.rpow_nonneg hNk _
  have hδ : ∀ r, 0 < delta Nk r := Submission.Lib.K4XInterface.gδ_pos Nk
  have hδb := hδ (p.r (p.lev b))
  have hδa := hδ (p.r a.level + e * (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk))
  apply (uniform_spatial_band_mass 2).choose_spec.2 μ base direction
    (a.groupResidual v width g) (p.test b)
    (ha.groupResidual_degree v width g) (hp.chart b).2.2.2.2.1 S A hS hA hsub
    _ _ _ _ G (by positivity) (by positivity) (mul_nonneg hpow hB) (mul_nonneg hκ hB) hG
  intro z hz
  obtain ⟨q, hqv, hqb, hcode, w, hpoint, hJ⟩ := hpoints z hz
  refine ⟨w, ?_⟩
  have hbands := original_class_packet_bands hp ha v b hworld q hqv hqb hw g hcode
  rw [← hpoint]
  exact ⟨hbands.1, hbands.2.1, hbands.2.2.1, hbands.2.2.2, hJ⟩

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
