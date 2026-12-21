/-
Adapted from: here:o107 (session x0735), RequestedVelocityCaps.lean.
The conditional raw-cell estimate is a theorem parameter; the spatial
and velocity-range assembly imports no obligation module.
-/
import Submission.Lib.K4ReferenceMeshPreparation.Types

/-! The raw-hidden upgrade only enlarges the base and hidden ranges.
The external velocity palette is queried on the originally requested
range throughout, including inside every conditional raw-cell estimate. -/

namespace Submission.Lib.K4ReferenceMeshPreparation

noncomputable section

open MeasureTheory Set MvPolynomial
open scoped ENNReal

/-- A particular original law's conditional native-to-raw estimate.
The event and its original scalar factor are arbitrary. -/
abbrev ConditionalRawCellTransfer {Ω : Type*} [MeasurableSpace Ω]
    (N K d R T : ℝ) (μ : Measure Ω) (x : Ω → Fin 4 → ℝ)
    (P : MvPolynomial (Fin 4) ℝ) : Prop :=
  ∀ (C : Set Ω) (β : ℝ≥0∞), β ≠ ⊤ →
    (∀ r s, T⁻¹ ≤ r → r ≤ T → 0 ≤ s → s ≤ T →
      ∀ q a, μ {p | Submission.Lib.K4AffineMeshCaps.baseMesh (N^(-r))
        (fun i : Fin 3 => x p i.castSucc) = q ∧
        ⌊eval (x p) P/N^(-s)⌋ = a ∧ p ∈ C} ≤
          ENNReal.ofReal (K*N^(-3*r-d*s))*β) →
    ∀ r s, 0 ≤ r → r ≤ R → 0 ≤ s → s ≤ R →
      ∀ q a, μ {p | Submission.Lib.K4AffineMeshCaps.baseMesh (N^(-r))
        (fun i : Fin 3 => x p i.castSucc) = q ∧ ⌊x p 3/N^(-s)⌋ = a ∧ p ∈ C} ≤
          ENNReal.ofReal (400*K^2*N^(-3*r-d*s))*β

/-- Assemble every Boolean cap using fine spatial/native caps, while
requiring palette estimates only on the requested velocity range. The
pure/joint input budget and the final palette budget may differ. -/
theorem full_caps_on_requested_velocity_range
    {Ω : Type*} [MeasurableSpace Ω]
    (N K D d S R T : ℝ) (hN : 0 < N) (hK : 1 ≤ K) (hR : 0 < R) (hRT : R < T)
    (hbudget : 400*K^2 ≤ D)
    (μ : Measure Ω) (π : Measure ℝ) [IsFiniteMeasure π]
    (x : Ω → Fin 4 → ℝ) (P : MvPolynomial (Fin 4) ℝ) (velocity : Ω → ℝ)
    (hraw : ConditionalRawCellTransfer N K d R T μ x P)
    (hpalette : ∀ v, R⁻¹ ≤ v → v ≤ R → ∀ a : ℤ,
      π {w | ⌊w/N^(-v)⌋ = a} ≤ ENNReal.ofReal (D*N^(-S*v)))
    (hpure : ∀ r s, T⁻¹ ≤ r → r ≤ T → 0 ≤ s → s ≤ T →
      ∀ q a, μ {p | Submission.Lib.K4AffineMeshCaps.baseMesh (N^(-r))
        (fun i : Fin 3 => x p i.castSucc) = q ∧ ⌊eval (x p) P/N^(-s)⌋ = a} ≤
          ENNReal.ofReal (K*N^(-3*r-d*s)))
    (hjoint : ∀ r s v, T⁻¹ ≤ r → r ≤ T → 0 ≤ s → s ≤ T → R⁻¹ ≤ v → v ≤ R →
      ∀ q a z, μ {p | Submission.Lib.K4AffineMeshCaps.baseMesh (N^(-r))
        (fun i : Fin 3 => x p i.castSucc) = q ∧ ⌊eval (x p) P/N^(-s)⌋ = a ∧
        ⌊velocity p/N^(-v)⌋ = z} ≤
          ENNReal.ofReal (K*N^(-3*r-d*s))*π {w | ⌊w/N^(-v)⌋ = z}) :
    FullCellCaps N D d S R μ π x P velocity := by
  have hKD : K ≤ D := (show K ≤ 400*K^2 by nlinarith).trans hbudget
  have hscale (a : ℝ) : ENNReal.ofReal (K*N^a) ≤ ENNReal.ofReal (D*N^a) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKD (Real.rpow_nonneg hN.le _))
  have hscaleRaw (a : ℝ) : ENNReal.ofReal (400*K^2*N^a) ≤ ENNReal.ofReal (D*N^a) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hN.le _))
  have hinv : T⁻¹ ≤ R⁻¹ := inv_anti₀ hR hRT.le
  intro r s v hrl hrh hs0 hsh hvl hvh
  have hr0 : 0 ≤ r := (inv_pos.mpr hR).le.trans hrl
  have hrlT := hinv.trans hrl
  have hrhT := hrh.trans hRT.le
  have hshT := hsh.trans hRT.le
  refine ⟨hpalette v hvl hvh,?_,?_⟩
  · intro h q a
    cases h with
    | true => exact (hpure r s hrlT hrhT hs0 hshT q a).trans (hscale _)
    | false =>
      have hcap := hraw univ 1 (by simp) (fun u t hu₀ hu₁ ht₀ ht₁ q' a' => by
        simpa only [mem_univ,and_true,mul_one] using hpure u t hu₀ hu₁ ht₀ ht₁ q' a')
        r s hr0 hrh hs0 hsh q a
      have hcap' : μ {p | Submission.Lib.K4AffineMeshCaps.baseMesh (N^(-r))
          (fun i : Fin 3 => x p i.castSucc) = q ∧ ⌊x p 3/N^(-s)⌋ = a} ≤
            ENNReal.ofReal (400*K^2*N^(-3*r-d*s)) := by simpa using hcap
      exact hcap'.trans (hscaleRaw _)
  · intro h q a z
    cases h with
    | true =>
      exact (hjoint r s v hrlT hrhT hs0 hshT hvl hvh q a z).trans
        (mul_le_mul' (hscale _) le_rfl)
    | false =>
      have hcap := hraw {p | ⌊velocity p/N^(-v)⌋ = z}
        (π {w | ⌊w/N^(-v)⌋ = z}) (measure_ne_top _ _)
        (fun u t hu₀ hu₁ ht₀ ht₁ q' a' =>
          hjoint u t v hu₀ hu₁ ht₀ ht₁ hvl hvh q' a' z)
        r s hr0 hrh hs0 hsh q a
      exact hcap.trans (mul_le_mul' (hscaleRaw _) le_rfl)

end

end Submission.Lib.K4ReferenceMeshPreparation
