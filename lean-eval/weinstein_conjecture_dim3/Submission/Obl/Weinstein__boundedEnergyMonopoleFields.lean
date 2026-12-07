import Mathlib
import ChallengeDeps
import Submission.Lib.MonopoleVortices
import Submission.Obl.Weinstein__boundedEnergyMonopoleFields.ContactCharts
import Submission.Obl.Weinstein__boundedEnergyMonopoleFields.Energy
import Submission.Obl.Weinstein__boundedEnergyMonopoleFields.Deficit
import Submission.Obl.Weinstein__boundedEnergyMonopoleFields.Estimates
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily
import Submission.Obl.Weinstein__smallCurvaturePrimitive
import Submission.Obl.Weinstein__interiorSpinorGradients
set_option linter.unusedVariables false

/-! # Selecting and estimating the critical points of the fixed degree -/

open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole
open Submission.Obl.Weinstein__boundedEnergyMonopoleFields
open Filter Set MeasureTheory
open scoped Topology

theorem Submission.Weinstein.boundedEnergyMonopoleFields : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (R : ∀ x : M, TangentSpace I x) (φ : Flow ℝ M), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → LeanEval.Geometry.WeinsteinConjecture3DProblem.IsReebVectorField I a da R → (∀ x : M, @IsMIntegralCurve E _ _ H _ I M _ _ (fun t => φ t x) R) → ∃ (r : ℕ → ℝ) (m : ℕ → M → ℝ), Submission.Lib.MonopoleVortices.LargeScale r ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∃ x : M, m n x ≤ 1 - δ) ∧ ∀ x : M, ∃ (τ : ℝ) (f : ℕ → Submission.Lib.MonopoleVortices.BoxSpace → ℂ), 0 < τ ∧ Submission.Lib.MonopoleVortices.Represents φ m x τ f ∧ Submission.Lib.MonopoleVortices.MonopoleBounds r τ f := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ a da R φ hc hR hφ
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨c, hcBox⟩ := exists_reebBoxCover hc hR φ hφ
  obtain ⟨S, action, energy, μ, m, r₀, C, δ, hbranches, hμ, hC, hδ, hcrit, hcharts⟩ :=
    Submission.Weinstein.fixedDegreeCriticalFamily E H I M a da R c hc hR hcBox
  have : IsFiniteMeasure μ := hμ
  obtain ⟨D, hD, hprimitive⟩ := Submission.Weinstein.smallCurvaturePrimitive E H I M c
  let cs (s : ℝ) := s * energy s - action s
  have hC₀ := zero_le_one.trans hC
  have hcs : ∀ᶠ s in atTop ⊓ 𝓟 Sᶜ,
      cs s ≤ (C * (1 + D * C)) * s ^ (2 / 3 : ℝ) * (1 + |energy s|) ^ (4 / 3 : ℝ) := by
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop r₀, eventually_ge_atTop (1 : ℝ)] with s hs₀ hs hsS
    have he : 1 ≤ 1 + |energy s| := by linarith [abs_nonneg (energy s)]
    obtain ⟨F, hexact, hbounds, hpair⟩ := (hcrit s hs₀ hsS).1
    obtain ⟨P, hdP, hP⟩ := hprimitive F _ _ (one_le_mul_of_one_le_of_one_le hC hs)
      (one_le_mul_of_one_le_of_one_le hC he) hexact hbounds
    exact pairing_power_bound hC hs he (hpair P _ hdP hP)
  obtain ⟨hS, hcont, hder, hspec⟩ := hbranches
  obtain ⟨B, r, hr, hreg⟩ := boundedEnergy_scales (cs := cs) hS (by positivity)
    hcont hder (Eventually.of_forall (fun _ ↦ rfl)) hspec hcs r₀
  have hdata (n : ℕ) := hcrit (r n) (hreg n).1 (hreg n).2.1
  refine ⟨r, (fun n ↦ m (r n)), hr, ⟨δ, hδ, fun n ↦ (hdata n).2.2.2.1⟩, ?_⟩
  intro x
  obtain ⟨τ, hτ, e, hchart, hsrc, hx, hflow⟩ := exists_centered_reebChart hc hR φ hφ x
  obtain ⟨J, q, K, hK, hvol, hfields⟩ := hcharts τ e hτ hchart
  choose u hu hm using fun n ↦ hfields (r n) (hreg n).1 (hreg n).2.1
  obtain ⟨L, _, hgrad⟩ := Submission.Weinstein.interiorSpinorGradients τ q K hτ hK
  have henergy (n : ℕ) := box_energy_of_signed_energy μ hsrc hvol (hdata n).2.1 (hm n)
    (hr.1 n) hC₀ (ae_of_all _ (hdata n).2.2.1)
    ((hdata n).2.2.2.2.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hreg n).2.2 1) hC₀))
  obtain ⟨f, hnorm, hf⟩ := gauged_sequence hr.1 hK hu
    (fun n ↦ hgrad (r n) (u n) (hr.1 n) (hu n)) henergy
  exact ⟨τ, f, hτ, ⟨e, hsrc, hx, hflow,
    fun n p hp ↦ (hnorm n p hp).trans (hm n p hp)⟩, hf⟩
