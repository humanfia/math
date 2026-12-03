-- Adapted from o232 (k4_finite_positive_prepared_models), session branches merged: x0891 1eea2098, x0807 96b53fe0, x0812 ed32fd12, x0923 e804508c; namespace and module path renamed to k4_finite_affine_parent_sources.
-- Adapted from this LOT tree, o107, session x0735, commit 334b24fb.
-- Source: Submission/Obl/k4_finite_narrowness_path_improvement/FiniteSignalCapUpgrade.lean.
-- Only the namespace and own-module import prefix are changed here.
import Submission.Obl.k4_finite_affine_parent_sources.SignalUpgrade.ConditionalRawHiddenCaps

/-! The complete finite E2 cap upgrade on the unchanged original law and
palette. It retains the native caps and supplies both raw alternatives. -/

namespace Submission.Obl.k4_finite_affine_parent_sources.SignalUpgrade

noncomputable section

open MeasureTheory Set MvPolynomial
open scoped ENNReal

abbrev NativeCellCaps {Ω : Type*} [MeasurableSpace Ω]
    (N K d S R : ℝ) (μ : Measure Ω) (π : Measure ℝ)
    (x : Ω → Fin 4 → ℝ) (P : MvPolynomial (Fin 4) ℝ) (velocity : Ω → ℝ) : Prop :=
  ∀ r s v : ℝ, R⁻¹ ≤ r → r ≤ R → 0 ≤ s → s ≤ R → R⁻¹ ≤ v → v ≤ R →
    (∀ a : ℤ, π {w | ⌊w / N ^ (-v)⌋ = a} ≤ ENNReal.ofReal (K * N ^ (-S*v))) ∧
    (∀ (q : Fin 3 → ℤ) (a : ℤ),
      μ {p | Submission.Lib.K4AffineMeshCaps.baseMesh (N ^ (-r))
          (fun i : Fin 3 => x p i.castSucc) = q ∧ ⌊eval (x p) P / N ^ (-s)⌋ = a} ≤
        ENNReal.ofReal (K * N ^ (-3*r-d*s))) ∧
    (∀ (q : Fin 3 → ℤ) (a z : ℤ),
      μ {p | Submission.Lib.K4AffineMeshCaps.baseMesh (N ^ (-r))
          (fun i : Fin 3 => x p i.castSucc) = q ∧ ⌊eval (x p) P / N ^ (-s)⌋ = a ∧
        ⌊velocity p / N ^ (-v)⌋ = z} ≤
        ENNReal.ofReal (K * N ^ (-3*r-d*s)) * π {w | ⌊w / N ^ (-v)⌋ = z})

abbrev FullCellCaps {Ω : Type*} [MeasurableSpace Ω]
    (N K d S R : ℝ) (μ : Measure Ω) (π : Measure ℝ)
    (x : Ω → Fin 4 → ℝ) (P : MvPolynomial (Fin 4) ℝ) (velocity : Ω → ℝ) : Prop :=
  ∀ r s v : ℝ, R⁻¹ ≤ r → r ≤ R → 0 ≤ s → s ≤ R → R⁻¹ ≤ v → v ≤ R →
    (∀ a : ℤ, π {w | ⌊w / N ^ (-v)⌋ = a} ≤ ENNReal.ofReal (K * N ^ (-S*v))) ∧
    (∀ h : Bool, ∀ (q : Fin 3 → ℤ) (a : ℤ),
      μ {p | Submission.Lib.K4AffineMeshCaps.baseMesh (N ^ (-r))
          (fun i : Fin 3 => x p i.castSucc) = q ∧
        ⌊(if h then eval (x p) P else x p 3) / N ^ (-s)⌋ = a} ≤
        ENNReal.ofReal (K * N ^ (-3*r-d*s))) ∧
    (∀ h : Bool, ∀ (q : Fin 3 → ℤ) (a z : ℤ),
      μ {p | Submission.Lib.K4AffineMeshCaps.baseMesh (N ^ (-r))
          (fun i : Fin 3 => x p i.castSucc) = q ∧
        ⌊(if h then eval (x p) P else x p 3) / N ^ (-s)⌋ = a ∧
        ⌊velocity p / N ^ (-v)⌋ = z} ≤
        ENNReal.ofReal (K * N ^ (-3*r-d*s)) * π {w | ⌊w / N ^ (-v)⌋ = z})

/-- Native signal caps on a fixed larger range supply the FULL original
Boolean cap hypotheses on the requested range at budget `400*K^2`. All
choices precede the law, original polynomial and reference palette. -/
theorem finite_signal_caps_upgrade (R : ℝ) (hR : 1 < R) :
    ∃ T N₀ : ℝ, R < T ∧ 1 < T ∧ 2 ≤ N₀ ∧
      ∀ N K d S : ℝ, N₀ ≤ N → 1 ≤ K → K ≤ N → 0 ≤ d → d ≤ 1 →
        ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
          (π : Measure ℝ) [IsFiniteMeasure π] (x : Ω → Fin 4 → ℝ), Measurable x →
          ∀ (P : MvPolynomial (Fin 4) ℝ) (velocity : Ω → ℝ), P.totalDegree ≤ 2 →
          (∀ᵐ p ∂μ, (∀ i : Fin 3, |x p i.castSucc| ≤ K) ∧
            |eval (x p) P| ≤ K ∧ |eval (x p) (pderiv (3 : Fin 4) P)| ≤ K ∧
            |eval (x p) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P))| ≤ K) →
          NativeCellCaps N K d S T μ π x P velocity →
          FullCellCaps N (400*K^2) d S R μ π x P velocity := by
  obtain ⟨T,N₀,hRT,hT,hN₀,hraw⟩ := uniform_conditional_raw_hidden_caps_from_signal R hR.le
  refine ⟨T,N₀,hRT,hT,hN₀,?_⟩
  intro N K d S hN hK hKN hd hd1 Ω _ μ _ π _ x hx P velocity hP hgood hnative
  have hNpos : 0 < N := by linarith [hN₀.trans hN]
  have hK0 : 0 ≤ K := by linarith
  have hRpos : 0 < R := by linarith
  have hInv : T⁻¹ ≤ R⁻¹ := inv_anti₀ hRpos hRT.le
  have hKL : K ≤ 400*K^2 := by nlinarith
  have hcapK (u : ℝ) : ENNReal.ofReal (K*N^u) ≤ ENNReal.ofReal (400*K^2*N^u) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKL (by positivity))
  intro r s v hrl hrh hs0 hsh hvl hvh
  have hrlT := hInv.trans hrl
  have hrhT := hrh.trans hRT.le
  have hshT := hsh.trans hRT.le
  have hvlT := hInv.trans hvl
  have hvhT := hvh.trans hRT.le
  obtain ⟨hπ,hpure,hjoint⟩ := hnative r s v hrlT hrhT hs0 hshT hvlT hvhT
  have hr0 : 0 ≤ r := (inv_pos.mpr hRpos).le.trans hrl
  refine ⟨fun a => (hπ a).trans (hcapK _), ?_, ?_⟩
  · intro h q a
    cases h with
    | true => exact (hpure q a).trans (hcapK _)
    | false =>
      have hrawPure := hraw N K d hN hK hKN hd hd1 Ω μ x hx P hP hgood
        univ 1 (by simp) ?_ r s hr0 hrh hs0 hsh q a
      · simpa using hrawPure
      · intro u t hu₀ hu₁ ht₀ ht₁ q' a'
        have hp := (hnative u t v hu₀ hu₁ ht₀ ht₁ hvlT hvhT).2.1 q' a'
        simpa only [mem_univ, and_true, mul_one] using hp
  · intro h q a z
    cases h with
    | true => exact (hjoint q a z).trans (mul_le_mul' (hcapK _) le_rfl)
    | false =>
      exact hraw N K d hN hK hKN hd hd1 Ω μ x hx P hP hgood
        {p | ⌊velocity p / N ^ (-v)⌋ = z} (π {w | ⌊w / N ^ (-v)⌋ = z})
        (measure_ne_top _ _) (fun u t hu₀ hu₁ ht₀ ht₁ q' a' =>
          (hnative u t v hu₀ hu₁ ht₀ ht₁ hvlT hvhT).2.2 q' a' z)
        r s hr0 hrh hs0 hsh q a

end

end Submission.Obl.k4_finite_affine_parent_sources.SignalUpgrade
