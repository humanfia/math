import Submission.Obl.k4_subcritical_endpoint_native_pairing.EndpointLevel

namespace Submission.Obl.k4_subcritical_endpoint_native_pairing.Data

open Set MeasureTheory
open Submission.Obl.k4_critical_intercept_concentration.Data

noncomputable section

variable {α : Type} [MeasurableSpace α] {cfg : Data α}

/-- Enlarge the endpoint loss while preserving every original domain, tag,
coefficient and whole-domain floor certificate. -/
def EndpointLevel.relax {k : ℕ} {s M RE ζ ε : ℝ}
    (H : cfg.EndpointLevel k s M RE ζ) (hN : 1 ≤ cfg.N k) (hζε : ζ ≤ ε) :
    cfg.EndpointLevel k s M RE ε := by
  have hNp : 0 < cfg.N k := zero_lt_one.trans_le hN
  have hpow := Real.rpow_le_rpow_of_exponent_le hN hζε
  have ha : 0 ≤ cfg.hiddenWidth k s := Real.rpow_nonneg hNp.le _
  refine {
    count := H.count
    A := H.A
    tag := H.tag
    coeff := H.coeff
    measurable := H.measurable
    disjoint := H.disjoint
    bins := H.bins
    coefficient_bound := H.coefficient_bound
    norm_bound := fun i t ht p hp q hq => (H.norm_bound i t ht p hp q hq).trans hpow
    fit := fun i l hl t ht => (H.fit i l hl t ht).trans
      (mul_le_mul_of_nonneg_right hpow ha)
    floor := ?_ }
  intro i
  have hnum : 0 ≤ cfg.parameterWidth k s ^ 2 * cfg.hiddenWidth k s ^ cfg.d :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ha _)
  exact (mul_le_mul'
    (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left hnum (Real.rpow_pos_of_pos hNp ζ) hpow))
    le_rfl).trans (H.floor i)

/-- The exact whole-block comparison requested by the frozen paired output. -/
def EndpointLevel.comparesNative {k : ℕ} {s M RE ε : ℝ}
    (H : cfg.EndpointLevel k s M RE ε) (h : Fin H.count) (i : Fin (cfg.n k s)) : Prop :=
  ∀ t ∈ I (cfg.T k s) (cfg.j k s i),
    ∀ p ∈ Icc ((H.tag h 1 : ℝ) * cfg.parameterWidth k s)
      (((H.tag h 1 : ℝ) + 1) * cfg.parameterWidth k s),
    ∀ q ∈ Icc ((H.tag h 2 : ℝ) * cfg.parameterWidth k s)
      (((H.tag h 2 : ℝ) + 1) * cfg.parameterWidth k s),
      |cfg.nativeParameter k s i ((H.tag h 0 : ℝ) * cfg.N k ^ (-M)) t p q -
        predictor (H.coeff h) t p q| ≤ cfg.N k ^ ε * cfg.hiddenWidth k s

/-- Package two endpoint levels and their retained native relations into the
frozen output, retaining the original endpoint domains and original floors. -/
theorem pairedAt_of_endpoint_levels {k : ℕ} {M RE s₀ ε : ℝ}
    (H : (r : Fin 2) → cfg.EndpointLevel k (![s₀, 3 * s₀ / 2] r) M RE ε)
    (σ : Measure (α × ℝ)) (hσ : σ ≤ cfg.ρ k)
    (hmass : ENNReal.ofReal (cfg.N k ^ (-ε)) ≤ σ univ)
    (paired : (r : Fin 2) → Fin (H r).count → Fin (cfg.n k (![s₀, 3 * s₀ / 2] r)) → Prop)
    (hcomp : ∀ r h i, paired r h i → (H r).comparesNative h i)
    (hcard : ∀ r h (j₀ : Fin (2 ^ cfg.T k (![s₀, 3 * s₀ / 2] r))),
      ({i | paired r h i ∧ cfg.j k (![s₀, 3 * s₀ / 2] r) i = j₀}.ncard : ℝ) ≤ cfg.N k ^ ε)
    (hcover : ∀ᵐ p ∂σ, ∀ r, ∃ h i,
      p.1 ∈ (H r).A h ∧ p.1 ∈ cfg.B k (![s₀, 3 * s₀ / 2] r) i ∧
      p.2 ∈ I (cfg.T k (![s₀, 3 * s₀ / 2] r)) (cfg.j k (![s₀, 3 * s₀ / 2] r) i) ∧
      paired r h i) : cfg.PairedAt k M RE s₀ ε := by
  refine ⟨σ, (fun r => (H r).count), (fun r => (H r).A), (fun r => (H r).tag),
    (fun r => (H r).coeff), paired, hσ, hmass, ?_, hcover⟩
  intro r
  refine ⟨(H r).measurable, (H r).disjoint, ?_, hcomp r, hcard r⟩
  intro h
  exact ⟨(H r).bins h, (H r).coefficient_bound h, (H r).norm_bound h,
    (H r).fit h, (H r).floor h⟩

end

end Submission.Obl.k4_subcritical_endpoint_native_pairing.Data
