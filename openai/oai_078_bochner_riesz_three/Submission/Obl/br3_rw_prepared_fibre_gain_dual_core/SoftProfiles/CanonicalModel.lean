/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CanonicalModel.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalZoom
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.LocalEstimate

/-
The loss calculation extends accepted o162, Longitudinal/LocalEstimate.lean,
IncidenceBound.local_estimate. Its original attribution is o078/x0518,
commit8af322e04b402c7050d3c81763d9a8a11308f1e6,
Submission/Obl/br3_rw_subcritical_step/LocalEstimate.lean.
Here an actual configuration is returned, with the finest degree preserved;
no analytic incidence estimate on the local configuration is assumed.
-/
namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree

open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- A source configuration and the actual point-cell population budget
produce a normalized local model with a controlled new degree. All source
losses are chosen before the relative scales or the point cell. -/
theorem local_model_from_population {s d κ ηlocal : ℝ}
    (hκ : 0 < κ) (hηlocal : 0 < ηlocal)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2) :
    ∃ η ε D : ℝ, 0 < η ∧ 0 < ε ∧ 0 < D ∧
      ∀ δ R r : ℝ, 0 < δ → δ < D → 0 < R → R ≤ 1 →
        0 < r → r ≤ 1 → R * r = δ → R ≤ δ ^ κ →
      ∀ (P Q : Finset Plane) (T : Plane → Finset Plane) (m n μ : ℕ),
        Configuration δ η s d m P T → Q ⊆ P → Q.Nonempty →
        ∀ q : Plane, |q 0| ≤ 1 →
        (∀ x ∈ Q, |x 0 - q 0| ≤ r ∧ |x 1 - q 1| ≤ r) →
        (P.card : ℝ) ≤ δ ^ (-ε) * r ^ (-d) * Q.card →
        0 < n → 0 < μ → m = n * μ →
        (∀ x ∈ Q,
          ((T x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)).card = n) →
        (∀ x ∈ Q, ∀ a ∈ (T x).image
            (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R),
          ((T x).filter (fun l =>
            Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = a)).card = μ) →
      ∃ (Q' : Finset Plane) (n' μ' : ℕ) (V : Plane → Finset Plane),
        Q' ⊆ Q ∧ Q'.Nonempty ∧ Q.card ≤ 3600 * Q'.card ∧
        0 < n' ∧ 0 < μ' ∧ μ' ≤ μ ∧ (n : ℝ) ≤ 224 * (n' : ℝ) ∧
        (m : ℝ) ≤ 3136 * (n' : ℝ) * μ' ∧
        Configuration (3 * R / 4) ηlocal s d n' (Q'.image (localPoint r q)) V ∧
        (μ' : ℝ) * ((Q'.image (localPoint r q)).biUnion V).card ≤
          ((Q.biUnion T).card : ℝ) := by
  classical
  obtain ⟨τ, Da, hτ, hDa, hbudget⟩ :=
    exists_relative_input_loss hκ hηlocal (by norm_num : (0 : ℝ) < 129600)
  refine ⟨τ / 2, τ / 2, min Da 1, half_pos hτ, half_pos hτ,
    lt_min hDa zero_lt_one, ?_⟩
  intro δ R r hδ hδD hR hR1 hr hr1 hscale hRδ P Q T m n μ hcfg hQP hQ
    q hq hbox hpopulation hn hμ hm hdegree huniform
  have hδDa : δ < Da := hδD.trans_le (min_le_left _ _)
  have hδ1 : δ ≤ 1 :=
    (hδD.trans_le (min_le_right _ _)).le
  let CP := δ ^ (-τ) * r ^ (-d)
  let CT := δ ^ (-(τ / 2))
  have hδτ : 1 ≤ δ ^ (-τ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : -τ ≤ 0)
  have hrd : 1 ≤ r ^ (-d) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith : -d ≤ 0)
  have hCP : 1 ≤ CP := by dsimp [CP]; nlinarith
  have hCT : 1 ≤ CT := by
    dsimp [CT]
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : -(τ / 2) ≤ 0)
  have hCTτ : CT ≤ δ ^ (-τ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hbudget' := hbudget δ R hδ hδDa hR hRδ
  have hpointLoss : (3600 * CP) * (6 * r) ^ d ≤ (3 * R / 4) ^ (-ηlocal) := by
    dsimp [CP]
    rw [prefix_point_chart_constant hδ hr]
    have h6 : (6 : ℝ) ^ d ≤ 36 := by
      calc
        _ ≤ (6 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
        _ = 36 := by norm_num
    have h := mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hδ.le (-τ))
    nlinarith
  have hlineLoss : 3136 * CT * (12 : ℝ) ^ s ≤ (3 * R / 4) ^ (-ηlocal) := by
    have h12 : (12 : ℝ) ^ s ≤ 12 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 12) hs1
    have h1 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 3136 * CT)
    have h2 := mul_le_mul_of_nonneg_left hCTτ (by norm_num : (0 : ℝ) ≤ 37632)
    have hδτ0 := Real.rpow_nonneg hδ.le (-τ)
    nlinarith
  have hQnc : Nonconcentrated δ d CP Q := by
    have h := nonconcentrated_of_prefix_population hδ hr hcfg.point_nc hQP hpopulation
    simpa only [show τ / 2 + τ / 2 = τ by ring, CP] using h
  obtain ⟨Q', n', μ', V, hQ'Q, hQ', hQcard, hn', hμ', hμle, hdegree', hpop, hmodel, hlift⟩ :=
    local_configuration_with_degree hδ hR hR1 hr hr1 hscale q hq hs hd hCP hCT
      hpointLoss hlineLoss Q T n μ hQ hn hμ hbox
      (fun x hx y hy hxy => hcfg.point_sep x (hQP hx) y (hQP hy) hxy) hQnc
      (fun x hx l hl => (hcfg.line_bound x (hQP hx) l hl).1)
      (fun x hx => hcfg.incident x (hQP hx))
      (fun x hx => hcfg.line_nc x (hQP hx)) hdegree huniform
  refine ⟨Q', n', μ', V, hQ'Q, hQ', hQcard, hn', hμ', hμle, hdegree', ?_, hmodel, hlift⟩
  rw [hm, Nat.cast_mul]
  exact hpop

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree
