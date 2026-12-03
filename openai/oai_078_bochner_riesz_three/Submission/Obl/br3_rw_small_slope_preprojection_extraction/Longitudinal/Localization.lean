/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/Localization.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.LocalFibers
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Frozen
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.PointThinning

/-!
# Rescaled configurations with explicit losses

Point separation is repaired by a fixed thinning before the local chart.
The source point normalization and both comparisons with the new input
loss are hypotheses: no profile or suffix-length reserve is inferred by
the geometric construction.
-/

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)

/-- Construct an exact configuration at the relative scale, preserving
the original fiber multiplicity and recording both local loss budgets. -/
theorem canonical_local_configuration {δ R r η s d CP CT : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hR1 : R ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hscale : R * r = δ) (q : Plane) (hq : |q 0| ≤ 1)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hCP : 1 ≤ CP) (hCT : 1 ≤ CT)
    (hpointLoss : (3600 * CP) * (6 * r) ^ d ≤ (3 * R / 4) ^ (-η))
    (hlineLoss : 3136 * CT * (12 : ℝ) ^ s ≤ (3 * R / 4) ^ (-η))
    (P : Finset Plane) (T : Plane → Finset Plane) (n μ : ℕ)
    (hP : P.Nonempty) (hn : 0 < n) (hμ : 0 < μ)
    (hPbox : ∀ x ∈ P, |x 0 - q 0| ≤ r ∧ |x 1 - q 1| ≤ r)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y)
    (hPnc : Nonconcentrated δ d CP P)
    (hTslope : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (hTinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ δ)
    (hTnc : ∀ x ∈ P, Nonconcentrated δ s CT (T x))
    (hdegree : ∀ x ∈ P,
      ((T x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)).card = n)
    (huniform : ∀ x ∈ P, ∀ a ∈ (T x).image (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R),
      ((T x).filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = a)).card = μ) :
    ∃ (Q : Finset Plane) (n' μ' : ℕ) (V : Plane → Finset Plane),
      Q ⊆ P ∧ Q.Nonempty ∧ P.card ≤ 3600 * Q.card ∧ 0 < n' ∧ 0 < μ' ∧
      (n : ℝ) * μ ≤ 3136 * (n' : ℝ) * μ' ∧
      Configuration (3 * R / 4) η s d n' (Q.image (localPoint r q)) V ∧
      (μ' : ℝ) * ((Q.image (localPoint r q)).biUnion V).card ≤
        ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨Q, hQP, hQ, hQcard, hQsep, hQnc⟩ :=
    exists_six_separated_subset hδ (by linarith : 0 ≤ CP) P hP hPsep hPnc
  obtain ⟨n', μ', V, hn', hμ', hgain, hfibers, hlift⟩ :=
    canonical_fiber_model hδ hR hR1 hr hr1 hscale q hq hs hCT Q T n μ hn hμ
      (fun x hx => hPbox x (hQP hx))
      (fun x hx => hTslope x (hQP hx))
      (fun x hx => hTinc x (hQP hx))
      (fun x hx => hTnc x (hQP hx))
      (fun x hx => hdegree x (hQP hx))
      (fun x hx => huniform x (hQP hx))
  refine ⟨Q, n', μ', V, hQP, hQ, hQcard, hn', hμ', hgain, ?_, ?_⟩
  · have hpoint := localPoint_nonconcentrated hδ hR hr hscale hd
      (by linarith : 1 ≤ 3600 * CP) Q q hQnc
    apply Configuration.of_frozen (hQ.image (localPoint r q)) ?_ ?_
      (hpoint.mono_constant (by positivity) hpointLoss) ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hb := localPoint_bound hr (hPbox x (hQP hx)).1 (hPbox x (hQP hx)).2
      exact ⟨hb.1.trans (by norm_num), hb.2.trans (by norm_num)⟩
    · intro y hy z hz hyz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hz
      have hxx : x ≠ x' := fun hh => hyz (by rw [hh])
      have hsep := localPoint_separated (q := q) hr hscale (hQsep x hx x' hx' hxx)
      linarith
    · intro y hy
      obtain ⟨hcard, hbox, hsep, hnc, hinc⟩ := hfibers y hy
      exact ⟨hcard, hbox, hsep, hnc.mono_constant (by positivity) hlineLoss, hinc⟩
  · refine hlift.trans ?_
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro L hL
    obtain ⟨x, hx, hLx⟩ := Finset.mem_biUnion.mp hL
    exact Finset.mem_biUnion.mpr ⟨x, hQP hx, hLx⟩

/-- A linear incidence estimate on a local model lifts with the original
fiber size. Its cell population does not cost an exponent. -/
theorem local_union_bound_of_configuration {ρ η s d L : ℝ}
    (hG : ScaleEstimate ρ η s d (fun m => L * m)) (hL : 0 ≤ L)
    (P Q : Finset Plane) (T V : Plane → Finset Plane) (n μ n' μ' : ℕ)
    (hn' : 0 < n') (_hμ' : 0 < μ')
    (hcfg : Configuration ρ η s d n' Q V)
    (hpopulation : (n : ℝ) * μ ≤ 3136 * (n' : ℝ) * μ')
    (hlift : (μ' : ℝ) * (Q.biUnion V).card ≤ ((P.biUnion T).card : ℝ)) :
    (L / 3136) * (n : ℝ) * μ ≤ ((P.biUnion T).card : ℝ) := by
  classical
  have hbound := hG Q hcfg.nonempty hcfg.point_bound hcfg.point_sep hcfg.point_nc
    n' V hn' hcfg.frozen_fibers
  have hscaled := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg μ')
  have hpop := mul_le_mul_of_nonneg_left hpopulation
    (by positivity : 0 ≤ L / 3136)
  nlinarith

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
