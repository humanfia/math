/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CanonicalZoom.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalFibers
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Localization

/-
Strengthened from accepted o162, Longitudinal/Localization.lean,
canonical_local_configuration. The source attributes its construction to
o078/x0518, commit8af322e04b402c7050d3c81763d9a8a11308f1e6,
Submission/Obl/br3_rw_subcritical_step/Localization.lean.
The actual new degree and population are now bounded individually.
-/
namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree

open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

theorem local_configuration_with_degree {δ R r η s d CP CT : ℝ}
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
      μ' ≤ μ ∧ (n : ℝ) ≤ 224 * (n' : ℝ) ∧
      (n : ℝ) * μ ≤ 3136 * (n' : ℝ) * μ' ∧
      Configuration (3 * R / 4) η s d n' (Q.image (localPoint r q)) V ∧
      (μ' : ℝ) * ((Q.image (localPoint r q)).biUnion V).card ≤
        ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨Q, hQP, hQ, hQcard, hQsep, hQnc⟩ :=
    exists_six_separated_subset hδ (by linarith : 0 ≤ CP) P hP hPsep hPnc
  obtain ⟨n', μ', V, hn', hμ', hμle, hngain, hgain, hfibers, hlift⟩ :=
    fiber_model_with_degree hδ hR hR1 hr hr1 hscale q hq hs hCT Q T n μ hn hμ
      (fun x hx => hPbox x (hQP hx))
      (fun x hx => hTslope x (hQP hx))
      (fun x hx => hTinc x (hQP hx))
      (fun x hx => hTnc x (hQP hx))
      (fun x hx => hdegree x (hQP hx))
      (fun x hx => huniform x (hQP hx))
  refine ⟨Q, n', μ', V, hQP, hQ, hQcard, hn', hμ', hμle, hngain, hgain, ?_, ?_⟩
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


end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CanonicalDegree
