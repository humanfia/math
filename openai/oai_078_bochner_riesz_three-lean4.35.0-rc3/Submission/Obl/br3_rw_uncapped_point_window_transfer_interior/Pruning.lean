/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/Pruning.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.Model

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- Restricting a normalized counting bound costs exactly the retained power. -/
theorem nonconcentrated_subset_with_loss {E : Type*} [PseudoMetricSpace E]
    {ρ η ε d : ℝ} {P Q : Finset E} (hρ : 0 < ρ)
    (h : Nonconcentrated ρ d (ρ ^ (-η)) P) (hQP : Q ⊆ P)
    (hret : ρ ^ ε * (P.card : ℝ) ≤ Q.card) :
    Nonconcentrated ρ d (ρ ^ (-(η + ε))) Q := by
  classical
  have hcancel : ρ ^ (-ε) * ρ ^ ε = 1 := by
    rw [← Real.rpow_add hρ]
    simp
  have hcard : (P.card : ℝ) ≤ ρ ^ (-ε) * Q.card := by
    have hh := mul_le_mul_of_nonneg_left hret
      (Real.rpow_pos_of_pos hρ (-ε)).le
    simpa only [← mul_assoc, hcancel, one_mul] using hh
  intro z r hρr hr1
  have hrpos : 0 < r := hρ.trans_le hρr
  calc
    ((Q.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        ((P.filter (fun x => dist x z ≤ r)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hQP))
    _ ≤ ρ ^ (-η) * r ^ d * P.card := h z r hρr hr1
    _ ≤ ρ ^ (-η) * r ^ d * (ρ ^ (-ε) * Q.card) :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = ρ ^ (-(η + ε)) * r ^ d * Q.card := by
      rw [show -(η + ε) = -η + -ε by ring, Real.rpow_add hρ]
      ring

/-- Exact common-cardinality pruning retains all geometric conditions, paying
one power in each normalized ball bound. -/
theorem Cfg.prune {ρ η ε s d : ℝ} {P Q : Finset Plane} {m m' : ℕ}
    {T U : Plane → Finset Plane} (h : Cfg ρ η s d P m T)
    (hρ : 0 < ρ) (hQP : Q ⊆ P) (hQ : Q.Nonempty)
    (hret : ρ ^ ε * (P.card : ℝ) ≤ Q.card) (hm' : 0 < m')
    (hU : ∀ x ∈ Q, U x ⊆ T x ∧ (U x).card = m' ∧
      ρ ^ ε * ((T x).card : ℝ) ≤ m') :
    Cfg ρ (η + ε) s d Q m' U := by
  classical
  refine ⟨hQ, (fun x hx => h.2.1 x (hQP hx)),
    (fun x hx y hy hxy => h.2.2.1 x (hQP hx) y (hQP hy) hxy),
    nonconcentrated_subset_with_loss hρ h.2.2.2.1 hQP hret, hm', ?_⟩
  intro x hx
  obtain ⟨hsub, hcard, hmass⟩ := hU x hx
  obtain ⟨_, hbox, hsep, hnc, hinc⟩ := h.2.2.2.2.2 x (hQP hx)
  refine ⟨hcard, (fun l hl => hbox l (hsub hl)),
    (fun l hl l' hl' hne => hsep l (hsub hl) l' (hsub hl') hne), ?_,
    (fun l hl => hinc l (hsub hl))⟩
  apply nonconcentrated_subset_with_loss hρ hnc hsub
  simpa only [hcard] using hmass

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
