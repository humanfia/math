import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.FineStrips
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.FiberMass

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped BigOperators Classical
open Submission.Lib.BR3PacketPreparation
open Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem

/-- The literal local strip candidates with the full fine-position-strip
mass bound. The long tangent direction is summed by moving coherence,
retaining the full strip gain in the repayment inequality. -/
theorem exists_local_strip_fiber_bounds (hH : MovingCoherence) (B : ClassBounds) (hB : B.Valid)
    (R' : ℝ) (hR' : B.R ≤ R') (hR'0 : 0 ≤ R') :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (frames : (Fin 4 → ℤ) → E2 →ₗᵢ[ℝ] E2) (origin : (Fin 4 → ℤ) → ℝ)
        (posOrigin : Query → Fin 2 → ℝ)
        (j : Fin 16) (off : Fin 4 → ℝ) (F₀ : Finset (Fin S.n)) (a b : ℕ) (T₀ m : ℝ),
      0 ≤ m → T₀ * S.ρ0 ≤ S.ρt → (∀ i ∈ F₀, ‖S.co i‖ ^ 2 ≤ m) →
      let width := 64 * ((2 * R' + 1) * S.ρt)
      let fine := fineBin S (atomCell S width j off) frames origin
      let F := FiberSubdivision.subclass 2 F₀ (atomCell S width j off) fine a b
      let cand := candidates S width j off ((T₀ + 2 * R' + 1) * S.ρ0) F
      let mc := fun O => ‖S.pairing O (S.superpos (cand (query S width j off O)) S.co)‖ ^ 2
      (∀ q, (∑ O ∈ Finset.univ.filter (fun O => query S width j off O = q), mc O) ≤
        C * ((cand q).card : ℝ) * m) ∧
      (∀ z, (∑ O ∈ Finset.univ.filter
          (fun O => fineStripKey S width j off frames posOrigin O = z), mc O) ≤
        C * (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) * ((cand z.1).card : ℝ) * m) ∧
      (∀ O, Buffered S width j off O →
        ∀ i ∈ F, i ∉ cand (query S width j off O) →
          T₀ * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - 1 / 2) • S.V i‖ ∨
            B.R * (S.ρ0 + S.ρt) < ‖S.W O - S.V i‖) := by
  obtain ⟨C, hC, hmass⟩ := exists_prepared_strip_fiber_mass_bounds hH B hB
    (64 * (2 * R' + 1)) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro S hS frames origin posOrigin j off F₀ a b T₀ m hm hTρ hco
  dsimp only
  let width := 64 * ((2 * R' + 1) * S.ρt)
  have hw : 0 < width := by
    have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
    dsimp only [width]
    positivity
  let fine := fineBin S (atomCell S width j off) frames origin
  let F := FiberSubdivision.subclass 2 F₀ (atomCell S width j off) fine a b
  let cand := candidates S width j off ((T₀ + 2 * R' + 1) * S.ρ0) F
  have hmass' := hmass S hS (Fin 4 → ℤ) (atomCell S width j off) frames origin F₀ a b
    Query (query S width j off) (fun q => q.1) cand (fun q => cellPatch width j off q.1)
    (fun q => q.2.1) m hm hco
    (fun q i hi => by
      obtain ⟨hiF, hip, -⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hiF, hip⟩)
    (fun O => ⟨rfl, by
      have hh := norm_W_sub_cellPatch_le S hw j off O
      change ‖S.W O - cellPatch width j off (siteCell S width j off O)‖ ≤ _
      exact hh.trans_eq (by dsimp only [width]; ring)⟩)
    (fun q i hi => by
      have hip := (Finset.mem_filter.mp hi).2.1
      have hh := norm_V_sub_cellPatch_le S hw j off i
      rw [hip] at hh
      exact hh.trans_eq (by dsimp only [width]; ring))
    FineStripKey (fineStripKey S width j off frames posOrigin) Prod.fst
    (fineStripCenter S frames posOrigin) (fun _ => rfl)
    (fineStripKey_inRect hS width j off frames posOrigin)
  refine ⟨hmass'.1, hmass'.2, ?_⟩
  intro O hbuf
  exact noncandidate_far_or_separated hS j off O F hbuf hR' hR'0
    (le_of_eq rfl)
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot hS
      ((hB.2.1.trans_le hS.2.2.2.2.2.1).le)) hTρ

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
