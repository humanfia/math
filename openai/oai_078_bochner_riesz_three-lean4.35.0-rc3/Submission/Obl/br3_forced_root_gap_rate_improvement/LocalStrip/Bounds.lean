import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.Geometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.ShiftedMass

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped BigOperators Classical
open Submission.Lib.BR3PacketPreparation
open Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem

/-- A physical normal bin with its absolute velocity origin. The frame and
origin may depend on the actual coarse cell, before numerical subdivision. -/
noncomputable def fineBin (S : PacketSystem)
    (coarse : Fin S.n → (Fin 4 → ℤ))
    (frames : (Fin 4 → ℤ) → E2 →ₗᵢ[ℝ] E2) (origin : (Fin 4 → ℤ) → ℝ)
    (i : Fin S.n) : ℤ :=
  ⌊((frames (coarse i) (S.V i)) 1 + origin (coarse i)) / S.ρ0⌋

/-- Actual local strip preparation: literal offset grids, variable predicted
frames and absolute fine bins, candidate integrals with query-dependent time
boxes, and the far-or-disjoint geometry of every omitted atom. No mass,
energy, occupied-bin or coherence estimate is supplied as a hypothesis. -/
theorem exists_local_strip_bounds (hH : MovingCoherence) (B : ClassBounds) (hB : B.Valid)
    (R' : ℝ) (hR' : B.R ≤ R') (hR'0 : 0 ≤ R') :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (frames : (Fin 4 → ℤ) → E2 →ₗᵢ[ℝ] E2) (origin : (Fin 4 → ℤ) → ℝ)
        (j : Fin 16) (off : Fin 4 → ℝ) (F₀ : Finset (Fin S.n)) (a b : ℕ) (T₀ m : ℝ),
      0 ≤ m → T₀ * S.ρ0 ≤ S.ρt → (∀ i ∈ F₀, ‖S.co i‖ ^ 2 ≤ m) →
      let width := 64 * ((2 * R' + 1) * S.ρt)
      let fine := fineBin S (atomCell S width j off) frames origin
      let F := FiberSubdivision.subclass 2 F₀ (atomCell S width j off) fine a b
      let cand := candidates S width j off ((T₀ + 2 * R' + 1) * S.ρ0) F
      let mc := fun O => ‖S.pairing O (S.superpos (cand (query S width j off O)) S.co)‖ ^ 2
      (∀ q, (∑ O ∈ Finset.univ.filter (fun O => query S width j off O = q), mc O) ≤
        C * ((cand q).card : ℝ) * m) ∧
      (∀ O, mc O ≤ C * (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) *
        ((cand (query S width j off O)).card : ℝ) * m) ∧
      (∀ O, Buffered S width j off O →
        ∀ i ∈ F, i ∉ cand (query S width j off O) →
          T₀ * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - 1 / 2) • S.V i‖ ∨
            B.R * (S.ρ0 + S.ρt) < ‖S.W O - S.V i‖) := by
  obtain ⟨C, hC, hmass⟩ := exists_shifted_query_prepared_candidate_mass_bounds hH B hB
    (64 * (2 * R' + 1)) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro S hS frames origin j off F₀ a b T₀ m hm hTρ hco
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
  refine ⟨hmass'.1, hmass'.2, ?_⟩
  intro O hbuf
  exact noncandidate_far_or_separated hS j off O F hbuf hR' hR'0
    (le_of_eq rfl)
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot hS
      ((hB.2.1.trans_le hS.2.2.2.2.2.1).le)) hTρ

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
