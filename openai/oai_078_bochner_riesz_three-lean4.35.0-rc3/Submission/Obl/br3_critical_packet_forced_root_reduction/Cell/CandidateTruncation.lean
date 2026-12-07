import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PacketCoherence
import Submission.Obl.br3_mixed_packet_decay_and_tails
import Submission.Obl.br3_packet_preliminary_rate.Cells

/-!
# From winning masses to candidate masses (paper, Section 11, "candidate masses")

At the root of a packet system (the local root of a cut), the atoms whose
transported position at a site's time is at least `T ρ₀` from the site position
contribute at most `H T^{-(k+1)}` times the coefficient energy to the site pairing
(accepted o108 `TailBound`). Hence, above a matching mass floor, a site's pairing
with a class is controlled by its pairing with the nearby candidates:
`m_O(class) ≤ 4 m_O(candidates)`.
-/

open MeasureTheory
open scoped BigOperators

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

namespace PacketSystem

open Submission.Obl.br3_packet_preliminary_rate

/-- The atoms of `F` whose transported position at the site's time is at least `T ρ₀`
from the site position. -/
noncomputable def farAtoms (S : PacketSystem) (O : Fin S.m) (F : Finset (Fin S.n)) (T : ℝ) :
    Finset (Fin S.n) :=
  F.filter (fun i => T * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - 1 / 2) • S.V i‖)

/-- **Transport tail of a far subfamily** (accepted o108 `TailBound`), for root atoms with
windows of support radius at most `4`. -/
theorem exists_far_atoms_pairing_le (B : ClassBounds) (hB : B.Valid) (k : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ S : PacketSystem, S.InClass B → 2 ≤ S.lam →
      (∀ i, ∀ v, S.η i v ≠ 0 → ‖v‖ ≤ 4) →
      ∀ (O : Fin S.m) (F : Finset (Fin S.n)) (T : ℝ), 2 ≤ T →
      ‖S.pairing O (S.superpos (farAtoms S O F T) S.co)‖ ≤
        H * T ^ (-((k : ℝ) + 1)) * Real.sqrt (∑ i, ‖S.co i‖ ^ 2) := by
  obtain ⟨A₀, hA₀, hA⟩ := hB.2.2.2.2.2.2
  obtain ⟨H, hH, htail⟩ := Submission.Obl.br3_mixed_packet_decay_and_tails.Tails.tail_bound
    B.a₀ A₀ B.R B.R B.M B.M B.J hB.1 hA₀ hB.2.2.2.2.1 k
  refine ⟨H, hH, ?_⟩
  intro S hS hlam h4 O F T hT
  obtain ⟨hε, hε1, hlam1, hHlo, hHhi, htlo, htHP, hPhase, hcols, hseps, hη, hcolt, hsept, hψ⟩ :=
    hS
  have hS' : S.InClass B := ⟨hε, hε1, hlam1, hHlo, hHhi, htlo, htHP, hPhase, hcols, hseps,
    hη, hcolt, hsept, hψ⟩
  let col : Fin S.n → Fin B.J := fun i => ⟨S.col i, hcols i⟩
  have ht0 : 0 ≤ S.t := (hB.2.1.trans_le htlo).le
  have hsite := hψ O
  have h := htail S.lam hlam B.a₁ S.σ S.ζ S.Φ hPhase.1 (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.phaseClass_mixed hPhase hA) S.ρ0 rfl
    S.n S.V S.X S.η S.co col
    (fun i j hij hc => hseps i j hij (congrArg Fin.val hc))
    (fun i => ⟨(hη i).1, (hη i).2.1, (hη i).2.2.1, h4 i, (hη i).2.2.2.2⟩)
    (S.c O) S.ρt (S.W O) (S.Y O) (S.ψ O) hsite.1 (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_le_rhot hS' ht0) (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_le_one hS')
    hsite.2.1 hsite.2.2.1 ⟨hsite.2.2.2.1, hsite.2.2.2.2.1, hsite.2.2.2.2.2⟩ F T hT
  convert h using 2
  unfold farAtoms
  simp only [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.superpos, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.atom]
  simp only [Submission.Obl.br3_mixed_packet_decay_and_tails.test,
    Submission.Obl.br3_mixed_packet_decay_and_tails.atom]

/-- Pairings are additive over disjoint candidate splits. -/
theorem pairing_superpos_sdiff {B : ClassBounds} {S : PacketSystem} (hS : S.InClass B)
    (O : Fin S.m) (F Cand : Finset (Fin S.n)) (hsub : Cand ⊆ F) :
    S.pairing O (S.superpos F S.co) =
      S.pairing O (S.superpos Cand S.co) + S.pairing O (S.superpos (F \ Cand) S.co) := by
  classical
  have hint : ∀ U : Finset (Fin S.n), ∀ i ∈ U, Integrable (fun v =>
      Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
        S.ψ O (S.ρt⁻¹ • (v - S.W O)) * S.atom i v) :=
    fun U i _ => Submission.Obl.br3_packet_preliminary_rate.PacketSystem.integrable_test_atom hS O i
  rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing_superpos O _ _ (hint _),
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing_superpos O _ _ (hint _),
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing_superpos O _ _ (hint _)]
  exact (Finset.sum_sdiff (f := fun i => S.co i * S.pairing O (S.atom i)) hsub).symm.trans
    (add_comm _ _)

/-- Atoms of `F \ Cand` are either far in transported position or have disjoint velocity
support; then the non-candidate pairing is the far pairing. -/
theorem pairing_noncandidates_eq_far {B : ClassBounds} {S : PacketSystem} (hS : S.InClass B)
    (O : Fin S.m) (F Cand : Finset (Fin S.n)) (T : ℝ)
    (hrest : ∀ i ∈ F, i ∉ Cand →
      T * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - 1 / 2) • S.V i‖ ∨
        B.R * (S.ρ0 + S.ρt) < ‖S.W O - S.V i‖) :
    S.pairing O (S.superpos (F \ Cand) S.co) =
      S.pairing O (S.superpos (farAtoms S O (F \ Cand) T) S.co) := by
  classical
  have hint : ∀ U : Finset (Fin S.n), ∀ i ∈ U, Integrable (fun v =>
      Complex.exp (Complex.I * ((S.lam * S.Φ (S.c O) (S.Y O) v : ℝ) : ℂ)) *
        S.ψ O (S.ρt⁻¹ • (v - S.W O)) * S.atom i v) :=
    fun U i _ => Submission.Obl.br3_packet_preliminary_rate.PacketSystem.integrable_test_atom hS O i
  rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing_superpos O _ _ (hint _),
    Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing_superpos O _ _ (hint _)]
  have hfar : farAtoms S O (F \ Cand) T ⊆ F \ Cand := Finset.filter_subset _ _
  rw [← Finset.sum_sdiff (f := fun i => S.co i * S.pairing O (S.atom i)) hfar]
  have hzero : ∑ i ∈ (F \ Cand) \ farAtoms S O (F \ Cand) T,
      S.co i * S.pairing O (S.atom i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨hiFC, hinotfar⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hiF, hiC⟩ := Finset.mem_sdiff.mp hiFC
    rcases hrest i hiF hiC with hpos | hvel
    · exact absurd (Finset.mem_filter.mpr ⟨hiFC, hpos⟩) hinotfar
    · have hρ0 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
      have hρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
      have hψ := (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).2.2.2.2.1
      have hη := (hS.2.2.2.2.2.2.2.2.2.2.1 i).2.2.2.1
      rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing_atom_eq_zero
        O i hρ0 hρt hψ hη hvel, mul_zero]
  rw [hzero, zero_add]

/-- **Candidate truncation.** Above a floor of twice the far-atom tail, the pairing of a
site with a class is at most twice its pairing with the candidates. -/
theorem class_mass_le_four_candidates {B : ClassBounds} {S : PacketSystem} (hS : S.InClass B)
    (O : Fin S.m) (F Cand : Finset (Fin S.n)) (T τ : ℝ) (hsub : Cand ⊆ F)
    (hrest : ∀ i ∈ F, i ∉ Cand →
      T * S.ρ0 ≤ ‖S.Y O - S.X i - (S.c O - 1 / 2) • S.V i‖ ∨
        B.R * (S.ρ0 + S.ρt) < ‖S.W O - S.V i‖)
    (htail : ‖S.pairing O (S.superpos (farAtoms S O (F \ Cand) T) S.co)‖ ≤ τ)
    (hfloor : 2 * τ ≤ ‖S.pairing O (S.superpos F S.co)‖) :
    ‖S.pairing O (S.superpos F S.co)‖ ^ 2 ≤ 4 * ‖S.pairing O (S.superpos Cand S.co)‖ ^ 2 := by
  have hsplit := pairing_superpos_sdiff hS O F Cand hsub
  rw [pairing_noncandidates_eq_far hS O F Cand T hrest] at hsplit
  have htri : ‖S.pairing O (S.superpos F S.co)‖ ≤
      ‖S.pairing O (S.superpos Cand S.co)‖ + τ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hle : ‖S.pairing O (S.superpos F S.co)‖ ≤ 2 * ‖S.pairing O (S.superpos Cand S.co)‖ := by
    linarith
  have h0 := norm_nonneg (S.pairing O (S.superpos F S.co))
  nlinarith

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
