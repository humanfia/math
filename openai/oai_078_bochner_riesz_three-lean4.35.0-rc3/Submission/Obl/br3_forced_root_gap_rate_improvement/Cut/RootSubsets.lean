-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/RootSubsets.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.TestPartition
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.WinningScores
import Submission.Obl.br3_packet_preliminary_rate.Main

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3PacketScore

namespace PacketSystem

/-- Keep a literal subset of the root synthesis, with all physical
coordinates, observation windows and separation colors unchanged. -/
noncomputable abbrev restrictRoots (S : PacketSystem) (F : Finset (Fin S.n)) : PacketSystem :=
  { S with co := fun i => if i ∈ F then S.co i else 0 }

theorem restrictRoots_inClass {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    (F : Finset (Fin S.n)) : (restrictRoots S F).InClass B := hS

theorem restrictRoots_input (S : PacketSystem) (F : Finset (Fin S.n)) :
    (restrictRoots S F).input = fun v =>
      ∑ i ∈ F, S.co i * rootAtom S.lam S.ρ0 S.Φ (S.V i) (S.X i) (S.η i) v := by
  classical
  funext v
  change synth S.lam S.ρ0 S.Φ S.V S.X S.η (fun i => if i ∈ F then S.co i else 0) v = _
  simp [synth, rootAtom, Submission.Obl.br3_mixed_packet_decay_and_tails.atom,
    ite_mul, mul_assoc]

theorem restrictRoots_partition_pairing {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {q : ℕ} (tag : Fin S.n → Fin q) (O : Fin S.m) :
    S.pairing O S.input = ∑ j : Fin q,
      (restrictRoots S (Finset.univ.filter (fun i => tag i = j))).pairing O
        (restrictRoots S (Finset.univ.filter (fun i => tag i = j))).input := by
  classical
  let T := fun j : Fin q => restrictRoots S (Finset.univ.filter (fun i => tag i = j))
  have hsum : S.input = fun v => ∑ j : Fin q, (T j).input v := by
    funext v
    simp only [T, restrictRoots_input, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp [input, synth, rootAtom, Submission.Obl.br3_mixed_packet_decay_and_tails.atom,
      mul_assoc]
  have hsite := hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O
  change packetTest S.lam S.Φ (S.c O) S.ρt (S.W O) (S.Y O) (S.ψ O) S.input =
    ∑ j : Fin q, packetTest S.lam S.Φ (S.c O) S.ρt (S.W O) (S.Y O) (S.ψ O) (T j).input
  rw [hsum]
  have hρ : 0 < S.ρt := by
    dsimp [ρt]
    exact mul_pos (Real.rpow_pos_of_pos (by linarith [hS.2.2.1]) _)
      (Real.rpow_pos_of_pos hS.1 _)
  exact packetTest_finset_sum Finset.univ _ hS.2.2.2.2.2.2.2.1.2.1
    S.lam (S.c O) hρ
    (S.W O) (S.Y O) ⟨hsite.2.2.2.1, hsite.2.2.2.2.1, hsite.2.2.2.2.2⟩
    (fun j _ => memLp_input (restrictRoots_inClass hS _))

/-- A finite partition of the actual root coefficients has an actual
nonzero winning synthesis at every positive physical output. -/
theorem exists_winning_root_class {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {q : ℕ} (hq : 0 < q) (tag : Fin S.n → Fin q) :
    ∃ win : Fin S.m → Fin q, ∀ O, 0 < S.mass O →
      let T := restrictRoots S (Finset.univ.filter (fun i => tag i = win O))
      S.mass O ≤ 4 * (q : ℝ) ^ 2 * T.mass O ∧ 0 < T.mass O := by
  obtain ⟨win, hwin⟩ :=
    Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.exists_winning_mass_tag
      hq (fun O : Fin S.m => 0 < S.mass O)
      (fun O => S.pairing O S.input) (fun _ => 0)
      (fun O j => (restrictRoots S (Finset.univ.filter (fun i => tag i = j))).pairing O
        (restrictRoots S (Finset.univ.filter (fun i => tag i = j))).input)
      (q := 0) (by norm_num)
      (fun O _ => by simpa using restrictRoots_partition_pairing hS tag O)
      (fun O _ => by simp)
      (fun O hO => by intro hz; simpa [mass, hz] using hO)
  refine ⟨win, fun O hO => ⟨(hwin O hO).1, ?_⟩⟩
  exact sq_pos_of_pos (norm_pos_iff.mpr (hwin O hO).2)

/-- Conditioning on the winning class gives an endpoint law for that
literal synthesis. No old physical site or aperture is copied. -/
theorem endpointLaw_winning_class {S : PacketSystem} {q k : ℕ}
    (tag : Fin S.n → Fin q) (win : Fin S.m → Fin q)
    (hmass : ∀ O, 0 < S.mass O →
      0 < (restrictRoots S (Finset.univ.filter (fun i => tag i = win O))).mass O)
    (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) (hp : S.EndpointLaw p D)
    (j : Fin q) (hj : 0 < labelMass p win j) :
    (restrictRoots S (Finset.univ.filter (fun i => tag i = j))).EndpointLaw
      (condTable p win j) D := by
  have hnonneg : ∀ O l, 0 ≤ condTable p win j O l := by
    intro O l
    unfold condTable
    split_ifs
    · exact div_nonneg (hp.1 O l) hj.le
    · exact le_rfl
  refine ⟨hnonneg, ?_, ?_⟩
  · change (∑ O : Fin S.m, ∑ l : Fin k, condTable p win j O l) = 1
    apply mul_left_cancel₀ hj.ne'
    simp_rw [Finset.mul_sum, labelMass_mul_condTable hp.1]
    simp only [mul_one]
    rfl
  · intro O l hOl
    have hpos : win O = j ∧ 0 < p O l := by
      unfold condTable at hOl
      split_ifs at hOl with hw
      · exact ⟨hw, (div_pos_iff_of_pos_right hj).mp hOl⟩
      · exact (lt_irrefl _ hOl).elim
    obtain ⟨hadm, hcompat, hm⟩ := hp.2.2 O l hpos.2
    refine ⟨hadm, hcompat, ?_⟩
    have hh := hmass O hm
    rw [hpos.1] at hh
    exact hh

/-- The current law splits into the actual winning class laws. Only the
fixed class alphabet and its mass comparison are charged as errors. -/
theorem exists_winning_class_laws {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {q k : ℕ} (hq : 0 < q) (tag : Fin S.n → Fin q)
    (γ : ℝ) (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
    (hp : S.EndpointLaw p D) :
    ∃ win : Fin S.m → Fin q,
      (∀ j, 0 < labelMass p win j →
        (restrictRoots S (Finset.univ.filter (fun i => tag i = j))).EndpointLaw
          (condTable p win j) D) ∧
      S.scoreNat γ p D ≤ labelEntropy p win +
        (∑ j, labelMass p win j *
          (restrictRoots S (Finset.univ.filter (fun i => tag i = j))).scoreNat
            γ (condTable p win j) D) +
          (3 / 2 : ℝ) * Real.log (4 * (q : ℝ) ^ 2) + (1 / 2 : ℝ) * Real.log q := by
  classical
  obtain ⟨win, hwin⟩ := exists_winning_root_class hS hq tag
  let T := fun j => restrictRoots S (Finset.univ.filter (fun i => tag i = j))
  have hcp (j : Fin q) : ∀ O l, 0 ≤ condTable p win j O l := by
    intro O l
    unfold condTable
    split_ifs
    · exact div_nonneg (hp.1 O l) (labelMass_nonneg hp.1 j)
    · exact le_rfl
  have hs :=
    Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.packetScoreNat_le_winning_localizer_scores
      p win (fun (_ : Fin k) (j : Fin q) => j) (fun (_ : Fin k) (j : Fin q) => j)
      S.mass (fun j => (T j).mass) (fun l => apWeight γ (D l).b (D l).a)
      (fun _ l => apWeight γ (D l).b (D l).a) S.ℓ (4 * (q : ℝ) ^ 2) 0
      hp.1 hp.2.1 (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS).le
      (by positivity) (fun _ _ _ => rfl)
      (fun O l hOl => ⟨(hp.2.2 O l hOl).2.2, (hwin O (hp.2.2 O l hOl).2.2).1⟩)
      (fun _ _ _ => by simp)
  have hscore : packetScoreNat p S.mass (fun l => apWeight γ (D l).b (D l).a) S.ℓ =
      S.scoreNat γ p D := by
    rw [packetScoreNat_eq_frozen p hp.1]
    rfl
  have hscoreT (j : Fin q) :
      packetScoreNat (condTable p win j) (T j).mass
        (fun l => apWeight γ (D l).b (D l).a) S.ℓ =
          (T j).scoreNat γ (condTable p win j) D := by
    exact packetScoreNat_eq_frozen (condTable p win j) (hcp j)
      (fun O : Fin S.m => (T j).mass O) (fun l => apWeight γ (D l).b (D l).a) S.ℓ
  rw [hscore] at hs
  simp only [hscoreT, zero_mul, add_zero, Fintype.card_fin] at hs
  exact ⟨win, fun j hj => endpointLaw_winning_class tag win
    (fun O hO => (hwin O hO).2) p D hp j hj, hs⟩

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
