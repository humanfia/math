import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.Averaging
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.ListEntropy
import Submission.Obl.br3_packet_preliminary_rate.TableBridge
import Submission.Obl.br3_packet_preliminary_rate.Systems

/-!
# Local scores averaged over a label are a joint score

If a finite law `p` disintegrates over a label `J` into conditional laws `laws j`, then

  `H(J) + Σ_j P(J = j) · score_j = H(J, O) + ½ H((J, O) | (J, D)) + (3/2) 𝔼 log m + (ℓ/2) 𝔼 w`,

where `score_j` is the frozen score of the table of the `j`-th local site `O` and local
aperture label `D` under `laws j`, and on the right the local sites and labels of all
`j` are encoded in common finite types `Fin M`, `Fin ML`. This converts the composition
bound (original score `≤ H(J) + Σ_j P(J = j) score_j +` costs) into the saturation input of
`iso_cut_repayment`.
-/

open MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

section Helpers

variable {Ω S T U : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
  [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]

/-- Entropies under a finite table depend only on the values at positive samples. -/
theorem entropy_congr_support (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (X X' : Ω → S) (hX : ∀ ω, 0 < p ω → X ω = X' ω) :
    entropy (tableMeasure p) X = entropy (tableMeasure p) X' := by
  rw [entropy_table_expectation p hp hsum, entropy_table_expectation p hp hsum]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  rcases (hp ω).eq_or_lt with h0 | hω
  · simp [← h0]
  · rw [fiberMass_congr_support p hp X X' hX hω]

/-- Conditioning on a constant does nothing. -/
theorem conditional_unit (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (X : Ω → S) : conditional (tableMeasure p) X (fun _ => ()) = entropy (tableMeasure p) X := by
  unfold conditional
  have h1 : entropy (tableMeasure p) (fun ω => (X ω, ())) = entropy (tableMeasure p) X :=
    entropy_comp_injective (tableMeasure p) Measurable.of_discrete (fun s : S => (s, ()))
      (fun a b h => (Prod.mk.inj h).1)
  have h2 : entropy (tableMeasure p) (fun _ : Ω => ()) = 0 := by
    rw [entropy_table p hp hsum]
    simp [hsum]
  rw [h1, h2, sub_zero]

omit [Fintype U] in
/-- Injective relabelings of the target preserve conditional entropy. -/
theorem conditional_comp_injective_left (μ : Measure Ω) (X : Ω → S) (Y : Ω → T)
    (f : S → U) (hf : Function.Injective f) :
    conditional μ (f ∘ X) Y = conditional μ X Y := by
  unfold conditional
  have h := entropy_comp_injective μ (Measurable.of_discrete : Measurable (fun ω => (X ω, Y ω)))
    (fun q : S × T => (f q.1, q.2)) (by
      intro a b hab
      have hh := Prod.mk.inj hab
      exact Prod.ext (hf hh.1) hh.2)
  exact congrArg (fun x => x - entropy μ Y) h

end Helpers

variable {Ω Jt : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype Jt] [DecidableEq Jt] [MeasurableSpace Jt] [MeasurableSingletonClass Jt]

/-- **Averaged local scores are a joint score.** -/
theorem local_scores_eq_joint (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (J : Ω → Jt) (laws : Jt → Ω → ℝ) (hlaws : ∀ j ω, 0 ≤ laws j ω)
    (hlawsum : ∀ j, ∑ ω, laws j ω = 1)
    (hjoint : ∀ ω j, (if J ω = j then p ω else 0) = fiberMass p J j * laws j ω)
    {m L : Jt → ℕ} (site : ∀ j, Ω → Fin (m j)) (label : ∀ j, Ω → Fin (L j))
    (mass : ∀ j, Fin (m j) → ℝ) (w : ∀ j, Fin (L j) → ℝ) (ℓ : ℝ) {M ML : ℕ}
    (hM : ∀ j, m j ≤ M) (hML : ∀ j, L j ≤ ML) :
    entropy (tableMeasure p) J + ∑ j, fiberMass p J j *
        Submission.Obl.br3_packet_preliminary_rate.frozenScore
          (Submission.Lib.BR3Homogenization.FiniteObservations.table (laws j) (site j) (label j))
          (mass j) (w j) ℓ =
      entropy (tableMeasure p) (fun ω => (J ω, Fin.castLE (hM (J ω)) (site (J ω) ω))) +
        (1 / 2 : ℝ) * conditional (tableMeasure p)
          (fun ω => (J ω, Fin.castLE (hM (J ω)) (site (J ω) ω)))
          (fun ω => (J ω, Fin.castLE (hML (J ω)) (label (J ω) ω))) +
        (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mass (J ω) (site (J ω) ω)) +
        (ℓ / 2) * ∑ ω, p ω * w (J ω) (label (J ω) ω) := by
  classical
  have hμ := tableMeasure_probability p hp hsum
  set S' : Ω → Fin M := fun ω => Fin.castLE (hM (J ω)) (site (J ω) ω) with hS'
  set L' : Ω → Fin ML := fun ω => Fin.castLE (hML (J ω)) (label (J ω) ω) with hL'
  -- on the fiber `J = j` the encoded labels are the local ones
  have hSj : ∀ j ω, J ω = j → S' ω = Fin.castLE (hM j) (site j ω) := by
    intro j ω h; subst h; rfl
  have hLj : ∀ j ω, J ω = j → L' ω = Fin.castLE (hML j) (label j ω) := by
    intro j ω h; subst h; rfl
  -- the conditional laws on fibers of positive mass
  have hcond : ∀ j, 0 < fiberMass p J j → condTable p J j = laws j := by
    intro j hj
    funext ω
    have h := hjoint ω j
    unfold condTable
    split_ifs at h ⊢ with hJ
    · rw [h]; field_simp
    · have : fiberMass p J j * laws j ω = 0 := h.symm
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hj.ne'
      · exact h0.symm
  have hsupp : ∀ j, 0 < fiberMass p J j → ∀ ω, 0 < laws j ω → J ω = j := by
    intro j hj ω hω
    by_contra hJ
    have h := hjoint ω j
    rw [if_neg hJ] at h
    have : fiberMass p J j * laws j ω = 0 := h.symm
    rcases mul_eq_zero.mp this with h0 | h0
    · exact hj.ne' h0
    · exact hω.ne' h0
  -- expectations
  have hexp : ∀ f : Jt → Ω → ℝ, ∑ j, fiberMass p J j * ∑ ω, laws j ω * f j ω =
      ∑ ω, p ω * f (J ω) ω := by
    intro f
    have h1 : ∀ j, fiberMass p J j * ∑ ω, laws j ω * f j ω =
        ∑ ω, (if J ω = j then p ω else 0) * f j ω := by
      intro j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      rw [hjoint ω j]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.sum_eq_single (J ω)]
    · rw [if_pos rfl]
    · intro j _ hj
      rw [if_neg (Ne.symm hj), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- the site entropy
  have hent_j : ∀ j, fiberMass p J j * entropy (tableMeasure (condTable p J j)) S' =
      fiberMass p J j * entropy (tableMeasure (laws j)) (site j) := by
    intro j
    rcases (fiberMass_nonneg' p hp J j).eq_or_lt with h0 | hj
    · rw [← h0, zero_mul, zero_mul]
    · rw [hcond j hj]
      congr 1
      rw [entropy_congr_support (laws j) (hlaws j) (hlawsum j) S'
        ((Fin.castLE (hM j)) ∘ site j) (fun ω hω => hSj j ω (hsupp j hj ω hω))]
      exact entropy_comp_injective _ Measurable.of_discrete _ (Fin.castLE_injective (hM j))
  have hA : entropy (tableMeasure p) (fun ω => (J ω, S' ω)) =
      entropy (tableMeasure p) J + ∑ j, fiberMass p J j * entropy (tableMeasure (laws j)) (site j) := by
    rw [entropy_swap (tableMeasure p) Measurable.of_discrete Measurable.of_discrete]
    have hc : conditional (tableMeasure p) S' J =
        ∑ j, fiberMass p J j * entropy (tableMeasure (condTable p J j)) S' := by
      rw [← conditional_comp_injective (tableMeasure p) Measurable.of_discrete Measurable.of_discrete
        (fun j : Jt => ((), j)) (fun a b h => (Prod.mk.inj h).2)]
      have := conditional_pair_eq_sum_condTable p hp hsum J S' (fun _ => ())
      refine this.trans ?_
      apply Finset.sum_congr rfl
      intro j _
      rcases (fiberMass_nonneg' p hp J j).eq_or_lt with h0 | hj
      · rw [← h0, zero_mul, zero_mul]
      · rw [conditional_unit (condTable p J j) (condTable_nonneg p hp J j)
          (condTable_sum p J j hj) S']
    have hdef : conditional (tableMeasure p) S' J =
        entropy (tableMeasure p) (fun ω => (S' ω, J ω)) - entropy (tableMeasure p) J := rfl
    rw [← Finset.sum_congr rfl (fun j _ => hent_j j), ← hc, hdef]
    ring
  -- the conditional term
  have hC : conditional (tableMeasure p) (fun ω => (J ω, S' ω)) (fun ω => (J ω, L' ω)) =
      ∑ j, fiberMass p J j * conditional (tableMeasure (laws j)) (site j) (label j) := by
    have h1 : conditional (tableMeasure p) (fun ω => (J ω, S' ω)) (fun ω => (J ω, L' ω)) =
        conditional (tableMeasure p) S' (fun ω => (L' ω, J ω)) := by
      unfold conditional
      have e1 : entropy (tableMeasure p) (fun ω => ((J ω, S' ω), (J ω, L' ω))) =
          entropy (tableMeasure p) (fun ω => (S' ω, (L' ω, J ω))) :=
        entropy_eq_of_maps (tableMeasure p) Measurable.of_discrete Measurable.of_discrete
          (fun x => (x.1.2, (x.2.2, x.1.1))) (fun y => ((y.2.2, y.1), (y.2.2, y.2.1)))
          (fun _ => rfl) (fun _ => rfl)
      have e2 : entropy (tableMeasure p) (fun ω => (J ω, L' ω)) =
          entropy (tableMeasure p) (fun ω => (L' ω, J ω)) :=
        entropy_swap (tableMeasure p) Measurable.of_discrete Measurable.of_discrete
      rw [e1, e2]
    rw [h1, conditional_pair_eq_sum_condTable p hp hsum J S' L']
    apply Finset.sum_congr rfl
    intro j _
    rcases (fiberMass_nonneg' p hp J j).eq_or_lt with h0 | hj
    · rw [← h0, zero_mul, zero_mul]
    · rw [hcond j hj]
      congr 1
      rw [conditional_congr_support (laws j) (hlaws j) (hlawsum j) S'
        ((Fin.castLE (hM j)) ∘ site j) L' ((Fin.castLE (hML j)) ∘ label j)
        (fun ω hω => hSj j ω (hsupp j hj ω hω)) (fun ω hω => hLj j ω (hsupp j hj ω hω))]
      rw [conditional_comp_injective (tableMeasure (laws j)) Measurable.of_discrete
        Measurable.of_discrete _ (Fin.castLE_injective (hML j))]
      exact conditional_comp_injective_left _ _ _ _ (Fin.castLE_injective (hM j))
  -- each local score in entropy form
  have hscore : ∀ j, Submission.Obl.br3_packet_preliminary_rate.frozenScore
      (Submission.Lib.BR3Homogenization.FiniteObservations.table (laws j) (site j) (label j))
      (mass j) (w j) ℓ =
        entropy (tableMeasure (laws j)) (site j) +
          (1 / 2 : ℝ) * conditional (tableMeasure (laws j)) (site j) (label j) +
          (3 / 2 : ℝ) * (∑ ω, laws j ω * Real.log (mass j (site j ω))) +
          (ℓ / 2) * (∑ ω, laws j ω * w j (label j ω)) :=
    fun j => Submission.Obl.br3_packet_preliminary_rate.frozenScore_jointTable (laws j) (hlaws j)
      (hlawsum j) (site j) (label j) (mass j) (w j) ℓ
  simp_rw [hscore]
  have hsplit : ∀ j, fiberMass p J j * (entropy (tableMeasure (laws j)) (site j) +
        (1 / 2 : ℝ) * conditional (tableMeasure (laws j)) (site j) (label j) +
        (3 / 2 : ℝ) * (∑ ω, laws j ω * Real.log (mass j (site j ω))) +
        (ℓ / 2) * (∑ ω, laws j ω * w j (label j ω))) =
      fiberMass p J j * entropy (tableMeasure (laws j)) (site j) +
        (1 / 2 : ℝ) * (fiberMass p J j * conditional (tableMeasure (laws j)) (site j) (label j)) +
        (3 / 2 : ℝ) * (fiberMass p J j * ∑ ω, laws j ω * Real.log (mass j (site j ω))) +
        (ℓ / 2) * (fiberMass p J j * ∑ ω, laws j ω * w j (label j ω)) := fun j => by ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    hexp (fun j ω => Real.log (mass j (site j ω))), hexp (fun j ω => w j (label j ω)), ← hC]
  have hA' := hA
  rw [hA']
  ring

/-- **Averaged packet scores are a joint score**, for local packet systems `Sj j` with
local sites and aperture labels (the shape of `CurrentWinnerData.score_bound`). The encoded
mass function `massEnc` agrees with the local masses on the encoded sites. -/
theorem local_scoreNat_eq_joint (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (J : Ω → Jt) (laws : Jt → Ω → ℝ) (hlaws : ∀ j ω, 0 ≤ laws j ω)
    (hlawsum : ∀ j, ∑ ω, laws j ω = 1)
    (hjoint : ∀ ω j, (if J ω = j then p ω else 0) = fiberMass p J j * laws j ω)
    (Sj : Jt → Submission.Obl.br3_packet_preliminary_rate.PacketSystem) {L : Jt → ℕ}
    (site : ∀ j, Ω → Fin (Sj j).m) (label : ∀ j, Ω → Fin (L j))
    (Ap : ∀ j, Fin (L j) → Submission.Obl.br3_packet_preliminary_rate.Aperture) (γ ℓ : ℝ)
    (hℓ : ∀ j, (Sj j).ℓ = ℓ) {M ML : ℕ} (hM : ∀ j, (Sj j).m ≤ M) (hML : ∀ j, L j ≤ ML)
    (massEnc : Jt × Fin M → ℝ)
    (hmassEnc : ∀ j (O : Fin (Sj j).m), massEnc (j, Fin.castLE (hM j) O) = (Sj j).mass O) :
    entropy (tableMeasure p) J + ∑ j, fiberMass p J j *
        (Sj j).scoreNat γ
          (Submission.Lib.BR3Homogenization.FiniteObservations.table (laws j) (site j) (label j))
          (Ap j) =
      entropy (tableMeasure p) (fun ω => (J ω, Fin.castLE (hM (J ω)) (site (J ω) ω))) +
        (1 / 2 : ℝ) * conditional (tableMeasure p)
          (fun ω => (J ω, Fin.castLE (hM (J ω)) (site (J ω) ω)))
          (fun ω => (J ω, Fin.castLE (hML (J ω)) (label (J ω) ω))) +
        (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (massEnc (J ω, Fin.castLE (hM (J ω)) (site (J ω) ω))) +
        (ℓ / 2) * ∑ ω, p ω * Submission.Obl.br3_packet_preliminary_rate.apWeight γ
          (Ap (J ω) (label (J ω) ω)).b (Ap (J ω) (label (J ω) ω)).a := by
  have hsc : ∀ j, (Sj j).scoreNat γ
      (Submission.Lib.BR3Homogenization.FiniteObservations.table (laws j) (site j) (label j))
      (Ap j) = Submission.Obl.br3_packet_preliminary_rate.frozenScore
        (Submission.Lib.BR3Homogenization.FiniteObservations.table (laws j) (site j) (label j))
        (fun O => (Sj j).mass O)
        (fun a => Submission.Obl.br3_packet_preliminary_rate.apWeight γ (Ap j a).b (Ap j a).a)
        ℓ := by
    intro j
    rw [← hℓ j]
    rfl
  simp_rw [hsc]
  rw [local_scores_eq_joint p hp hsum J laws hlaws hlawsum hjoint site label
    (fun j O => (Sj j).mass O)
    (fun j a => Submission.Obl.br3_packet_preliminary_rate.apWeight γ (Ap j a).b (Ap j a).a)
    ℓ hM hML]
  simp_rw [hmassEnc]

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
