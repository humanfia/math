/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474 at
fd04017411dc5f58ce61301d7df7fe9144bcb9ab, files
Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/ScoreRefinement.lean,
.../ScoreAmbiguity.lean and .../WinningScores.lean (generic finite-table score lemmas).
ScoreRefinement.lean there says: "Adapted from this LOT tree, o084, session x0308, branch
x0308 at 449941407bfa856d87b27f81b0263c1cc300be81. Source:
Submission/Obl/br3_gevrey_unit_population_moment/Packet/ScoreRefinement.lean".
Only the namespace and the imports were changed; the PacketSystem-specific bridge at the
end of ScoreRefinement.lean is restated for the accepted o110 model.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Model
import Submission.Lib.BR3Transport
import Submission.Lib.BR3PacketScore.ScoreSplit
import Submission.Lib.BR3PacketScore.FrozenScore
import Submission.Lib.BR3PacketScore.Winner
import Submission.Lib.BR3PacketScore.LabelSplit

/-! Generic finite-table score lemmas used by the root cut: the exact cost of a
deterministic aperture tag, the localizer split with a relative aperture code, and
the winner mass comparison. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut

open scoped BigOperators


noncomputable def tablePacketScore {I D : Type*} [Fintype I] [Fintype D]
    (p : I → D → ℝ) (mass : I → ℝ) (wt : D → ℝ) (ell : ℝ) : ℝ :=
  (∑ i, Real.negMulLog (∑ j, p i j)) +
    (1 / 2 : ℝ) * (∑ i, ∑ j, p i j * Real.log ((∑ l, p l j) / p i j)) +
    (3 / 2 : ℝ) * (∑ i, ∑ j, p i j * Real.log (mass i)) +
    (ell / 2) * (∑ i, ∑ j, p i j * wt j)

theorem tablePacketScore_eq_information {I D : Type*} [Fintype I] [Fintype D]
    (p : I → D → ℝ) (mass : I → ℝ) (wt : D → ℝ) (ell : ℝ)
    (hp : ∀ i j, 0 ≤ p i j) :
    tablePacketScore p mass wt ell =
      (3 / 2 : ℝ) * Submission.Lib.BR3Transport.massEntropy (fun i => ∑ j, p i j) -
      (1 / 2 : ℝ) * Submission.Lib.BR3Transport.tableInformation p +
      (3 / 2 : ℝ) * (∑ i, ∑ j, p i j * Real.log (mass i)) +
      (ell / 2) * (∑ i, ∑ j, p i j * wt j) := by
  have hcond : (∑ i, ∑ j, p i j * Real.log ((∑ l, p l j) / p i j)) +
      Submission.Lib.BR3Transport.tableInformation p =
      Submission.Lib.BR3Transport.massEntropy (fun i => ∑ j, p i j) := by
    rw [Submission.Lib.BR3Transport.tableInformation_eq_sum p hp,
      ← Finset.sum_add_distrib]
    calc
      _ = ∑ i, ∑ j, -(p i j * Real.log (∑ k, p i k)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hz : p i j = 0
        · simp [hz]
        · have hij : 0 < p i j := lt_of_le_of_ne (hp i j) (Ne.symm hz)
          have hr : 0 < ∑ k, p i k := hij.trans_le
            (Finset.single_le_sum (fun k _ => hp i k) (Finset.mem_univ j))
          have hc : 0 < ∑ l, p l j := hij.trans_le
            (Finset.single_le_sum (fun l _ => hp l j) (Finset.mem_univ i))
          rw [Real.log_div hc.ne' hz, Real.log_div hz (mul_ne_zero hr.ne' hc.ne'),
            Real.log_mul hr.ne' hc.ne']
          ring
      _ = _ := by
        simp only [Finset.sum_neg_distrib, ← Finset.sum_mul,
          Submission.Lib.BR3Transport.massEntropy, Real.negMulLog, neg_mul]
  unfold tablePacketScore Submission.Lib.BR3Transport.massEntropy at *
  linarith

/-- A deterministic refinement of aperture labels loses at most half the
tag entropy. No positivity of observation masses is required at unused rows. -/
theorem tablePacketScore_le_refineTable {I D K : Type*}
    [Fintype I] [Fintype D] [Fintype K] [DecidableEq K]
    (p : I → D → ℝ) (tag : I → D → K) (mass : I → ℝ) (wt : D → ℝ) (ell : ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : (∑ i, ∑ j, p i j) = 1) :
    tablePacketScore p mass wt ell ≤
      tablePacketScore (Submission.Lib.BR3Transport.refineTable p tag) mass
        (fun jk => wt jk.1) ell + (1 / 2 : ℝ) * Real.log (Fintype.card K) := by
  classical
  have hp' := Submission.Lib.BR3Transport.refineTable_nonneg p tag hp
  have hinfo := Submission.Lib.BR3Transport.tableInformation_refineTable_le p tag hp
  rw [hsum, one_mul] at hinfo
  rw [tablePacketScore_eq_information p mass wt ell hp,
    tablePacketScore_eq_information _ mass _ ell hp']
  have hrow : (fun i => ∑ jk, Submission.Lib.BR3Transport.refineTable p tag i jk) =
      fun i => ∑ j, p i j := by
    funext i
    exact Submission.Lib.BR3Transport.sum_refineTable_row p tag i
  have hmass : (∑ i, ∑ jk, Submission.Lib.BR3Transport.refineTable p tag i jk *
      Real.log (mass i)) = ∑ i, ∑ j, p i j * Real.log (mass i) := by
    simp_rw [← Finset.sum_mul, Submission.Lib.BR3Transport.sum_refineTable_row]
  have hwt : (∑ i, ∑ jk, Submission.Lib.BR3Transport.refineTable p tag i jk * wt jk.1) =
      ∑ i, ∑ j, p i j * wt j := by
    simp [Submission.Lib.BR3Transport.refineTable, Fintype.sum_prod_type,
      ite_mul]
  rw [hrow, hmass, hwt]
  linarith

/-- Relabeling the finite aperture alphabet preserves the literal score. -/
theorem tablePacketScore_reindex {I D E : Type*} [Fintype I] [Fintype D] [Fintype E]
    (e : D ≃ E) (p : I → D → ℝ) (mass : I → ℝ) (wt : D → ℝ) (ell : ℝ) :
    tablePacketScore (fun i j => p i (e.symm j)) mass (fun j => wt (e.symm j)) ell =
      tablePacketScore p mass wt ell := by
  have hs (f : D → ℝ) : (∑ j : E, f (e.symm j)) = ∑ j : D, f j := e.symm.sum_comp f
  have hsum (f : I → D → ℝ) : (∑ i, ∑ j : E, f i (e.symm j)) = ∑ i, ∑ j : D, f i j :=
    Finset.sum_congr rfl (fun i _ => hs (f i))
  unfold tablePacketScore
  simp only [hs]
  rw [hsum (fun i j => p i j * Real.log ((∑ l, p l j) / p i j)),
    hsum (fun i j => p i j * Real.log (mass i)), hsum (fun i j => p i j * wt j)]

theorem rootScoreNat_as_tablePacketScore {n k : ℕ} (p : Fin n → Fin k → ℝ)
    (co : Fin n → ℂ) (γ ell : ℝ) (b a : Fin k → ℝ) :
    rootScoreNat p co γ ell b a = tablePacketScore p (fun i => ‖co i‖ ^ 2)
      (fun j => apWeight γ (b j) (a j)) ell := rfl

theorem scoreNat_as_tablePacketScore (S : PacketSystem) {k : ℕ}
    (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) (γ : ℝ) :
    S.scoreNat γ p D = tablePacketScore p S.mass
      (fun j => apWeight γ (D j).b (D j).a) S.ℓ := rfl


open scoped BigOperators
open Submission.Lib.BR3PacketScore Submission.Lib.BR3Transport

theorem packetScoreNat_eq_tablePacketScore {O D : Type*} [Fintype O] [Fintype D]
    (p : O → D → ℝ) (m : O → ℝ) (w : D → ℝ) (ℓ : ℝ) (hp : ∀ o d, 0 ≤ p o d) :
    packetScoreNat p m w ℓ = tablePacketScore p m w ℓ := by
  rw [packetScoreNat_eq_frozen p hp]
  rfl

/-- A label already determined by the aperture does not change its score. -/
theorem packetScoreNat_refine_column {O D K : Type*}
    [Fintype O] [Fintype D] [Fintype K] [DecidableEq K]
    (p : O → D → ℝ) (tag : D → K) (m : O → ℝ) (w : D → ℝ) (ℓ : ℝ)
    (hp : ∀ o d, 0 ≤ p o d) :
    packetScoreNat (refineTable p (fun _ d => tag d)) m (fun dk => w dk.1) ℓ =
      packetScoreNat p m w ℓ := by
  classical
  let q := refineTable p (fun _ d => tag d)
  have hq := refineTable_nonneg p (fun _ d => tag d) hp
  have hrow : (fun o => ∑ dk, q o dk) = fun o => ∑ d, p o d := by
    funext o
    exact sum_refineTable_row p (fun _ d => tag d) o
  have hcol (d : D) (k : K) : (∑ o, q o (d, k)) =
      if tag d = k then ∑ o, p o d else 0 := by
    by_cases h : tag d = k <;> simp [q, refineTable, h]
  have hinfo : tableInformation q = tableInformation p := by
    unfold tableInformation
    rw [hrow, massEntropy_refineTable]
    congr 1
    unfold massEntropy
    simp only [Fintype.sum_prod_type, hcol]
    simp [apply_ite]
  have hmass : (∑ o, ∑ dk, q o dk * Real.log (m o)) =
      ∑ o, ∑ d, p o d * Real.log (m o) := by
    simp_rw [← Finset.sum_mul]
    exact congrArg (fun f : O → ℝ => ∑ o, f o * Real.log (m o)) hrow
  have hwt : (∑ o, ∑ dk, q o dk * w dk.1) = ∑ o, ∑ d, p o d * w d := by
    simp [q, refineTable, Fintype.sum_prod_type, ite_mul]
  rw [packetScoreNat_eq_tablePacketScore _ _ _ _ hq,
    packetScoreNat_eq_tablePacketScore _ _ _ _ hp,
    tablePacketScore_eq_information _ _ _ _ hq,
    tablePacketScore_eq_information _ _ _ _ hp, hrow, hinfo, hmass, hwt]

section Localizer

variable {O D I K : Type*} [Fintype O] [Fintype D] [Fintype I] [Fintype K]
  [DecidableEq I] [DecidableEq K]

theorem labelMass_refine_localizer (p : O → D → ℝ) (J : O → I)
    (encode : D → I → K) (j : I) :
    labelMass (refineTable p (fun o d => encode d (J o))) J j = labelMass p J j := by
  unfold labelMass
  apply Finset.sum_congr rfl
  intro o _
  by_cases h : J o = j
  · simp only [if_pos h]
    exact sum_refineTable_row p (fun o d => encode d (J o)) o
  · simp only [if_neg h, Finset.sum_const_zero]

theorem condTable_refine_localizer (p : O → D → ℝ) (J : O → I)
    (encode : D → I → K) (j : I) :
    condTable (refineTable p (fun o d => encode d (J o))) J j =
      refineTable (condTable p J j) (fun _ d => encode d j) := by
  funext o dk
  unfold condTable
  rw [labelMass_refine_localizer]
  by_cases h : J o = j <;> simp [refineTable, h, ite_div]

/-- A fixed-size code relative to the aperture charges only its own
ambiguity cost. The possibly large geometric localizer entropy is kept
with coefficient one and the current conditional laws are unchanged. -/
theorem packetScoreNat_le_localizer_split
    (p : O → D → ℝ) (J : O → I) (encode : D → I → K) (decode : D → K → I)
    (hp : ∀ o d, 0 ≤ p o d) (hprob : (∑ o, ∑ d, p o d) = 1)
    (hcode : ∀ o d, p o d ≠ 0 → decode d (encode d (J o)) = J o)
    (m : O → ℝ) (w : D → ℝ) (ℓ : ℝ) :
    packetScoreNat p m w ℓ ≤ labelEntropy p J +
      (∑ j, labelMass p J j * packetScoreNat (condTable p J j) m w ℓ) +
      (1 / 2 : ℝ) * Real.log (Fintype.card K) := by
  classical
  let q := refineTable p (fun o d => encode d (J o))
  have hq := refineTable_nonneg p (fun o d => encode d (J o)) hp
  have hsupp : ∀ o dk, q o dk ≠ 0 → J o = decode dk.1 dk.2 := by
    intro o dk h
    have ht : encode dk.1 (J o) = dk.2 := by
      by_contra hz
      exact h (by simp [q, refineTable, hz])
    have hpos : p o dk.1 ≠ 0 := by
      intro hz
      exact h (by simp [q, refineTable, hz])
    have hc := hcode o dk.1 hpos
    rw [ht] at hc
    exact hc.symm
  have hsplit := packetScoreNat_split (J := J) hq hsupp m (fun dk => w dk.1) ℓ
  change packetScoreNat q m (fun dk => w dk.1) ℓ = labelEntropy q J +
    ∑ j, labelMass q J j * packetScoreNat (condTable q J j) m (fun dk => w dk.1) ℓ at hsplit
  have hlabel : labelEntropy q J = labelEntropy p J := by
    simp only [q, labelEntropy, labelMass_refine_localizer]
  have hcond (j : I) : packetScoreNat (condTable q J j) m (fun dk => w dk.1) ℓ =
      packetScoreNat (condTable p J j) m w ℓ := by
    rw [show condTable q J j = refineTable (condTable p J j) (fun _ d => encode d j) from
      condTable_refine_localizer p J encode j]
    apply packetScoreNat_refine_column
    intro o d
    unfold condTable
    split_ifs
    · exact div_nonneg (hp o d) (labelMass_nonneg hp j)
    · exact le_rfl
  rw [hlabel] at hsplit
  have hL (j : I) : labelMass q J j = labelMass p J j := labelMass_refine_localizer p J encode j
  simp_rw [hL, hcond] at hsplit
  have hbound := tablePacketScore_le_refineTable p (fun o d => encode d (J o)) m w ℓ hp hprob
  rw [← packetScoreNat_eq_tablePacketScore _ _ _ _ hp,
    ← packetScoreNat_eq_tablePacketScore _ _ _ _ hq, hsplit] at hbound
  exact hbound

end Localizer

/-- Bounded lists of localizers at each aperture give an actual fixed
finite relative code. Empty unused lists impose no extra condition. -/
theorem exists_relative_localizer_code {D I : Type*} [DecidableEq I] [Nonempty I]
    (C : ℕ) (hC : 0 < C) (s : D → Finset I) (hcard : ∀ d, (s d).card ≤ C) :
    ∃ (encode : D → I → Fin C) (decode : D → Fin C → I),
      ∀ d j, j ∈ s d → decode d (encode d j) = j := by
  classical
  let encode : D → I → Fin C := fun d j =>
    if hj : j ∈ s d then
      ⟨((s d).equivFin ⟨j, hj⟩).val,
        lt_of_lt_of_le ((s d).equivFin ⟨j, hj⟩).isLt (hcard d)⟩
    else ⟨0, hC⟩
  let decode : D → Fin C → I := fun d k =>
    if hk : k.val < (s d).card then ((s d).equivFin.symm ⟨k.val, hk⟩).val
    else Classical.arbitrary I
  refine ⟨encode, decode, ?_⟩
  intro d j hj
  have hi := ((s d).equivFin ⟨j, hj⟩).isLt
  simp only [encode, dif_pos hj, decode, dif_pos hi]
  exact congrArg Subtype.val ((s d).equivFin.symm_apply_apply ⟨j, hj⟩)

/-- A literal finite compatible-localizer count suffices for the score
split; the number of all geometric localizers is never charged. -/
theorem packetScoreNat_le_localizer_split_of_cover
    {O D I : Type*} [Fintype O] [Fintype D] [Fintype I] [DecidableEq I] [Nonempty I]
    (p : O → D → ℝ) (J : O → I) (C : ℕ) (hC : 0 < C)
    (s : D → Finset I) (hcard : ∀ d, (s d).card ≤ C)
    (hp : ∀ o d, 0 ≤ p o d) (hprob : (∑ o, ∑ d, p o d) = 1)
    (hcover : ∀ o d, p o d ≠ 0 → J o ∈ s d)
    (m : O → ℝ) (w : D → ℝ) (ℓ : ℝ) :
    packetScoreNat p m w ℓ ≤ labelEntropy p J +
      (∑ j, labelMass p J j * packetScoreNat (condTable p J j) m w ℓ) +
      (1 / 2 : ℝ) * Real.log C := by
  obtain ⟨encode, decode, hcode⟩ := exists_relative_localizer_code C hC s hcard
  simpa only [Fintype.card_fin] using packetScoreNat_le_localizer_split p J encode decode
    hp hprob (fun o d h => hcode d (J o) (hcover o d h)) m w ℓ


open scoped BigOperators
open Submission.Lib.BR3PacketScore

/-- Pointwise mass domination and a constant aperture-weight shift give
their precise score costs, with no condition on unused masses or labels. -/
theorem packetScoreNat_le_of_mass_and_weight
    {O D : Type*} [Fintype O] [Fintype D]
    (p : O → D → ℝ) (m m' : O → ℝ) (w w' : D → ℝ) (ℓ C c : ℝ)
    (hp : ∀ o d, 0 ≤ p o d) (hprob : (∑ o, ∑ d, p o d) = 1)
    (hell : 0 ≤ ℓ) (hC : 0 < C)
    (hm : ∀ o d, 0 < p o d → 0 < m o ∧ m o ≤ C * m' o)
    (hw : ∀ o d, 0 < p o d → w d ≤ w' d + c) :
    packetScoreNat p m w ℓ ≤ packetScoreNat p m' w' ℓ +
      (3 / 2 : ℝ) * Real.log C + (ℓ / 2) * c := by
  have hlog : (∑ o, ∑ d, p o d * Real.log (m o)) ≤
      (∑ o, ∑ d, p o d * Real.log (m' o)) + Real.log C := by
    calc
      _ ≤ ∑ o, ∑ d, p o d * (Real.log (m' o) + Real.log C) := by
        apply Finset.sum_le_sum
        intro o _
        apply Finset.sum_le_sum
        intro d _
        rcases (hp o d).eq_or_lt with hz | hpos
        · simp [← hz]
        · have hprod := (hm o d hpos).1.trans_le (hm o d hpos).2
          have hm' : 0 < m' o := pos_of_mul_pos_right hprod hC.le
          have h := Real.log_le_log (hm o d hpos).1 (hm o d hpos).2
          rw [Real.log_mul hC.ne' hm'.ne'] at h
          exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hprob, one_mul]
  have hweight : (∑ o, ∑ d, p o d * w d) ≤
      (∑ o, ∑ d, p o d * w' d) + c := by
    calc
      _ ≤ ∑ o, ∑ d, p o d * (w' d + c) := by
        apply Finset.sum_le_sum
        intro o _
        apply Finset.sum_le_sum
        intro d _
        rcases (hp o d).eq_or_lt with hz | hpos
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (hw o d hpos) hpos.le
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hprob, one_mul]
  have hweight' := mul_le_mul_of_nonneg_left hweight
    (show 0 ≤ ℓ / 2 from div_nonneg hell (by norm_num))
  rw [packetScoreNat_eq_frozen p hp, packetScoreNat_eq_frozen p hp]
  nlinarith only [hlog, hweight']

/-- Choose one actual class at each active output. A nonzero original
test forces the selected class test to be nonzero. -/
theorem exists_winning_mass_tag {O : Type*} {S : ℕ} (hS : 0 < S)
    (active : O → Prop) (x err : O → ℂ) (y : O → Fin S → ℂ) {q : ℝ}
    (hq : q ≤ 1 / 2)
    (hdec : ∀ o, active o → x o = ∑ j, y o j + err o)
    (herr : ∀ o, active o → ‖err o‖ ≤ q * ‖x o‖)
    (hx : ∀ o, active o → x o ≠ 0) :
    ∃ win : O → Fin S, ∀ o, active o →
      ‖x o‖ ^ 2 ≤ 4 * (S : ℝ) ^ 2 * ‖y o (win o)‖ ^ 2 ∧ y o (win o) ≠ 0 := by
  classical
  have hex (o : O) : ∃ j : Fin S, active o →
      ‖x o‖ ^ 2 ≤ 4 * (S : ℝ) ^ 2 * ‖y o j‖ ^ 2 ∧ y o j ≠ 0 := by
    by_cases ha : active o
    · obtain ⟨j, hj⟩ := winner_norm_sq_le_four hS (x o) (err o) (y o) hq (hdec o ha) (herr o ha)
      refine ⟨j, fun _ => ⟨hj, ?_⟩⟩
      intro hz
      have hp := sq_pos_of_pos (norm_pos_iff.mpr (hx o ha))
      rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hj
      exact (not_lt_of_ge hj) hp
    · exact ⟨⟨0, hS⟩, fun h => (ha h).elim⟩
  choose win hwin using hex
  exact ⟨win, hwin⟩

/-- The current output score is controlled by the actual winning local
mass scores. Relative aperture coding preserves the geometric entropy;
mass loss and the rescaling shift are the only other displayed costs. -/
theorem packetScoreNat_le_winning_localizer_scores
    {O D I K : Type*} [Fintype O] [Fintype D] [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K]
    (p : O → D → ℝ) (J : O → I) (encode : D → I → K) (decode : D → K → I)
    (m : O → ℝ) (mloc : I → O → ℝ) (w : D → ℝ) (wloc : I → D → ℝ)
    (ℓ C b₀ : ℝ) (hp : ∀ o d, 0 ≤ p o d) (hprob : (∑ o, ∑ d, p o d) = 1)
    (hell : 0 ≤ ℓ) (hC : 0 < C)
    (hcode : ∀ o d, p o d ≠ 0 → decode d (encode d (J o)) = J o)
    (hm : ∀ o d, 0 < p o d → 0 < m o ∧ m o ≤ C * mloc (J o) o)
    (hw : ∀ o d, 0 < p o d → w d ≤ wloc (J o) d + 2 * b₀) :
    packetScoreNat p m w ℓ ≤ labelEntropy p J + b₀ * ℓ +
      (∑ j, labelMass p J j * packetScoreNat (condTable p J j) (mloc j) (wloc j) ℓ) +
      (3 / 2 : ℝ) * Real.log C + (1 / 2 : ℝ) * Real.log (Fintype.card K) := by
  classical
  have hμ (j : I) : 0 ≤ labelMass p J j := labelMass_nonneg hp j
  have hμsum : (∑ j, labelMass p J j) = 1 := by
    change (∑ j, tagMass p (fun o _ => J o) j) = 1
    rw [sum_tagMass]
    exact hprob
  have hcomp (j : I) (hj : 0 < labelMass p J j) :
      packetScoreNat (condTable p J j) m w ℓ ≤
        packetScoreNat (condTable p J j) (mloc j) (wloc j) ℓ +
          (3 / 2 : ℝ) * Real.log C + b₀ * ℓ := by
    have hcp : ∀ o d, 0 ≤ condTable p J j o d := by
      intro o d
      unfold condTable
      split_ifs
      · exact div_nonneg (hp o d) hj.le
      · exact le_rfl
    have hcsum : (∑ o, ∑ d, condTable p J j o d) = 1 := by
      apply mul_left_cancel₀ hj.ne'
      have h : labelMass p J j * (∑ o, ∑ d, condTable p J j o d) = labelMass p J j := by
        simp_rw [Finset.mul_sum, labelMass_mul_condTable hp]
        rfl
      simpa only [mul_one] using h
    have hpos (o : O) (d : D) (h : 0 < condTable p J j o d) : J o = j ∧ 0 < p o d := by
      unfold condTable at h
      split_ifs at h with hJ
      · exact ⟨hJ, (div_pos_iff_of_pos_right hj).mp h⟩
      · exact (lt_irrefl _ h).elim
    have h := packetScoreNat_le_of_mass_and_weight (condTable p J j) m (mloc j) w (wloc j)
      ℓ C (2 * b₀) hcp hcsum hell hC
      (fun o d h => by simpa only [(hpos o d h).1] using hm o d (hpos o d h).2)
      (fun o d h => by simpa only [(hpos o d h).1] using hw o d (hpos o d h).2)
    nlinarith only [h]
  have hsum : (∑ j, labelMass p J j * packetScoreNat (condTable p J j) m w ℓ) ≤
      (∑ j, labelMass p J j * packetScoreNat (condTable p J j) (mloc j) (wloc j) ℓ) +
        (3 / 2 : ℝ) * Real.log C + b₀ * ℓ := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      show labelMass p J j * packetScoreNat (condTable p J j) m w ℓ ≤
        labelMass p J j * (packetScoreNat (condTable p J j) (mloc j) (wloc j) ℓ +
          (3 / 2 : ℝ) * Real.log C + b₀ * ℓ) from by
        rcases (hμ j).eq_or_lt with hz | hj
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (hcomp j hj) hj.le)
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμsum, one_mul] at h
    exact h
  have hsplit := packetScoreNat_le_localizer_split p J encode decode hp hprob hcode m w ℓ
  linarith only [hsum, hsplit]

end Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut
