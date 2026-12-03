import Mathlib
import Submission.Lib.BR3Transport
import Submission.Obl.br3_transport_score_row_conditioning.Score

-- Written by session x0147 on o040 (branch x0147, commit 62d09fc), moved into this
-- obligation's namespace for o057.

/-!
# Splitting the transport score along a column tag

Let `ζ : Fin m → Fin K` tag the columns of a finite table `p` (for instance by a
bin of their shape).  Restricting `p` to the columns of tag `z` and normalizing
gives tables `tagRestr p ζ z` of mass one, mixed with weights `tagMass p ζ z`.

* `tscore_le_tag_mixture`: the transport score of o039/o040 satisfies
  `tscore p ≤ ∑ z, π z * tscore (q z) + 3 log K / ℓ`.
  The weight term mixes exactly.  Row information rises by at most
  `I(T;Z) ≤ ...`, and conditional time entropy falls by at most `H(Z | T)`.
  Each of these is at most `log K` per unit mass.
* `tagRestr_row_le`: the particle marginal of a component is at most the
  original marginal divided by the tag mass.  Hence a cap bound at level `h`
  for `p` gives one at level `h + log (1 / π z) / ℓ` for `q z`.
-/

open Finset

namespace Submission.Obl.br3_variable_shape_cap_standardization

open Submission.Obl.br3_transport_score_row_conditioning

section ColumnTags

variable {n m K : ℕ}

/-- Row mass carried by the columns of tag `z`. -/
noncomputable def tagRow (p : Fin n → Fin m → ℝ) (ζ : Fin m → Fin K) (z : Fin K)
    (i : Fin n) : ℝ :=
  ∑ j, if ζ j = z then p i j else 0

/-- Total mass of tag `z`. -/
noncomputable def tagMass (p : Fin n → Fin m → ℝ) (ζ : Fin m → Fin K) (z : Fin K) : ℝ :=
  ∑ i, tagRow p ζ z i

/-- The normalized restriction of `p` to the columns of tag `z`. -/
noncomputable def tagRestr (p : Fin n → Fin m → ℝ) (ζ : Fin m → Fin K) (z : Fin K) :
    Fin n → Fin m → ℝ :=
  fun i j => if ζ j = z then p i j / tagMass p ζ z else 0

/-- Time mass of a row inside one tag. -/
noncomputable def tagTime (p : Fin n → Fin m → ℝ) (ζ : Fin m → Fin K) (c : Fin m → ℝ)
    (z : Fin K) (i : Fin n) (j : Fin m) : ℝ :=
  ∑ k, if c k = c j then (if ζ k = z then p i k else 0) else 0

variable {p : Fin n → Fin m → ℝ} (ζ : Fin m → Fin K)

lemma tagRow_nonneg (hp : ∀ i j, 0 ≤ p i j) (z : Fin K) (i : Fin n) :
    0 ≤ tagRow p ζ z i :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hp i j]

lemma tagMass_nonneg (hp : ∀ i j, 0 ≤ p i j) (z : Fin K) : 0 ≤ tagMass p ζ z :=
  Finset.sum_nonneg fun i _ => tagRow_nonneg ζ hp z i

lemma le_tagRow (hp : ∀ i j, 0 ≤ p i j) (i : Fin n) (j : Fin m) :
    p i j ≤ tagRow p ζ (ζ j) i := by
  unfold tagRow
  have := Finset.single_le_sum (f := fun j' => if ζ j' = ζ j then p i j' else 0)
    (fun j' _ => by split_ifs <;> simp [hp i j']) (Finset.mem_univ j)
  simpa using this

lemma tagRow_le_row (hp : ∀ i j, 0 ≤ p i j) (z : Fin K) (i : Fin n) :
    tagRow p ζ z i ≤ ∑ j, p i j :=
  Finset.sum_le_sum fun j _ => by split_ifs <;> simp [hp i j]

lemma tagRow_le_tagMass (hp : ∀ i j, 0 ≤ p i j) (z : Fin K) (i : Fin n) :
    tagRow p ζ z i ≤ tagMass p ζ z :=
  Finset.single_le_sum (f := fun i' => tagRow p ζ z i') (fun i' _ => tagRow_nonneg ζ hp z i')
    (Finset.mem_univ i)

lemma sum_tagRow (i : Fin n) : ∑ z, tagRow p ζ z i = ∑ j, p i j := by
  unfold tagRow
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq]
  simp

lemma sum_tagMass : ∑ z, tagMass p ζ z = ∑ i, ∑ j, p i j := by
  unfold tagMass
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_tagRow ζ i

lemma tagTime_le (hp : ∀ i j, 0 ≤ p i j) (c : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    tagTime p ζ c (ζ j) i j ≤ ∑ k, if c k = c j then p i k else 0 :=
  Finset.sum_le_sum fun k _ => by split_ifs <;> simp [hp i k]

lemma le_tagTime (hp : ∀ i j, 0 ≤ p i j) (c : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    p i j ≤ tagTime p ζ c (ζ j) i j := by
  unfold tagTime
  have := Finset.single_le_sum
    (f := fun k => if c k = c j then (if ζ k = ζ j then p i k else 0) else 0)
    (fun k _ => by split_ifs <;> simp [hp i k]) (Finset.mem_univ j)
  simpa using this

lemma tagRestr_nonneg (hp : ∀ i j, 0 ≤ p i j) (z : Fin K) (i : Fin n) (j : Fin m) :
    0 ≤ tagRestr p ζ z i j := by
  unfold tagRestr
  split_ifs
  · exact div_nonneg (hp i j) (tagMass_nonneg ζ hp z)
  · exact le_rfl

lemma tagRestr_row (z : Fin K) (i : Fin n) :
    ∑ j, tagRestr p ζ z i j = tagRow p ζ z i / tagMass p ζ z := by
  unfold tagRestr tagRow
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma tagRestr_col (z : Fin K) (j : Fin m) :
    ∑ i, tagRestr p ζ z i j = if ζ j = z then (∑ i, p i j) / tagMass p ζ z else 0 := by
  unfold tagRestr
  split_ifs with h
  · rw [Finset.sum_div]
  · simp

lemma tagRestr_time (c : Fin m → ℝ) (z : Fin K) (i : Fin n) (j : Fin m) :
    (∑ k, if c k = c j then tagRestr p ζ z i k else 0) =
      tagTime p ζ c z i j / tagMass p ζ z := by
  unfold tagRestr tagTime
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

lemma sum_tagRestr (z : Fin K) (hz : 0 < tagMass p ζ z) :
    ∑ i, ∑ j, tagRestr p ζ z i j = 1 := by
  simp_rw [tagRestr_row]
  rw [← Finset.sum_div]
  exact div_self hz.ne'

/-- Particle marginals of a component are bounded by the original ones over
the tag mass. -/
lemma tagRestr_row_le (hp : ∀ i j, 0 ≤ p i j) (z : Fin K) (i : Fin n) :
    ∑ j, tagRestr p ζ z i j ≤ (∑ j, p i j) / tagMass p ζ z := by
  rw [tagRestr_row]
  exact div_le_div_of_nonneg_right (tagRow_le_row ζ hp z i) (tagMass_nonneg ζ hp z)

lemma mixture_tag_entry (hp : ∀ i j, 0 ≤ p i j) (c : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    (∑ z, tagMass p ζ z * (tagRestr p ζ z i j *
      (Real.log (tagRestr p ζ z i j / ((∑ l, tagRestr p ζ z i l) * ∑ l, tagRestr p ζ z l j)) +
        2 * Real.log ((∑ l, if c l = c j then tagRestr p ζ z i l else 0) /
          (∑ l, tagRestr p ζ z i l))))) =
      p i j * (Real.log (p i j * tagMass p ζ (ζ j) / (tagRow p ζ (ζ j) i * ∑ l, p l j)) +
        2 * Real.log (tagTime p ζ c (ζ j) i j / tagRow p ζ (ζ j) i)) := by
  rw [Finset.sum_eq_single (ζ j)]
  · rw [tagRestr_row, tagRestr_col, tagRestr_time, ite_eq_left rfl]
    rcases (tagMass_nonneg ζ hp (ζ j)).eq_or_lt with h0 | hPpos
    · have hpij : p i j = 0 := le_antisymm
        (h0 ▸ (le_tagRow ζ hp i j).trans (tagRow_le_tagMass ζ hp (ζ j) i)) (hp i j)
      have hr : tagRestr p ζ (ζ j) i j = 0 := by simp [tagRestr, hpij]
      rw [hr, hpij]; simp
    · have hcr : tagRestr p ζ (ζ j) i j = p i j / tagMass p ζ (ζ j) := by
        simp [tagRestr]
      rw [hcr]
      rcases (hp i j).eq_or_lt with hz | hpos
      · rw [← hz]; simp
      · have hrow : 0 < tagRow p ζ (ζ j) i := lt_of_lt_of_le hpos (le_tagRow ζ hp i j)
        have hcol : 0 < ∑ l, p l j := lt_of_lt_of_le hpos
          (Finset.single_le_sum (f := fun l => p l j) (fun l _ => hp l j) (Finset.mem_univ i))
        have e1 : p i j / tagMass p ζ (ζ j) /
            (tagRow p ζ (ζ j) i / tagMass p ζ (ζ j) * ((∑ l, p l j) / tagMass p ζ (ζ j))) =
            p i j * tagMass p ζ (ζ j) / (tagRow p ζ (ζ j) i * ∑ l, p l j) := by
          field_simp
        have e2 : tagTime p ζ c (ζ j) i j / tagMass p ζ (ζ j) /
            (tagRow p ζ (ζ j) i / tagMass p ζ (ζ j)) =
            tagTime p ζ c (ζ j) i j / tagRow p ζ (ζ j) i := by
          field_simp
        rw [e1, e2]
        field_simp
  · intro z _ hz
    have : tagRestr p ζ z i j = 0 := by simp [tagRestr, Ne.symm hz]
    rw [this]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mixture_tag_weight (hp : ∀ i j, 0 ≤ p i j) (ω : Fin m → ℝ) :
    ∑ z, tagMass p ζ z * (∑ j, (∑ i, tagRestr p ζ z i j) * ω j) =
      ∑ j, (∑ i, p i j) * ω j := by
  have h1 : ∀ z, tagMass p ζ z * (∑ j, (∑ i, tagRestr p ζ z i j) * ω j) =
      ∑ j, (if ζ j = z then (∑ i, p i j) * ω j else 0) := by
    intro z
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tagRestr_col]
    split_ifs with h
    · rcases (tagMass_nonneg ζ hp z).eq_or_lt with h0 | hpos
      · have hcol : ∑ i, p i j = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have := (le_tagRow ζ hp i j).trans (tagRow_le_tagMass ζ hp (ζ j) i)
          rw [h, ← h0] at this
          exact le_antisymm this (hp i j)
        rw [hcol]; simp
      · field_simp
    · simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- Splitting along a column tag costs at most `3 log K / ℓ` in the transport
score. -/
theorem tscore_le_tag_mixture (ω c : Fin m → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∑ i, ∑ j, p i j = 1) :
    tscore ω c ℓ p ≤
      ∑ z, tagMass p ζ z * tscore ω c ℓ (tagRestr p ζ z) + 3 * Real.log K / ℓ := by
  set μ : Fin n → ℝ := fun i => ∑ l, p i l with hμ
  set ν : Fin m → ℝ := fun j => ∑ l, p l j with hν
  set T : Fin n → Fin m → ℝ := fun i j => ∑ l, if c l = c j then p i l else 0 with hT
  set Bp := ∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log (T i j / μ i))
    with hBp
  set Bq : Fin K → ℝ := fun z => ∑ i, ∑ j, tagRestr p ζ z i j *
    (Real.log (tagRestr p ζ z i j / ((∑ l, tagRestr p ζ z i l) * ∑ l, tagRestr p ζ z l j)) +
      2 * Real.log ((∑ l, if c l = c j then tagRestr p ζ z i l else 0) /
        (∑ l, tagRestr p ζ z i l))) with hBq
  have hmix : ∑ z, tagMass p ζ z * Bq z = ∑ i, ∑ j, p i j *
      (Real.log (p i j * tagMass p ζ (ζ j) / (tagRow p ζ (ζ j) i * ν j)) +
        2 * Real.log (tagTime p ζ c (ζ j) i j / tagRow p ζ (ζ j) i)) := by
    have hexp : ∀ z, tagMass p ζ z * Bq z = ∑ i, ∑ j, tagMass p ζ z * (tagRestr p ζ z i j *
        (Real.log (tagRestr p ζ z i j /
          ((∑ l, tagRestr p ζ z i l) * ∑ l, tagRestr p ζ z l j)) +
          2 * Real.log ((∑ l, if c l = c j then tagRestr p ζ z i l else 0) /
            (∑ l, tagRestr p ζ z i l)))) := by
      intro z
      simp only [hBq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mixture_tag_entry ζ hp c i j
  -- the per-entry comparison
  have hentry : ∀ i j, p i j *
      (Real.log (p i j * tagMass p ζ (ζ j) / (tagRow p ζ (ζ j) i * ν j)) +
        2 * Real.log (tagTime p ζ c (ζ j) i j / tagRow p ζ (ζ j) i)) -
      p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log (T i j / μ i)) ≤
      3 * (p i j * Real.log (μ i / tagRow p ζ (ζ j) i)) := by
    intro i j
    rcases (hp i j).eq_or_lt with hz | hpos
    · rw [← hz]; simp
    · have hrow : 0 < tagRow p ζ (ζ j) i := lt_of_lt_of_le hpos (le_tagRow ζ hp i j)
      have hμi : 0 < μ i := lt_of_lt_of_le hrow (tagRow_le_row ζ hp (ζ j) i)
      have hνj : 0 < ν j := lt_of_lt_of_le hpos
        (Finset.single_le_sum (f := fun l => p l j) (fun l _ => hp l j) (Finset.mem_univ i))
      have hP : 0 < tagMass p ζ (ζ j) := lt_of_lt_of_le hrow (tagRow_le_tagMass ζ hp (ζ j) i)
      have hP1 : tagMass p ζ (ζ j) ≤ 1 := by
        rw [← hsum, ← sum_tagMass ζ]
        exact Finset.single_le_sum (f := fun z => tagMass p ζ z)
          (fun z _ => tagMass_nonneg ζ hp z) (Finset.mem_univ (ζ j))
      have hT' : 0 < tagTime p ζ c (ζ j) i j := lt_of_lt_of_le hpos (le_tagTime ζ hp c i j)
      have hTT : tagTime p ζ c (ζ j) i j ≤ T i j := tagTime_le ζ hp c i j
      have hTpos : 0 < T i j := lt_of_lt_of_le hT' hTT
      -- expand all logarithms
      have l1 : Real.log (p i j * tagMass p ζ (ζ j) / (tagRow p ζ (ζ j) i * ν j)) =
          Real.log (p i j) + Real.log (tagMass p ζ (ζ j)) - Real.log (tagRow p ζ (ζ j) i) -
            Real.log (ν j) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul hpos.ne' hP.ne',
          Real.log_mul hrow.ne' hνj.ne']
        ring
      have l2 : Real.log (tagTime p ζ c (ζ j) i j / tagRow p ζ (ζ j) i) =
          Real.log (tagTime p ζ c (ζ j) i j) - Real.log (tagRow p ζ (ζ j) i) :=
        Real.log_div hT'.ne' hrow.ne'
      have l3 : Real.log (p i j / (μ i * ν j)) =
          Real.log (p i j) - Real.log (μ i) - Real.log (ν j) := by
        rw [Real.log_div hpos.ne' (by positivity), Real.log_mul hμi.ne' hνj.ne']
        ring
      have l4 : Real.log (T i j / μ i) = Real.log (T i j) - Real.log (μ i) :=
        Real.log_div hTpos.ne' hμi.ne'
      have l5 : Real.log (μ i / tagRow p ζ (ζ j) i) =
          Real.log (μ i) - Real.log (tagRow p ζ (ζ j) i) :=
        Real.log_div hμi.ne' hrow.ne'
      have hlogP : Real.log (tagMass p ζ (ζ j)) ≤ 0 := Real.log_nonpos hP.le hP1
      have hlogT : Real.log (tagTime p ζ c (ζ j) i j) ≤ Real.log (T i j) :=
        Real.log_le_log hT' hTT
      rw [l1, l2, l3, l4, l5]
      nlinarith
  -- regroup the right side by tags
  have hgroup : ∑ i, ∑ j, p i j * Real.log (μ i / tagRow p ζ (ζ j) i) =
      ∑ i, ∑ z, tagRow p ζ z i * Real.log (μ i / tagRow p ζ z i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_fiberwise univ ζ (fun j => p i j * Real.log (μ i / tagRow p ζ (ζ j) i))]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hfib : ∀ j ∈ univ.filter (fun j => ζ j = z),
        p i j * Real.log (μ i / tagRow p ζ (ζ j) i) =
          p i j * Real.log (μ i / tagRow p ζ z i) := by
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_mul]
    congr 1
    unfold tagRow
    rw [Finset.sum_filter]
  have hrowent : ∀ i, ∑ z, tagRow p ζ z i * Real.log (μ i / tagRow p ζ z i) ≤
      μ i * Real.log K := by
    intro i
    have hb := Submission.Lib.BR3Transport.sum_mul_log_mass_le (fun z => tagRow p ζ z i)
      (fun z => tagRow_nonneg ζ hp z i)
    simp only [Fintype.card_fin] at hb
    rw [sum_tagRow] at hb
    convert hb using 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases (tagRow_nonneg ζ hp z i).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hμi : 0 < μ i := lt_of_lt_of_le hpos (tagRow_le_row ζ hp z i)
      rw [Real.log_div hμi.ne' hpos.ne']
  have hμsum : ∑ i, μ i = 1 := hsum
  have hdiff : (∑ z, tagMass p ζ z * Bq z) - Bp ≤ 3 * Real.log K := by
    rw [hmix, hBp, ← Finset.sum_sub_distrib]
    calc ∑ i, ((∑ j, p i j *
          (Real.log (p i j * tagMass p ζ (ζ j) / (tagRow p ζ (ζ j) i * ν j)) +
            2 * Real.log (tagTime p ζ c (ζ j) i j / tagRow p ζ (ζ j) i))) -
          ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log (T i j / μ i)))
        = ∑ i, ∑ j, (p i j *
          (Real.log (p i j * tagMass p ζ (ζ j) / (tagRow p ζ (ζ j) i * ν j)) +
            2 * Real.log (tagTime p ζ c (ζ j) i j / tagRow p ζ (ζ j) i)) -
          p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log (T i j / μ i))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i, ∑ j, 3 * (p i j * Real.log (μ i / tagRow p ζ (ζ j) i)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = 3 * ∑ i, ∑ z, tagRow p ζ z i * Real.log (μ i / tagRow p ζ z i) := by
          rw [← hgroup, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
      _ ≤ 3 * ∑ i, μ i * Real.log K := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum fun i _ => hrowent i
      _ = 3 * Real.log K := by rw [← Finset.sum_mul, hμsum, one_mul]
  -- assemble
  have hsplit : ∀ z, tagMass p ζ z * tscore ω c ℓ (tagRestr p ζ z) =
      tagMass p ζ z * (∑ j, (∑ i, tagRestr p ζ z i j) * ω j) - tagMass p ζ z * Bq z / ℓ := by
    intro z; unfold tscore; ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, mixture_tag_weight ζ hp ω, ← Finset.sum_div]
  unfold tscore
  have hB : (∑ i, ∑ j, p i j * (Real.log (p i j / ((∑ l, p i l) * ∑ l, p l j)) +
      2 * Real.log ((∑ l, if c l = c j then p i l else 0) / (∑ l, p i l)))) = Bp := rfl
  rw [hB]
  have h3 : ((∑ z, tagMass p ζ z * Bq z) - Bp) / ℓ ≤ 3 * Real.log K / ℓ :=
    div_le_div_of_nonneg_right hdiff hℓ.le
  rw [sub_div] at h3
  linarith

end ColumnTags

end Submission.Obl.br3_variable_shape_cap_standardization
