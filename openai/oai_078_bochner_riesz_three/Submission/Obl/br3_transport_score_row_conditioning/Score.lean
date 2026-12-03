import Mathlib

-- Adapted from this LOT tree, root branch x0002, commit c924cc9,
-- Submission/Obl/Root/CapMixture.lean (announced by x0002 at 2026-10-20T12:56Z).

/-!
# o039, part 1: the transport score does not decrease under a row partition

For a finite joint table `p` (particle `i`, label `j`) and a partition of the particles into
classes `κ i`, let `q l` be `p` restricted to the rows of class `l`, normalized by its mass
`P l`. The transport score of o039,
`F q = Σ_j col_j ω_j - (Σ q log(q/(row·col)) + 2 Σ q log(time/row)) / ℓ`,
satisfies `F p ≤ Σ_l P l · F (q l)`: the omega and time terms average exactly and the mutual
information term differs by `I(L; G) ≥ 0` (Gibbs' inequality), `L = κ T`.
-/

open Finset

namespace Submission.Obl.br3_transport_score_row_conditioning

/-- The transport score of o039 (its `F`, with `ℓ = log (1/e)`). -/
noncomputable def tscore {n m : ℕ} (ω c : Fin m → ℝ) (ℓ : ℝ) (q : Fin n → Fin m → ℝ) : ℝ :=
  (∑ j, (∑ i, q i j) * ω j) - (∑ i, ∑ j, q i j * (Real.log (q i j / ((∑ l, q i l) * ∑ l, q l j)) +
    2 * Real.log ((∑ l, if c l = c j then q i l else 0) / (∑ l, q i l)))) / ℓ

/-- The class mass `P l`. -/
noncomputable def cmass {n m K : ℕ} (p : Fin n → Fin m → ℝ) (κ : Fin n → Fin K) (l : Fin K) : ℝ :=
  ∑ i ∈ univ.filter (fun i => κ i = l), ∑ j, p i j

/-- The normalized restriction of `p` to the rows of class `l`. -/
noncomputable def crestr {n m K : ℕ} (p : Fin n → Fin m → ℝ) (κ : Fin n → Fin K) (l : Fin K) :
    Fin n → Fin m → ℝ :=
  fun i j => if κ i = l then p i j / cmass p κ l else 0

/-- Gibbs' inequality in the form `Σ r log(r/s) ≥ 0` for `Σ s ≤ Σ r`, `s > 0` where `r > 0`. -/
lemma gibbs_sum {ι : Type*} (t : Finset ι) (r s : ι → ℝ) (hr : ∀ x ∈ t, 0 ≤ r x)
    (hs : ∀ x ∈ t, 0 ≤ s x) (hrs : ∀ x ∈ t, 0 < r x → 0 < s x)
    (hsum : ∑ x ∈ t, s x ≤ ∑ x ∈ t, r x) :
    0 ≤ ∑ x ∈ t, r x * Real.log (r x / s x) := by
  have key : ∀ x ∈ t, r x - s x ≤ r x * Real.log (r x / s x) := by
    intro x hx
    rcases (hr x hx).eq_or_lt with h0 | hpos
    · rw [← h0]; simp [hs x hx]
    · have hsx := hrs x hx hpos
      have h1 : Real.log (s x / r x) ≤ s x / r x - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log (r x / s x) = -Real.log (s x / r x) := by
        rw [← Real.log_inv, inv_div]
      rw [h2]
      have : r x * (s x / r x - 1) = s x - r x := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]
  have := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib] at this
  linarith

end Submission.Obl.br3_transport_score_row_conditioning

namespace Submission.Obl.br3_transport_score_row_conditioning

open Finset

section Mixture

variable {n m K : ℕ} (p : Fin n → Fin m → ℝ) (κ : Fin n → Fin K)

/-- Unnormalized class column mass `Σ_{κ i = l} p i j`. -/
noncomputable def ccol (l : Fin K) (j : Fin m) : ℝ := ∑ i ∈ univ.filter (fun i => κ i = l), p i j

lemma cmass_eq_sum_ccol (l : Fin K) : cmass p κ l = ∑ j, ccol p κ l j := by
  unfold cmass ccol
  rw [Finset.sum_comm]

variable {p}

lemma ccol_nonneg (hp : ∀ i j, 0 ≤ p i j) (l : Fin K) (j : Fin m) : 0 ≤ ccol p κ l j :=
  Finset.sum_nonneg fun i _ => hp i j

lemma ccol_le_cmass (hp : ∀ i j, 0 ≤ p i j) (l : Fin K) (j : Fin m) :
    ccol p κ l j ≤ cmass p κ l := by
  rw [cmass_eq_sum_ccol]
  exact Finset.single_le_sum (fun j _ => ccol_nonneg κ hp l j) (Finset.mem_univ j)

lemma p_le_ccol (hp : ∀ i j, 0 ≤ p i j) (i : Fin n) (j : Fin m) : p i j ≤ ccol p κ (κ i) j :=
  Finset.single_le_sum (f := fun i' => p i' j) (fun i' _ => hp i' j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)

lemma ccol_le_col (hp : ∀ i j, 0 ≤ p i j) (l : Fin K) (j : Fin m) :
    ccol p κ l j ≤ ∑ i, p i j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hp i j)

lemma sum_ccol (l_sum : Fin m) : ∑ l, ccol p κ l l_sum = ∑ i, p i l_sum := by
  unfold ccol
  exact Finset.sum_fiberwise univ κ (fun i => p i l_sum)

lemma crestr_row (i : Fin n) (l : Fin K) :
    ∑ j, crestr p κ l i j = if κ i = l then (∑ j, p i j) / cmass p κ l else 0 := by
  unfold crestr
  split_ifs with h
  · rw [Finset.sum_div]
  · simp

lemma crestr_col (l : Fin K) (j : Fin m) :
    ∑ i, crestr p κ l i j = ccol p κ l j / cmass p κ l := by
  unfold crestr ccol
  rw [Finset.sum_div, Finset.sum_filter]

lemma crestr_time (c : Fin m → ℝ) (i : Fin n) (l : Fin K) (j : Fin m) :
    (∑ l', if c l' = c j then crestr p κ l i l' else 0) =
      if κ i = l then (∑ l', if c l' = c j then p i l' else 0) / cmass p κ l else 0 := by
  unfold crestr
  split_ifs with h
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l' _ => ?_
    split_ifs <;> simp
  · simp

end Mixture

end Submission.Obl.br3_transport_score_row_conditioning

namespace Submission.Obl.br3_transport_score_row_conditioning

open Finset

section MixtureMain

variable {n m K : ℕ} {p : Fin n → Fin m → ℝ} (κ : Fin n → Fin K)

lemma mixture_A (hp : ∀ i j, 0 ≤ p i j) (ω : Fin m → ℝ) :
    ∑ l, cmass p κ l * (∑ j, (∑ i, crestr p κ l i j) * ω j) = ∑ j, (∑ i, p i j) * ω j := by
  have h1 : ∀ l, cmass p κ l * (∑ j, (∑ i, crestr p κ l i j) * ω j) =
      ∑ j, ccol p κ l j * ω j := by
    intro l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [crestr_col]
    rcases (show 0 ≤ cmass p κ l from le_trans (ccol_nonneg κ hp l j)
      (ccol_le_cmass κ hp l j)).eq_or_lt with h0 | hpos
    · have : ccol p κ l j = 0 := le_antisymm (h0 ▸ ccol_le_cmass κ hp l j) (ccol_nonneg κ hp l j)
      rw [← h0, this]; simp
    · field_simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, sum_ccol]

/-- The per-entry identity behind the mixture inequality. -/
lemma mixture_entry (hp : ∀ i j, 0 ≤ p i j) (c : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    (∑ l, cmass p κ l * (crestr p κ l i j *
      (Real.log (crestr p κ l i j / ((∑ l', crestr p κ l i l') * ∑ l', crestr p κ l l' j)) +
        2 * Real.log ((∑ l', if c l' = c j then crestr p κ l i l' else 0) /
          (∑ l', crestr p κ l i l'))))) =
      p i j * (Real.log (p i j * cmass p κ (κ i) / ((∑ l', p i l') * ccol p κ (κ i) j)) +
        2 * Real.log ((∑ l', if c l' = c j then p i l' else 0) / (∑ l', p i l'))) := by
  rw [Finset.sum_eq_single (κ i)]
  · rw [crestr_row, crestr_col, crestr_time, ite_eq_left rfl, ite_eq_left rfl]
    have hPnn : 0 ≤ cmass p κ (κ i) :=
      le_trans (ccol_nonneg κ hp (κ i) j) (ccol_le_cmass κ hp (κ i) j)
    rcases hPnn.eq_or_lt with h0 | hPpos
    · have hpij : p i j = 0 := le_antisymm
        (h0 ▸ (p_le_ccol κ hp i j).trans (ccol_le_cmass κ hp (κ i) j)) (hp i j)
      rw [← h0, hpij]; simp
    · have hcr : crestr p κ (κ i) i j = p i j / cmass p κ (κ i) := by
        simp [crestr]
      rw [hcr]
      rcases (hp i j).eq_or_lt with hz | hpos
      · rw [← hz]; simp
      · have hμ : 0 < ∑ l', p i l' :=
          lt_of_lt_of_le hpos (Finset.single_le_sum (fun l' _ => hp i l') (Finset.mem_univ j))
        have hcc : 0 < ccol p κ (κ i) j := lt_of_lt_of_le hpos (p_le_ccol κ hp i j)
        have e1 : p i j / cmass p κ (κ i) /
            ((∑ l', p i l') / cmass p κ (κ i) * (ccol p κ (κ i) j / cmass p κ (κ i))) =
            p i j * cmass p κ (κ i) / ((∑ l', p i l') * ccol p κ (κ i) j) := by
          field_simp
        have e2 : (∑ l', if c l' = c j then p i l' else 0) / cmass p κ (κ i) /
            ((∑ l', p i l') / cmass p κ (κ i)) =
            (∑ l', if c l' = c j then p i l' else 0) / (∑ l', p i l') := by
          field_simp
        rw [e1, e2]
        field_simp
  · intro l _ hl
    have : crestr p κ l i j = 0 := by simp [crestr, Ne.symm hl]
    rw [this]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem tscore_le_mixture (ω c : Fin m → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hp : ∀ i j, 0 ≤ p i j)
    (hsum : ∑ i, ∑ j, p i j = 1) :
    tscore ω c ℓ p ≤ ∑ l, cmass p κ l * tscore ω c ℓ (crestr p κ l) := by
  set μ : Fin n → ℝ := fun i => ∑ l', p i l' with hμ
  set ν : Fin m → ℝ := fun j => ∑ l', p l' j with hν
  set T : Fin n → Fin m → ℝ := fun i j => ∑ l', if c l' = c j then p i l' else 0 with hT
  set P := cmass p κ with hP
  set Bp := ∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log (T i j / μ i))
    with hBp
  set Bq : Fin K → ℝ := fun l => ∑ i, ∑ j, crestr p κ l i j *
    (Real.log (crestr p κ l i j / ((∑ l', crestr p κ l i l') * ∑ l', crestr p κ l l' j)) +
      2 * Real.log ((∑ l', if c l' = c j then crestr p κ l i l' else 0) /
        (∑ l', crestr p κ l i l'))) with hBq
  -- the information term: `Σ P_l Bq_l ≤ Bp`
  have hmix : ∑ l, P l * Bq l = ∑ i, ∑ j, p i j * (Real.log (p i j * P (κ i) /
      (μ i * ccol p κ (κ i) j)) + 2 * Real.log (T i j / μ i)) := by
    have hexp : ∀ l, P l * Bq l = ∑ i, ∑ j, P l * (crestr p κ l i j *
        (Real.log (crestr p κ l i j / ((∑ l', crestr p κ l i l') * ∑ l', crestr p κ l l' j)) +
          2 * Real.log ((∑ l', if c l' = c j then crestr p κ l i l' else 0) /
            (∑ l', crestr p κ l i l')))) := by
      intro l
      simp only [hBq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mixture_entry κ hp c i j
  have hdiff : Bp - ∑ l, P l * Bq l = ∑ l, ∑ j, ccol p κ l j *
      Real.log (ccol p κ l j / (P l * ν j)) := by
    rw [hmix, hBp, ← Finset.sum_sub_distrib]
    have h1 : ∀ i, (∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log (T i j / μ i))) -
        (∑ j, p i j * (Real.log (p i j * P (κ i) / (μ i * ccol p κ (κ i) j)) +
          2 * Real.log (T i j / μ i))) =
        ∑ j, p i j * Real.log (ccol p κ (κ i) j / (P (κ i) * ν j)) := by
      intro i
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases (hp i j).eq_or_lt with hz | hpos
      · rw [← hz]; simp
      · have hμi : 0 < μ i :=
          lt_of_lt_of_le hpos (Finset.single_le_sum (fun l' _ => hp i l') (Finset.mem_univ j))
        have hνj : 0 < ν j :=
          lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun l' => p l' j) (fun l' _ => hp l' j)
            (Finset.mem_univ i))
        have hcc : 0 < ccol p κ (κ i) j := lt_of_lt_of_le hpos (p_le_ccol κ hp i j)
        have hPp : 0 < P (κ i) := lt_of_lt_of_le hcc (ccol_le_cmass κ hp (κ i) j)
        have hA : p i j / (μ i * ν j) ≠ 0 := by positivity
        have hB : p i j * P (κ i) / (μ i * ccol p κ (κ i) j) ≠ 0 := by positivity
        have hq : (p i j / (μ i * ν j)) / (p i j * P (κ i) / (μ i * ccol p κ (κ i) j)) =
            ccol p κ (κ i) j / (P (κ i) * ν j) := by
          field_simp
        calc p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log (T i j / μ i)) -
              p i j * (Real.log (p i j * P (κ i) / (μ i * ccol p κ (κ i) j)) +
                2 * Real.log (T i j / μ i))
            = p i j * (Real.log (p i j / (μ i * ν j)) -
                Real.log (p i j * P (κ i) / (μ i * ccol p κ (κ i) j))) := by ring
          _ = p i j * Real.log (ccol p κ (κ i) j / (P (κ i) * ν j)) := by
              rw [← Real.log_div hA hB, hq]
    simp_rw [h1]
    -- regroup by classes
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := univ) (t := univ) (f := fun l j => ccol p κ l j *
      Real.log (ccol p κ l j / (P l * ν j)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_fiberwise univ κ (fun i => p i j * Real.log (ccol p κ (κ i) j /
      (P (κ i) * ν j)))]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hfib : ∀ i ∈ univ.filter (fun i => κ i = l), p i j * Real.log (ccol p κ (κ i) j /
        (P (κ i) * ν j)) = p i j * Real.log (ccol p κ l j / (P l * ν j)) := by
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_mul]
    rfl
  have hgibbs : 0 ≤ ∑ l, ∑ j, ccol p κ l j * Real.log (ccol p κ l j / (P l * ν j)) := by
    rw [← Finset.sum_product']
    refine gibbs_sum (univ ×ˢ univ) (fun x => ccol p κ x.1 x.2) (fun x => P x.1 * ν x.2)
      (fun x _ => ccol_nonneg κ hp x.1 x.2) (fun x _ => mul_nonneg
        (le_trans (ccol_nonneg κ hp x.1 x.2) (ccol_le_cmass κ hp x.1 x.2))
        (Finset.sum_nonneg fun i _ => hp i x.2)) (fun x _ hx => mul_pos
        (lt_of_lt_of_le hx (ccol_le_cmass κ hp x.1 x.2))
        (lt_of_lt_of_le hx (ccol_le_col κ hp x.1 x.2))) ?_
    rw [Finset.sum_product, Finset.sum_product]
    have hPsum : ∑ l, P l = 1 := by
      rw [← hsum]
      simp only [hP, cmass]
      exact Finset.sum_fiberwise univ κ (fun i => ∑ j, p i j)
    have hνsum : ∑ j, ν j = 1 := by rw [← hsum, Finset.sum_comm]
    have hr : ∑ l, ∑ j, ccol p κ l j = 1 := by
      simp_rw [← cmass_eq_sum_ccol]; exact hPsum
    simp_rw [← Finset.mul_sum]
    rw [hνsum, hr]
    simp [hPsum]
  have hBle : ∑ l, P l * Bq l ≤ Bp := by linarith
  -- assemble
  have hsplit : ∀ l, P l * tscore ω c ℓ (crestr p κ l) =
      P l * (∑ j, (∑ i, crestr p κ l i j) * ω j) - P l * Bq l / ℓ := by
    intro l; unfold tscore; ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, mixture_A κ hp ω, ← Finset.sum_div]
  unfold tscore
  have : (∑ i, ∑ j, p i j * (Real.log (p i j / ((∑ l, p i l) * ∑ l, p l j)) +
      2 * Real.log ((∑ l, if c l = c j then p i l else 0) / (∑ l, p i l)))) = Bp := rfl
  rw [this]
  have := div_le_div_of_nonneg_right hBle hℓ.le
  linarith

end MixtureMain

end Submission.Obl.br3_transport_score_row_conditioning
