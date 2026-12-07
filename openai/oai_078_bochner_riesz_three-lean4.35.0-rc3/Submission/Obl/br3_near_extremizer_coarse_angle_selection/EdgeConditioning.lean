import Submission.Lib.BR3Transport
import Submission.Lib.BR3RateModel
import Submission.Obl.br3_transport_score_row_conditioning.Score
import Submission.Obl.br3_variable_shape_cap_standardization.VariableShape

/-!
Conditioning the transport score on a finite tag of the edges. Unlike a
column tag, the tag used to keep predictable angles depends on both indices.
-/

namespace Submission.Obl.br3_near_extremizer_coarse_angle_selection

open Finset
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_transport_score_row_conditioning

section EdgeTags

variable {n m k : ℕ}

noncomputable def edgeRow (p : Fin n → Fin m → ℝ)
    (d : Fin n → Fin m → Fin k) (t : Fin k) (i : Fin n) : ℝ :=
  ∑ j, if d i j = t then p i j else 0

noncomputable def edgeCol (p : Fin n → Fin m → ℝ)
    (d : Fin n → Fin m → Fin k) (t : Fin k) (j : Fin m) : ℝ :=
  ∑ i, if d i j = t then p i j else 0

noncomputable def edgeMass (p : Fin n → Fin m → ℝ)
    (d : Fin n → Fin m → Fin k) (t : Fin k) : ℝ :=
  ∑ i, edgeRow p d t i

noncomputable def edgeRestr (p : Fin n → Fin m → ℝ)
    (d : Fin n → Fin m → Fin k) (t : Fin k) (i : Fin n) (j : Fin m) : ℝ :=
  if d i j = t then p i j / edgeMass p d t else 0

noncomputable def edgeTime (p : Fin n → Fin m → ℝ)
    (d : Fin n → Fin m → Fin k) (c : Fin m → ℝ)
    (t : Fin k) (i : Fin n) (j : Fin m) : ℝ :=
  ∑ l, if c l = c j then (if d i l = t then p i l else 0) else 0

variable {p : Fin n → Fin m → ℝ} (d : Fin n → Fin m → Fin k)

lemma edgeRow_nonneg (hp : ∀ i j, 0 ≤ p i j) (t : Fin k) (i : Fin n) :
    0 ≤ edgeRow p d t i := by
  apply sum_nonneg
  intro j _
  split_ifs <;> first | exact hp i j | exact le_rfl

lemma edgeCol_nonneg (hp : ∀ i j, 0 ≤ p i j) (t : Fin k) (j : Fin m) :
    0 ≤ edgeCol p d t j := by
  apply sum_nonneg
  intro i _
  split_ifs <;> first | exact hp i j | exact le_rfl

lemma edgeMass_nonneg (hp : ∀ i j, 0 ≤ p i j) (t : Fin k) :
    0 ≤ edgeMass p d t := sum_nonneg fun i _ => edgeRow_nonneg d hp t i

lemma sum_edgeRow (i : Fin n) : ∑ t, edgeRow p d t i = ∑ j, p i j := by
  unfold edgeRow
  rw [sum_comm]
  simp

lemma sum_edgeCol (j : Fin m) : ∑ t, edgeCol p d t j = ∑ i, p i j := by
  unfold edgeCol
  rw [sum_comm]
  simp

lemma sum_edgeMass : ∑ t, edgeMass p d t = ∑ i, ∑ j, p i j := by
  unfold edgeMass
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_edgeRow d i

lemma edgeMass_eq_sum_col (t : Fin k) : edgeMass p d t = ∑ j, edgeCol p d t j := by
  unfold edgeMass edgeRow edgeCol
  rw [sum_comm]

lemma le_edgeRow (hp : ∀ i j, 0 ≤ p i j) (i : Fin n) (j : Fin m) :
    p i j ≤ edgeRow p d (d i j) i := by
  have hh := single_le_sum (s := univ) (f := fun l => if d i l = d i j then p i l else 0)
    (fun l _ => by split_ifs <;> first | exact hp i l | exact le_rfl) (mem_univ j)
  simpa [edgeRow] using hh

lemma le_edgeCol (hp : ∀ i j, 0 ≤ p i j) (i : Fin n) (j : Fin m) :
    p i j ≤ edgeCol p d (d i j) j := by
  have hh := single_le_sum (s := univ) (f := fun l => if d l j = d i j then p l j else 0)
    (fun l _ => by split_ifs <;> first | exact hp l j | exact le_rfl) (mem_univ i)
  simpa [edgeCol] using hh

lemma edgeRow_le_row (hp : ∀ i j, 0 ≤ p i j) (t : Fin k) (i : Fin n) :
    edgeRow p d t i ≤ ∑ j, p i j := by
  apply sum_le_sum
  intro j _
  split_ifs <;> first | exact le_rfl | exact hp i j

lemma edgeCol_le_col (hp : ∀ i j, 0 ≤ p i j) (t : Fin k) (j : Fin m) :
    edgeCol p d t j ≤ ∑ i, p i j := by
  apply sum_le_sum
  intro i _
  split_ifs <;> first | exact le_rfl | exact hp i j

lemma edgeRow_le_mass (hp : ∀ i j, 0 ≤ p i j) (t : Fin k) (i : Fin n) :
    edgeRow p d t i ≤ edgeMass p d t :=
  single_le_sum (fun l _ => edgeRow_nonneg d hp t l) (mem_univ i)

lemma edgeRestr_nonneg (hp : ∀ i j, 0 ≤ p i j) (t : Fin k) (i : Fin n) (j : Fin m) :
    0 ≤ edgeRestr p d t i j := by
  unfold edgeRestr
  split_ifs
  · exact div_nonneg (hp i j) (edgeMass_nonneg d hp t)
  · exact le_rfl

lemma edgeRestr_row (t : Fin k) (i : Fin n) :
    ∑ j, edgeRestr p d t i j = edgeRow p d t i / edgeMass p d t := by
  unfold edgeRestr edgeRow
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp

lemma edgeRestr_col (t : Fin k) (j : Fin m) :
    ∑ i, edgeRestr p d t i j = edgeCol p d t j / edgeMass p d t := by
  unfold edgeRestr edgeCol
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

lemma edgeRestr_time (c : Fin m → ℝ) (t : Fin k) (i : Fin n) (j : Fin m) :
    (∑ l, if c l = c j then edgeRestr p d t i l else 0) =
      edgeTime p d c t i j / edgeMass p d t := by
  unfold edgeRestr edgeTime
  rw [sum_div]
  apply sum_congr rfl
  intro l _
  split_ifs <;> simp

lemma edgeRestr_prob (t : Fin k) (ht : 0 < edgeMass p d t) :
    (∑ i, ∑ j, edgeRestr p d t i j) = 1 := by
  simp_rw [edgeRestr_row]
  rw [← sum_div, ← edgeMass, div_self ht.ne']

lemma edgeRestr_support (hp : ∀ i j, 0 ≤ p i j)
    (t : Fin k) (i : Fin n) (j : Fin m) (hij : 0 < edgeRestr p d t i j) :
    0 < p i j ∧ d i j = t := by
  unfold edgeRestr at hij
  split_ifs at hij with hd
  · exact ⟨((div_pos_iff.mp hij).resolve_right
      (fun hh => (not_lt_of_ge (hp i j) hh.1))).1, hd⟩
  · exact (lt_irrefl 0 hij).elim

lemma le_edgeTime (hp : ∀ i j, 0 ≤ p i j) (c : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    p i j ≤ edgeTime p d c (d i j) i j := by
  have hh := single_le_sum (s := univ)
    (f := fun l => if c l = c j then (if d i l = d i j then p i l else 0) else 0)
    (fun l _ => by split_ifs <;> first | exact hp i l | exact le_rfl) (mem_univ j)
  simpa [edgeTime] using hh

lemma edgeTime_le (hp : ∀ i j, 0 ≤ p i j) (c : Fin m → ℝ)
    (t : Fin k) (i : Fin n) (j : Fin m) :
    edgeTime p d c t i j ≤ ∑ l, if c l = c j then p i l else 0 := by
  apply sum_le_sum
  intro l _
  split_ifs <;> first | exact le_rfl | exact hp i l

lemma edge_mixture_entry (hp : ∀ i j, 0 ≤ p i j) (c : Fin m → ℝ)
    (i : Fin n) (j : Fin m) :
    (∑ t, edgeMass p d t * (edgeRestr p d t i j *
      (Real.log (edgeRestr p d t i j /
        ((∑ l, edgeRestr p d t i l) * ∑ l, edgeRestr p d t l j)) +
        2 * Real.log ((∑ l, if c l = c j then edgeRestr p d t i l else 0) /
          (∑ l, edgeRestr p d t i l))))) =
    p i j * (Real.log (p i j * edgeMass p d (d i j) /
      (edgeRow p d (d i j) i * edgeCol p d (d i j) j)) +
      2 * Real.log (edgeTime p d c (d i j) i j / edgeRow p d (d i j) i)) := by
  classical
  rw [sum_eq_single (d i j)]
  · rw [edgeRestr_row, edgeRestr_col, edgeRestr_time]
    by_cases hx : p i j = 0
    · simp [edgeRestr, hx]
    have hxpos : 0 < p i j := lt_of_le_of_ne (hp i j) (Ne.symm hx)
    have hr : 0 < edgeRow p d (d i j) i := hxpos.trans_le (le_edgeRow d hp i j)
    have hs : 0 < edgeCol p d (d i j) j := hxpos.trans_le (le_edgeCol d hp i j)
    have hP : 0 < edgeMass p d (d i j) := hr.trans_le (edgeRow_le_mass d hp _ i)
    simp only [edgeRestr, ite_true]
    have e1 : p i j / edgeMass p d (d i j) /
        (edgeRow p d (d i j) i / edgeMass p d (d i j) *
          (edgeCol p d (d i j) j / edgeMass p d (d i j))) =
        p i j * edgeMass p d (d i j) /
          (edgeRow p d (d i j) i * edgeCol p d (d i j) j) := by field_simp
    have e2 : edgeTime p d c (d i j) i j / edgeMass p d (d i j) /
        (edgeRow p d (d i j) i / edgeMass p d (d i j)) =
        edgeTime p d c (d i j) i j / edgeRow p d (d i j) i := by field_simp
    rw [e1, e2]
    field_simp
  · intro t _ ht
    simp [edgeRestr, Ne.symm ht]
  · intro hh
    exact (hh (mem_univ _)).elim

private lemma log_cost_le {x P R S r s T t : ℝ}
    (hx : 0 < x) (hP : 0 < P) (hP1 : P ≤ 1)
    (hR : 0 < R) (hS : 0 < S) (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) (htT : t ≤ T) :
    x * (Real.log (x * P / (r * s)) + 2 * Real.log (t / r)) -
      x * (Real.log (x / (R * S)) + 2 * Real.log (T / R)) ≤
      x * (Real.log (S / s) + 3 * Real.log (R / r)) := by
  have hT : 0 < T := ht.trans_le htT
  have hlogP := Real.log_nonpos hP.le hP1
  have hlogT := Real.log_le_log ht htT
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul hx.ne' hP.ne', Real.log_mul hr.ne' hs.ne',
    Real.log_div ht.ne' hr.ne', Real.log_div hx.ne' (by positivity),
    Real.log_mul hR.ne' hS.ne', Real.log_div hT.ne' hR.ne',
    Real.log_div hS.ne' hs.ne', Real.log_div hR.ne' hr.ne']
  nlinarith

lemma edge_mixture_entry_le (hp : ∀ i j, 0 ≤ p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1) (c : Fin m → ℝ) (i : Fin n) (j : Fin m) :
    p i j * (Real.log (p i j * edgeMass p d (d i j) /
      (edgeRow p d (d i j) i * edgeCol p d (d i j) j)) +
      2 * Real.log (edgeTime p d c (d i j) i j / edgeRow p d (d i j) i)) -
    p i j * (Real.log (p i j / ((∑ l, p i l) * ∑ l, p l j)) +
      2 * Real.log ((∑ l, if c l = c j then p i l else 0) / (∑ l, p i l))) ≤
    p i j * (Real.log ((∑ l, p l j) / edgeCol p d (d i j) j) +
      3 * Real.log ((∑ l, p i l) / edgeRow p d (d i j) i)) := by
  rcases (hp i j).eq_or_lt with hz | hx
  · simp [← hz]
  have hr := hx.trans_le (le_edgeRow d hp i j)
  have hs := hx.trans_le (le_edgeCol d hp i j)
  have hP := hr.trans_le (edgeRow_le_mass d hp _ i)
  have hP1 : edgeMass p d (d i j) ≤ 1 := by
    rw [← hprob, ← sum_edgeMass d]
    exact single_le_sum (fun t _ => edgeMass_nonneg d hp t) (mem_univ _)
  exact log_cost_le hx hP hP1 (hr.trans_le (edgeRow_le_row d hp _ i))
    (hs.trans_le (edgeCol_le_col d hp _ j)) hr hs
    (hx.trans_le (le_edgeTime d hp c i j)) (edgeTime_le d hp c _ i j)

lemma edge_row_entropy_le (hp : ∀ i j, 0 ≤ p i j) (i : Fin n) :
    (∑ j, p i j * Real.log ((∑ l, p i l) / edgeRow p d (d i j) i)) ≤
      (∑ l, p i l) * Real.log k := by
  classical
  have hgroup : (∑ j, p i j * Real.log ((∑ l, p i l) / edgeRow p d (d i j) i)) =
      ∑ t, edgeRow p d t i * Real.log ((∑ l, p i l) / edgeRow p d t i) := by
    rw [← sum_fiberwise univ (d i)
      (fun j => p i j * Real.log ((∑ l, p i l) / edgeRow p d (d i j) i))]
    apply sum_congr rfl
    intro t _
    have heq : ∀ j ∈ univ.filter (fun j => d i j = t),
        p i j * Real.log ((∑ l, p i l) / edgeRow p d (d i j) i) =
          p i j * Real.log ((∑ l, p i l) / edgeRow p d t i) := by
      intro j hj
      rw [(mem_filter.mp hj).2]
    rw [sum_congr rfl heq, ← sum_mul]
    simp only [edgeRow, sum_filter]
  rw [hgroup]
  have hb := Submission.Lib.BR3Transport.sum_mul_log_mass_le
    (fun t => edgeRow p d t i) (fun t => edgeRow_nonneg d hp t i)
  rw [sum_edgeRow d] at hb
  simp only [Fintype.card_fin] at hb
  convert hb using 1
  apply sum_congr rfl
  intro t _
  rcases (edgeRow_nonneg d hp t i).eq_or_lt with hz | ht
  · simp [← hz]
  · rw [Real.log_div (ht.trans_le (edgeRow_le_row d hp t i)).ne' ht.ne']

lemma edge_col_entropy_le (hp : ∀ i j, 0 ≤ p i j) (j : Fin m) :
    (∑ i, p i j * Real.log ((∑ l, p l j) / edgeCol p d (d i j) j)) ≤
      (∑ l, p l j) * Real.log k := by
  have hh := edge_row_entropy_le (fun j i => d i j) (fun j i => hp i j) j
  exact hh

lemma logTransport_edge_mixture_le (hp : ∀ i j, 0 ≤ p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1) (c : Fin m → ℝ) :
    (∑ t, edgeMass p d t * logTransport (edgeRestr p d t)
      (fun i => ∑ j, edgeRestr p d t i j) (fun j => ∑ i, edgeRestr p d t i j) c) ≤
      logTransport p (fun i => ∑ j, p i j) (fun j => ∑ i, p i j) c +
        4 * Real.log k := by
  classical
  have hmix : (∑ t, edgeMass p d t * logTransport (edgeRestr p d t)
      (fun i => ∑ j, edgeRestr p d t i j) (fun j => ∑ i, edgeRestr p d t i j) c) =
      ∑ i, ∑ j, p i j * (Real.log (p i j * edgeMass p d (d i j) /
        (edgeRow p d (d i j) i * edgeCol p d (d i j) j)) +
        2 * Real.log (edgeTime p d c (d i j) i j / edgeRow p d (d i j) i)) := by
    have hexp (t : Fin k) : edgeMass p d t * logTransport (edgeRestr p d t)
        (fun i => ∑ j, edgeRestr p d t i j) (fun j => ∑ i, edgeRestr p d t i j) c =
        ∑ i, ∑ j, edgeMass p d t * (edgeRestr p d t i j *
          (Real.log (edgeRestr p d t i j /
            ((∑ l, edgeRestr p d t i l) * ∑ l, edgeRestr p d t l j)) +
            2 * Real.log ((∑ l, if c l = c j then edgeRestr p d t i l else 0) /
              (∑ l, edgeRestr p d t i l)))) := by
      unfold logTransport
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_sum _ _ _
    simp_rw [hexp]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _ => edge_mixture_entry d hp c i j
  have hentry := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => edge_mixture_entry_le d hp hprob c i j
  have hr := sum_le_sum (s := univ) fun i _ => edge_row_entropy_le d hp i
  have hc := sum_le_sum (s := univ) fun j _ => edge_col_entropy_le d hp j
  rw [← sum_mul, hprob, one_mul] at hr
  have hprobcol : (∑ j, ∑ i, p i j) = 1 := by rw [sum_comm]; exact hprob
  rw [← sum_mul, hprobcol, one_mul] at hc
  have heq : (∑ i, ∑ j, p i j *
      (Real.log ((∑ l, p l j) / edgeCol p d (d i j) j) +
        3 * Real.log ((∑ l, p i l) / edgeRow p d (d i j) i))) =
      (∑ j, ∑ i, p i j * Real.log ((∑ l, p l j) / edgeCol p d (d i j) j)) +
        3 * (∑ i, ∑ j, p i j * Real.log ((∑ l, p i l) / edgeRow p d (d i j) i)) := by
    simp only [mul_add, mul_left_comm, sum_add_distrib, mul_sum]
    rw [sum_comm (f := fun i j => p i j * Real.log ((∑ l, p l j) / edgeCol p d (d i j) j))]
  rw [heq] at hentry
  simp only [sum_sub_distrib] at hentry
  rw [hmix]
  change _ ≤ logTransport p _ _ c + _
  unfold logTransport
  linarith

end EdgeTags

lemma capMassBound_of_domination {n : ℕ} {ρ γ L h P : ℝ}
    {μ μ' : Fin n → ℝ} {V A₀ : Fin n → ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hP : 0 < P)
    (hdom : ∀ i, μ' i ≤ μ i / P) (hcap : CapMassBound ρ γ L μ V A₀ h) :
    CapMassBound ρ γ L μ' V A₀ (h + Real.log (1 / P) / Real.log (1 / ρ)) := by
  intro B A R Z W hB hBA hAL hR
  calc
    _ ≤ ∑ i ∈ univ.filter (fun i =>
        |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧
        |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i / P :=
      sum_le_sum fun i _ => hdom i
    _ = (∑ i ∈ univ.filter (fun i =>
        |((V i - Z) * R).re| ≤ ρ ^ B ∧ |((V i - Z) * R).im| ≤ ρ ^ A ∧
        |((A₀ i - W) * R).re| ≤ ρ ^ B ∧ |((A₀ i - W) * R).im| ≤ ρ ^ A), μ i) / P :=
      (sum_div _ _ _).symm
    _ ≤ ρ ^ ((1 + γ) * B + (1 - γ) * A - h) / P :=
      div_le_div_of_nonneg_right (hcap B A R Z W hB hBA hAL hR) hP.le
    _ = _ := by
      rw [show (1 + γ) * B + (1 - γ) * A -
        (h + Real.log (1 / P) / Real.log (1 / ρ)) =
        ((1 + γ) * B + (1 - γ) * A - h) -
          Real.log (1 / P) / Real.log (1 / ρ) by ring]
      exact (Submission.Obl.br3_variable_shape_cap_standardization.rpow_level_shift
        hρ hρ1 hP _).symm

/-- A positive edge class is a finite test with unchanged geometric data. -/
noncomputable def conditionData {γ ρ a : ℝ} (F : FiniteCapData γ ρ a)
    {k : ℕ} (d : Fin F.n → Fin F.m → Fin k) (t : Fin k)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 < edgeMass F.p d t) :
    FiniteCapData γ ρ a where
  n := F.n
  m := F.m
  p := edgeRestr F.p d t
  μ := fun i => ∑ j, edgeRestr F.p d t i j
  ν := fun j => ∑ i, edgeRestr F.p d t i j
  V := F.V
  A₀ := F.A₀
  c := F.c
  r := F.r
  z := F.z
  w := F.w
  h := F.h + Real.log (1 / edgeMass F.p d t) / Real.log (1 / ρ)
  nonneg := edgeRestr_nonneg d F.nonneg t
  prob := edgeRestr_prob d t ht
  row := fun _ => rfl
  col := fun _ => rfl
  norm := F.norm
  time := F.time
  sep := F.sep
  compat := fun i j hij => F.compat i j (edgeRestr_support d F.nonneg t i j hij).1
  cap := capMassBound_of_domination hρ hρ1 ht (fun i => by
    rw [edgeRestr_row, F.row i]
    exact div_le_div_of_nonneg_right (edgeRow_le_row d F.nonneg t i) ht.le) F.cap

/-- The excess formula also makes sense for zero-mass classes. Their
contribution to the weighted average is zero. -/
noncomputable def conditionExcess {γ ρ a : ℝ} (F : FiniteCapData γ ρ a)
    {k : ℕ} (d : Fin F.n → Fin F.m → Fin k) (t : Fin k) : ℝ :=
  (1 - γ) * a - logTransport (edgeRestr F.p d t)
    (fun i => ∑ j, edgeRestr F.p d t i j)
    (fun j => ∑ i, edgeRestr F.p d t i j) F.c / Real.log (1 / ρ) -
    (F.h + Real.log (1 / edgeMass F.p d t) / Real.log (1 / ρ))

lemma conditionData_excess {γ ρ a : ℝ} (F : FiniteCapData γ ρ a)
    {k : ℕ} (d : Fin F.n → Fin F.m → Fin k) (t : Fin k)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 < edgeMass F.p d t) :
    (conditionData F d t hρ hρ1 ht).excess = conditionExcess F d t := rfl

/-- Conditioning on a finite edge tag costs at most five times its
normalized log-cardinality, including the exact cap-level shifts. -/
theorem excess_le_condition_mixture {γ ρ a : ℝ} (F : FiniteCapData γ ρ a)
    {k : ℕ} (d : Fin F.n → Fin F.m → Fin k) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    F.excess ≤ (∑ t, edgeMass F.p d t * conditionExcess F d t) +
      5 * Real.log k / Real.log (1 / ρ) := by
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hPsum : ∑ t, edgeMass F.p d t = 1 := by rw [sum_edgeMass, F.prob]
  have hb := logTransport_edge_mixture_le d F.nonneg F.prob F.c
  have hrow : (fun i => ∑ j, F.p i j) = F.μ := (funext F.row).symm
  have hcol : (fun j => ∑ i, F.p i j) = F.ν := (funext F.col).symm
  rw [hrow, hcol] at hb
  have hd := div_le_div_of_nonneg_right hb hell.le
  rw [add_div] at hd
  have he := Submission.Lib.BR3Transport.sum_mul_log_mass_le
    (edgeMass F.p d) (edgeMass_nonneg d F.nonneg)
  rw [hPsum, Real.log_one] at he
  simp only [Fintype.card_fin, zero_sub, mul_neg, sum_neg_distrib, one_mul] at he
  have hent : (∑ t, edgeMass F.p d t * Real.log (1 / edgeMass F.p d t)) ≤
      Real.log k := by
    simpa only [one_div, Real.log_inv, mul_neg, sum_neg_distrib] using he
  have hde := div_le_div_of_nonneg_right hent hell.le
  have hm : (∑ t, edgeMass F.p d t * conditionExcess F d t) =
      (1 - γ) * a - F.h -
        (∑ t, edgeMass F.p d t * logTransport (edgeRestr F.p d t)
          (fun i => ∑ j, edgeRestr F.p d t i j)
          (fun j => ∑ i, edgeRestr F.p d t i j) F.c) / Real.log (1 / ρ) -
        (∑ t, edgeMass F.p d t * Real.log (1 / edgeMass F.p d t)) / Real.log (1 / ρ) := by
    have hpoint (t : Fin k) : edgeMass F.p d t * conditionExcess F d t =
        edgeMass F.p d t * ((1 - γ) * a - F.h) -
          (edgeMass F.p d t * logTransport (edgeRestr F.p d t)
            (fun i => ∑ j, edgeRestr F.p d t i j)
            (fun j => ∑ i, edgeRestr F.p d t i j) F.c) / Real.log (1 / ρ) -
          (edgeMass F.p d t * Real.log (1 / edgeMass F.p d t)) / Real.log (1 / ρ) := by
      unfold conditionExcess
      ring
    simp_rw [hpoint]
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, hPsum, one_mul,
      ← sum_div, ← sum_div]
  rw [hm]
  unfold FiniteCapData.excess
  simp only [div_eq_mul_inv] at hd hde ⊢
  linarith only [hd, hde]

end Submission.Obl.br3_near_extremizer_coarse_angle_selection
