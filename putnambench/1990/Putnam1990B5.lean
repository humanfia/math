import Mathlib

open Filter Polynomial Topology Nat

abbrev putnam_1990_b5_solution : Prop := True
-- True

noncomputable section

namespace Putnam1990B5

def alternates (i : ℕ) (x : ℝ) : Prop := if Even i then x < 0 else 0 < x

def trunc (a : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (n + 1), a i • X ^ i

def Good (n : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ y : ℕ → ℝ,
    (∀ i ≤ n, alternates i (a i)) ∧
    (∀ i < n, y i < y (i + 1)) ∧
    (∀ i ≤ n, alternates i ((trunc a n).eval (y i)))

lemma coeff_trunc_top (a : ℕ → ℝ) (n : ℕ) :
    (trunc a n).coeff n = a n := by
  classical
  simp [trunc, Polynomial.coeff_smul, Polynomial.coeff_X_pow]

lemma natDegree_trunc_le (a : ℕ → ℝ) (n : ℕ) :
    (trunc a n).natDegree ≤ n := by
  classical
  unfold trunc
  refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range (n + 1))
    (fun i => a i • (X ^ i : Polynomial ℝ)) ?_
  intro i hi
  exact (Polynomial.natDegree_smul_le (a i) (X ^ i : Polynomial ℝ)).trans
    ((Polynomial.natDegree_X_pow_le i).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

lemma natDegree_trunc_eq (a : ℕ → ℝ) {n : ℕ} (ha : a n ≠ 0) :
    (trunc a n).natDegree = n := by
  classical
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_trunc_le a n
  · simpa [coeff_trunc_top] using ha

lemma trunc_update_succ (a : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    trunc (Function.update a (n + 1) c) (n + 1) = trunc a n + c • X ^ (n + 1) := by
  classical
  unfold trunc
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro x hx
    have hxne : x ≠ n + 1 := _root_.ne_of_lt (Finset.mem_range.mp hx)
    simp [Function.update, hxne]
  · simp [Function.update]

lemma alternates_add_of_abs_lt {i : ℕ} {x e : ℝ}
    (hx : alternates i x) (he : |e| < |x|) : alternates i (x + e) := by
  by_cases hi : Even i
  · have hxneg : x < 0 := by simpa [alternates, hi] using hx
    have habs : |x| = -x := abs_of_neg hxneg
    have he_le : e ≤ |e| := le_abs_self e
    have : e < -x := lt_of_le_of_lt he_le (by simpa [habs] using he)
    have hxeneg : x + e < 0 := by linarith
    simpa [alternates, hi] using hxeneg
  · have hxpos : 0 < x := by simpa [alternates, hi] using hx
    have habs : |x| = x := abs_of_pos hxpos
    have hneg_le : -e ≤ |e| := neg_le_abs e
    have : -e < x := lt_of_le_of_lt hneg_le (by simpa [habs] using he)
    have hxepos : 0 < x + e := by linarith
    simpa [alternates, hi] using hxepos

lemma alternates_ne_zero {i : ℕ} {x : ℝ} (hx : alternates i x) : x ≠ 0 := by
  by_cases hi : Even i
  · exact ne_of_lt (by simpa [alternates, hi] using hx)
  · exact ne_of_gt (by simpa [alternates, hi] using hx)

lemma exists_root_between_of_alternates (p : Polynomial ℝ) {a b : ℝ} (hab : a < b)
    {i : ℕ} (ha : alternates i (p.eval a)) (hb : alternates (i + 1) (p.eval b)) :
    ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  by_cases hi : Even i
  · have hpa : p.eval a < 0 := by simpa [alternates, hi] using ha
    have hi1 : ¬ Even (i + 1) := by simp [Nat.even_add_one, hi]
    have hpb : 0 < p.eval b := by simpa [alternates, hi1] using hb
    rcases (intermediate_value_Ioo hab.le p.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (p.eval a) (p.eval b) by exact ⟨hpa, hpb⟩)) with
      ⟨x, hx, hfx⟩
    exact ⟨x, hx, hfx⟩
  · have hpa : 0 < p.eval a := by simpa [alternates, hi] using ha
    have hi1 : Even (i + 1) := by simp [Nat.even_add_one, hi]
    have hpb : p.eval b < 0 := by simpa [alternates, hi1] using hb
    rcases (intermediate_value_Ioo' hab.le p.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (p.eval b) (p.eval a) by exact ⟨hpb, hpa⟩)) with
      ⟨x, hx, hfx⟩
    exact ⟨x, hx, hfx⟩

lemma card_roots_toFinset_eq_of_alternates (p : Polynomial ℝ) {n : ℕ}
    (hdeg : p.natDegree ≤ n) (y : ℕ → ℝ)
    (hy : ∀ i < n, y i < y (i + 1))
    (hsign : ∀ i ≤ n, alternates i (p.eval (y i))) :
    p.roots.toFinset.card = n := by
  classical
  have hp : p ≠ 0 := by
    have h0 := hsign 0 (Nat.zero_le n)
    have hne : p.eval (y 0) ≠ 0 := by
      have hneg : p.eval (y 0) < 0 := by simpa [alternates] using h0
      exact ne_of_lt hneg
    intro hp0
    exact hne (by simp [hp0])
  have hy_le : ∀ {i j : ℕ}, i ≤ j → j ≤ n → y i ≤ y j := by
    intro i j hij hjn
    induction hij with
    | refl => exact le_rfl
    | @step k hik ih =>
        exact (ih (Nat.le_of_succ_le hjn)).trans (le_of_lt (hy k hjn))
  have hex : ∀ k : Fin n, ∃ x ∈ Set.Ioo (y k.val) (y (k.val + 1)), p.eval x = 0 := by
    intro k
    exact exists_root_between_of_alternates p (hy k.val k.isLt)
      (hsign k.val (Nat.le_of_lt k.isLt))
      (hsign (k.val + 1) (Nat.succ_le_of_lt k.isLt))
  let r : Fin n → ℝ := fun k => Classical.choose (hex k)
  have hrmem : ∀ k : Fin n, r k ∈ p.roots.toFinset := by
    intro k
    have hroot : p.eval (r k) = 0 := (Classical.choose_spec (hex k)).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    simpa [Polynomial.IsRoot] using hroot
  have hrleft : ∀ k : Fin n, y k.val < r k := by
    intro k
    exact (Classical.choose_spec (hex k)).1.1
  have hrright : ∀ k : Fin n, r k < y (k.val + 1) := by
    intro k
    exact (Classical.choose_spec (hex k)).1.2
  have hr_lt_of_lt : ∀ {i j : Fin n}, i.val < j.val → r i < r j := by
    intro i j hij
    calc
      r i < y (i.val + 1) := hrright i
      _ ≤ y j.val := hy_le (Nat.succ_le_of_lt hij) (Nat.le_of_lt j.isLt)
      _ < r j := hrleft j
  have hinj : Function.Injective r := by
    intro i j hij
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have : r i < r j := hr_lt_of_lt hlt
      exact (ne_of_lt this hij).elim
    · exact heq
    · have : r j < r i := hr_lt_of_lt hgt
      exact (ne_of_gt this hij).elim
  let rootSet : Finset ℝ := Finset.univ.image r
  have hrootcard : rootSet.card = n := by
    simp [rootSet, Finset.card_image_of_injective, hinj]
  have hsubset : rootSet ⊆ p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _hk, rfl⟩
    exact hrmem k
  have hlower : n ≤ p.roots.toFinset.card := by
    rw [← hrootcard]
    exact Finset.card_le_card hsubset
  have hupper : p.roots.toFinset.card ≤ n := by
    exact (Multiset.toFinset_card_le p.roots).trans ((Polynomial.card_roots' p).trans hdeg)
  exact le_antisymm hupper hlower

lemma base_good : Good 0 (fun _ : ℕ => (-1 : ℝ)) := by
  refine ⟨fun _ => 0, ?_, ?_, ?_⟩
  · intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    simp [alternates]
  · intro i hi
    omega
  · intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    simp [alternates, trunc]

lemma extend_good {n : ℕ} {a : ℕ → ℝ} (hgood : Good n a) :
    ∃ a' : ℕ → ℝ, (∀ i ≤ n, a' i = a i) ∧ Good (n + 1) a' := by
  classical
  rcases hgood with ⟨y, hcoeff, hy, hsign⟩
  let p : Polynomial ℝ := trunc a n
  let vals : Finset ℝ := (Finset.range (n + 1)).image fun i => |p.eval (y i)|
  have hvals_nonempty : vals.Nonempty := by
    refine ⟨|p.eval (y 0)|, ?_⟩
    refine Finset.mem_image.mpr ⟨0, ?_, rfl⟩
    simp
  have hvals_pos : ∀ v ∈ vals, 0 < v := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    have hile : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact abs_pos.mpr (alternates_ne_zero (hsign i hile))
  let m : ℝ := vals.min' hvals_nonempty
  have hm_pos : 0 < m := hvals_pos m (Finset.min'_mem vals hvals_nonempty)
  have hm_le : ∀ i ≤ n, m ≤ |p.eval (y i)| := by
    intro i hi
    exact Finset.min'_le vals _
      (Finset.mem_image.mpr ⟨i, by simpa [Nat.lt_succ_iff] using hi, rfl⟩)
  let M : ℝ := ∑ i ∈ Finset.range (n + 1), |y i| ^ (n + 1)
  have hM_nonneg : 0 ≤ M := by
    exact Finset.sum_nonneg (fun i _ => pow_nonneg (abs_nonneg (y i)) (n + 1))
  let δ : ℝ := m / (2 * (M + 1))
  have hden_pos : 0 < 2 * (M + 1) := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδM_lt_m : δ * M < m := by
    have hδM_le : δ * M ≤ m / 2 := by
      dsimp [δ]
      field_simp [hden_pos.ne']
      nlinarith [hM_nonneg]
    have hm_half : m / 2 < m := by linarith
    exact lt_of_le_of_lt hδM_le hm_half
  let c : ℝ := if Even (n + 1) then -δ else δ
  have hc_abs : |c| = δ := by
    by_cases hc : Even (n + 1)
    · simp [c, hc, abs_of_pos hδ_pos]
    · simp [c, hc, abs_of_pos hδ_pos]
  have hc_alt : alternates (n + 1) c := by
    by_cases hc : Even (n + 1)
    · have : c < 0 := by simp [c, hc, hδ_pos]
      simpa [alternates, hc] using this
    · have : 0 < c := by simp [c, hc, hδ_pos]
      simpa [alternates, hc] using this
  have hc_ne : c ≠ 0 := alternates_ne_zero hc_alt
  let a' : ℕ → ℝ := Function.update a (n + 1) c
  have hold : ∀ i ≤ n, a' i = a i := by
    intro i hi
    have hne : i ≠ n + 1 := by omega
    simp [a', hne]
  let q : Polynomial ℝ := trunc a' (n + 1)
  have hq_old : ∀ i ≤ n, alternates i (q.eval (y i)) := by
    intro i hi
    have hpow_mem : i ∈ Finset.range (n + 1) := by simpa [Nat.lt_succ_iff] using hi
    have hpow_le_M : |y i| ^ (n + 1) ≤ M := by
      exact Finset.single_le_sum
        (fun j _ => pow_nonneg (abs_nonneg (y j)) (n + 1)) hpow_mem
    have herr_le : |c * y i ^ (n + 1)| ≤ δ * M := by
      calc
        |c * y i ^ (n + 1)| = |c| * |y i ^ (n + 1)| := abs_mul _ _
        _ = δ * |y i| ^ (n + 1) := by rw [hc_abs, abs_pow]
        _ ≤ δ * M := mul_le_mul_of_nonneg_left hpow_le_M hδ_pos.le
    have herr_lt : |c * y i ^ (n + 1)| < |p.eval (y i)| :=
      lt_of_le_of_lt herr_le (lt_of_lt_of_le hδM_lt_m (hm_le i hi))
    have hqeval : q.eval (y i) = p.eval (y i) + c * y i ^ (n + 1) := by
      simp [q, p, a', trunc_update_succ, Polynomial.eval_add, Polynomial.eval_smul]
    rw [hqeval]
    exact alternates_add_of_abs_lt (hsign i hi) herr_lt
  have hq_top : a' (n + 1) ≠ 0 := by simpa [a'] using hc_ne
  have hq_natDegree : q.natDegree = n + 1 := by
    simpa [q] using natDegree_trunc_eq a' hq_top
  have hq_degree_pos : 0 < q.degree := by
    rw [← Polynomial.natDegree_pos_iff_degree_pos, hq_natDegree]
    exact Nat.succ_pos n
  have hq_lc : q.leadingCoeff = c := by
    rw [← Polynomial.coeff_natDegree, hq_natDegree]
    simp [q, coeff_trunc_top, a']
  obtain ⟨z, hz_gt, hz_alt⟩ : ∃ z, y n < z ∧ alternates (n + 1) (q.eval z) := by
    by_cases hcEven : Even (n + 1)
    · have hcneg : c < 0 := by simp [c, hcEven, hδ_pos]
      have htend : Tendsto (fun x => q.eval x) atTop atBot :=
        q.tendsto_atBot_of_leadingCoeff_nonpos hq_degree_pos (by rw [hq_lc]; exact hcneg.le)
      rcases ((eventually_gt_atTop (y n)).and (htend.eventually_lt_atBot (0 : ℝ))).exists with
        ⟨z, hzgt, hzneg⟩
      refine ⟨z, hzgt, ?_⟩
      simpa [alternates, hcEven] using hzneg
    · have hcpos : 0 < c := by simp [c, hcEven, hδ_pos]
      have htend : Tendsto (fun x => q.eval x) atTop atTop :=
        q.tendsto_atTop_of_leadingCoeff_nonneg hq_degree_pos (by rw [hq_lc]; exact hcpos.le)
      rcases ((eventually_gt_atTop (y n)).and (htend.eventually_gt_atTop (0 : ℝ))).exists with
        ⟨z, hzgt, hzpos⟩
      refine ⟨z, hzgt, ?_⟩
      simpa [alternates, hcEven] using hzpos
  let y' : ℕ → ℝ := Function.update y (n + 1) z
  refine ⟨a', hold, ⟨y', ?_, ?_, ?_⟩⟩
  · intro i hi
    by_cases hin : i ≤ n
    · rw [hold i hin]
      exact hcoeff i hin
    · have hi_eq : i = n + 1 := by omega
      subst i
      simpa [a'] using hc_alt
  · intro i hi
    by_cases hin : i < n
    · have hne_i : i ≠ n + 1 := by omega
      have hne_s : i + 1 ≠ n + 1 := by omega
      have hne_eq : i ≠ n := by omega
      simpa [y', Function.update, hne_i, hne_s, hne_eq] using hy i hin
    · have hi_eq : i = n := by omega
      subst i
      simp [y', hz_gt]
  · intro i hi
    by_cases hin : i ≤ n
    · have hne : i ≠ n + 1 := by omega
      rw [show y' i = y i by simp [y', hne]]
      exact hq_old i hin
    · have hi_eq : i = n + 1 := by omega
      subst i
      simpa [y'] using hz_alt

noncomputable def goodSeq : (n : ℕ) → {a : ℕ → ℝ // Good n a}
  | 0 => ⟨fun _ => (-1 : ℝ), base_good⟩
  | n + 1 =>
      let h := extend_good (goodSeq n).property
      ⟨Classical.choose h, (Classical.choose_spec h).2⟩

lemma goodSeq_succ_agree (n i : ℕ) (hi : i ≤ n) :
    (goodSeq (n + 1)).val i = (goodSeq n).val i := by
  change (Classical.choose (extend_good (goodSeq n).property)) i = (goodSeq n).val i
  exact (Classical.choose_spec (extend_good (goodSeq n).property)).1 i hi

lemma goodSeq_agree_of_le {i n : ℕ} (hin : i ≤ n) :
    (goodSeq n).val i = (goodSeq i).val i := by
  induction n with
  | zero =>
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hin
      subst i
      rfl
  | succ n ih =>
      by_cases hle : i ≤ n
      · calc
          (goodSeq (n + 1)).val i = (goodSeq n).val i := goodSeq_succ_agree n i hle
          _ = (goodSeq i).val i := ih hle
      · have hi_eq : i = n + 1 := by omega
        subst i
        rfl

noncomputable def finalA (i : ℕ) : ℝ := (goodSeq i).val i

lemma finalA_eq_goodSeq {i n : ℕ} (hin : i ≤ n) :
    finalA i = (goodSeq n).val i := by
  unfold finalA
  exact (goodSeq_agree_of_le hin).symm

lemma finalA_ne_zero (i : ℕ) : finalA i ≠ 0 := by
  rcases (goodSeq i).property with ⟨_, hcoeff, _, _⟩
  exact alternates_ne_zero (by simpa [finalA] using hcoeff i le_rfl)

lemma trunc_finalA_eq_goodSeq (n : ℕ) :
    trunc finalA n = trunc (goodSeq n).val n := by
  classical
  unfold trunc
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [finalA_eq_goodSeq hle]

lemma finalA_roots_card (n : ℕ) :
    (trunc finalA n).roots.toFinset.card = n := by
  rcases (goodSeq n).property with ⟨y, _, hy, hsign⟩
  have htrunc := trunc_finalA_eq_goodSeq n
  refine card_roots_toFinset_eq_of_alternates (trunc finalA n) (natDegree_trunc_le finalA n) y hy ?_
  intro i hi
  rw [htrunc]
  exact hsign i hi

lemma exists_sequence :
    ∃ a : ℕ → ℝ, (∀ i, a i ≠ 0) ∧
      (∀ n ≥ 1, (∑ i ∈ Finset.Iic n, a i • X ^ i : Polynomial ℝ).roots.toFinset.card = n) := by
  refine ⟨finalA, finalA_ne_zero, ?_⟩
  intro n hn
  have hcard := finalA_roots_card n
  simpa [trunc, Nat.range_succ_eq_Iic] using hcard

end Putnam1990B5

/--
Is there an infinite sequence $a_0,a_1,a_2,\dots$ of nonzero real numbers such that for $n=1,2,3,\dots$ the polynomial $p_n(x)=a_0+a_1x+a_2x^2+\cdots+a_nx^n$ has exactly $n$ distinct real roots?
-/
theorem putnam_1990_b5 :
    (∃ a : ℕ → ℝ, (∀ i, a i ≠ 0) ∧
      (∀ n ≥ 1, (∑ i ∈ Finset.Iic n, a i • X ^ i : Polynomial ℝ).roots.toFinset.card = n)) ↔
    putnam_1990_b5_solution := by
  constructor
  · intro _
    trivial
  · intro _
    exact Putnam1990B5.exists_sequence
