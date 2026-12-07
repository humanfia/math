import Mathlib

open Matrix Function

abbrev putnam_2012_a5_solution : Set (ℕ × ℕ) :=
  {q | let ⟨n, _⟩ := q; n = 1} ∪ {(2, 2)}
-- {q | let ⟨n, _⟩ := q; n = 1} ∪ {(2,2)}

private lemma putnam_2012_a5_iterate_add_one {F : Type*} [Field F] (k : ℕ) :
    ((fun x : Fin 1 → F => (1 : Fin 1 → F) + x)^[k] 0) = fun _ => (k : F) := by
  induction k with
  | zero =>
      ext i
      simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      ext i
      rw [ih]
      simp [Nat.cast_succ, add_comm]

private lemma putnam_2012_a5_four_cycle_no_dup {F : Type*} [Field F] [CharP F 2] :
    ¬(∃ i j : Finset.range 4, i ≠ j ∧
      ((fun x : Fin 2 → F => ![(1 : F) + x 0, x 0 + x 1])^[i + 1] 0 =
        (fun x : Fin 2 → F => ![(1 : F) + x 0, x 0 + x 1])^[j + 1] 0)) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h3 : (3 : F) = 1 := by
    calc
      (3 : F) = (2 : F) + 1 := by norm_num
      _ = 0 + 1 := by rw [h2]
      _ = 1 := by simp
  have h6 : (6 : F) = 0 := by
    calc
      (6 : F) = (2 : F) * 3 := by norm_num
      _ = 0 * 3 := by rw [h2]
      _ = 0 := by simp
  rintro ⟨i, j, hij, heq⟩
  fin_cases i <;> fin_cases j <;>
    simp [Function.iterate_succ_apply'] at hij heq <;>
    ring_nf at heq <;>
    simp [h2, h3, h6] at heq

private lemma putnam_2012_a5_iterate_card_eq_self_of_no_dup {α : Type*} [Fintype α]
    (f : α → α) (x : α)
    (h : ¬(∃ i j : Finset.range (Fintype.card α),
      i ≠ j ∧ f^[i + 1] x = f^[j + 1] x)) :
    f^[Fintype.card α] x = x := by
  classical
  let φ : Finset.range (Fintype.card α) → α := fun i => f^[i.1 + 1] x
  have hφinj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    exact h ⟨i, j, hne, hij⟩
  have hcard : Fintype.card (Finset.range (Fintype.card α)) = Fintype.card α := by
    simpa using Fintype.card_coe (Finset.range (Fintype.card α))
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard
  have hφsurj : Function.Surjective φ := hφinj.surjective_of_finite e
  obtain ⟨i, hi⟩ := hφsurj x
  have hi' : f^[i.1 + 1] x = x := by simpa [φ] using hi
  have hcardpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  have hi_lt_card : i.1 < Fintype.card α := Finset.mem_range.mp i.2
  have hikle : i.1 + 1 ≤ Fintype.card α := Nat.succ_le_of_lt hi_lt_card
  by_cases hlt : i.1 + 1 < Fintype.card α
  · let i' : Finset.range (Fintype.card α) := ⟨i.1 + 1, Finset.mem_range.mpr hlt⟩
    let j' : Finset.range (Fintype.card α) := ⟨0, Finset.mem_range.mpr hcardpos⟩
    have hne : i' ≠ j' := by
      intro h_eq
      have hv : i'.1 = j'.1 := congrArg Subtype.val h_eq
      dsimp [i', j'] at hv
      omega
    have hdup : f^[i' + 1] x = f^[j' + 1] x := by
      change f^[i.1 + 1 + 1] x = f^[0 + 1] x
      rw [show i.1 + 1 + 1 = (i.1 + 1) + 1 by omega]
      rw [Function.iterate_succ_apply']
      rw [hi']
      simp
    exact False.elim (h ⟨i', j', hne, hdup⟩)
  · have hik : i.1 + 1 = Fintype.card α := le_antisymm hikle (le_of_not_gt hlt)
    simpa [hik] using hi'

private lemma putnam_2012_a5_two_pow_ge_add_two {m : ℕ} (hm : 2 ≤ m) :
    m + 2 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm2 : 2 ≤ m
      · have ih' := ih hm2
        calc
          m + 1 + 2 ≤ 2 * (m + 2) := by omega
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih'
          _ = 2 ^ (m + 1) := by ring
      · have hmle : m ≤ 1 := by omega
        interval_cases m
        · omega
        · norm_num

private lemma putnam_2012_a5_large_power {n p : ℕ} (hn : 0 < n) (hp : Nat.Prime p)
    (hnot : ¬ (n = 1 ∨ n = 2 ∧ p = 2)) : n + 1 ≤ p ^ (n - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hn2 : n = 2
  · subst n
    have hpne2 : p ≠ 2 := by
      intro hp_eq
      exact hnot (Or.inr ⟨rfl, hp_eq⟩)
    have hpge3 : 3 ≤ p := by omega
    simpa using hpge3
  · have hnne1 : n ≠ 1 := by
      intro hn1
      exact hnot (Or.inl hn1)
    have hnge3 : 3 ≤ n := by omega
    have hbase : 2 ^ (n - 1) ≤ p ^ (n - 1) := Nat.pow_le_pow_left hp2 (n - 1)
    have htwo : n + 1 ≤ 2 ^ (n - 1) := by
      have hm : 2 ≤ n - 1 := by omega
      have h := putnam_2012_a5_two_pow_ge_add_two hm
      have hn_eq : n - 1 + 2 = n + 1 := by omega
      simpa [hn_eq] using h
    exact htwo.trans hbase

private lemma putnam_2012_a5_end_freshman {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FaithfulSMul F (Module.End F V)]
    (p m : ℕ) [Fact p.Prime] [CharP F p]
    (B T : Module.End F V) (hT : T = 1 + B) :
    (T ^ (p ^ m) : Module.End F V) = 1 + B ^ (p ^ m) := by
  haveI : CharP (Module.End F V) p := charP_of_injective_algebraMap' F p
  have hcomm : Commute (1 : Module.End F V) B := by simp [Commute]
  calc
    (T ^ (p ^ m) : Module.End F V) = (1 + B) ^ (p ^ m) := by rw [hT]
    _ = 1 ^ (p ^ m) + B ^ (p ^ m) := by
      simpa using add_pow_char_pow_of_commute (p := p) (n := m) hcomm
    _ = 1 + B ^ (p ^ m) := by simp

private lemma putnam_2012_a5_property_mem_solution
  (n p : ℕ)
  (hn : n > 0)
  (hp : Nat.Prime p)
  {F : Type*} [Field F] [Fintype F]
  (hK : Fintype.card F = p)
  (G : Matrix (Fin n) (Fin n) F → (Fin n → F) → (Fin n → F) → (Fin n → F))
  (hG : ∀ M v x, G M v x = v + mulVec M x)
  (hprop : ∃ᵉ (M : Matrix (Fin n) (Fin n) F) (v : (Fin n → F)),
      ¬(∃ i j : Finset.range (p^n), i ≠ j ∧
        (G M v)^[i + 1] 0 = (G M v)^[j + 1] 0)) :
  n = 1 ∨ n = 2 ∧ p = 2 := by
  classical
  by_contra hnot
  rcases hprop with ⟨M, v, hnodup⟩
  letI : Fact p.Prime := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_prime hK
  have hcardV : Fintype.card (Fin n → F) = p ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, hK]
  have hnodup_card : ¬(∃ i j : Finset.range (Fintype.card (Fin n → F)),
      i ≠ j ∧ (G M v)^[i + 1] 0 = (G M v)^[j + 1] 0) := by
    simpa [hcardV] using hnodup
  have hperiod_card : (G M v)^[Fintype.card (Fin n → F)] 0 = 0 :=
    putnam_2012_a5_iterate_card_eq_self_of_no_dup (G M v) (0 : Fin n → F) hnodup_card
  have hperiod : (G M v)^[p ^ n] 0 = 0 := by simpa [hcardV] using hperiod_card
  let a : Option (Fin n) → F := fun o => match o with | none => 1 | some _ => 0
  let T : Module.End F (Option (Fin n) → F) :=
  { toFun := fun y o =>
      match o with
      | none => y none
      | some i => y none * v i + M.mulVec (fun j => y (some j)) i
    map_add' := by
      intro y z
      ext o
      cases o with
      | none => simp
      | some i =>
          simp [Matrix.mulVec, add_mul, add_assoc, add_left_comm]
          change (fun j => M i j) ⬝ᵥ ((fun j => y (some j)) + fun j => z (some j)) =
            (fun j => M i j) ⬝ᵥ (fun j => y (some j)) +
              (fun j => M i j) ⬝ᵥ (fun j => z (some j))
          rw [dotProduct_add]
    map_smul' := by
      intro c y
      ext o
      cases o with
      | none => simp
      | some i =>
          simp [Matrix.mulVec, mul_add, mul_assoc]
          change (fun j => M i j) ⬝ᵥ (c • fun j => y (some j)) =
            c * ((fun j => M i j) ⬝ᵥ fun j => y (some j))
          rw [dotProduct_smul]
          rfl }
  have hT_none : ∀ k : ℕ, (T ^ k) a none = 1 := by
    intro k
    induction k with
    | zero => simp [a]
    | succ k ih =>
        rw [pow_succ', Module.End.mul_apply]
        simpa [T] using ih
  have hT_some : ∀ k : ℕ, ∀ i : Fin n, (T ^ k) a (some i) = ((G M v)^[k] 0) i := by
    intro k
    induction k with
    | zero =>
        intro i
        simp [a]
    | succ k ih =>
        intro i
        rw [pow_succ', Module.End.mul_apply]
        rw [Function.iterate_succ_apply']
        rw [hG]
        simp [T, hT_none k, ih]
  have hTq : (T ^ (p ^ n)) a = a := by
    ext o
    cases o with
    | none => simp [a, hT_none]
    | some i =>
        have hc := congrFun hperiod i
        simpa [a, hT_some (p ^ n) i] using hc
  let B : Module.End F (Option (Fin n) → F) := T - 1
  have hT_eq : T = 1 + B := by
    dsimp [B]
    abel
  have hfresh_q : (T ^ (p ^ n) : Module.End F (Option (Fin n) → F)) =
      1 + B ^ (p ^ n) :=
    putnam_2012_a5_end_freshman p n B T hT_eq
  have hBq : (B ^ (p ^ n)) a = 0 := by
    have happ := congrArg (fun L : Module.End F (Option (Fin n) → F) => L a) hfresh_q
    have happ' : a = a + (B ^ (p ^ n)) a := by simpa [hTq] using happ
    have hcancel : a + (B ^ (p ^ n)) a = a + 0 := by simpa using happ'.symm
    exact add_left_cancel hcancel
  have hmemq : a ∈ LinearMap.ker (B ^ (p ^ n)) := by
    simpa [LinearMap.mem_ker] using hBq
  have hmemfin : a ∈ LinearMap.ker (B ^ Module.finrank F (Option (Fin n) → F)) :=
    Module.End.ker_pow_le_ker_pow_finrank B (p ^ n) hmemq
  have hBfin : (B ^ Module.finrank F (Option (Fin n) → F)) a = 0 := by
    simpa [LinearMap.mem_ker] using hmemfin
  have hfinrank : Module.finrank F (Option (Fin n) → F) = n + 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin]
  let r := p ^ (n - 1)
  have hle_r : Module.finrank F (Option (Fin n) → F) ≤ r := by
    dsimp [r]
    rw [hfinrank]
    exact putnam_2012_a5_large_power hn hp hnot
  have hBr : (B ^ r) a = 0 := by
    rw [← Nat.sub_add_cancel hle_r, pow_add, Module.End.mul_apply]
    rw [hBfin]
    simp
  have hfresh_r : (T ^ r : Module.End F (Option (Fin n) → F)) = 1 + B ^ r := by
    dsimp [r]
    exact putnam_2012_a5_end_freshman p (n - 1) B T hT_eq
  have hTr : (T ^ r) a = a := by
    calc
      (T ^ r) a = (1 + B ^ r : Module.End F (Option (Fin n) → F)) a := by rw [hfresh_r]
      _ = a := by simp [hBr]
  have hfr : (G M v)^[r] 0 = 0 := by
    ext i
    have hc := congrFun hTr (some i)
    simpa [a, hT_some r i] using hc
  have hrpos : 0 < r := by
    dsimp [r]
    exact Nat.pow_pos (a := p) (n := n - 1) hp.pos
  have hrlt : r < p ^ n := by
    dsimp [r]
    rw [← Nat.sub_add_cancel hn]
    exact Nat.pow_lt_pow_succ (a := p) (n := n - 1) hp.one_lt
  have hqpos : 0 < p ^ n := Nat.pow_pos (a := p) (n := n) hp.pos
  let i' : Finset.range (p ^ n) := ⟨r, Finset.mem_range.mpr hrlt⟩
  let j' : Finset.range (p ^ n) := ⟨0, Finset.mem_range.mpr hqpos⟩
  have hne : i' ≠ j' := by
    intro h_eq
    have hv : i'.1 = j'.1 := congrArg Subtype.val h_eq
    dsimp [i', j'] at hv
    omega
  have hdup : (G M v)^[i' + 1] 0 = (G M v)^[j' + 1] 0 := by
    change (G M v)^[r + 1] 0 = (G M v)^[0 + 1] 0
    rw [Function.iterate_succ_apply']
    rw [hfr]
    simp
  exact hnodup ⟨i', j', hne, hdup⟩

/--
Let $\FF_p$ denote the field of integers modulo a prime $p$, and let $n$ be a positive integer. Let $v$ be a fixed vector in $\FF_p^n$, let $M$ be an $n \times n$ matrix with entries of $\FF_p$, and define $G: \FF_p^n \to \FF_p^n$ by $G(x) = v + Mx$. Let $G^{(k)}$ denote the $k$-fold composition of $G$ with itself, that is, $G^{(1)}(x) = G(x)$ and $G^{(k+1)}(x) = G(G^{(k)}(x))$. Determine all pairs $p, n$ for which there exist $v$ and $M$ such that the $p^n$ vectors $G^{(k)}(0)$, $k=1,2,\dots,p^n$ are distinct.
-/
theorem putnam_2012_a5
  (n p : ℕ)
  (hn : n > 0)
  (hp : Nat.Prime p)
  {F : Type*} [Field F] [Fintype F]
  (hK : Fintype.card F = p)
  (G : Matrix (Fin n) (Fin n) F → (Fin n → F) → (Fin n → F) → (Fin n → F))
  (hG : ∀ M v x, G M v x = v + mulVec M x) :
  (n, p) ∈ putnam_2012_a5_solution ↔
    ∃ᵉ (M : Matrix (Fin n) (Fin n) F) (v : (Fin n → F)),
      ¬(∃ i j : Finset.range (p^n), i ≠ j ∧ (G M v)^[i + 1] 0 = (G M v)^[j + 1] 0) :=
by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_prime hK
  have hmem :
      (n, p) ∈ putnam_2012_a5_solution ↔ n = 1 ∨ n = 2 ∧ p = 2 := by
    simp [putnam_2012_a5_solution]
    tauto
  rw [hmem]
  constructor
  · intro hsol
    rcases hsol with hn1 | h22
    · subst n
      refine ⟨1, (1 : Fin 1 → F), ?_⟩
      have hmap : G (1 : Matrix (Fin 1) (Fin 1) F) (1 : Fin 1 → F) =
          fun x => (1 : Fin 1 → F) + x := by
        funext x
        rw [hG]
        simp [Matrix.one_mulVec]
      rintro ⟨i, j, hij, heq⟩
      have hcast : ((i.1 + 1 : ℕ) : F) = ((j.1 + 1 : ℕ) : F) := by
        have hc := congrFun heq 0
        simpa [hmap, putnam_2012_a5_iterate_add_one] using hc
      have hmod : i.1 + 1 ≡ j.1 + 1 [MOD p] :=
        (CharP.natCast_eq_natCast F p).1 hcast
      have hmodij : i.1 ≡ j.1 [MOD p] := Nat.ModEq.add_right_cancel' 1 hmod
      have hi_lt : i.1 < p := by simpa using Finset.mem_range.mp i.2
      have hj_lt : j.1 < p := by simpa using Finset.mem_range.mp j.2
      have hval : i.1 = j.1 := hmodij.eq_of_lt_of_lt hi_lt hj_lt
      exact hij (Subtype.ext hval)
    · rcases h22 with ⟨hn2, hp2⟩
      subst n
      cases hp2
      letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      haveI : CharP F 2 := charP_of_card_eq_prime hK
      refine ⟨(!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) F), (![1, 0] : Fin 2 → F), ?_⟩
      have hmap : G (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) F)
          (![1, 0] : Fin 2 → F) =
          fun x => ![(1 : F) + x 0, x 0 + x 1] := by
        funext x
        rw [hG]
        ext i
        fin_cases i
        · simp
          rfl
        · simp
          rfl
      simpa [hmap] using (putnam_2012_a5_four_cycle_no_dup (F := F))
  · intro hprop
    exact putnam_2012_a5_property_mem_solution n p hn hp hK G hG hprop
