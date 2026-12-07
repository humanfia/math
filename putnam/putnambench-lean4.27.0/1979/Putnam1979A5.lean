import Mathlib

open Set

noncomputable section

private def putnam_1979_a5_p (x : ℝ) : ℝ :=
  x^3 - 10*x^2 + 29*x - 25

private abbrev putnam_1979_a5_Occ (t : ℕ) :=
  (Fin (60*t) ⊕ Fin (36*t)) ⊕ Fin (17*t)

private abbrev putnam_1979_a5_Code (n M : ℕ) :=
  (Fin 3 × Fin (n + 1)) ⊕ Fin M

private def putnam_1979_a5_occLabel {t : ℕ} :
    putnam_1979_a5_Occ t → Fin 3
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr _) => 1
  | Sum.inr _ => 2

private def putnam_1979_a5_occFloor {t : ℕ} (a b c : ℝ)
    (o : putnam_1979_a5_Occ t) : ℤ :=
  match o with
  | Sum.inl (Sum.inl k) => Int.floor (((k.1 + 1 : ℕ) : ℝ) * a)
  | Sum.inl (Sum.inr k) => Int.floor (((k.1 + 1 : ℕ) : ℝ) * b)
  | Sum.inr k => Int.floor (((k.1 + 1 : ℕ) : ℝ) * c)

private def putnam_1979_a5_common (x y : ℝ) (n : ℕ) : Prop :=
  ∃ m : ℤ, m > (n : ℤ) ∧ ∃ c d : ℕ,
    Int.floor (c * x) = m ∧ Int.floor (d * y) = m

private lemma putnam_1979_a5_floor_strictMono {x : ℝ} (hx : 1 < x) :
    StrictMono fun k : ℕ => Int.floor (((k + 1 : ℕ) : ℝ) * x) := by
  intro i j hij
  rw [Int.lt_floor_iff]
  have hfloor : ((Int.floor (((i + 1 : ℕ) : ℝ) * x) : ℝ) + 1) ≤
      (((i + 1 : ℕ) : ℝ) * x) + 1 := by
    have hle := Int.floor_le (((i + 1 : ℕ) : ℝ) * x)
    linarith
  have hstep : (((i + 1 : ℕ) : ℝ) * x) + 1 ≤ (((j + 1 : ℕ) : ℝ) * x) := by
    have hsucc : i + 1 ≤ j := Nat.succ_le_iff.mpr hij
    have hsucc' : i + 2 ≤ j + 1 := Nat.succ_le_succ hsucc
    have hreal : (((i + 1 : ℕ) : ℝ) + 1) ≤ ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast hsucc'
    have hxnonneg : 0 ≤ x := by linarith
    have hmul := mul_le_mul_of_nonneg_right hreal hxnonneg
    nlinarith
  exact hfloor.trans hstep

private lemma putnam_1979_a5_same_label_eq_of_floor_eq {t : ℕ} {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    {o₁ o₂ : putnam_1979_a5_Occ t}
    (hlabel : putnam_1979_a5_occLabel o₁ = putnam_1979_a5_occLabel o₂)
    (hfloor : putnam_1979_a5_occFloor a b c o₁ =
      putnam_1979_a5_occFloor a b c o₂) : o₁ = o₂ := by
  rcases o₁ with (k₁ | k₁) | k₁ <;> rcases o₂ with (k₂ | k₂) | k₂ <;>
    simp [putnam_1979_a5_occLabel] at hlabel
  · congr
    apply Fin.ext
    have h := (putnam_1979_a5_floor_strictMono ha).injective hfloor
    exact h
  · congr
    apply Fin.ext
    have h := (putnam_1979_a5_floor_strictMono hb).injective hfloor
    exact h
  · congr
    apply Fin.ext
    have h := (putnam_1979_a5_floor_strictMono hc).injective hfloor
    exact h

private lemma putnam_1979_a5_occFloor_pos {t : ℕ} {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (o : putnam_1979_a5_Occ t) :
    0 < putnam_1979_a5_occFloor a b c o := by
  rcases o with (k | k) | k <;>
    simp [putnam_1979_a5_occFloor, Int.lt_floor_iff] <;>
    nlinarith [ha, hb, hc, Nat.succ_pos k.1]

private lemma putnam_1979_a5_occFloor_lt {t M : ℕ} {a b c : ℝ}
    (ha : a < 5 / 3) (hb : b < 11 / 4) (hc : c < 17 / 3)
    (hM : M = 100 * t) (o : putnam_1979_a5_Occ t) :
    putnam_1979_a5_occFloor a b c o < (M : ℤ) := by
  rcases o with (k | k) | k
  · rw [hM]
    simp [putnam_1979_a5_occFloor]
    rw [Int.floor_lt]
    have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ 60 * (t : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt k.2
    have hprod : ((k.1 + 1 : ℕ) : ℝ) * a < (60 * (t : ℝ)) * (5 / 3 : ℝ) :=
      mul_lt_mul_of_pos_of_nonneg hk ha (by positivity) (by norm_num)
    norm_num at hprod ⊢
    nlinarith
  · rw [hM]
    simp [putnam_1979_a5_occFloor]
    rw [Int.floor_lt]
    have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ 36 * (t : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt k.2
    have hprod : ((k.1 + 1 : ℕ) : ℝ) * b < (36 * (t : ℝ)) * (11 / 4 : ℝ) :=
      mul_lt_mul_of_pos_of_nonneg hk hb (by positivity) (by norm_num)
    norm_num at hprod ⊢
    nlinarith
  · rw [hM]
    simp [putnam_1979_a5_occFloor]
    rw [Int.floor_lt]
    have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ 17 * (t : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt k.2
    have hprod : ((k.1 + 1 : ℕ) : ℝ) * c < (17 * (t : ℝ)) * (17 / 3 : ℝ) :=
      mul_lt_mul_of_pos_of_nonneg hk hc (by positivity) (by norm_num)
    norm_num at hprod ⊢
    nlinarith

private lemma putnam_1979_a5_duplicate_common {t n M : ℕ} {a b c : ℝ}
    (ha1 : 1 < a) (hb1 : 1 < b) (hc1 : 1 < c)
    (hpos : ∀ o : putnam_1979_a5_Occ t, 0 < putnam_1979_a5_occFloor a b c o)
    (hltM : ∀ o : putnam_1979_a5_Occ t,
      putnam_1979_a5_occFloor a b c o < (M : ℤ))
    {o₁ o₂ : putnam_1979_a5_Occ t}
    (hne : o₁ ≠ o₂)
    (hcode :
      (if hs : (putnam_1979_a5_occFloor a b c o₁).toNat ≤ n then
          Sum.inl (putnam_1979_a5_occLabel o₁,
            ⟨(putnam_1979_a5_occFloor a b c o₁).toNat, Nat.lt_succ_of_le hs⟩)
        else
          Sum.inr ⟨(putnam_1979_a5_occFloor a b c o₁).toNat,
            (Int.toNat_lt (le_of_lt (hpos o₁))).2 (hltM o₁)⟩ :
        putnam_1979_a5_Code n M) =
      (if hs : (putnam_1979_a5_occFloor a b c o₂).toNat ≤ n then
          Sum.inl (putnam_1979_a5_occLabel o₂,
            ⟨(putnam_1979_a5_occFloor a b c o₂).toNat, Nat.lt_succ_of_le hs⟩)
        else
          Sum.inr ⟨(putnam_1979_a5_occFloor a b c o₂).toNat,
            (Int.toNat_lt (le_of_lt (hpos o₂))).2 (hltM o₂)⟩ :
        putnam_1979_a5_Code n M)) :
    putnam_1979_a5_common a b n ∨
      putnam_1979_a5_common a c n ∨
      putnam_1979_a5_common b c n := by
  classical
  set z₁ := putnam_1979_a5_occFloor a b c o₁
  set z₂ := putnam_1979_a5_occFloor a b c o₂
  have hz₁nonneg : 0 ≤ z₁ := le_of_lt (by simpa [z₁] using hpos o₁)
  have hz₂nonneg : 0 ≤ z₂ := le_of_lt (by simpa [z₂] using hpos o₂)
  by_cases hs₁ : z₁.toNat ≤ n
  · by_cases hs₂ : z₂.toNat ≤ n
    · have hpair : ((putnam_1979_a5_occLabel o₁,
          ⟨z₁.toNat, Nat.lt_succ_of_le hs₁⟩) : Fin 3 × Fin (n + 1)) =
          (putnam_1979_a5_occLabel o₂,
          ⟨z₂.toNat, Nat.lt_succ_of_le hs₂⟩) := by
        simpa [z₁, z₂, hs₁, hs₂] using hcode
      have hlabel : putnam_1979_a5_occLabel o₁ = putnam_1979_a5_occLabel o₂ :=
        congrArg Prod.fst hpair
      have hnat : z₁.toNat = z₂.toNat := by
        exact congrArg (fun p : Fin 3 × Fin (n + 1) => (p.2 : ℕ)) hpair
      have hz : z₁ = z₂ := by
        calc
          z₁ = (z₁.toNat : ℤ) := (Int.natCast_toNat_eq_self.mpr hz₁nonneg).symm
          _ = (z₂.toNat : ℤ) := by exact_mod_cast hnat
          _ = z₂ := Int.natCast_toNat_eq_self.mpr hz₂nonneg
      exact False.elim (hne (putnam_1979_a5_same_label_eq_of_floor_eq ha1 hb1 hc1 hlabel
        (by simpa [z₁, z₂] using hz)))
    · exfalso
      simp [z₁, z₂, hs₁, hs₂] at hcode
  · by_cases hs₂ : z₂.toNat ≤ n
    · exfalso
      simp [z₁, z₂, hs₁, hs₂] at hcode
    · have hfin : (⟨z₁.toNat, (Int.toNat_lt hz₁nonneg).2 (by simpa [z₁] using hltM o₁)⟩ : Fin M) =
          ⟨z₂.toNat, (Int.toNat_lt hz₂nonneg).2 (by simpa [z₂] using hltM o₂)⟩ := by
        simpa [z₁, z₂, hs₁, hs₂] using hcode
      have hnat : z₁.toNat = z₂.toNat := congrArg (fun q : Fin M => (q : ℕ)) hfin
      have hz : z₁ = z₂ := by
        calc
          z₁ = (z₁.toNat : ℤ) := (Int.natCast_toNat_eq_self.mpr hz₁nonneg).symm
          _ = (z₂.toNat : ℤ) := by exact_mod_cast hnat
          _ = z₂ := Int.natCast_toNat_eq_self.mpr hz₂nonneg
      have hlarge : (n : ℤ) < z₁ := by
        have hnlt : n < z₁.toNat := Nat.lt_of_not_ge hs₁
        have hcast : (n : ℤ) < (z₁.toNat : ℤ) := by exact_mod_cast hnlt
        exact hcast.trans_eq (Int.natCast_toNat_eq_self.mpr hz₁nonneg)
      have hlabel_ne : putnam_1979_a5_occLabel o₁ ≠ putnam_1979_a5_occLabel o₂ := by
        intro hlabel
        exact hne (putnam_1979_a5_same_label_eq_of_floor_eq ha1 hb1 hc1 hlabel
          (by simpa [z₁, z₂] using hz))
      rcases o₁ with (k₁ | k₁) | k₁ <;> rcases o₂ with (k₂ | k₂) | k₂ <;>
        simp [putnam_1979_a5_occLabel] at hlabel_ne
      · left
        refine ⟨z₁, hlarge, ?_⟩
        exact ⟨k₁.1 + 1, k₂.1 + 1, by simp [putnam_1979_a5_occFloor, z₁],
          by simpa [putnam_1979_a5_occFloor, z₁, z₂] using hz.symm⟩
      · right; left
        refine ⟨z₁, hlarge, ?_⟩
        exact ⟨k₁.1 + 1, k₂.1 + 1, by simp [putnam_1979_a5_occFloor, z₁],
          by simpa [putnam_1979_a5_occFloor, z₁, z₂] using hz.symm⟩
      · left
        refine ⟨z₁, hlarge, ?_⟩
        exact ⟨k₂.1 + 1, k₁.1 + 1, by simpa [putnam_1979_a5_occFloor, z₁, z₂] using hz.symm,
          by simp [putnam_1979_a5_occFloor, z₁]⟩
      · right; right
        refine ⟨z₁, hlarge, ?_⟩
        exact ⟨k₁.1 + 1, k₂.1 + 1, by simp [putnam_1979_a5_occFloor, z₁],
          by simpa [putnam_1979_a5_occFloor, z₁, z₂] using hz.symm⟩
      · right; left
        refine ⟨z₁, hlarge, ?_⟩
        exact ⟨k₂.1 + 1, k₁.1 + 1, by simpa [putnam_1979_a5_occFloor, z₁, z₂] using hz.symm,
          by simp [putnam_1979_a5_occFloor, z₁]⟩
      · right; right
        refine ⟨z₁, hlarge, ?_⟩
        exact ⟨k₂.1 + 1, k₁.1 + 1, by simpa [putnam_1979_a5_occFloor, z₁, z₂] using hz.symm,
          by simp [putnam_1979_a5_occFloor, z₁]⟩

private lemma putnam_1979_a5_some_common {a b c : ℝ}
    (ha1 : 1 < a) (hb1 : 1 < b) (hc1 : 1 < c)
    (haU : a < 5 / 3) (hbU : b < 11 / 4) (hcU : c < 17 / 3) :
    ∀ n : ℕ,
      putnam_1979_a5_common a b n ∨
      putnam_1979_a5_common a c n ∨
      putnam_1979_a5_common b c n := by
  classical
  intro n
  let t := n + 1
  let M := 100 * t
  let code : putnam_1979_a5_Occ t → putnam_1979_a5_Code n M := fun o =>
    if hs : (putnam_1979_a5_occFloor a b c o).toNat ≤ n then
      Sum.inl (putnam_1979_a5_occLabel o,
        ⟨(putnam_1979_a5_occFloor a b c o).toNat, Nat.lt_succ_of_le hs⟩)
    else
      Sum.inr ⟨(putnam_1979_a5_occFloor a b c o).toNat,
        (Int.toNat_lt (le_of_lt (putnam_1979_a5_occFloor_pos ha1 hb1 hc1 o))).2
          (putnam_1979_a5_occFloor_lt haU hbU hcU rfl o)⟩
  have hcard : Fintype.card (putnam_1979_a5_Code n M) <
      Fintype.card (putnam_1979_a5_Occ t) := by
    simp [putnam_1979_a5_Code, putnam_1979_a5_Occ, M, t]
    omega
  rcases Fintype.exists_ne_map_eq_of_card_lt code hcard with ⟨o₁, o₂, hne, hcode⟩
  exact putnam_1979_a5_duplicate_common ha1 hb1 hc1
    (putnam_1979_a5_occFloor_pos ha1 hb1 hc1)
    (putnam_1979_a5_occFloor_lt haU hbU hcU rfl) hne hcode

private lemma putnam_1979_a5_unbounded_pair {a b c : ℝ}
    (h : ∀ n : ℕ,
      putnam_1979_a5_common a b n ∨
      putnam_1979_a5_common a c n ∨
      putnam_1979_a5_common b c n) :
    (∀ n : ℕ, putnam_1979_a5_common a b n) ∨
      (∀ n : ℕ, putnam_1979_a5_common a c n) ∨
      (∀ n : ℕ, putnam_1979_a5_common b c n) := by
  classical
  by_cases hab : ∀ n : ℕ, putnam_1979_a5_common a b n
  · exact Or.inl hab
  · by_cases hac : ∀ n : ℕ, putnam_1979_a5_common a c n
    · exact Or.inr (Or.inl hac)
    · right; right
      intro n
      by_contra hbc
      push_neg at hab hac
      rcases hab with ⟨nab, hnab⟩
      rcases hac with ⟨nac, hnac⟩
      let N := max (max nab nac) n
      have hNab : nab ≤ N := by simp [N]
      have hNac : nac ≤ N := by simp [N]
      have hNbc : n ≤ N := by simp [N]
      rcases h N with hAB | hAC | hBC
      · exact hnab (by
          rcases hAB with ⟨m, hm, c₁, d₁, hc₁, hd₁⟩
          exact ⟨m, lt_of_le_of_lt (by exact_mod_cast hNab) hm, c₁, d₁, hc₁, hd₁⟩)
      · exact hnac (by
          rcases hAC with ⟨m, hm, c₁, d₁, hc₁, hd₁⟩
          exact ⟨m, lt_of_le_of_lt (by exact_mod_cast hNac) hm, c₁, d₁, hc₁, hd₁⟩)
      · exact hbc (by
          rcases hBC with ⟨m, hm, c₁, d₁, hc₁, hd₁⟩
          exact ⟨m, lt_of_le_of_lt (by exact_mod_cast hNbc) hm, c₁, d₁, hc₁, hd₁⟩)

private lemma putnam_1979_a5_exists_root_Icc (u v : ℝ)
    (huv : u ≤ v)
    (hmem : (0 : ℝ) ∈ Icc (putnam_1979_a5_p u) (putnam_1979_a5_p v)) :
    ∃ x ∈ Icc u v, putnam_1979_a5_p x = 0 := by
  have hcont : Continuous putnam_1979_a5_p := by
    unfold putnam_1979_a5_p
    continuity
  simpa [putnam_1979_a5_p] using
    (intermediate_value_Icc huv hcont.continuousOn hmem)

private lemma putnam_1979_a5_exists_root_Icc' (u v : ℝ)
    (huv : u ≤ v)
    (hmem : (0 : ℝ) ∈ Icc (putnam_1979_a5_p v) (putnam_1979_a5_p u)) :
    ∃ x ∈ Icc u v, putnam_1979_a5_p x = 0 := by
  have hcont : Continuous putnam_1979_a5_p := by
    unfold putnam_1979_a5_p
    continuity
  simpa [putnam_1979_a5_p] using
    (intermediate_value_Icc' huv hcont.continuousOn hmem)

/--
Let $S(x)$ denote the sequence $\lfloor 0 \rfloor, \lfloor x \rfloor, \lfloor 2x \rfloor, \lfloor 3x \rfloor, \dots$, where $\lfloor x \rfloor$ denotes the greatest integer less than or equal to $x$. Prove that there exist distinct real roots $\alpha$ and $\beta$ of $x^3 - 10x^2 + 29x - 25$ such that infinitely many positive integers appear in both $S(\alpha)$ and $S(\beta)$.
-/
theorem putnam_1979_a5
(S : ℝ → ℕ → ℤ)
(hS : S = fun x : ℝ => fun n : ℕ => Int.floor (n*x))
(P : ℝ → Prop)
(hP : ∀ x, P x ↔ x^3 - 10*x^2 + 29*x - 25 = 0)
: ∃ α β : ℝ, α ≠ β ∧ P α ∧ P β ∧ ∀ n : ℕ, ∃ m : ℤ, m > n ∧ ∃ c d : ℕ, S α c = m ∧ S β d = m :=
by
  classical
  rcases putnam_1979_a5_exists_root_Icc 1 (5 / 3) (by norm_num)
      (by norm_num [putnam_1979_a5_p]) with ⟨a, haI, ha0⟩
  rcases putnam_1979_a5_exists_root_Icc' 2 (11 / 4) (by norm_num)
      (by norm_num [putnam_1979_a5_p]) with ⟨b, hbI, hb0⟩
  rcases putnam_1979_a5_exists_root_Icc (11 / 2) (17 / 3) (by norm_num)
      (by norm_num [putnam_1979_a5_p]) with ⟨c, hcI, hc0⟩
  have ha1 : 1 < a := by
    refine lt_of_le_of_ne haI.1 ?_
    intro h
    subst a
    norm_num [putnam_1979_a5_p] at ha0
  have haU : a < 5 / 3 := by
    refine lt_of_le_of_ne haI.2 ?_
    intro h
    subst a
    norm_num [putnam_1979_a5_p] at ha0
  have hb1 : 1 < b := by nlinarith [hbI.1]
  have hbU : b < 11 / 4 := by
    refine lt_of_le_of_ne hbI.2 ?_
    intro h
    subst b
    norm_num [putnam_1979_a5_p] at hb0
  have hc1 : 1 < c := by nlinarith [hcI.1]
  have hcU : c < 17 / 3 := by
    refine lt_of_le_of_ne hcI.2 ?_
    intro h
    subst c
    norm_num [putnam_1979_a5_p] at hc0
  have hsome := putnam_1979_a5_some_common ha1 hb1 hc1 haU hbU hcU
  have hpairs := putnam_1979_a5_unbounded_pair hsome
  have hPa : P a := (hP a).2 (by simpa [putnam_1979_a5_p] using ha0)
  have hPb : P b := (hP b).2 (by simpa [putnam_1979_a5_p] using hb0)
  have hPc : P c := (hP c).2 (by simpa [putnam_1979_a5_p] using hc0)
  rcases hpairs with hAB | hAC | hBC
  · refine ⟨a, b, ?_, hPa, hPb, ?_⟩
    · nlinarith [haU, hbI.1]
    · intro n
      rcases hAB n with ⟨m, hm, i, j, hi, hj⟩
      exact ⟨m, hm, i, j, by simpa [hS] using hi, by simpa [hS] using hj⟩
  · refine ⟨a, c, ?_, hPa, hPc, ?_⟩
    · nlinarith [haU, hcI.1]
    · intro n
      rcases hAC n with ⟨m, hm, i, j, hi, hj⟩
      exact ⟨m, hm, i, j, by simpa [hS] using hi, by simpa [hS] using hj⟩
  · refine ⟨b, c, ?_, hPb, hPc, ?_⟩
    · nlinarith [hbU, hcI.1]
    · intro n
      rcases hBC n with ⟨m, hm, i, j, hi, hj⟩
      exact ⟨m, hm, i, j, by simpa [hS] using hi, by simpa [hS] using hj⟩
