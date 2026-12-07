import Mathlib

private lemma putnam_2012_a4_int_eq_zero_of_dvd_of_abs_cast_lt {q D : ℤ} (hq : 0 < q)
    (hdvd : q ∣ D) (hlt : |(D : ℝ)| < (q : ℝ)) : D = 0 := by
  rcases hdvd with ⟨k, hk⟩
  by_contra hD
  have hk_ne : k ≠ 0 := by
    intro hk0
    apply hD
    simp [hk, hk0]
  have hk_abs_ge_int : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
  have hk_abs_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast hk_abs_ge_int
  have hq_nonneg : 0 ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hq_le_absD : (q : ℝ) ≤ |(D : ℝ)| := by
    calc
      (q : ℝ) = (q : ℝ) * 1 := by ring
      _ ≤ (q : ℝ) * |(k : ℝ)| := mul_le_mul_of_nonneg_left hk_abs_ge hq_nonneg
      _ = |((q * k : ℤ) : ℝ)| := by
        rw [Int.cast_mul, abs_mul, abs_of_nonneg hq_nonneg]
      _ = |(D : ℝ)| := by rw [hk]
  linarith

private lemma putnam_2012_a4_int_rect_abs_sub_le {L U : ℝ} {x y : ℤ}
    (hx : (x : ℝ) ∈ Set.Icc L U) (hy : (y : ℝ) ∈ Set.Icc L U) :
    |(x : ℝ) - (y : ℝ)| ≤ U - L := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma putnam_2012_a4_det_eq_zero
    {q r a1 a2 a3 b1 b2 b3 m1 m2 m3 : ℤ}
    {A B : Fin 2 → ℝ}
    (qpos : q > 0)
    (ABlt : A 0 < A 1 ∧ B 0 < B 1)
    (ha1A : (a1 : ℝ) ∈ Set.Icc (A 0) (A 1))
    (ha3A : (a3 : ℝ) ∈ Set.Icc (A 0) (A 1))
    (hb1B : (b1 : ℝ) ∈ Set.Icc (B 0) (B 1))
    (hb2B : (b2 : ℝ) ∈ Set.Icc (B 0) (B 1))
    (hb3B : (b3 : ℝ) ∈ Set.Icc (B 0) (B 1))
    (ha12 : a1 ≤ a2) (ha23 : a2 ≤ a3)
    (h1 : r * a1 = b1 + m1 * q)
    (h2 : r * a2 = b2 + m2 * q)
    (h3 : r * a3 = b3 + m3 * q)
    (prod_lt : (A 1 - A 0) * (B 1 - B 0) < q) :
    (a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1) = 0 := by
  let D : ℤ := (a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1)
  have hDdvd : q ∣ D := by
    refine ⟨(a3 - a1) * (m2 - m1) - (a2 - a1) * (m3 - m1), ?_⟩
    have hb31 : b3 - b1 = r * (a3 - a1) - (m3 - m1) * q := by nlinarith
    have hb21 : b2 - b1 = r * (a2 - a1) - (m2 - m1) * q := by nlinarith
    dsimp [D]
    rw [hb31, hb21]
    ring
  have hD_cast : (D : ℝ) =
      ((a2 : ℝ) - (a1 : ℝ)) * ((b3 : ℝ) - (b2 : ℝ)) -
        ((a3 : ℝ) - (a2 : ℝ)) * ((b2 : ℝ) - (b1 : ℝ)) := by
    dsimp [D]
    norm_num
    ring
  have h12_nonneg : 0 ≤ (a2 : ℝ) - (a1 : ℝ) := by
    have : (a1 : ℝ) ≤ a2 := by exact_mod_cast ha12
    linarith
  have h32_nonneg : 0 ≤ (a3 : ℝ) - (a2 : ℝ) := by
    have : (a2 : ℝ) ≤ a3 := by exact_mod_cast ha23
    linarith
  have hBdiff_nonneg : 0 ≤ B 1 - B 0 := by linarith [ABlt.2]
  have hsum_le :
      ((a2 : ℝ) - (a1 : ℝ)) + ((a3 : ℝ) - (a2 : ℝ)) ≤ A 1 - A 0 := by
    linarith [ha1A.1, ha3A.2]
  have hb32_abs : |(b3 : ℝ) - (b2 : ℝ)| ≤ B 1 - B 0 :=
    putnam_2012_a4_int_rect_abs_sub_le hb3B hb2B
  have hb21_abs : |(b2 : ℝ) - (b1 : ℝ)| ≤ B 1 - B 0 :=
    putnam_2012_a4_int_rect_abs_sub_le hb2B hb1B
  have hD_abs_le : |(D : ℝ)| ≤ (A 1 - A 0) * (B 1 - B 0) := by
    calc
      |(D : ℝ)| =
          |((a2 : ℝ) - (a1 : ℝ)) * ((b3 : ℝ) - (b2 : ℝ)) -
            ((a3 : ℝ) - (a2 : ℝ)) * ((b2 : ℝ) - (b1 : ℝ))| := by rw [hD_cast]
      _ ≤ |((a2 : ℝ) - (a1 : ℝ)) * ((b3 : ℝ) - (b2 : ℝ))| +
            |((a3 : ℝ) - (a2 : ℝ)) * ((b2 : ℝ) - (b1 : ℝ))| := abs_sub _ _
      _ = ((a2 : ℝ) - (a1 : ℝ)) * |(b3 : ℝ) - (b2 : ℝ)| +
            ((a3 : ℝ) - (a2 : ℝ)) * |(b2 : ℝ) - (b1 : ℝ)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h12_nonneg, abs_of_nonneg h32_nonneg]
      _ ≤ ((a2 : ℝ) - (a1 : ℝ)) * (B 1 - B 0) +
            ((a3 : ℝ) - (a2 : ℝ)) * (B 1 - B 0) := by
              exact add_le_add
                (mul_le_mul_of_nonneg_left hb32_abs h12_nonneg)
                (mul_le_mul_of_nonneg_left hb21_abs h32_nonneg)
      _ = (((a2 : ℝ) - (a1 : ℝ)) + ((a3 : ℝ) - (a2 : ℝ))) * (B 1 - B 0) := by
        ring
      _ ≤ (A 1 - A 0) * (B 1 - B 0) :=
        mul_le_mul_of_nonneg_right hsum_le hBdiff_nonneg
  have hD_abs_lt : |(D : ℝ)| < (q : ℝ) := lt_of_le_of_lt hD_abs_le prod_lt
  have hD_zero : D = 0 :=
    putnam_2012_a4_int_eq_zero_of_dvd_of_abs_cast_lt qpos hDdvd hD_abs_lt
  simpa [D] using hD_zero

private lemma putnam_2012_a4_reflected_b_mem
    {a1 a2 a3 b1 b2 b3 : ℤ} {B : Fin 2 → ℝ}
    (ha12 : a1 ≤ a2) (ha23 : a2 ≤ a3) (ha13 : a1 < a3)
    (hb1B : (b1 : ℝ) ∈ Set.Icc (B 0) (B 1))
    (hb3B : (b3 : ℝ) ∈ Set.Icc (B 0) (B 1))
    (hdet : (a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1) = 0) :
    ((b1 + b3 - b2 : ℤ) : ℝ) ∈ Set.Icc (B 0) (B 1) := by
  let t : ℝ := (a2 : ℝ) - (a1 : ℝ)
  let u : ℝ := (a3 : ℝ) - (a2 : ℝ)
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    have : (a1 : ℝ) ≤ a2 := by exact_mod_cast ha12
    linarith
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    have : (a2 : ℝ) ≤ a3 := by exact_mod_cast ha23
    linarith
  have hden_pos : 0 < t + u := by
    dsimp [t, u]
    have : (a1 : ℝ) < a3 := by exact_mod_cast ha13
    linarith
  have hdet_real :
      ((a2 : ℝ) - (a1 : ℝ)) * ((b3 : ℝ) - (b1 : ℝ)) -
        ((a3 : ℝ) - (a1 : ℝ)) * ((b2 : ℝ) - (b1 : ℝ)) = 0 := by
    exact_mod_cast hdet
  have hb4_formula : ((b1 + b3 - b2 : ℤ) : ℝ) =
      (t * (b1 : ℝ) + u * (b3 : ℝ)) / (t + u) := by
    have hden_ne : t + u ≠ 0 := ne_of_gt hden_pos
    rw [eq_div_iff hden_ne]
    dsimp [t, u] at *
    norm_num
    nlinarith [hdet_real]
  have hlow_num : B 0 * (t + u) ≤ t * (b1 : ℝ) + u * (b3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hb1B.1 ht_nonneg
    have h3 := mul_le_mul_of_nonneg_left hb3B.1 hu_nonneg
    nlinarith
  have hhigh_num : t * (b1 : ℝ) + u * (b3 : ℝ) ≤ B 1 * (t + u) := by
    have h1 := mul_le_mul_of_nonneg_left hb1B.2 ht_nonneg
    have h3 := mul_le_mul_of_nonneg_left hb3B.2 hu_nonneg
    nlinarith
  constructor
  · rw [hb4_formula]
    exact (le_div_iff₀ hden_pos).2 hlow_num
  · rw [hb4_formula]
    exact (div_le_iff₀ hden_pos).2 hhigh_num

private theorem putnam_2012_a4_finite_int_closed_isAP
    (IsFiniteAP : Set ℤ → Prop)
    (IsFiniteAP_def : ∀ s,
      IsFiniteAP s ↔ ∃ n : ℕ, ∃ a d : ℤ, 0 < d ∧ s = {a + i * d | i : Fin n})
    (s : Set ℤ)
    (hfin : s.Finite)
    (hclosed : ∀ a b c : ℤ, a ∈ s → b ∈ s → c ∈ s → a ≤ b → b ≤ c → a + c - b ∈ s) :
    IsFiniteAP s := by
  classical
  rw [IsFiniteAP_def]
  by_cases hs_empty : s = ∅
  · refine ⟨0, 0, 1, by norm_num, ?_⟩
    ext x
    simp [hs_empty]
  · let F := hfin.toFinset
    have hsNonempty : s.Nonempty := Set.nonempty_iff_ne_empty.mpr hs_empty
    have hFne : F.Nonempty := by
      rcases hsNonempty with ⟨x, hx⟩
      exact ⟨x, (hfin.mem_toFinset).2 hx⟩
    let lo := F.min' hFne
    have hloF : lo ∈ F := Finset.min'_mem F hFne
    have hlo_mem : lo ∈ s := (hfin.mem_toFinset).1 hloF
    have hlo_le : ∀ x ∈ s, lo ≤ x := by
      intro x hx
      exact Finset.min'_le F x ((hfin.mem_toFinset).2 hx)
    let hi := F.max' hFne
    have hhi_mem : hi ∈ s := (hfin.mem_toFinset).1 (Finset.max'_mem F hFne)
    have hle_hi : ∀ x ∈ s, x ≤ hi := by
      intro x hx
      exact Finset.le_max' F x ((hfin.mem_toFinset).2 hx)
    by_cases hsingle : ∀ x ∈ s, x = lo
    · refine ⟨1, lo, 1, by norm_num, ?_⟩
      have hs_eq : s = {lo} := by
        ext x
        constructor
        · intro hx
          exact hsingle x hx
        · intro hx
          rw [Set.mem_singleton_iff] at hx
          subst x
          exact hlo_mem
      ext x
      simp [hs_eq]
    · push_neg at hsingle
      rcases hsingle with ⟨other, hother_mem, hother_ne⟩
      let G := F.erase lo
      have hGne : G.Nonempty := by
        refine ⟨other, ?_⟩
        exact Finset.mem_erase.mpr ⟨hother_ne, (hfin.mem_toFinset).2 hother_mem⟩
      let nxt := G.min' hGne
      have hnxtG : nxt ∈ G := Finset.min'_mem G hGne
      have hnxt_ne_lo : nxt ≠ lo := (Finset.mem_erase.mp hnxtG).1
      have hnxtF : nxt ∈ F := (Finset.mem_erase.mp hnxtG).2
      have hnxt_mem : nxt ∈ s := (hfin.mem_toFinset).1 hnxtF
      have hlo_lt_nxt : lo < nxt :=
        lt_of_le_of_ne (hlo_le nxt hnxt_mem) (Ne.symm hnxt_ne_lo)
      let d : ℤ := nxt - lo
      have hdpos : 0 < d := by
        dsimp [d]
        omega
      have hnxt_le_of_ne_lo : ∀ x ∈ s, x ≠ lo → nxt ≤ x := by
        intro x hx hxne
        exact Finset.min'_le G x (Finset.mem_erase.mpr ⟨hxne, (hfin.mem_toFinset).2 hx⟩)
      have hstep_down : ∀ x ∈ s, nxt ≤ x → x - d ∈ s := by
        intro x hx hnx
        have hmem := hclosed lo nxt x hlo_mem hnxt_mem hx (le_of_lt hlo_lt_nxt) hnx
        have heq : lo + x - nxt = x - d := by
          dsimp [d]
          ring
        simpa [heq] using hmem
      let μ : ℤ → ℕ := fun x => (x - lo).toNat
      have hchain_aux : ∀ n : ℕ, ∀ x ∈ s, μ x = n →
          ∃ k : ℕ, x = lo + (k : ℤ) * d ∧
            ∀ j : ℕ, j ≤ k → lo + (j : ℤ) * d ∈ s := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n IH =>
            intro x hx hmu
            by_cases hxlo : x = lo
            · subst x
              refine ⟨0, by simp, ?_⟩
              intro j hj
              have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
              simpa [hj0] using hlo_mem
            · have hnxt_le_x : nxt ≤ x := hnxt_le_of_ne_lo x hx hxlo
              have hxsub_mem : x - d ∈ s := hstep_down x hx hnxt_le_x
              have hxsub_lo : lo ≤ x - d := by
                dsimp [d] at *
                omega
              have hmeasure_lt0 : μ (x - d) < μ x := by
                dsimp [μ]
                have hcast :
                    (((x - d - lo).toNat : ℕ) : ℤ) < (((x - lo).toNat : ℕ) : ℤ) := by
                  rw [Int.toNat_of_nonneg]
                  · rw [Int.toNat_of_nonneg]
                    · omega
                    · exact sub_nonneg.mpr (hlo_le x hx)
                  · exact sub_nonneg.mpr hxsub_lo
                exact_mod_cast hcast
              have hmeasure_lt : μ (x - d) < n := by
                simpa [hmu] using hmeasure_lt0
              rcases IH (μ (x - d)) hmeasure_lt (x - d) hxsub_mem rfl with
                ⟨k, hk_eq, hk_mem⟩
              have hcast_succ : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by norm_num
              have hxeq_new : x = lo + ((k + 1 : ℕ) : ℤ) * d := by
                calc
                  x = (x - d) + d := by ring
                  _ = (lo + (k : ℤ) * d) + d := by rw [hk_eq]
                  _ = lo + ((k + 1 : ℕ) : ℤ) * d := by rw [hcast_succ]; ring
              refine ⟨k + 1, hxeq_new, ?_⟩
              intro j hj
              by_cases hlast : j = k + 1
              · subst j
                simpa [hcast_succ, hxeq_new] using hx
              · have hjle : j ≤ k := Nat.lt_succ_iff.mp (lt_of_le_of_ne hj hlast)
                exact hk_mem j hjle
      rcases hchain_aux (μ hi) hi hhi_mem rfl with ⟨K, hhi_eq, hK_mem⟩
      refine ⟨K + 1, lo, d, hdpos, ?_⟩
      ext x
      constructor
      · intro hx
        rcases hchain_aux (μ x) x hx rfl with ⟨k, hx_eq, _hk_mem⟩
        have hx_le_hi : x ≤ hi := hle_hi x hx
        have hk_le_K_int : (k : ℤ) ≤ (K : ℤ) := by
          nlinarith [hx_eq, hhi_eq, hx_le_hi, hdpos]
        have hk_le_K : k ≤ K := by exact_mod_cast hk_le_K_int
        refine ⟨⟨k, Nat.lt_succ_iff.mpr hk_le_K⟩, ?_⟩
        simpa using hx_eq.symm
      · intro hx
        rcases hx with ⟨i, rfl⟩
        exact hK_mem i (Nat.le_of_lt_succ i.isLt)

/--
Let $q$ and $r$ be integers with $q>0$, and let $A$ and $B$ be intervals on the real line. Let $T$ be the set of all $b+mq$ where $b$ and $m$ are integers with $b$ in $B$, and let $S$ be the set of all integers $a$ in $A$ such that $ra$ is in $T$. Show that if the product of the lengths of $A$ and $B$ is less than $q$, then $S$ is the intersection of $A$ with some arithmetic progression.
-/
theorem putnam_2012_a4
    (IsFiniteAP : Set ℤ → Prop)
    (IsFiniteAP_def : ∀ s,
      IsFiniteAP s ↔ ∃ n : ℕ, ∃ a d : ℤ, 0 < d ∧ s = {a + i * d | i : Fin n})
    (q r : ℤ)
    (A B : Fin 2 → ℝ)
    (T : Set ℤ)
    (S : Set ℤ)
    (qpos : q > 0)
    (ABlt : A 0 < A 1 ∧ B 0 < B 1)
    (hT : T = {x : ℤ | ∃ b m : ℤ, (b : ℝ) ∈ Set.Icc (B 0) (B 1) ∧ x = b + m * q})
    (hS : S = {a : ℤ | (a : ℝ) ∈ Set.Icc (A 0) (A 1) ∧ r * a ∈ T})
    (prod_lt : (A 1 - A 0) * (B 1 - B 0) < q) :
    IsFiniteAP {x | x ∈ S ∧ (x : ℝ) ∈ Set.Icc (A 0) (A 1)} :=
  by
  classical
  let U : Set ℤ := {x | x ∈ S ∧ (x : ℝ) ∈ Set.Icc (A 0) (A 1)}
  have hfinite : U.Finite := by
    refine (Set.finite_Icc (⌈A 0⌉) (⌊A 1⌋)).subset ?_
    intro x hx
    have hxA : (x : ℝ) ∈ Set.Icc (A 0) (A 1) := hx.2
    exact ⟨(Int.ceil_le).2 hxA.1, (Int.le_floor).2 hxA.2⟩
  have hpair : ∀ x : ℤ, x ∈ U →
      ∃ b m : ℤ, (b : ℝ) ∈ Set.Icc (B 0) (B 1) ∧ r * x = b + m * q := by
    intro x hx
    have hxS : x ∈ S := hx.1
    rw [hS] at hxS
    have hxT : r * x ∈ T := hxS.2
    rw [hT] at hxT
    exact hxT
  have hclosed : ∀ a b c : ℤ, a ∈ U → b ∈ U → c ∈ U → a ≤ b → b ≤ c →
      a + c - b ∈ U := by
    intro a1 a2 a3 ha1 ha2 ha3 ha12 ha23
    by_cases ha13eq : a1 = a3
    · have hres : a1 + a3 - a2 = a1 := by omega
      simpa [hres] using ha1
    · have ha13 : a1 < a3 := lt_of_le_of_ne (le_trans ha12 ha23) ha13eq
      rcases hpair a1 ha1 with ⟨b1, m1, hb1B, hr1⟩
      rcases hpair a2 ha2 with ⟨b2, m2, hb2B, hr2⟩
      rcases hpair a3 ha3 with ⟨b3, m3, hb3B, hr3⟩
      have ha4A : ((a1 + a3 - a2 : ℤ) : ℝ) ∈ Set.Icc (A 0) (A 1) := by
        have ha12R : (a1 : ℝ) ≤ a2 := by exact_mod_cast ha12
        have ha23R : (a2 : ℝ) ≤ a3 := by exact_mod_cast ha23
        constructor <;> norm_num <;> nlinarith [ha1.2.1, ha3.2.2, ha12R, ha23R]
      have hdet := putnam_2012_a4_det_eq_zero (q := q) (r := r) (A := A) (B := B)
        qpos ABlt ha1.2 ha3.2 hb1B hb2B hb3B ha12 ha23 hr1 hr2 hr3 prod_lt
      have hb4B : ((b1 + b3 - b2 : ℤ) : ℝ) ∈ Set.Icc (B 0) (B 1) :=
        putnam_2012_a4_reflected_b_mem (B := B) ha12 ha23 ha13 hb1B hb3B hdet
      have hr4 : r * (a1 + a3 - a2) = (b1 + b3 - b2) + (m1 + m3 - m2) * q := by
        nlinarith [hr1, hr2, hr3]
      have ha4T : r * (a1 + a3 - a2) ∈ T := by
        rw [hT]
        exact ⟨b1 + b3 - b2, m1 + m3 - m2, hb4B, hr4⟩
      have ha4S : a1 + a3 - a2 ∈ S := by
        rw [hS]
        exact ⟨ha4A, ha4T⟩
      exact ⟨ha4S, ha4A⟩
  simpa [U] using
    putnam_2012_a4_finite_int_closed_isAP IsFiniteAP IsFiniteAP_def U hfinite hclosed
