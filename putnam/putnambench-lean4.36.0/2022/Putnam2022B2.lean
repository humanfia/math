import Mathlib
import Mathlib.Combinatorics.Configuration

noncomputable section

private abbrev V := Fin 3 → ℝ

private def q (v : V) : ℝ := v ⬝ᵥ v

private def Good (S : Finset V) : Prop :=
  (S : Set V) = {u : V | ∃ v w : S, u = crossProduct v w}

private def e0 : V := ![1, 0, 0]
private def e1 : V := ![0, 1, 0]
private def e2 : V := ![0, 0, 1]

private def S7 : Finset V := {0, e0, -e0, e1, -e1, e2, -e2}

abbrev putnam_2022_b2_solution : Set ℕ := {1, 7}
-- {1, 7}

private lemma q_nonneg (v : V) : 0 ≤ q v := by
  simpa [q] using (dotProduct_star_self_nonneg (v := v))

private lemma q_pos {v : V} (hv : v ≠ 0) : 0 < q v := by
  exact lt_of_le_of_ne (q_nonneg v)
    (fun h => hv ((dotProduct_self_eq_zero).mp (by simpa [q] using h.symm)))

private lemma eq_one_of_pow_mul_eq_pow_mul {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0)
    {i j : ℕ} (hij : i ≠ j) (h : a ^ i * b = a ^ j * b) : a = 1 := by
  have hpow : a ^ i = a ^ j := mul_right_cancel₀ hb h
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hj : j = i + (j - i) := by omega
    have hpow' : a ^ i = a ^ i * a ^ (j - i) := by
      calc
        a ^ i = a ^ j := hpow
        _ = a ^ (i + (j - i)) := congrArg (fun n : ℕ => a ^ n) hj
        _ = a ^ i * a ^ (j - i) := by rw [pow_add]
    have hai : a ^ i ≠ 0 := pow_ne_zero _ ha.ne'
    have hm : a ^ (j - i) = 1 := by
      apply mul_left_cancel₀ hai
      simpa using hpow'.symm
    exact (pow_eq_one_iff_of_nonneg ha.le (by omega)).mp hm
  · have hi : i = j + (i - j) := by omega
    have hpow' : a ^ j = a ^ j * a ^ (i - j) := by
      calc
        a ^ j = a ^ i := hpow.symm
        _ = a ^ (j + (i - j)) := congrArg (fun n : ℕ => a ^ n) hi
        _ = a ^ j * a ^ (i - j) := by rw [pow_add]
    have haj : a ^ j ≠ 0 := pow_ne_zero _ ha.ne'
    have hm : a ^ (i - j) = 1 := by
      apply mul_left_cancel₀ haj
      simpa using hpow'.symm
    exact (pow_eq_one_iff_of_nonneg ha.le (by omega)).mp hm

private lemma q_smul (c : ℝ) (x : V) : q (c • x) = c ^ 2 * q x := by
  simp [q, smul_dotProduct, dotProduct_smul, pow_two, mul_assoc]

private lemma eq_or_eq_neg_of_cross_eq_zero {x y : V}
    (hxne : x ≠ 0) (hqx : q x = 1) (hqy : q y = 1)
    (hcross : crossProduct x y = 0) : x = y ∨ x = -y := by
  have hnotLI : ¬ LinearIndependent ℝ ![x, y] := by
    intro hli
    exact ((crossProduct_ne_zero_iff_linearIndependent).2 hli) hcross
  rw [LinearIndependent.pair_iff' hxne] at hnotLI
  push_neg at hnotLI
  obtain ⟨c, hc⟩ := hnotLI
  have hc2 : c ^ 2 = 1 := by
    have hqy' : q y = c ^ 2 * q x := by rw [← hc, q_smul]
    nlinarith
  rcases sq_eq_one_iff.mp hc2 with hc1 | hcm1
  · left
    rw [← hc, hc1]
    simp
  · right
    rw [← hc, hcm1]
    simp

private lemma ne_neg_of_q_eq_one {x : V} (hx : q x = 1) : x ≠ -x := by
  intro h
  have hd : x ⬝ᵥ x = x ⬝ᵥ (-x) := congrArg (fun v => x ⬝ᵥ v) h
  simp [q] at hx
  simp at hd
  nlinarith

private lemma ne_of_dot_zero {u v : V} (hv : q v = 1) (huv : u ⬝ᵥ v = 0) : u ≠ v := by
  intro h
  rw [h] at huv
  simp [q] at hv
  nlinarith

private lemma ne_neg_of_dot_zero {u v : V} (hv : q v = 1) (huv : u ⬝ᵥ v = 0) :
    u ≠ -v := by
  intro h
  rw [h] at huv
  have hz : v = 0 := by simpa using huv
  have : v ⬝ᵥ v = 0 := by rw [hz]; simp
  simp [q] at hv
  nlinarith

private lemma ne_zero_of_q_eq_one {x : V} (hx : q x = 1) : x ≠ 0 := by
  intro h
  have : q x = 0 := by rw [h]; simp [q]
  nlinarith

private lemma Good.cross_mem {S : Finset V} (hS : Good S)
    {v w : V} (hv : v ∈ S) (hw : w ∈ S) : crossProduct v w ∈ S := by
  change crossProduct v w ∈ (S : Set V)
  rw [hS]
  exact ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl⟩

private lemma Good.exists_cross {S : Finset V} (hS : Good S)
    {u : V} (hu : u ∈ S) : ∃ v w : S, u = crossProduct v w := by
  have : u ∈ (S : Set V) := by simpa using hu
  rwa [hS] at this

private lemma Good.iter_cross_mem {S : Finset V} (hS : Good S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ∀ k : ℕ, (fun z : V => crossProduct x z)^[k] y ∈ S := by
  intro k
  induction k with
  | zero => simpa using hy
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hS.cross_mem hx ih

private lemma Good.q_eq_one_of_mem_ne_zero {S : Finset V} (hS : Good S)
    {x : V} (hxmem : x ∈ S) (hxne : x ≠ 0) : q x = 1 := by
  obtain ⟨v, w, hxvw⟩ := hS.exists_cross hxmem
  have hvne : (v : V) ≠ 0 := by
    intro hv0
    apply hxne
    rw [hxvw, hv0]
    simp
  have hxorthv : x ⬝ᵥ (v : V) = 0 := by
    rw [hxvw, dotProduct_comm]
    simp
  let T : V → V := fun y => crossProduct x y
  have hmem : ∀ k : ℕ, T^[k] (v : V) ∈ S := by
    intro k
    exact hS.iter_cross_mem hxmem v.property k
  have horth : ∀ k : ℕ, x ⬝ᵥ T^[k] (v : V) = 0 := by
    intro k
    induction k with
    | zero => simpa [T] using hxorthv
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        simp [T]
  have hqiter : ∀ k : ℕ, q (T^[k] (v : V)) = (q x) ^ k * q (v : V) := by
    intro k
    induction k with
    | zero => simp [q]
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        have horthk := horth k
        have hih :
            T^[k] (v : V) ⬝ᵥ T^[k] (v : V) =
              (x ⬝ᵥ x) ^ k * ((v : V) ⬝ᵥ (v : V)) := by
          simpa [q] using ih
        simp [T, q, cross_dot_cross, horthk, dotProduct_comm, hih, pow_succ]
        ring
  let f : ℕ → S := fun k => ⟨T^[k] (v : V), hmem k⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hvec : T^[i] (v : V) = T^[j] (v : V) := congrArg Subtype.val heq
  have hqeq : q (T^[i] (v : V)) = q (T^[j] (v : V)) := congrArg q hvec
  rw [hqiter i, hqiter j] at hqeq
  exact eq_one_of_pow_mul_eq_pow_mul (q_pos hxne) (ne_of_gt (q_pos hvne)) hij hqeq

private lemma Good.eq_or_neg_or_dot_eq_zero {S : Finset V} (hS : Good S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxne : x ≠ 0) (hyne : y ≠ 0) :
    y = x ∨ y = -x ∨ x ⬝ᵥ y = 0 := by
  have hqx : q x = 1 := hS.q_eq_one_of_mem_ne_zero hx hxne
  have hqy : q y = 1 := hS.q_eq_one_of_mem_ne_zero hy hyne
  by_cases hcross : crossProduct x y = 0
  · rcases eq_or_eq_neg_of_cross_eq_zero hxne hqx hqy hcross with h | h
    · exact Or.inl h.symm
    · right; left
      rw [h]
      simp
  · right; right
    have hcrossmem : crossProduct x y ∈ S := hS.cross_mem hx hy
    have hqcross : q (crossProduct x y) = 1 := hS.q_eq_one_of_mem_ne_zero hcrossmem hcross
    have hident : q (crossProduct x y) = q x * q y - (x ⬝ᵥ y) * (y ⬝ᵥ x) := by
      simp [q, cross_dot_cross]
    have hcomm : y ⬝ᵥ x = x ⬝ᵥ y := dotProduct_comm _ _
    nlinarith

private lemma Good.zero_mem_of_nonempty {S : Finset V} (hS : Good S) (hne : S.Nonempty) :
    (0 : V) ∈ S := by
  rcases hne with ⟨x, hx⟩
  simpa using hS.cross_mem hx hx

private lemma seven_card {a b c : V} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hqa : q a = 1) (hqb : q b = 1) (hqc : q c = 1)
    (hba : b ⬝ᵥ a = 0) (hca : c ⬝ᵥ a = 0) (hbc : b ⬝ᵥ c = 0) :
    ({0, a, -a, b, -b, c, -c} : Finset V).card = 7 := by
  have hab : a ⬝ᵥ b = 0 := by simpa [dotProduct_comm] using hba
  have hac : a ⬝ᵥ c = 0 := by simpa [dotProduct_comm] using hca
  have hcb : c ⬝ᵥ b = 0 := by simpa [dotProduct_comm] using hbc
  have hana : a ≠ -a := ne_neg_of_q_eq_one hqa
  have hbnb : b ≠ -b := ne_neg_of_q_eq_one hqb
  have hcnc : c ≠ -c := ne_neg_of_q_eq_one hqc
  have habne : a ≠ b := ne_of_dot_zero hqb hab
  have hanb : a ≠ -b := ne_neg_of_dot_zero hqb hab
  have hacne : a ≠ c := ne_of_dot_zero hqc hac
  have hanc : a ≠ -c := ne_neg_of_dot_zero hqc hac
  have hbcne : b ≠ c := ne_of_dot_zero hqc hbc
  have hbnc : b ≠ -c := ne_neg_of_dot_zero hqc hbc
  have h0a : (0 : V) ≠ a := ha0.symm
  have h0b : (0 : V) ≠ b := hb0.symm
  have h0c : (0 : V) ≠ c := hc0.symm
  have hnab : -a ≠ b := fun h => (ne_neg_of_dot_zero hqa hba) h.symm
  have hnac : -a ≠ c := fun h => (ne_neg_of_dot_zero hqa hca) h.symm
  have hnbc : -b ≠ c := fun h => (ne_neg_of_dot_zero hqb hcb) h.symm
  change
    (insert (0 : V)
      (insert a (insert (-a) (insert b (insert (-b) (insert c ({-c} : Finset V))))))).card = 7
  rw [Finset.card_insert_of_notMem]
  rw [Finset.card_insert_of_notMem]
  rw [Finset.card_insert_of_notMem]
  rw [Finset.card_insert_of_notMem]
  rw [Finset.card_insert_of_notMem]
  rw [Finset.card_insert_of_notMem]
  simp
  all_goals
    simp [ha0, hb0, hc0, h0a, h0b, h0c, hana, hbnb, hcnc, habne, hanb, hacne,
      hanc, hbcne, hbnc, hnab, hnac, hnbc]

private lemma Good.card_eq_one_or_seven {S : Finset V} (hS : Good S) (hne : S.Nonempty) :
    S.card = 1 ∨ S.card = 7 := by
  classical
  have h0 : (0 : V) ∈ S := hS.zero_mem_of_nonempty hne
  by_cases hnonzero : ∃ a ∈ S, a ≠ (0 : V)
  · obtain ⟨a, ha, hane⟩ := hnonzero
    obtain ⟨bS, cS, haeq⟩ := hS.exists_cross ha
    let b : V := bS
    let c : V := cS
    have hb : b ∈ S := bS.property
    have hc : c ∈ S := cS.property
    have haeq' : a = crossProduct b c := haeq
    have hbne : b ≠ 0 := by
      intro hb0
      apply hane
      rw [haeq', hb0]
      simp
    have hcne : c ≠ 0 := by
      intro hc0
      apply hane
      rw [haeq', hc0]
      simp
    have hqa : q a = 1 := hS.q_eq_one_of_mem_ne_zero ha hane
    have hqb : q b = 1 := hS.q_eq_one_of_mem_ne_zero hb hbne
    have hqc : q c = 1 := hS.q_eq_one_of_mem_ne_zero hc hcne
    have hbc : b ⬝ᵥ c = 0 := by
      have hident : q a = q b * q c - (b ⬝ᵥ c) * (c ⬝ᵥ b) := by
        rw [haeq']
        simp [q, cross_dot_cross]
      have hcomm : c ⬝ᵥ b = b ⬝ᵥ c := dotProduct_comm _ _
      nlinarith
    have hba : b ⬝ᵥ a = 0 := by
      rw [haeq']
      simp
    have hca : c ⬝ᵥ a = 0 := by
      rw [haeq']
      simp
    have hneg_a : -a ∈ S := by
      have h : crossProduct c b ∈ S := hS.cross_mem hc hb
      convert h using 1
      rw [haeq']
      simp
    have hneg_b : -b ∈ S := by
      have h : crossProduct a c ∈ S := hS.cross_mem ha hc
      convert h using 1
      rw [haeq', cross_cross_eq_smul_sub_smul]
      have hqc' : c ⬝ᵥ c = 1 := by simpa [q] using hqc
      simp [hbc, hqc']
    have hneg_c : -c ∈ S := by
      have h : crossProduct b a ∈ S := hS.cross_mem hb ha
      convert h using 1
      rw [haeq', cross_cross_eq_smul_sub_smul']
      have hqb' : b ⬝ᵥ b = 1 := by simpa [q] using hqb
      simp [hbc, hqb']
    let T : Finset V := {0, a, -a, b, -b, c, -c}
    have hS_eq : S = T := by
      ext x
      constructor
      · intro hx
        by_cases hx0 : x = (0 : V)
        · simp [T, hx0]
        have hxne : x ≠ (0 : V) := hx0
        have hqx : q x = 1 := hS.q_eq_one_of_mem_ne_zero hx hxne
        by_cases hxa : x = a
        · simp [T, hxa]
        by_cases hxna : x = -a
        · simp [T, hxna]
        by_cases hxb : x = b
        · simp [T, hxb]
        by_cases hxnb : x = -b
        · simp [T, hxnb]
        by_cases hxc : x = c
        · simp [T, hxc]
        by_cases hxnc : x = -c
        · simp [T, hxnc]
        have hax : a ⬝ᵥ x = 0 := by
          rcases hS.eq_or_neg_or_dot_eq_zero ha hx hane hxne with h | h | h
          · exact False.elim (hxa h)
          · exact False.elim (hxna h)
          · exact h
        have hbx : b ⬝ᵥ x = 0 := by
          rcases hS.eq_or_neg_or_dot_eq_zero hb hx hbne hxne with h | h | h
          · exact False.elim (hxb h)
          · exact False.elim (hxnb h)
          · exact h
        have hcx : c ⬝ᵥ x = 0 := by
          rcases hS.eq_or_neg_or_dot_eq_zero hc hx hcne hxne with h | h | h
          · exact False.elim (hxc h)
          · exact False.elim (hxnc h)
          · exact h
        have hor := Configuration.ofField.crossProduct_eq_zero_of_dotProduct_eq_zero
          (a := b) (b := c) (c := x) (d := a) hbx hcx hba hca
        have hxa_cross : crossProduct x a = 0 := by
          rcases hor with hbcross | hxa_cross
          · exfalso
            apply hane
            rw [haeq']
            exact hbcross
          · exact hxa_cross
        rcases eq_or_eq_neg_of_cross_eq_zero hxne hqx hqa hxa_cross with h | h
        · exact False.elim (hxa h)
        · exact False.elim (hxna h)
      · intro hx
        simp [T] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h0
        · exact ha
        · exact hneg_a
        · exact hb
        · exact hneg_b
        · exact hc
        · exact hneg_c
    right
    rw [hS_eq]
    exact seven_card hane hbne hcne hqa hqb hqc hba hca hbc
  · left
    have hS_eq : S = {0} := by
      ext x
      constructor
      · intro hx
        have hxzero : x = (0 : V) := by
          by_contra hxne
          exact hnonzero ⟨x, hx, hxne⟩
        simp [hxzero]
      · intro hx
        have hxzero : x = (0 : V) := by simpa using hx
        simpa [hxzero] using h0
    rw [hS_eq]
    norm_num

private lemma good_zero : Good ({0} : Finset V) := by
  ext u
  constructor
  · intro hu
    have hu0 : u = 0 := by simpa using hu
    subst u
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, by simp⟩
  · rintro ⟨v, w, rfl⟩
    rcases v with ⟨v, hv⟩
    rcases w with ⟨w, hw⟩
    have hv0 : v = 0 := by simpa using hv
    have hw0 : w = 0 := by simpa using hw
    subst v
    subst w
    simp

private lemma good_S7 : Good S7 := by
  ext u
  constructor
  · intro hu
    simp [S7] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by simp [S7]⟩, ⟨0, by simp [S7]⟩, by simp⟩
    · exact ⟨⟨e1, by simp [S7]⟩, ⟨e2, by simp [S7]⟩,
        by simp [e0, e1, e2, cross_apply]⟩
    · exact ⟨⟨e2, by simp [S7]⟩, ⟨e1, by simp [S7]⟩,
        by simp [e0, e1, e2, cross_apply]⟩
    · exact ⟨⟨e2, by simp [S7]⟩, ⟨e0, by simp [S7]⟩,
        by simp [e0, e1, e2, cross_apply]⟩
    · exact ⟨⟨e0, by simp [S7]⟩, ⟨e2, by simp [S7]⟩,
        by simp [e0, e1, e2, cross_apply]⟩
    · exact ⟨⟨e0, by simp [S7]⟩, ⟨e1, by simp [S7]⟩,
        by simp [e0, e1, e2, cross_apply]⟩
    · exact ⟨⟨e1, by simp [S7]⟩, ⟨e0, by simp [S7]⟩,
        by simp [e0, e1, e2, cross_apply]⟩
  · rintro ⟨v, w, rfl⟩
    rcases v with ⟨v, hv⟩
    rcases w with ⟨w, hw⟩
    simp [S7] at hv hw ⊢
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [e0, e1, e2, cross_apply]

private lemma q_e0 : q e0 = 1 := by norm_num [q, e0, Matrix.vec3_dotProduct]
private lemma q_e1 : q e1 = 1 := by norm_num [q, e1, Matrix.vec3_dotProduct]
private lemma q_e2 : q e2 = 1 := by norm_num [q, e2, Matrix.vec3_dotProduct]

private lemma dot_e1_e0 : e1 ⬝ᵥ e0 = 0 := by norm_num [e0, e1, Matrix.vec3_dotProduct]
private lemma dot_e2_e0 : e2 ⬝ᵥ e0 = 0 := by norm_num [e0, e2, Matrix.vec3_dotProduct]
private lemma dot_e1_e2 : e1 ⬝ᵥ e2 = 0 := by norm_num [e1, e2, Matrix.vec3_dotProduct]

private lemma S7_card : S7.card = 7 := by
  simpa [S7] using seven_card (ne_zero_of_q_eq_one q_e0) (ne_zero_of_q_eq_one q_e1)
    (ne_zero_of_q_eq_one q_e2) q_e0 q_e1 q_e2 dot_e1_e0 dot_e2_e0 dot_e1_e2

/--
Let $\times$ represent the cross product in $\mathbb{R}^3$. For what positive integers $n$ does there exist a set $S \subset \mathbb{R}^3$ with exactly $n$ elements such that $S=\{v \times w:v,w \in S\}$?
-/
theorem putnam_2022_b2
  (n : ℕ)
  (P : Finset (Fin 3 → ℝ) → Prop)
  (P_def : ∀ S : Finset (Fin 3 → ℝ), P S ↔ (S = {u : Fin 3 → ℝ | ∃ v w : S, u = crossProduct v w})) :
  (0 < n ∧ ∃ S : Finset (Fin 3 → ℝ), S.card = n ∧ P S) ↔ n ∈ putnam_2022_b2_solution :=
by
  constructor
  · rintro ⟨hnpos, S, hcard, hP⟩
    have hS : Good S := (P_def S).mp hP
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hcard_cases := hS.card_eq_one_or_seven hne
    rw [hcard] at hcard_cases
    simpa [putnam_2022_b2_solution] using hcard_cases
  · intro hn
    simp [putnam_2022_b2_solution] at hn
    rcases hn with rfl | rfl
    · refine ⟨by norm_num, {0}, by norm_num, ?_⟩
      exact (P_def _).mpr good_zero
    · refine ⟨by norm_num, S7, S7_card, ?_⟩
      exact (P_def _).mpr good_S7
