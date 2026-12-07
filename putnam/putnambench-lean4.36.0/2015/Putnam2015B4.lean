import Mathlib

set_option maxHeartbeats 2000000

abbrev putnam_2015_b4_solution : ℤ × ℕ := (17, 21)
-- (17, 21)

private abbrev Putnam2015B4Trip := ℕ × ℕ × ℕ
private abbrev Putnam2015B4Param := Putnam2015B4Trip ⊕ Putnam2015B4Trip

private def putnam_2015_b4_triangle (t : Fin 3 → ℤ) : Prop :=
  (∀ n : Fin 3, t n > 0) ∧ t 0 < t 1 + t 2 ∧ t 1 < t 2 + t 0 ∧ t 2 < t 0 + t 1

private noncomputable def putnam_2015_b4_termQ (t : Fin 3 → ℤ) : ℚ := by
  classical
  exact if putnam_2015_b4_triangle t then
    (2 : ℚ) ^ (t 0) / (3 ^ (t 1) * 5 ^ (t 2)) else 0

private noncomputable def putnam_2015_b4_termR (t : Fin 3 → ℤ) : ℝ := by
  classical
  exact if putnam_2015_b4_triangle t then
    (2 : ℝ) ^ (t 0) / (3 ^ (t 1) * 5 ^ (t 2)) else 0

private noncomputable def putnam_2015_b4_paramTerm : Putnam2015B4Param → ℝ
  | Sum.inl p => (2 / 15 : ℝ) *
      ((1 / 15 : ℝ) ^ p.1 * ((2 / 5 : ℝ) ^ p.2.1 * (2 / 3 : ℝ) ^ p.2.2))
  | Sum.inr p => (4 / 225 : ℝ) *
      ((1 / 15 : ℝ) ^ p.1 * ((2 / 5 : ℝ) ^ p.2.1 * (2 / 3 : ℝ) ^ p.2.2))

private def putnam_2015_b4_paramToTriple : Putnam2015B4Param → (Fin 3 → ℤ)
  | Sum.inl p => ![
      ((p.2.1 + p.2.2 + 1 : ℕ) : ℤ),
      ((p.2.2 + p.1 + 1 : ℕ) : ℤ),
      ((p.1 + p.2.1 + 1 : ℕ) : ℤ)]
  | Sum.inr p => ![
      ((p.2.1 + p.2.2 + 2 : ℕ) : ℤ),
      ((p.2.2 + p.1 + 2 : ℕ) : ℤ),
      ((p.1 + p.2.1 + 2 : ℕ) : ℤ)]

private lemma putnam_2015_b4_hasSum_rat_of_real {ι : Type*} {f : ι → ℚ} {q : ℚ}
    (h : HasSum (fun i => (f i : ℝ)) (q : ℝ)) : HasSum f q := by
  rw [HasSum] at h ⊢
  rw [Rat.isEmbedding_coe_real.tendsto_nhds_iff]
  simpa [Function.comp_def, Rat.cast_sum] using h

private lemma putnam_2015_b4_norm_geom_summable {r : ℝ} (hr : ‖r‖ < 1) :
    Summable fun n : ℕ => ‖r ^ n‖ := by
  have hnr : ‖(‖r‖ : ℝ)‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg r)] using hr
  simpa [norm_pow] using summable_geometric_of_norm_lt_one (x := ‖r‖) hnr

private lemma putnam_2015_b4_summable_prod3 (A B C K : ℝ)
    (hA : ‖A‖ < 1) (hB : ‖B‖ < 1) (hC : ‖C‖ < 1) :
    Summable fun p : Putnam2015B4Trip => K * (A ^ p.1 * (B ^ p.2.1 * C ^ p.2.2)) := by
  have hAn : Summable fun n : ℕ => ‖A ^ n‖ := putnam_2015_b4_norm_geom_summable hA
  have hBn : Summable fun n : ℕ => ‖B ^ n‖ := putnam_2015_b4_norm_geom_summable hB
  have hCn : Summable fun n : ℕ => ‖C ^ n‖ := putnam_2015_b4_norm_geom_summable hC
  have hBCn : Summable fun p : ℕ × ℕ => ‖B ^ p.1 * C ^ p.2‖ :=
    Summable.mul_norm (f := fun n : ℕ => B ^ n) (g := fun n : ℕ => C ^ n) hBn hCn
  have hABCn : Summable fun p : ℕ × (ℕ × ℕ) =>
      ‖A ^ p.1 * (B ^ p.2.1 * C ^ p.2.2)‖ :=
    Summable.mul_norm (f := fun n : ℕ => A ^ n)
      (g := fun p : ℕ × ℕ => B ^ p.1 * C ^ p.2) hAn hBCn
  have hABC : Summable fun p : ℕ × (ℕ × ℕ) => A ^ p.1 * (B ^ p.2.1 * C ^ p.2.2) :=
    Summable.of_norm hABCn
  exact hABC.mul_left K

private lemma putnam_2015_b4_tsum_prod2 (r s : ℝ) (hr : ‖r‖ < 1) (hs : ‖s‖ < 1) :
    (∑' p : ℕ × ℕ, r ^ p.1 * s ^ p.2) = (1 - r)⁻¹ * (1 - s)⁻¹ := by
  have hrn : Summable fun n : ℕ => ‖r ^ n‖ := putnam_2015_b4_norm_geom_summable hr
  have hsn : Summable fun n : ℕ => ‖s ^ n‖ := putnam_2015_b4_norm_geom_summable hs
  rw [← tsum_mul_tsum_of_summable_norm hrn hsn]
  rw [tsum_geometric_of_norm_lt_one hr, tsum_geometric_of_norm_lt_one hs]

private lemma putnam_2015_b4_tsum_prod3 (A B C K : ℝ)
    (hA : ‖A‖ < 1) (hB : ‖B‖ < 1) (hC : ‖C‖ < 1) :
    (∑' p : Putnam2015B4Trip, K * (A ^ p.1 * (B ^ p.2.1 * C ^ p.2.2))) =
      K * ((1 - A)⁻¹ * ((1 - B)⁻¹ * (1 - C)⁻¹)) := by
  have hAn : Summable fun n : ℕ => ‖A ^ n‖ := putnam_2015_b4_norm_geom_summable hA
  have hBn : Summable fun n : ℕ => ‖B ^ n‖ := putnam_2015_b4_norm_geom_summable hB
  have hCn : Summable fun n : ℕ => ‖C ^ n‖ := putnam_2015_b4_norm_geom_summable hC
  have hBCn : Summable fun p : ℕ × ℕ => ‖B ^ p.1 * C ^ p.2‖ :=
    Summable.mul_norm hBn hCn
  have hBCsum : (∑' p : ℕ × ℕ, B ^ p.1 * C ^ p.2) = (1 - B)⁻¹ * (1 - C)⁻¹ :=
    putnam_2015_b4_tsum_prod2 B C hB hC
  calc
    (∑' p : Putnam2015B4Trip, K * (A ^ p.1 * (B ^ p.2.1 * C ^ p.2.2)))
        = K * (∑' p : Putnam2015B4Trip, A ^ p.1 * (B ^ p.2.1 * C ^ p.2.2)) := by
          rw [tsum_mul_left]
    _ = K * ((∑' i : ℕ, A ^ i) * (∑' p : ℕ × ℕ, B ^ p.1 * C ^ p.2)) := by
          rw [← tsum_mul_tsum_of_summable_norm hAn hBCn]
    _ = K * ((1 - A)⁻¹ * ((1 - B)⁻¹ * (1 - C)⁻¹)) := by
          rw [tsum_geometric_of_norm_lt_one hA, hBCsum]

private lemma putnam_2015_b4_paramTerm_ne_zero (x : Putnam2015B4Param) :
    putnam_2015_b4_paramTerm x ≠ 0 := by
  cases x with
  | inl p => rcases p with ⟨i, j, k⟩; simp [putnam_2015_b4_paramTerm]
  | inr p => rcases p with ⟨i, j, k⟩; simp [putnam_2015_b4_paramTerm]

private lemma putnam_2015_b4_paramTerm_summable : Summable putnam_2015_b4_paramTerm := by
  have hA : ‖(1 / 15 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hB : ‖(2 / 5 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hC : ‖(2 / 3 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hodd : Summable (fun p : Putnam2015B4Trip => putnam_2015_b4_paramTerm (Sum.inl p)) := by
    simpa [putnam_2015_b4_paramTerm] using
      putnam_2015_b4_summable_prod3 (1/15 : ℝ) (2/5 : ℝ) (2/3 : ℝ) (2/15 : ℝ) hA hB hC
  have heven : Summable (fun p : Putnam2015B4Trip => putnam_2015_b4_paramTerm (Sum.inr p)) := by
    simpa [putnam_2015_b4_paramTerm] using
      putnam_2015_b4_summable_prod3 (1/15 : ℝ) (2/5 : ℝ) (2/3 : ℝ) (4/225 : ℝ) hA hB hC
  exact Summable.sum putnam_2015_b4_paramTerm hodd heven

private lemma putnam_2015_b4_paramTerm_tsum :
    (∑' p : Putnam2015B4Param, putnam_2015_b4_paramTerm p) = 17 / 21 := by
  have hA : ‖(1 / 15 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hB : ‖(2 / 5 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hC : ‖(2 / 3 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hodd : Summable (fun p : Putnam2015B4Trip => putnam_2015_b4_paramTerm (Sum.inl p)) := by
    simpa [putnam_2015_b4_paramTerm] using
      putnam_2015_b4_summable_prod3 (1/15 : ℝ) (2/5 : ℝ) (2/3 : ℝ) (2/15 : ℝ) hA hB hC
  have heven : Summable (fun p : Putnam2015B4Trip => putnam_2015_b4_paramTerm (Sum.inr p)) := by
    simpa [putnam_2015_b4_paramTerm] using
      putnam_2015_b4_summable_prod3 (1/15 : ℝ) (2/5 : ℝ) (2/3 : ℝ) (4/225 : ℝ) hA hB hC
  have hoddSum : (∑' i : Putnam2015B4Trip, putnam_2015_b4_paramTerm (Sum.inl i)) =
      (5/7 : ℝ) := by
    calc
      (∑' i : Putnam2015B4Trip, putnam_2015_b4_paramTerm (Sum.inl i))
          = (∑' p : Putnam2015B4Trip, (2 / 15 : ℝ) *
              ((1 / 15 : ℝ) ^ p.1 * ((2 / 5 : ℝ) ^ p.2.1 * (2 / 3 : ℝ) ^ p.2.2))) := by rfl
      _ = (2 / 15 : ℝ) *
            ((1 - (1 / 15 : ℝ))⁻¹ * ((1 - (2 / 5 : ℝ))⁻¹ * (1 - (2 / 3 : ℝ))⁻¹)) :=
        putnam_2015_b4_tsum_prod3 (1 / 15 : ℝ) (2 / 5 : ℝ) (2 / 3 : ℝ) (2 / 15 : ℝ) hA hB hC
      _ = 5 / 7 := by norm_num
  have hevenSum : (∑' i : Putnam2015B4Trip, putnam_2015_b4_paramTerm (Sum.inr i)) =
      (2/21 : ℝ) := by
    calc
      (∑' i : Putnam2015B4Trip, putnam_2015_b4_paramTerm (Sum.inr i))
          = (∑' p : Putnam2015B4Trip, (4 / 225 : ℝ) *
              ((1 / 15 : ℝ) ^ p.1 * ((2 / 5 : ℝ) ^ p.2.1 * (2 / 3 : ℝ) ^ p.2.2))) := by rfl
      _ = (4 / 225 : ℝ) *
            ((1 - (1 / 15 : ℝ))⁻¹ * ((1 - (2 / 5 : ℝ))⁻¹ * (1 - (2 / 3 : ℝ))⁻¹)) :=
        putnam_2015_b4_tsum_prod3 (1 / 15 : ℝ) (2 / 5 : ℝ) (2 / 3 : ℝ) (4 / 225 : ℝ) hA hB hC
      _ = 2 / 21 := by norm_num
  rw [Summable.tsum_sum hodd heven, hoddSum, hevenSum]
  norm_num

private lemma putnam_2015_b4_triangle_param (x : Putnam2015B4Param) :
    putnam_2015_b4_triangle (putnam_2015_b4_paramToTriple x) := by
  cases x with
  | inl p =>
      rcases p with ⟨i, j, k⟩
      constructor
      · intro n
        fin_cases n <;> simp [putnam_2015_b4_paramToTriple] <;> omega
      · simp [putnam_2015_b4_paramToTriple]
        omega
  | inr p =>
      rcases p with ⟨i, j, k⟩
      constructor
      · intro n
        fin_cases n <;> simp [putnam_2015_b4_paramToTriple] <;> omega
      · simp [putnam_2015_b4_paramToTriple]
        omega

private lemma putnam_2015_b4_odd_term_formula (i j k : ℕ) :
    (2 : ℝ) ^ (j+k+1) / (3 ^ (k+i+1) * 5 ^ (i+j+1)) =
      (2 / 15) * (1 / 15) ^ i * (2 / 5) ^ j * (2 / 3) ^ k := by
  rw [pow_add, pow_add, pow_one]
  rw [pow_add, pow_add, pow_one]
  rw [pow_add, pow_add, pow_one]
  rw [show (15:ℝ)=3*5 by norm_num]
  rw [div_pow, div_pow, div_pow, mul_pow]
  field_simp
  ring

private lemma putnam_2015_b4_even_term_formula (i j k : ℕ) :
    (2 : ℝ) ^ (j+k+2) / (3 ^ (k+i+2) * 5 ^ (i+j+2)) =
      (4 / 225) * (1 / 15) ^ i * (2 / 5) ^ j * (2 / 3) ^ k := by
  rw [show j+k+2 = j+k+1+1 by omega]
  rw [show k+i+2 = k+i+1+1 by omega]
  rw [show i+j+2 = i+j+1+1 by omega]
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  rw [show (15:ℝ)=3*5 by norm_num]
  rw [div_pow, div_pow, div_pow, mul_pow]
  field_simp
  ring

private lemma putnam_2015_b4_termR_param (x : Putnam2015B4Param) :
    putnam_2015_b4_termR (putnam_2015_b4_paramToTriple x) = putnam_2015_b4_paramTerm x := by
  classical
  rw [putnam_2015_b4_termR]
  rw [if_pos (putnam_2015_b4_triangle_param x)]
  cases x with
  | inl p =>
      rcases p with ⟨i, j, k⟩
      simp [putnam_2015_b4_paramToTriple, putnam_2015_b4_paramTerm]
      rw [show ((j : ℤ) + ↑k + 1) = ((j+k+1 : ℕ) : ℤ) by omega]
      rw [show ((k : ℤ) + ↑i + 1) = ((k+i+1 : ℕ) : ℤ) by omega]
      rw [show ((i : ℤ) + ↑j + 1) = ((i+j+1 : ℕ) : ℤ) by omega]
      rw [zpow_natCast, zpow_natCast, zpow_natCast]
      rw [putnam_2015_b4_odd_term_formula]
      conv_lhs => rw [show (1 / 15 : ℝ) = 15⁻¹ by norm_num]
      rw [inv_pow]
      ring
  | inr p =>
      rcases p with ⟨i, j, k⟩
      simp [putnam_2015_b4_paramToTriple, putnam_2015_b4_paramTerm]
      rw [show ((j : ℤ) + ↑k + 2) = ((j+k+2 : ℕ) : ℤ) by omega]
      rw [show ((k : ℤ) + ↑i + 2) = ((k+i+2 : ℕ) : ℤ) by omega]
      rw [show ((i : ℤ) + ↑j + 2) = ((i+j+2 : ℕ) : ℤ) by omega]
      rw [zpow_natCast, zpow_natCast, zpow_natCast]
      rw [putnam_2015_b4_even_term_formula]
      conv_lhs => rw [show (1 / 15 : ℝ) = 15⁻¹ by norm_num]
      rw [inv_pow]
      ring

private lemma putnam_2015_b4_paramToTriple_injective :
    Function.Injective putnam_2015_b4_paramToTriple := by
  intro x y h
  cases x with
  | inl p =>
      cases y with
      | inl q =>
          rcases p with ⟨i, j, k⟩; rcases q with ⟨i', j', k'⟩
          have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
          simp [putnam_2015_b4_paramToTriple] at h0 h1 h2
          have hi : i = i' := by omega
          have hj : j = j' := by omega
          have hk : k = k' := by omega
          subst i'; subst j'; subst k'; rfl
      | inr q =>
          rcases p with ⟨i, j, k⟩; rcases q with ⟨i', j', k'⟩
          have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
          simp [putnam_2015_b4_paramToTriple] at h0 h1 h2
          omega
  | inr p =>
      cases y with
      | inl q =>
          rcases p with ⟨i, j, k⟩; rcases q with ⟨i', j', k'⟩
          have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
          simp [putnam_2015_b4_paramToTriple] at h0 h1 h2
          omega
      | inr q =>
          rcases p with ⟨i, j, k⟩; rcases q with ⟨i', j', k'⟩
          have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
          simp [putnam_2015_b4_paramToTriple] at h0 h1 h2
          have hi : i = i' := by omega
          have hj : j = j' := by omega
          have hk : k = k' := by omega
          subst i'; subst j'; subst k'; rfl

private lemma putnam_2015_b4_paramToTriple_support_injective :
    Function.Injective
      (fun x : ↑(Function.support putnam_2015_b4_paramTerm) => putnam_2015_b4_paramToTriple x) := by
  intro x y h
  exact Subtype.ext (putnam_2015_b4_paramToTriple_injective h)

private lemma putnam_2015_b4_odd_excess_param {u : ℤ} (hu_pos : 0 < u) (hu : u % 2 = 1) :
    ∃ i : ℕ, u = 2 * (i : ℤ) + 1 := by
  use ((u - 1) / 2).toNat
  have hnonneg : 0 ≤ (u - 1) / 2 := by omega
  have hcast : (((u - 1) / 2).toNat : ℤ) = (u - 1) / 2 := Int.toNat_of_nonneg hnonneg
  rw [hcast]
  omega

private lemma putnam_2015_b4_even_excess_param {u : ℤ} (hu_pos : 0 < u) (hu : u % 2 = 0) :
    ∃ i : ℕ, u = 2 * (i : ℤ) + 2 := by
  use ((u - 2) / 2).toNat
  have hnonneg : 0 ≤ (u - 2) / 2 := by omega
  have hcast : (((u - 2) / 2).toNat : ℤ) = (u - 2) / 2 := Int.toNat_of_nonneg hnonneg
  rw [hcast]
  omega

private lemma putnam_2015_b4_termR_support_subset :
    Function.support putnam_2015_b4_termR ⊆
      Set.range (fun x : ↑(Function.support putnam_2015_b4_paramTerm) =>
        putnam_2015_b4_paramToTriple x) := by
  classical
  intro t htne
  have httri : putnam_2015_b4_triangle t := by
    by_contra htri
    apply htne
    simp [putnam_2015_b4_termR, htri]
  let a : ℤ := t 0
  let b : ℤ := t 1
  let c : ℤ := t 2
  let u : ℤ := b + c - a
  let v : ℤ := c + a - b
  let w : ℤ := a + b - c
  have hupos : 0 < u := by
    rcases httri with ⟨_, h0, h1, h2⟩
    dsimp [u, a, b, c]
    omega
  have hvpos : 0 < v := by
    rcases httri with ⟨_, h0, h1, h2⟩
    dsimp [v, a, b, c]
    omega
  have hwpos : 0 < w := by
    rcases httri with ⟨_, h0, h1, h2⟩
    dsimp [w, a, b, c]
    omega
  have huv : u % 2 = v % 2 := by
    have huvsum : u + v = 2 * c := by dsimp [u, v, a, b, c]; ring
    omega
  have huw : u % 2 = w % 2 := by
    have huwsum : u + w = 2 * b := by dsimp [u, w, a, b, c]; ring
    omega
  rcases (show u % 2 = 0 ∨ u % 2 = 1 by omega) with hupar | hupar
  · obtain ⟨i, hi⟩ := putnam_2015_b4_even_excess_param hupos hupar
    obtain ⟨j, hj⟩ := putnam_2015_b4_even_excess_param hvpos (by omega)
    obtain ⟨k, hk⟩ := putnam_2015_b4_even_excess_param hwpos (by omega)
    let p : Putnam2015B4Param := Sum.inr (i, j, k)
    refine ⟨⟨p, putnam_2015_b4_paramTerm_ne_zero p⟩, ?_⟩
    ext n
    fin_cases n <;> simp [p, putnam_2015_b4_paramToTriple] <;>
      dsimp [u, v, w, a, b, c] at hi hj hk <;> omega
  · obtain ⟨i, hi⟩ := putnam_2015_b4_odd_excess_param hupos hupar
    obtain ⟨j, hj⟩ := putnam_2015_b4_odd_excess_param hvpos (by omega)
    obtain ⟨k, hk⟩ := putnam_2015_b4_odd_excess_param hwpos (by omega)
    let p : Putnam2015B4Param := Sum.inl (i, j, k)
    refine ⟨⟨p, putnam_2015_b4_paramTerm_ne_zero p⟩, ?_⟩
    ext n
    fin_cases n <;> simp [p, putnam_2015_b4_paramToTriple] <;>
      dsimp [u, v, w, a, b, c] at hi hj hk <;> omega

private lemma putnam_2015_b4_termR_hasSum : HasSum putnam_2015_b4_termR (17 / 21 : ℝ) := by
  have hp : HasSum putnam_2015_b4_paramTerm (17 / 21 : ℝ) :=
    (putnam_2015_b4_paramTerm_summable.hasSum_iff).2 putnam_2015_b4_paramTerm_tsum
  exact (hasSum_iff_hasSum_of_ne_zero_bij
    (fun x : ↑(Function.support putnam_2015_b4_paramTerm) => putnam_2015_b4_paramToTriple x)
    putnam_2015_b4_paramToTriple_support_injective putnam_2015_b4_termR_support_subset
    (fun x => by simpa using putnam_2015_b4_termR_param x)).2 hp

private lemma putnam_2015_b4_termQ_tsum :
    (∑' t : Fin 3 → ℤ, putnam_2015_b4_termQ t) = (17 / 21 : ℚ) := by
  have hReal :
      HasSum (fun t : Fin 3 → ℤ => ((putnam_2015_b4_termQ t : ℚ) : ℝ))
        ((17 / 21 : ℚ) : ℝ) := by
    convert putnam_2015_b4_termR_hasSum using 1
    · ext t
      by_cases ht : putnam_2015_b4_triangle t <;>
        simp [putnam_2015_b4_termQ, putnam_2015_b4_termR, ht, Rat.cast_zpow]
    · norm_num
  exact (putnam_2015_b4_hasSum_rat_of_real hReal).tsum_eq

/--
Let $T$ be the set of all triples $(a,b,c)$ of positive integers for which there exist triangles with side lengths $a,b,c$. Express
\[
\sum_{(a,b,c) \in T} \frac{2^a}{3^b 5^c}
\]
as a rational number in lowest terms.
-/
theorem putnam_2015_b4
(quotientof : ℚ → (ℤ × ℕ))
(hquotientof : ∀ q : ℚ, quotientof q = (q.num, q.den))
: quotientof (∑' t : (Fin 3 → ℤ), if (∀ n : Fin 3, t n > 0) ∧ t 0 < t 1 + t 2 ∧ t 1 < t 2 + t 0 ∧ t 2 < t 0 + t 1
then 2^(t 0)/(3^(t 1)*5^(t 2)) else 0) = putnam_2015_b4_solution := by
  have htsum :
      (∑' t : (Fin 3 → ℤ),
        if (∀ n : Fin 3, t n > 0) ∧ t 0 < t 1 + t 2 ∧ t 1 < t 2 + t 0 ∧ t 2 < t 0 + t 1
          then 2^(t 0)/(3^(t 1)*5^(t 2)) else 0) =
        (∑' t : Fin 3 → ℤ, putnam_2015_b4_termQ t) := by
    apply tsum_congr
    intro t
    simp [putnam_2015_b4_termQ, putnam_2015_b4_triangle]
  rw [htsum, putnam_2015_b4_termQ_tsum, hquotientof]
  norm_num [putnam_2015_b4_solution]
