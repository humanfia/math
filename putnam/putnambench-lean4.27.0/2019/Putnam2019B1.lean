import Mathlib

open Topology Filter

private def putnam_2019_b1_pointProp (n : ℕ) (p : Fin 2 → ℤ) : Prop :=
  (p 0 = 0 ∧ p 1 = 0) ∨
    ∃ k : Fin (n + 1), (p 0) ^ 2 + (p 1) ^ 2 = (2 : ℤ) ^ (k : ℕ)

private lemma putnam_2019_b1_pointProp_iff_original (n : ℕ) (p : Fin 2 → ℤ) :
    putnam_2019_b1_pointProp n p ↔
      ((p 0 = 0 ∧ p 1 = 0) ∨
        ∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = (2 : ℤ) ^ k) := by
  constructor
  · intro h
    rcases h with h0 | ⟨k, hk⟩
    · exact Or.inl h0
    · exact Or.inr ⟨(k : ℕ), Nat.lt_succ_iff.mp k.isLt, hk⟩
  · intro h
    rcases h with h0 | ⟨k, hk, hp⟩
    · exact Or.inl h0
    · exact Or.inr ⟨⟨k, Nat.lt_succ_iff.mpr hk⟩, hp⟩

private def putnam_2019_b1_bound (n : ℕ) : ℤ := (2 ^ n : ℕ)

private def putnam_2019_b1_pt (x y : ℤ) : Fin 2 → ℤ := ![x, y]

private lemma putnam_2019_b1_eq_pt_of_coords {p : Fin 2 → ℤ} {x y : ℤ}
    (hx : p 0 = x) (hy : p 1 = y) :
    p = putnam_2019_b1_pt x y := by
  ext i
  fin_cases i <;> simp [putnam_2019_b1_pt, hx, hy]

private lemma putnam_2019_b1_range_vec4_eq {α : Type*} [DecidableEq α]
    (a b c d : α) :
    Set.range (![a, b, c, d] : Fin 4 → α) =
      (({a, b, c, d} : Finset α) : Set α) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private lemma putnam_2019_b1_int_sq_eq_one_cases {z : ℤ} (h : z ^ 2 = 1) :
    z = 1 ∨ z = -1 := by
  have hz_low : -1 ≤ z := by
    nlinarith [sq_nonneg (z + 1)]
  have hz_high : z ≤ 1 := by
    nlinarith [sq_nonneg (z - 1)]
  interval_cases z
  · right
    rfl
  · norm_num at h
  · left
    rfl

private lemma putnam_2019_b1_int_sq_eq_self_cases {z : ℤ} (h : z ^ 2 = z) :
    z = 0 ∨ z = 1 := by
  have hz_low : 0 ≤ z := by
    nlinarith [sq_nonneg z]
  have hz_high : z ≤ 1 := by
    nlinarith [sq_nonneg (z - 1)]
  interval_cases z
  · left
    rfl
  · right
    rfl

private def putnam_2019_b1_pair (q : ℤ × ℤ) : Fin 2 → ℤ := ![q.1, q.2]

private def putnam_2019_b1_unitPoints : Finset (Fin 2 → ℤ) :=
  {putnam_2019_b1_pt 1 0, putnam_2019_b1_pt (-1) 0,
    putnam_2019_b1_pt 0 1, putnam_2019_b1_pt 0 (-1)}

private def putnam_2019_b1_axisSquare : Finset (Fin 2 → ℤ) :=
  {putnam_2019_b1_pt 1 0, putnam_2019_b1_pt 0 1,
    putnam_2019_b1_pt (-1) 0, putnam_2019_b1_pt 0 (-1)}

private def putnam_2019_b1_quadNE : Finset (Fin 2 → ℤ) :=
  {putnam_2019_b1_pt 0 0, putnam_2019_b1_pt 1 0,
    putnam_2019_b1_pt 1 1, putnam_2019_b1_pt 0 1}

private def putnam_2019_b1_quadNW : Finset (Fin 2 → ℤ) :=
  {putnam_2019_b1_pt 0 0, putnam_2019_b1_pt 0 1,
    putnam_2019_b1_pt (-1) 1, putnam_2019_b1_pt (-1) 0}

private def putnam_2019_b1_quadSW : Finset (Fin 2 → ℤ) :=
  {putnam_2019_b1_pt 0 0, putnam_2019_b1_pt (-1) 0,
    putnam_2019_b1_pt (-1) (-1), putnam_2019_b1_pt 0 (-1)}

private def putnam_2019_b1_quadSE : Finset (Fin 2 → ℤ) :=
  {putnam_2019_b1_pt 0 0, putnam_2019_b1_pt 0 (-1),
    putnam_2019_b1_pt 1 (-1), putnam_2019_b1_pt 1 0}

private def putnam_2019_b1_smallSquares : Finset (Finset (Fin 2 → ℤ)) :=
  {putnam_2019_b1_axisSquare, putnam_2019_b1_quadNE, putnam_2019_b1_quadNW,
    putnam_2019_b1_quadSW, putnam_2019_b1_quadSE}

private lemma putnam_2019_b1_smallSquares_card :
    putnam_2019_b1_smallSquares.card = 5 := by
  native_decide

private def putnam_2019_b1_negPoint (p : Fin 2 → ℤ) : Fin 2 → ℤ :=
  putnam_2019_b1_pt (-(p 0)) (-(p 1))

private def putnam_2019_b1_rotCW (p : Fin 2 → ℤ) : Fin 2 → ℤ :=
  putnam_2019_b1_pt (p 1) (-(p 0))

private def putnam_2019_b1_rotCCW (p : Fin 2 → ℤ) : Fin 2 → ℤ :=
  putnam_2019_b1_pt (-(p 1)) (p 0)

private lemma putnam_2019_b1_negPoint_injective :
    Function.Injective putnam_2019_b1_negPoint := by
  intro p q h
  ext i
  fin_cases i
  · have h0 := congr_fun h 0
    simp [putnam_2019_b1_negPoint, putnam_2019_b1_pt] at h0
    simpa using h0
  · have h1 := congr_fun h 1
    simp [putnam_2019_b1_negPoint, putnam_2019_b1_pt] at h1
    simpa using h1

private lemma putnam_2019_b1_rotCW_injective :
    Function.Injective putnam_2019_b1_rotCW := by
  intro p q h
  ext i
  fin_cases i
  · have h1 := congr_fun h 1
    simp [putnam_2019_b1_rotCW, putnam_2019_b1_pt] at h1
    simpa using h1
  · have h0 := congr_fun h 0
    simp [putnam_2019_b1_rotCW, putnam_2019_b1_pt] at h0
    simpa using h0

private lemma putnam_2019_b1_rotCCW_injective :
    Function.Injective putnam_2019_b1_rotCCW := by
  intro p q h
  ext i
  fin_cases i
  · have h1 := congr_fun h 1
    simp [putnam_2019_b1_rotCCW, putnam_2019_b1_pt] at h1
    simpa using h1
  · have h0 := congr_fun h 0
    simp [putnam_2019_b1_rotCCW, putnam_2019_b1_pt] at h0
    simpa using h0

private def putnam_2019_b1_negEmbedding :
    (Fin 2 → ℤ) ↪ (Fin 2 → ℤ) :=
  ⟨putnam_2019_b1_negPoint, putnam_2019_b1_negPoint_injective⟩

private def putnam_2019_b1_rotCWEmbedding :
    (Fin 2 → ℤ) ↪ (Fin 2 → ℤ) :=
  ⟨putnam_2019_b1_rotCW, putnam_2019_b1_rotCW_injective⟩

private def putnam_2019_b1_rotCCWEmbedding :
    (Fin 2 → ℤ) ↪ (Fin 2 → ℤ) :=
  ⟨putnam_2019_b1_rotCCW, putnam_2019_b1_rotCCW_injective⟩

private lemma putnam_2019_b1_negPoint_negPoint (p : Fin 2 → ℤ) :
    putnam_2019_b1_negPoint (putnam_2019_b1_negPoint p) = p := by
  ext i
  fin_cases i <;> simp [putnam_2019_b1_negPoint, putnam_2019_b1_pt]

private lemma putnam_2019_b1_rotCCW_rotCW (p : Fin 2 → ℤ) :
    putnam_2019_b1_rotCCW (putnam_2019_b1_rotCW p) = p := by
  ext i
  fin_cases i <;> simp [putnam_2019_b1_rotCW, putnam_2019_b1_rotCCW, putnam_2019_b1_pt]

private lemma putnam_2019_b1_rotCW_rotCCW (p : Fin 2 → ℤ) :
    putnam_2019_b1_rotCW (putnam_2019_b1_rotCCW p) = p := by
  ext i
  fin_cases i <;> simp [putnam_2019_b1_rotCW, putnam_2019_b1_rotCCW, putnam_2019_b1_pt]

private lemma putnam_2019_b1_smallSquares_map_neg :
    putnam_2019_b1_smallSquares.map
      (Finset.mapEmbedding putnam_2019_b1_negEmbedding).toEmbedding =
        putnam_2019_b1_smallSquares := by
  native_decide

private lemma putnam_2019_b1_smallSquares_map_rotCW :
    putnam_2019_b1_smallSquares.map
      (Finset.mapEmbedding putnam_2019_b1_rotCWEmbedding).toEmbedding =
        putnam_2019_b1_smallSquares := by
  native_decide

private lemma putnam_2019_b1_smallSquares_map_rotCCW :
    putnam_2019_b1_smallSquares.map
      (Finset.mapEmbedding putnam_2019_b1_rotCCWEmbedding).toEmbedding =
        putnam_2019_b1_smallSquares := by
  native_decide

private lemma putnam_2019_b1_finset_map_neg_neg (s : Finset (Fin 2 → ℤ)) :
    (s.map putnam_2019_b1_negEmbedding).map putnam_2019_b1_negEmbedding = s := by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨q, hq, hqp⟩
    rcases Finset.mem_map.mp hq with ⟨r, hr, hrq⟩
    change putnam_2019_b1_negPoint q = p at hqp
    change putnam_2019_b1_negPoint r = q at hrq
    rw [← hqp, ← hrq, putnam_2019_b1_negPoint_negPoint]
    exact hr
  · intro hp
    exact Finset.mem_map.mpr
      ⟨putnam_2019_b1_negPoint p,
        Finset.mem_map.mpr ⟨p, hp, rfl⟩,
        putnam_2019_b1_negPoint_negPoint p⟩

private lemma putnam_2019_b1_finset_map_rotCW_rotCCW (s : Finset (Fin 2 → ℤ)) :
    (s.map putnam_2019_b1_rotCWEmbedding).map putnam_2019_b1_rotCCWEmbedding = s := by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨q, hq, hqp⟩
    rcases Finset.mem_map.mp hq with ⟨r, hr, hrq⟩
    change putnam_2019_b1_rotCCW q = p at hqp
    change putnam_2019_b1_rotCW r = q at hrq
    rw [← hqp, ← hrq, putnam_2019_b1_rotCCW_rotCW]
    exact hr
  · intro hp
    exact Finset.mem_map.mpr
      ⟨putnam_2019_b1_rotCW p,
        Finset.mem_map.mpr ⟨p, hp, rfl⟩,
        putnam_2019_b1_rotCCW_rotCW p⟩

private lemma putnam_2019_b1_finset_map_rotCCW_rotCW (s : Finset (Fin 2 → ℤ)) :
    (s.map putnam_2019_b1_rotCCWEmbedding).map putnam_2019_b1_rotCWEmbedding = s := by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨q, hq, hqp⟩
    rcases Finset.mem_map.mp hq with ⟨r, hr, hrq⟩
    change putnam_2019_b1_rotCW q = p at hqp
    change putnam_2019_b1_rotCCW r = q at hrq
    rw [← hqp, ← hrq, putnam_2019_b1_rotCW_rotCCW]
    exact hr
  · intro hp
    exact Finset.mem_map.mpr
      ⟨putnam_2019_b1_rotCCW p,
        Finset.mem_map.mpr ⟨p, hp, rfl⟩,
        putnam_2019_b1_rotCW_rotCCW p⟩

private lemma putnam_2019_b1_smallSquares_of_map_neg_mem
    {s : Finset (Fin 2 → ℤ)}
    (h : s.map putnam_2019_b1_negEmbedding ∈ putnam_2019_b1_smallSquares) :
    s ∈ putnam_2019_b1_smallSquares := by
  have hmap :
      (s.map putnam_2019_b1_negEmbedding).map putnam_2019_b1_negEmbedding ∈
        putnam_2019_b1_smallSquares.map
          (Finset.mapEmbedding putnam_2019_b1_negEmbedding).toEmbedding :=
    Finset.mem_map.mpr ⟨s.map putnam_2019_b1_negEmbedding, h, rfl⟩
  rw [putnam_2019_b1_smallSquares_map_neg] at hmap
  simpa [putnam_2019_b1_finset_map_neg_neg] using hmap

private lemma putnam_2019_b1_smallSquares_of_map_rotCW_mem
    {s : Finset (Fin 2 → ℤ)}
    (h : s.map putnam_2019_b1_rotCWEmbedding ∈ putnam_2019_b1_smallSquares) :
    s ∈ putnam_2019_b1_smallSquares := by
  have hmap :
      (s.map putnam_2019_b1_rotCWEmbedding).map putnam_2019_b1_rotCCWEmbedding ∈
        putnam_2019_b1_smallSquares.map
          (Finset.mapEmbedding putnam_2019_b1_rotCCWEmbedding).toEmbedding :=
    Finset.mem_map.mpr ⟨s.map putnam_2019_b1_rotCWEmbedding, h, rfl⟩
  rw [putnam_2019_b1_smallSquares_map_rotCCW] at hmap
  simpa [putnam_2019_b1_finset_map_rotCW_rotCCW] using hmap

private lemma putnam_2019_b1_smallSquares_of_map_rotCCW_mem
    {s : Finset (Fin 2 → ℤ)}
    (h : s.map putnam_2019_b1_rotCCWEmbedding ∈ putnam_2019_b1_smallSquares) :
    s ∈ putnam_2019_b1_smallSquares := by
  have hmap :
      (s.map putnam_2019_b1_rotCCWEmbedding).map putnam_2019_b1_rotCWEmbedding ∈
        putnam_2019_b1_smallSquares.map
          (Finset.mapEmbedding putnam_2019_b1_rotCWEmbedding).toEmbedding :=
    Finset.mem_map.mpr ⟨s.map putnam_2019_b1_rotCCWEmbedding, h, rfl⟩
  rw [putnam_2019_b1_smallSquares_map_rotCW] at hmap
  simpa [putnam_2019_b1_finset_map_rotCCW_rotCW] using hmap

private noncomputable def putnam_2019_b1_box (n : ℕ) : Finset (Fin 2 → ℤ) := by
  classical
  let B : ℤ := putnam_2019_b1_bound n
  exact ((Finset.Icc (-B) B).product (Finset.Icc (-B) B)).image putnam_2019_b1_pair

private lemma putnam_2019_b1_sq_abs_le_bound {n : ℕ} {x y : ℤ} {k : Fin (n + 1)}
    (h : x ^ 2 + y ^ 2 = (2 : ℤ) ^ (k : ℕ)) :
    |x| ≤ putnam_2019_b1_bound n := by
  have hx_sq_le_powk : x ^ 2 ≤ (2 : ℤ) ^ (k : ℕ) := by
    nlinarith [sq_nonneg y]
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hpow_le_nat : 2 ^ (k : ℕ) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hpow_le_int : (2 : ℤ) ^ (k : ℕ) ≤ (2 : ℤ) ^ n := by
    exact_mod_cast hpow_le_nat
  have hB_ge_one : 1 ≤ putnam_2019_b1_bound n := by
    dsimp [putnam_2019_b1_bound]
    exact_mod_cast (Nat.one_le_pow n 2 (by decide))
  have hB_le_Bsq : putnam_2019_b1_bound n ≤ (putnam_2019_b1_bound n) ^ 2 := by
    nlinarith
  have hx_sq_le_Bsq : x ^ 2 ≤ (putnam_2019_b1_bound n) ^ 2 := by
    exact le_trans (le_trans hx_sq_le_powk hpow_le_int) hB_le_Bsq
  have hx_nat : x.natAbs ≤ (putnam_2019_b1_bound n).natAbs := by
    exact (Int.natAbs_le_iff_sq_le).2 hx_sq_le_Bsq
  rw [Int.abs_eq_natAbs]
  change (x.natAbs : ℤ) ≤ (2 ^ n : ℕ)
  rw [show (putnam_2019_b1_bound n).natAbs = 2 ^ n by
    simp [putnam_2019_b1_bound]] at hx_nat
  exact_mod_cast hx_nat

private lemma putnam_2019_b1_point_mem_box {n : ℕ} {p : Fin 2 → ℤ}
    (hp : putnam_2019_b1_pointProp n p) :
    p ∈ putnam_2019_b1_box n := by
  classical
  let B : ℤ := putnam_2019_b1_bound n
  have hB_nonneg : 0 ≤ B := by
    subst B
    dsimp [putnam_2019_b1_bound]
    exact_mod_cast (Nat.zero_le (2 ^ n))
  have hcoord0 : -B ≤ p 0 ∧ p 0 ≤ B := by
    rcases hp with h0 | ⟨k, hk⟩
    · rw [h0.1]
      constructor
      · nlinarith
      · nlinarith
    · have hxabs : |p 0| ≤ putnam_2019_b1_bound n :=
        putnam_2019_b1_sq_abs_le_bound (x := p 0) (y := p 1) (k := k) hk
      subst B
      exact abs_le.mp hxabs
  have hcoord1 : -B ≤ p 1 ∧ p 1 ≤ B := by
    rcases hp with h0 | ⟨k, hk⟩
    · rw [h0.2]
      constructor
      · nlinarith
      · nlinarith
    · have hxabs : |p 1| ≤ putnam_2019_b1_bound n := by
        have hswap : p 1 ^ 2 + p 0 ^ 2 = (2 : ℤ) ^ (k : ℕ) := by
          nlinarith [hk]
        exact putnam_2019_b1_sq_abs_le_bound (x := p 1) (y := p 0) (k := k) hswap
      subst B
      exact abs_le.mp hxabs
  change p ∈ ((Finset.Icc (-B) B).product (Finset.Icc (-B) B)).image
    putnam_2019_b1_pair
  rw [Finset.mem_image]
  refine ⟨(p 0, p 1), ?_, ?_⟩
  · simp [Finset.mem_product, Finset.mem_Icc, hcoord0, hcoord1]
  · ext i
    fin_cases i <;> simp [putnam_2019_b1_pair]

private noncomputable def putnam_2019_b1_points (n : ℕ) : Finset (Fin 2 → ℤ) := by
  classical
  exact (putnam_2019_b1_box n).filter (putnam_2019_b1_pointProp n)

private lemma putnam_2019_b1_mem_points_iff (n : ℕ) (p : Fin 2 → ℤ) :
    p ∈ putnam_2019_b1_points n ↔ putnam_2019_b1_pointProp n p := by
  classical
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨putnam_2019_b1_point_mem_box hp, hp⟩

private lemma putnam_2019_b1_pointProp_norm_eq_one_of_odd {n : ℕ}
    {p : Fin 2 → ℤ} (hp : putnam_2019_b1_pointProp n p)
    (hodd : Odd ((p 0) ^ 2 + (p 1) ^ 2)) :
    (p 0) ^ 2 + (p 1) ^ 2 = 1 := by
  rcases hp with h0 | ⟨k, hk⟩
  · rw [h0.1, h0.2] at hodd
    norm_num at hodd
  · rcases k with ⟨m, hm⟩
    cases m with
    | zero =>
        simpa using hk
    | succ m =>
        have hoddpow : Odd ((2 : ℤ) ^ (m + 1)) := by
          simpa [hk] using hodd
        have heven : Even ((2 : ℤ) ^ (m + 1)) :=
          even_two.pow_of_ne_zero (Nat.succ_ne_zero m)
        exact False.elim ((Int.not_even_iff_odd.mpr hoddpow) heven)

private lemma putnam_2019_b1_mem_unitPoints_of_norm_eq_one {p : Fin 2 → ℤ}
    (h : (p 0) ^ 2 + (p 1) ^ 2 = 1) :
    p ∈ putnam_2019_b1_unitPoints := by
  have hx_low : -1 ≤ p 0 := by
    nlinarith [sq_nonneg ((p 0) + 1)]
  have hx_high : p 0 ≤ 1 := by
    nlinarith [sq_nonneg ((p 0) - 1)]
  have hy_low : -1 ≤ p 1 := by
    nlinarith [sq_nonneg ((p 1) + 1)]
  have hy_high : p 1 ≤ 1 := by
    nlinarith [sq_nonneg ((p 1) - 1)]
  interval_cases hx : p 0 <;> interval_cases hy : p 1 <;>
    norm_num [hx, hy] at h
  all_goals
    first
    | have hp : p = putnam_2019_b1_pt 1 0 := by
        ext i
        fin_cases i <;> simp [putnam_2019_b1_pt, hx, hy]
      simp [putnam_2019_b1_unitPoints, hp]
    | have hp : p = putnam_2019_b1_pt (-1) 0 := by
        ext i
        fin_cases i <;> simp [putnam_2019_b1_pt, hx, hy]
      simp [putnam_2019_b1_unitPoints, hp]
    | have hp : p = putnam_2019_b1_pt 0 1 := by
        ext i
        fin_cases i <;> simp [putnam_2019_b1_pt, hx, hy]
      simp [putnam_2019_b1_unitPoints, hp]
    | have hp : p = putnam_2019_b1_pt 0 (-1) := by
        ext i
        fin_cases i <;> simp [putnam_2019_b1_pt, hx, hy]
      simp [putnam_2019_b1_unitPoints, hp]

private lemma putnam_2019_b1_mem_unitPoints_of_pointProp_of_odd {n : ℕ}
    {p : Fin 2 → ℤ} (hp : putnam_2019_b1_pointProp n p)
    (hodd : Odd ((p 0) ^ 2 + (p 1) ^ 2)) :
    p ∈ putnam_2019_b1_unitPoints :=
  putnam_2019_b1_mem_unitPoints_of_norm_eq_one
    (putnam_2019_b1_pointProp_norm_eq_one_of_odd hp hodd)

private lemma putnam_2019_b1_pointProp_origin (n : ℕ) :
    putnam_2019_b1_pointProp n (putnam_2019_b1_pt 0 0) := by
  left
  simp [putnam_2019_b1_pt]

private lemma putnam_2019_b1_pointProp_unit (n : ℕ) (p : Fin 2 → ℤ)
    (hp : p ∈ putnam_2019_b1_unitPoints) :
    putnam_2019_b1_pointProp n p := by
  right
  refine ⟨⟨0, Nat.succ_pos n⟩, ?_⟩
  simp [putnam_2019_b1_unitPoints] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [putnam_2019_b1_pt]

private lemma putnam_2019_b1_pointProp_mono_succ {n : ℕ} {p : Fin 2 → ℤ}
    (hp : putnam_2019_b1_pointProp n p) :
    putnam_2019_b1_pointProp (n + 1) p := by
  rcases hp with h0 | ⟨k, hk⟩
  · exact Or.inl h0
  · exact Or.inr ⟨⟨k, by omega⟩, hk⟩

private lemma putnam_2019_b1_pointProp_zero_origin_or_unit {p : Fin 2 → ℤ}
    (hp : putnam_2019_b1_pointProp 0 p) :
    p = putnam_2019_b1_pt 0 0 ∨ p ∈ putnam_2019_b1_unitPoints := by
  rcases hp with h0 | ⟨k, hk⟩
  · left
    exact putnam_2019_b1_eq_pt_of_coords h0.1 h0.2
  · right
    have hk0 : (k : ℕ) = 0 := by omega
    exact putnam_2019_b1_mem_unitPoints_of_norm_eq_one (by
      simpa [hk0] using hk)

private lemma putnam_2019_b1_not_pointProp_zero_diag {p : Fin 2 → ℤ}
    (hp : p ∈ ({putnam_2019_b1_pt 1 1, putnam_2019_b1_pt (-1) 1,
      putnam_2019_b1_pt (-1) (-1), putnam_2019_b1_pt 1 (-1)} :
      Finset (Fin 2 → ℤ))) :
    ¬ putnam_2019_b1_pointProp 0 p := by
  intro h
  simp at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals
    rcases h with h0 | ⟨k, hk⟩
    · norm_num [putnam_2019_b1_pt] at h0
    · have hk0 : (k : ℕ) = 0 := by omega
      norm_num [putnam_2019_b1_pt, hk0] at hk

private lemma putnam_2019_b1_pointProp_diag_succ (n : ℕ) (p : Fin 2 → ℤ)
    (hp : p ∈ ({putnam_2019_b1_pt 1 1, putnam_2019_b1_pt (-1) 1,
      putnam_2019_b1_pt (-1) (-1), putnam_2019_b1_pt 1 (-1)} :
      Finset (Fin 2 → ℤ))) :
    putnam_2019_b1_pointProp (n + 1) p := by
  right
  refine ⟨⟨1, by omega⟩, ?_⟩
  simp at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [putnam_2019_b1_pt]

private lemma putnam_2019_b1_pointProp_negPoint {n : ℕ} {p : Fin 2 → ℤ}
    (hp : putnam_2019_b1_pointProp n p) :
    putnam_2019_b1_pointProp n (putnam_2019_b1_negPoint p) := by
  rcases hp with h0 | ⟨k, hk⟩
  · left
    simp [putnam_2019_b1_negPoint, putnam_2019_b1_pt, h0.1, h0.2]
  · right
    refine ⟨k, ?_⟩
    calc
      (putnam_2019_b1_negPoint p 0) ^ 2 + (putnam_2019_b1_negPoint p 1) ^ 2 =
          (p 0) ^ 2 + (p 1) ^ 2 := by
            simp [putnam_2019_b1_negPoint, putnam_2019_b1_pt]
      _ = (2 : ℤ) ^ (k : ℕ) := hk

private lemma putnam_2019_b1_pointProp_rotCW {n : ℕ} {p : Fin 2 → ℤ}
    (hp : putnam_2019_b1_pointProp n p) :
    putnam_2019_b1_pointProp n (putnam_2019_b1_rotCW p) := by
  rcases hp with h0 | ⟨k, hk⟩
  · left
    simp [putnam_2019_b1_rotCW, putnam_2019_b1_pt, h0.1, h0.2]
  · right
    refine ⟨k, ?_⟩
    calc
      (putnam_2019_b1_rotCW p 0) ^ 2 + (putnam_2019_b1_rotCW p 1) ^ 2 =
          (p 0) ^ 2 + (p 1) ^ 2 := by
            simp [putnam_2019_b1_rotCW, putnam_2019_b1_pt]
            ring
      _ = (2 : ℤ) ^ (k : ℕ) := hk

private lemma putnam_2019_b1_pointProp_rotCCW {n : ℕ} {p : Fin 2 → ℤ}
    (hp : putnam_2019_b1_pointProp n p) :
    putnam_2019_b1_pointProp n (putnam_2019_b1_rotCCW p) := by
  rcases hp with h0 | ⟨k, hk⟩
  · left
    simp [putnam_2019_b1_rotCCW, putnam_2019_b1_pt, h0.1, h0.2]
  · right
    refine ⟨k, ?_⟩
    calc
      (putnam_2019_b1_rotCCW p 0) ^ 2 + (putnam_2019_b1_rotCCW p 1) ^ 2 =
          (p 0) ^ 2 + (p 1) ^ 2 := by
            simp [putnam_2019_b1_rotCCW, putnam_2019_b1_pt]
            ring
      _ = (2 : ℤ) ^ (k : ℕ) := hk

private noncomputable def putnam_2019_b1_zToR (p : Fin 2 → ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i => (p i : ℝ))

private def putnam_2019_b1_sqDist (p q : Fin 2 → ℤ) : ℤ :=
  (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

private lemma putnam_2019_b1_sqDist_negPoint (p q : Fin 2 → ℤ) :
    putnam_2019_b1_sqDist (putnam_2019_b1_negPoint p) (putnam_2019_b1_negPoint q) =
      putnam_2019_b1_sqDist p q := by
  simp [putnam_2019_b1_sqDist, putnam_2019_b1_negPoint, putnam_2019_b1_pt]
  ring

private lemma putnam_2019_b1_sqDist_comm (p q : Fin 2 → ℤ) :
    putnam_2019_b1_sqDist p q = putnam_2019_b1_sqDist q p := by
  simp [putnam_2019_b1_sqDist]
  ring

private lemma putnam_2019_b1_sqDist_rotCW (p q : Fin 2 → ℤ) :
    putnam_2019_b1_sqDist (putnam_2019_b1_rotCW p) (putnam_2019_b1_rotCW q) =
      putnam_2019_b1_sqDist p q := by
  simp [putnam_2019_b1_sqDist, putnam_2019_b1_rotCW, putnam_2019_b1_pt]
  ring

private lemma putnam_2019_b1_sqDist_rotCCW (p q : Fin 2 → ℤ) :
    putnam_2019_b1_sqDist (putnam_2019_b1_rotCCW p) (putnam_2019_b1_rotCCW q) =
      putnam_2019_b1_sqDist p q := by
  simp [putnam_2019_b1_sqDist, putnam_2019_b1_rotCCW, putnam_2019_b1_pt]
  ring

private def putnam_2019_b1_grow (p : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![p 0 - p 1, p 0 + p 1]

private def putnam_2019_b1_shrink (p : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![(p 0 + p 1) / 2, (p 1 - p 0) / 2]

private lemma putnam_2019_b1_shrink_grow (p : Fin 2 → ℤ) :
    putnam_2019_b1_shrink (putnam_2019_b1_grow p) = p := by
  ext i
  fin_cases i
  · simp [putnam_2019_b1_shrink, putnam_2019_b1_grow]
    have hEven : Even (p 0 + p 0) := Even.add_self (p 0)
    have hmul := Int.two_mul_ediv_two_of_even hEven
    nlinarith
  · simp [putnam_2019_b1_shrink, putnam_2019_b1_grow]
    have hEven : Even (p 1 + p 1) := Even.add_self (p 1)
    have hmul := Int.two_mul_ediv_two_of_even hEven
    nlinarith

private lemma putnam_2019_b1_grow_shrink_of_even (p : Fin 2 → ℤ)
    (hadd : Even (p 0 + p 1)) (hsub : Even (p 1 - p 0)) :
    putnam_2019_b1_grow (putnam_2019_b1_shrink p) = p := by
  ext i
  fin_cases i
  · simp [putnam_2019_b1_grow, putnam_2019_b1_shrink]
    have h0 := Int.two_mul_ediv_two_of_even hadd
    have h1 := Int.two_mul_ediv_two_of_even hsub
    nlinarith
  · simp [putnam_2019_b1_grow, putnam_2019_b1_shrink]
    have h0 := Int.two_mul_ediv_two_of_even hadd
    have h1 := Int.two_mul_ediv_two_of_even hsub
    nlinarith

private lemma putnam_2019_b1_even_add_sub_of_sq_add_sq_even {x y : ℤ}
    (h : Even (x ^ 2 + y ^ 2)) : Even (x + y) ∧ Even (y - x) := by
  have hsame : Even x ↔ Even y := by
    rw [Int.even_add] at h
    have hx : Even (x * x) ↔ Even x := by
      rw [← Int.not_odd_iff_even, ← Int.not_odd_iff_even, Int.odd_mul]
      tauto
    have hy : Even (y * y) ↔ Even y := by
      rw [← Int.not_odd_iff_even, ← Int.not_odd_iff_even, Int.odd_mul]
      tauto
    simpa [pow_two, hx, hy] using h
  constructor
  · rw [Int.even_add]
    exact hsame
  · rw [sub_eq_add_neg, Int.even_add]
    simpa using hsame.symm

private lemma putnam_2019_b1_even_add_sub_of_sq_add_sq_pow_succ
    {x y : ℤ} {k : ℕ}
    (h : x ^ 2 + y ^ 2 = (2 : ℤ) ^ (k + 1)) :
    Even (x + y) ∧ Even (y - x) := by
  apply putnam_2019_b1_even_add_sub_of_sq_add_sq_even
  rw [h]
  exact even_two.pow_of_ne_zero (Nat.succ_ne_zero k)

private lemma putnam_2019_b1_grow_injective :
    Function.Injective putnam_2019_b1_grow := by
  intro p q hpq
  calc
    p = putnam_2019_b1_shrink (putnam_2019_b1_grow p) := (putnam_2019_b1_shrink_grow p).symm
    _ = putnam_2019_b1_shrink (putnam_2019_b1_grow q) := by rw [hpq]
    _ = q := putnam_2019_b1_shrink_grow q

private def putnam_2019_b1_growEmbedding :
    (Fin 2 → ℤ) ↪ (Fin 2 → ℤ) :=
  ⟨putnam_2019_b1_grow, putnam_2019_b1_grow_injective⟩

private lemma putnam_2019_b1_sqDist_grow (p q : Fin 2 → ℤ) :
    putnam_2019_b1_sqDist (putnam_2019_b1_grow p) (putnam_2019_b1_grow q) =
      2 * putnam_2019_b1_sqDist p q := by
  simp [putnam_2019_b1_sqDist, putnam_2019_b1_grow]
  ring

private lemma putnam_2019_b1_norm_grow (p : Fin 2 → ℤ) :
    (putnam_2019_b1_grow p 0) ^ 2 + (putnam_2019_b1_grow p 1) ^ 2 =
      2 * ((p 0) ^ 2 + (p 1) ^ 2) := by
  simp [putnam_2019_b1_grow]
  ring

private lemma putnam_2019_b1_pointProp_grow {n : ℕ} {p : Fin 2 → ℤ}
    (hp : putnam_2019_b1_pointProp n p) :
    putnam_2019_b1_pointProp (n + 1) (putnam_2019_b1_grow p) := by
  rcases hp with h0 | ⟨k, hk⟩
  · left
    simp [putnam_2019_b1_grow, h0.1, h0.2]
  · right
    refine ⟨⟨(k : ℕ) + 1, Nat.succ_lt_succ k.isLt⟩, ?_⟩
    calc
      (putnam_2019_b1_grow p 0) ^ 2 + (putnam_2019_b1_grow p 1) ^ 2
          = 2 * ((p 0) ^ 2 + (p 1) ^ 2) := putnam_2019_b1_norm_grow p
      _ = 2 * (2 : ℤ) ^ (k : ℕ) := by rw [hk]
      _ = (2 : ℤ) ^ ((k : ℕ) + 1) := by
            rw [pow_succ]
            ring

private lemma putnam_2019_b1_grow_ne_unit {q u : Fin 2 → ℤ}
    (hu : u ∈ putnam_2019_b1_unitPoints) :
    putnam_2019_b1_grow q ≠ u := by
  intro h
  simp [putnam_2019_b1_unitPoints] at hu
  rcases hu with rfl | rfl | rfl | rfl
  all_goals
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp [putnam_2019_b1_grow, putnam_2019_b1_pt] at h0 h1
    omega

private lemma putnam_2019_b1_pointProp_shrink_of_succ_not_unit {n : ℕ}
    {p : Fin 2 → ℤ} (hp : putnam_2019_b1_pointProp (n + 1) p)
    (hnot : p ∉ putnam_2019_b1_unitPoints) :
    putnam_2019_b1_pointProp n (putnam_2019_b1_shrink p) ∧
      putnam_2019_b1_grow (putnam_2019_b1_shrink p) = p := by
  rcases hp with h0 | ⟨k, hk⟩
  · constructor
    · left
      simp [putnam_2019_b1_shrink, h0.1, h0.2]
    · ext i
      fin_cases i <;> simp [putnam_2019_b1_grow, putnam_2019_b1_shrink, h0.1, h0.2]
  · rcases k with ⟨m, hm⟩
    cases m with
    | zero =>
        have hunit : p ∈ putnam_2019_b1_unitPoints :=
          putnam_2019_b1_mem_unitPoints_of_norm_eq_one (by simpa using hk)
        exact False.elim (hnot hunit)
    | succ m =>
        have hEven :=
          putnam_2019_b1_even_add_sub_of_sq_add_sq_pow_succ
            (x := p 0) (y := p 1) (k := m) (by simpa using hk)
        have hgrow : putnam_2019_b1_grow (putnam_2019_b1_shrink p) = p :=
          putnam_2019_b1_grow_shrink_of_even p hEven.1 hEven.2
        constructor
        · right
          refine ⟨⟨m, ?_⟩, ?_⟩
          · omega
          · have hnorm :
                (p 0) ^ 2 + (p 1) ^ 2 =
                  2 * ((putnam_2019_b1_shrink p 0) ^ 2 +
                    (putnam_2019_b1_shrink p 1) ^ 2) := by
              calc
                (p 0) ^ 2 + (p 1) ^ 2 =
                    (putnam_2019_b1_grow (putnam_2019_b1_shrink p) 0) ^ 2 +
                      (putnam_2019_b1_grow (putnam_2019_b1_shrink p) 1) ^ 2 := by
                        rw [hgrow]
                _ = 2 * ((putnam_2019_b1_shrink p 0) ^ 2 +
                      (putnam_2019_b1_shrink p 1) ^ 2) :=
                        putnam_2019_b1_norm_grow (putnam_2019_b1_shrink p)
            have hpow :
                (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by
              rw [pow_succ]
              ring
            nlinarith
        · exact hgrow

private lemma putnam_2019_b1_dist_sq (p q : Fin 2 → ℤ) :
    dist (putnam_2019_b1_zToR p) (putnam_2019_b1_zToR q) ^ 2 =
      (putnam_2019_b1_sqDist p q : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [putnam_2019_b1_zToR, putnam_2019_b1_sqDist, Fin.sum_univ_two, Real.dist_eq]

private lemma putnam_2019_b1_dist_eq_iff_sqDist_eq
    (p q r t : Fin 2 → ℤ) :
    dist (putnam_2019_b1_zToR p) (putnam_2019_b1_zToR q) =
        dist (putnam_2019_b1_zToR r) (putnam_2019_b1_zToR t) ↔
      putnam_2019_b1_sqDist p q = putnam_2019_b1_sqDist r t := by
  constructor
  · intro h
    have hs :
        dist (putnam_2019_b1_zToR p) (putnam_2019_b1_zToR q) ^ 2 =
          dist (putnam_2019_b1_zToR r) (putnam_2019_b1_zToR t) ^ 2 := by
      rw [h]
    rw [putnam_2019_b1_dist_sq p q, putnam_2019_b1_dist_sq r t] at hs
    exact_mod_cast hs
  · intro h
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [putnam_2019_b1_dist_sq p q, putnam_2019_b1_dist_sq r t]
    exact_mod_cast h

private lemma putnam_2019_b1_dist_pos_of_sqDist_pos {p q : Fin 2 → ℤ}
    (h : 0 < putnam_2019_b1_sqDist p q) :
    0 < dist (putnam_2019_b1_zToR p) (putnam_2019_b1_zToR q) := by
  have hsq : 0 < dist (putnam_2019_b1_zToR p) (putnam_2019_b1_zToR q) ^ 2 := by
    rw [putnam_2019_b1_dist_sq p q]
    exact_mod_cast h
  have hne : dist (putnam_2019_b1_zToR p) (putnam_2019_b1_zToR q) ≠ 0 :=
    sq_pos_iff.mp hsq
  exact lt_of_le_of_ne' dist_nonneg hne

private lemma putnam_2019_b1_sqDist_pos_of_dist_pos {p q : Fin 2 → ℤ}
    (h : 0 < dist (putnam_2019_b1_zToR p) (putnam_2019_b1_zToR q)) :
    0 < putnam_2019_b1_sqDist p q := by
  have hsq : 0 < (putnam_2019_b1_sqDist p q : ℝ) := by
    rw [← putnam_2019_b1_dist_sq p q]
    exact sq_pos_of_pos h
  exact_mod_cast hsq

private lemma putnam_2019_b1_pZtoR_eq_zToR
    {pZtoR : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2)}
    (hpZtoR : ∀ p i, (pZtoR p) i = p i) (p : Fin 2 → ℤ) :
    pZtoR p = putnam_2019_b1_zToR p := by
  ext i
  simpa [putnam_2019_b1_zToR] using hpZtoR p i

private def putnam_2019_b1_square (sPn : Finset (Fin 2 → ℤ)) : Prop :=
  sPn.card = 4 ∧
    ∃ p4 : Fin 4 → (Fin 2 → ℤ),
      Set.range p4 = sPn ∧
        0 < putnam_2019_b1_sqDist (p4 0) (p4 1) ∧
        (∀ i : Fin 4,
          putnam_2019_b1_sqDist (p4 i) (p4 (i + 1)) =
            putnam_2019_b1_sqDist (p4 0) (p4 1)) ∧
        putnam_2019_b1_sqDist (p4 0) (p4 2) =
          putnam_2019_b1_sqDist (p4 1) (p4 3)

private noncomputable def putnam_2019_b1_squareFinset (n : ℕ) :
    Finset (Finset (Fin 2 → ℤ)) := by
  classical
  exact ((putnam_2019_b1_points n).powersetCard 4).filter putnam_2019_b1_square

private lemma putnam_2019_b1_squareFinset_mono_succ {n : ℕ}
    {s : Finset (Fin 2 → ℤ)}
    (hs : s ∈ putnam_2019_b1_squareFinset n) :
    s ∈ putnam_2019_b1_squareFinset (n + 1) := by
  classical
  rw [putnam_2019_b1_squareFinset, Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
  rcases hs with ⟨⟨hsub, hcard⟩, hsquare⟩
  refine ⟨⟨?_, hcard⟩, hsquare⟩
  intro p hp
  exact (putnam_2019_b1_mem_points_iff (n + 1) p).2
    (putnam_2019_b1_pointProp_mono_succ
      ((putnam_2019_b1_mem_points_iff n p).1 (hsub hp)))

private lemma putnam_2019_b1_p4_injective_of_range_card
    {s : Finset (Fin 2 → ℤ)} {p4 : Fin 4 → (Fin 2 → ℤ)}
    (hcard : s.card = 4) (hrange : Set.range p4 = (s : Set (Fin 2 → ℤ))) :
    Function.Injective p4 := by
  classical
  have himage : (Finset.univ.image p4) = s := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      have : p4 i ∈ Set.range p4 := ⟨i, rfl⟩
      simpa [hrange] using this
    · intro hx
      have : x ∈ Set.range p4 := by simpa [hrange] using hx
      rcases this with ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i, by simp, rfl⟩
  have hci : (Finset.univ.image p4).card = (Finset.univ : Finset (Fin 4)).card := by
    rw [himage, hcard]
    simp
  have hinjOn : Set.InjOn p4 ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := by
    rwa [Finset.card_image_iff] at hci
  intro i j hij
  exact hinjOn (by simp) (by simp) hij

private lemma putnam_2019_b1_square_axis :
    putnam_2019_b1_square putnam_2019_b1_axisSquare := by
  refine ⟨by native_decide,
    (![putnam_2019_b1_pt 1 0, putnam_2019_b1_pt 0 1,
      putnam_2019_b1_pt (-1) 0, putnam_2019_b1_pt 0 (-1)] : Fin 4 → (Fin 2 → ℤ)),
    ?_, by native_decide, ?_, by native_decide⟩
  · simpa [putnam_2019_b1_axisSquare] using
      putnam_2019_b1_range_vec4_eq (putnam_2019_b1_pt 1 0) (putnam_2019_b1_pt 0 1)
        (putnam_2019_b1_pt (-1) 0) (putnam_2019_b1_pt 0 (-1))
  · intro i
    fin_cases i <;> native_decide

private lemma putnam_2019_b1_square_quadNE :
    putnam_2019_b1_square putnam_2019_b1_quadNE := by
  refine ⟨by native_decide,
    (![putnam_2019_b1_pt 0 0, putnam_2019_b1_pt 1 0,
      putnam_2019_b1_pt 1 1, putnam_2019_b1_pt 0 1] : Fin 4 → (Fin 2 → ℤ)),
    ?_, by native_decide, ?_, by native_decide⟩
  · simpa [putnam_2019_b1_quadNE, Finset.insert_comm] using
      putnam_2019_b1_range_vec4_eq (putnam_2019_b1_pt 0 0) (putnam_2019_b1_pt 1 0)
        (putnam_2019_b1_pt 1 1) (putnam_2019_b1_pt 0 1)
  · intro i
    fin_cases i <;> native_decide

private lemma putnam_2019_b1_square_quadNW :
    putnam_2019_b1_square putnam_2019_b1_quadNW := by
  refine ⟨by native_decide,
    (![putnam_2019_b1_pt 0 0, putnam_2019_b1_pt 0 1,
      putnam_2019_b1_pt (-1) 1, putnam_2019_b1_pt (-1) 0] : Fin 4 → (Fin 2 → ℤ)),
    ?_, by native_decide, ?_, by native_decide⟩
  · simpa [putnam_2019_b1_quadNW, Finset.insert_comm] using
      putnam_2019_b1_range_vec4_eq (putnam_2019_b1_pt 0 0) (putnam_2019_b1_pt 0 1)
        (putnam_2019_b1_pt (-1) 1) (putnam_2019_b1_pt (-1) 0)
  · intro i
    fin_cases i <;> native_decide

private lemma putnam_2019_b1_square_quadSW :
    putnam_2019_b1_square putnam_2019_b1_quadSW := by
  refine ⟨by native_decide,
    (![putnam_2019_b1_pt 0 0, putnam_2019_b1_pt (-1) 0,
      putnam_2019_b1_pt (-1) (-1), putnam_2019_b1_pt 0 (-1)] : Fin 4 → (Fin 2 → ℤ)),
    ?_, by native_decide, ?_, by native_decide⟩
  · simpa [putnam_2019_b1_quadSW, Finset.insert_comm] using
      putnam_2019_b1_range_vec4_eq (putnam_2019_b1_pt 0 0) (putnam_2019_b1_pt (-1) 0)
        (putnam_2019_b1_pt (-1) (-1)) (putnam_2019_b1_pt 0 (-1))
  · intro i
    fin_cases i <;> native_decide

private lemma putnam_2019_b1_square_quadSE :
    putnam_2019_b1_square putnam_2019_b1_quadSE := by
  refine ⟨by native_decide,
    (![putnam_2019_b1_pt 0 0, putnam_2019_b1_pt 0 (-1),
      putnam_2019_b1_pt 1 (-1), putnam_2019_b1_pt 1 0] : Fin 4 → (Fin 2 → ℤ)),
    ?_, by native_decide, ?_, by native_decide⟩
  · simpa [putnam_2019_b1_quadSE, Finset.insert_comm] using
      putnam_2019_b1_range_vec4_eq (putnam_2019_b1_pt 0 0) (putnam_2019_b1_pt 0 (-1))
        (putnam_2019_b1_pt 1 (-1)) (putnam_2019_b1_pt 1 0)
  · intro i
    fin_cases i <;> native_decide

private lemma putnam_2019_b1_axis_mem_squareFinset (n : ℕ) :
    putnam_2019_b1_axisSquare ∈ putnam_2019_b1_squareFinset n := by
  classical
  rw [putnam_2019_b1_squareFinset, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, by native_decide⟩, putnam_2019_b1_square_axis⟩
  intro p hp
  rw [putnam_2019_b1_mem_points_iff n p]
  simp [putnam_2019_b1_axisSquare] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    exact putnam_2019_b1_pointProp_unit n _ (by native_decide)

private lemma putnam_2019_b1_quadNE_mem_squareFinset_succ (n : ℕ) :
    putnam_2019_b1_quadNE ∈ putnam_2019_b1_squareFinset (n + 1) := by
  classical
  rw [putnam_2019_b1_squareFinset, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, by native_decide⟩, putnam_2019_b1_square_quadNE⟩
  intro p hp
  rw [putnam_2019_b1_mem_points_iff (n + 1) p]
  simp [putnam_2019_b1_quadNE] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact putnam_2019_b1_pointProp_origin (n + 1)
  · exact putnam_2019_b1_pointProp_unit (n + 1) _ (by native_decide)
  · exact putnam_2019_b1_pointProp_diag_succ n _ (by native_decide)
  · exact putnam_2019_b1_pointProp_unit (n + 1) _ (by native_decide)

private lemma putnam_2019_b1_quadNW_mem_squareFinset_succ (n : ℕ) :
    putnam_2019_b1_quadNW ∈ putnam_2019_b1_squareFinset (n + 1) := by
  classical
  rw [putnam_2019_b1_squareFinset, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, by native_decide⟩, putnam_2019_b1_square_quadNW⟩
  intro p hp
  rw [putnam_2019_b1_mem_points_iff (n + 1) p]
  simp [putnam_2019_b1_quadNW] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact putnam_2019_b1_pointProp_origin (n + 1)
  · exact putnam_2019_b1_pointProp_unit (n + 1) _ (by native_decide)
  · exact putnam_2019_b1_pointProp_diag_succ n _ (by native_decide)
  · exact putnam_2019_b1_pointProp_unit (n + 1) _ (by native_decide)

private lemma putnam_2019_b1_quadSW_mem_squareFinset_succ (n : ℕ) :
    putnam_2019_b1_quadSW ∈ putnam_2019_b1_squareFinset (n + 1) := by
  classical
  rw [putnam_2019_b1_squareFinset, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, by native_decide⟩, putnam_2019_b1_square_quadSW⟩
  intro p hp
  rw [putnam_2019_b1_mem_points_iff (n + 1) p]
  simp [putnam_2019_b1_quadSW] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact putnam_2019_b1_pointProp_origin (n + 1)
  · exact putnam_2019_b1_pointProp_unit (n + 1) _ (by native_decide)
  · exact putnam_2019_b1_pointProp_diag_succ n _ (by native_decide)
  · exact putnam_2019_b1_pointProp_unit (n + 1) _ (by native_decide)

private lemma putnam_2019_b1_quadSE_mem_squareFinset_succ (n : ℕ) :
    putnam_2019_b1_quadSE ∈ putnam_2019_b1_squareFinset (n + 1) := by
  classical
  rw [putnam_2019_b1_squareFinset, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, by native_decide⟩, putnam_2019_b1_square_quadSE⟩
  intro p hp
  rw [putnam_2019_b1_mem_points_iff (n + 1) p]
  simp [putnam_2019_b1_quadSE] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact putnam_2019_b1_pointProp_origin (n + 1)
  · exact putnam_2019_b1_pointProp_unit (n + 1) _ (by native_decide)
  · exact putnam_2019_b1_pointProp_diag_succ n _ (by native_decide)
  · exact putnam_2019_b1_pointProp_unit (n + 1) _ (by native_decide)

private lemma putnam_2019_b1_smallSquares_subset_squareFinset_succ (n : ℕ) :
    putnam_2019_b1_smallSquares ⊆ putnam_2019_b1_squareFinset (n + 1) := by
  intro s hs
  simp [putnam_2019_b1_smallSquares] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact putnam_2019_b1_axis_mem_squareFinset (n + 1)
  · exact putnam_2019_b1_quadNE_mem_squareFinset_succ n
  · exact putnam_2019_b1_quadNW_mem_squareFinset_succ n
  · exact putnam_2019_b1_quadSW_mem_squareFinset_succ n
  · exact putnam_2019_b1_quadSE_mem_squareFinset_succ n

private lemma putnam_2019_b1_east_west_vertices_mem_small
    {p1 p3 : Fin 2 → ℤ}
    (h12 : putnam_2019_b1_sqDist p1 (putnam_2019_b1_pt (-1) 0) =
      putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) p1)
    (h23 : putnam_2019_b1_sqDist (putnam_2019_b1_pt (-1) 0) p3 =
      putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) p1)
    (h30 : putnam_2019_b1_sqDist p3 (putnam_2019_b1_pt 1 0) =
      putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) p1)
    (hdiag : putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0)
      (putnam_2019_b1_pt (-1) 0) = putnam_2019_b1_sqDist p1 p3) :
    ({putnam_2019_b1_pt 1 0, p1, putnam_2019_b1_pt (-1) 0, p3} :
      Finset (Fin 2 → ℤ)) ∈ putnam_2019_b1_smallSquares := by
  have hA0 : p1 0 = 0 := by
    simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt] at h12
    nlinarith
  have hD0 : p3 0 = 0 := by
    simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt] at h23 h30
    nlinarith
  have hb2 : (p1 1) ^ 2 = 1 := by
    simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt, hA0, hD0] at h12 h30 hdiag
    nlinarith
  have hf2 : (p3 1) ^ 2 = 1 := by
    simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt, hA0, hD0] at h12 h30 hdiag
    nlinarith
  have hdiff : (p1 1 - p3 1) ^ 2 = 4 := by
    simpa [putnam_2019_b1_sqDist, putnam_2019_b1_pt, hA0, hD0] using hdiag.symm
  have hfneg : p3 1 = -(p1 1) := by
    nlinarith
  rcases putnam_2019_b1_int_sq_eq_one_cases hb2 with hb | hb
  · have hf : p3 1 = -1 := by simpa [hb] using hfneg
    have hp1 : p1 = putnam_2019_b1_pt 0 1 :=
      putnam_2019_b1_eq_pt_of_coords hA0 hb
    have hp3 : p3 = putnam_2019_b1_pt 0 (-1) :=
      putnam_2019_b1_eq_pt_of_coords hD0 hf
    rw [hp1, hp3]
    native_decide
  · have hf : p3 1 = 1 := by simpa [hb] using hfneg
    have hp1 : p1 = putnam_2019_b1_pt 0 (-1) :=
      putnam_2019_b1_eq_pt_of_coords hA0 hb
    have hp3 : p3 = putnam_2019_b1_pt 0 1 :=
      putnam_2019_b1_eq_pt_of_coords hD0 hf
    rw [hp1, hp3]
    native_decide

private lemma putnam_2019_b1_east_north_vertices_mem_small
    {p1 p3 : Fin 2 → ℤ}
    (h12 : putnam_2019_b1_sqDist p1 (putnam_2019_b1_pt 0 1) =
      putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) p1)
    (h23 : putnam_2019_b1_sqDist (putnam_2019_b1_pt 0 1) p3 =
      putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) p1)
    (h30 : putnam_2019_b1_sqDist p3 (putnam_2019_b1_pt 1 0) =
      putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) p1)
    (hdiag : putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0)
      (putnam_2019_b1_pt 0 1) = putnam_2019_b1_sqDist p1 p3) :
    ({putnam_2019_b1_pt 1 0, p1, putnam_2019_b1_pt 0 1, p3} :
      Finset (Fin 2 → ℤ)) ∈ putnam_2019_b1_smallSquares := by
  have hAline : p1 1 = p1 0 := by
    simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt] at h12
    nlinarith
  have hDline : p3 1 = p3 0 := by
    simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt] at h23 h30
    nlinarith
  have ha : (p1 0) ^ 2 = p1 0 := by
    simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt, hAline, hDline] at h12 h30 hdiag
    nlinarith
  have hdiff : (p1 0 - p3 0) ^ 2 = 1 := by
    have hD' := hdiag
    simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt, hAline, hDline] at hD'
    nlinarith
  have heq : p3 0 = 1 - p1 0 := by
    have he : (p3 0) ^ 2 = p3 0 := by
      simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt, hAline, hDline] at h12 h30 hdiag
      nlinarith
    nlinarith
  rcases putnam_2019_b1_int_sq_eq_self_cases ha with ha0 | ha1
  · have he1 : p3 0 = 1 := by simpa [ha0] using heq
    have hp1 : p1 = putnam_2019_b1_pt 0 0 :=
      putnam_2019_b1_eq_pt_of_coords ha0 (hAline.trans ha0)
    have hp3 : p3 = putnam_2019_b1_pt 1 1 :=
      putnam_2019_b1_eq_pt_of_coords he1 (hDline.trans he1)
    rw [hp1, hp3]
    native_decide
  · have he0 : p3 0 = 0 := by simpa [ha1] using heq
    have hp1 : p1 = putnam_2019_b1_pt 1 1 :=
      putnam_2019_b1_eq_pt_of_coords ha1 (hAline.trans ha1)
    have hp3 : p3 = putnam_2019_b1_pt 0 0 :=
      putnam_2019_b1_eq_pt_of_coords he0 (hDline.trans he0)
    rw [hp1, hp3]
    native_decide

private lemma putnam_2019_b1_east_south_vertices_mem_small
    {p1 p3 : Fin 2 → ℤ}
    (h12 : putnam_2019_b1_sqDist p1 (putnam_2019_b1_pt 0 (-1)) =
      putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) p1)
    (h23 : putnam_2019_b1_sqDist (putnam_2019_b1_pt 0 (-1)) p3 =
      putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) p1)
    (h30 : putnam_2019_b1_sqDist p3 (putnam_2019_b1_pt 1 0) =
      putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) p1)
    (hdiag : putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0)
      (putnam_2019_b1_pt 0 (-1)) = putnam_2019_b1_sqDist p1 p3) :
    ({putnam_2019_b1_pt 1 0, p1, putnam_2019_b1_pt 0 (-1), p3} :
      Finset (Fin 2 → ℤ)) ∈ putnam_2019_b1_smallSquares := by
  have hAline : p1 1 = -p1 0 := by
    simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt] at h12
    nlinarith
  have hDline : p3 1 = -p3 0 := by
    simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt] at h23 h30
    nlinarith
  have ha : (p1 0) ^ 2 = p1 0 := by
    simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt, hAline, hDline] at h12 h30 hdiag
    nlinarith
  have hdiff : (p1 0 - p3 0) ^ 2 = 1 := by
    have hD' := hdiag
    simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt, hAline, hDline] at hD'
    nlinarith
  have heq : p3 0 = 1 - p1 0 := by
    have he : (p3 0) ^ 2 = p3 0 := by
      simp [putnam_2019_b1_sqDist, putnam_2019_b1_pt, hAline, hDline] at h12 h30 hdiag
      nlinarith
    nlinarith
  rcases putnam_2019_b1_int_sq_eq_self_cases ha with ha0 | ha1
  · have he1 : p3 0 = 1 := by simpa [ha0] using heq
    have hy1 : p1 1 = 0 := by simpa [ha0] using hAline
    have hy3 : p3 1 = -1 := by simpa [he1] using hDline
    have hp1 : p1 = putnam_2019_b1_pt 0 0 :=
      putnam_2019_b1_eq_pt_of_coords ha0 hy1
    have hp3 : p3 = putnam_2019_b1_pt 1 (-1) :=
      putnam_2019_b1_eq_pt_of_coords he1 hy3
    rw [hp1, hp3]
    native_decide
  · have he0 : p3 0 = 0 := by simpa [ha1] using heq
    have hy1 : p1 1 = -1 := by simpa [ha1] using hAline
    have hy3 : p3 1 = 0 := by simpa [he0] using hDline
    have hp1 : p1 = putnam_2019_b1_pt 1 (-1) :=
      putnam_2019_b1_eq_pt_of_coords ha1 hy1
    have hp3 : p3 = putnam_2019_b1_pt 0 0 :=
      putnam_2019_b1_eq_pt_of_coords he0 hy3
    rw [hp1, hp3]
    native_decide

private lemma putnam_2019_b1_east_unit_vertices_mem_small {n : ℕ}
    {p1 p2 p3 : Fin 2 → ℤ}
    (hp2 : putnam_2019_b1_pointProp (n + 1) p2)
    (h02 : p2 ≠ putnam_2019_b1_pt 1 0)
    (h12 : putnam_2019_b1_sqDist p1 p2 =
      putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) p1)
    (h23 : putnam_2019_b1_sqDist p2 p3 =
      putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) p1)
    (h30 : putnam_2019_b1_sqDist p3 (putnam_2019_b1_pt 1 0) =
      putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) p1)
    (hdiag : putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) p2 =
      putnam_2019_b1_sqDist p1 p3) :
    ({putnam_2019_b1_pt 1 0, p1, p2, p3} : Finset (Fin 2 → ℤ)) ∈
      putnam_2019_b1_smallSquares := by
  have hodd : Odd ((p2 0) ^ 2 + (p2 1) ^ 2) := by
    use p2 0 * p1 0 + p2 1 * p1 1 - p1 0
    have hEq :
        (1 - p1 0) ^ 2 + (p1 1) ^ 2 =
          (p1 0 - p2 0) ^ 2 + (p1 1 - p2 1) ^ 2 := by
      simpa [putnam_2019_b1_sqDist, putnam_2019_b1_pt] using h12.symm
    nlinarith
  have hunit : p2 ∈ putnam_2019_b1_unitPoints :=
    putnam_2019_b1_mem_unitPoints_of_pointProp_of_odd hp2 hodd
  simp [putnam_2019_b1_unitPoints] at hunit
  rcases hunit with hC | hC | hC | hC
  · exact False.elim (h02 hC)
  · simpa [hC] using
      putnam_2019_b1_east_west_vertices_mem_small
        (p1 := p1) (p3 := p3)
        (by simpa [hC] using h12)
        (by simpa [hC] using h23)
        h30
        (by simpa [hC] using hdiag)
  · simpa [hC] using
      putnam_2019_b1_east_north_vertices_mem_small
        (p1 := p1) (p3 := p3)
        (by simpa [hC] using h12)
        (by simpa [hC] using h23)
        h30
        (by simpa [hC] using hdiag)
  · simpa [hC] using
      putnam_2019_b1_east_south_vertices_mem_small
        (p1 := p1) (p3 := p3)
        (by simpa [hC] using h12)
        (by simpa [hC] using h23)
        h30
        (by simpa [hC] using hdiag)

private lemma putnam_2019_b1_unit_vertices_mem_small {n : ℕ}
    {p0 p1 p2 p3 : Fin 2 → ℤ}
    (hp0 : p0 ∈ putnam_2019_b1_unitPoints)
    (hp2 : putnam_2019_b1_pointProp (n + 1) p2)
    (h02 : p2 ≠ p0)
    (h12 : putnam_2019_b1_sqDist p1 p2 = putnam_2019_b1_sqDist p0 p1)
    (h23 : putnam_2019_b1_sqDist p2 p3 = putnam_2019_b1_sqDist p0 p1)
    (h30 : putnam_2019_b1_sqDist p3 p0 = putnam_2019_b1_sqDist p0 p1)
    (hdiag : putnam_2019_b1_sqDist p0 p2 = putnam_2019_b1_sqDist p1 p3) :
    ({p0, p1, p2, p3} : Finset (Fin 2 → ℤ)) ∈ putnam_2019_b1_smallSquares := by
  simp [putnam_2019_b1_unitPoints] at hp0
  rcases hp0 with hC | hC | hC | hC
  · simpa [hC] using
      putnam_2019_b1_east_unit_vertices_mem_small
        (p1 := p1) (p2 := p2) (p3 := p3) hp2 (by simpa [hC] using h02)
        (by simpa [hC] using h12)
        (by simpa [hC] using h23)
        (by simpa [hC] using h30)
        (by simpa [hC] using hdiag)
  · have h02' : putnam_2019_b1_negPoint p2 ≠ putnam_2019_b1_pt 1 0 := by
      intro h
      have h' := congrArg putnam_2019_b1_negPoint h
      simp [putnam_2019_b1_negPoint, putnam_2019_b1_pt] at h'
      have hp2 : p2 = putnam_2019_b1_pt (-1) 0 :=
        putnam_2019_b1_eq_pt_of_coords h'.1 h'.2
      exact h02 (hp2.trans hC.symm)
    have hsmall :
        ({putnam_2019_b1_pt 1 0, putnam_2019_b1_negPoint p1,
          putnam_2019_b1_negPoint p2, putnam_2019_b1_negPoint p3} :
          Finset (Fin 2 → ℤ)) ∈ putnam_2019_b1_smallSquares := by
      refine putnam_2019_b1_east_unit_vertices_mem_small
        (p1 := putnam_2019_b1_negPoint p1) (p2 := putnam_2019_b1_negPoint p2)
        (p3 := putnam_2019_b1_negPoint p3)
        (putnam_2019_b1_pointProp_negPoint hp2) h02' ?_ ?_ ?_ ?_
      · calc
          putnam_2019_b1_sqDist (putnam_2019_b1_negPoint p1)
              (putnam_2019_b1_negPoint p2) = putnam_2019_b1_sqDist p1 p2 :=
                putnam_2019_b1_sqDist_negPoint p1 p2
          _ = putnam_2019_b1_sqDist p0 p1 := h12
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_negPoint p0)
                (putnam_2019_b1_negPoint p1) := (putnam_2019_b1_sqDist_negPoint p0 p1).symm
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0)
                (putnam_2019_b1_negPoint p1) := by
                  rw [hC]
                  simp [putnam_2019_b1_negPoint, putnam_2019_b1_pt]
      · calc
          putnam_2019_b1_sqDist (putnam_2019_b1_negPoint p2)
              (putnam_2019_b1_negPoint p3) = putnam_2019_b1_sqDist p2 p3 :=
                putnam_2019_b1_sqDist_negPoint p2 p3
          _ = putnam_2019_b1_sqDist p0 p1 := h23
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_negPoint p0)
                (putnam_2019_b1_negPoint p1) := (putnam_2019_b1_sqDist_negPoint p0 p1).symm
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0)
                (putnam_2019_b1_negPoint p1) := by
                  rw [hC]
                  simp [putnam_2019_b1_negPoint, putnam_2019_b1_pt]
      · calc
          putnam_2019_b1_sqDist (putnam_2019_b1_negPoint p3)
              (putnam_2019_b1_pt 1 0) =
              putnam_2019_b1_sqDist (putnam_2019_b1_negPoint p3)
                (putnam_2019_b1_negPoint p0) := by
                  rw [hC]
                  simp [putnam_2019_b1_negPoint, putnam_2019_b1_pt]
          _ = putnam_2019_b1_sqDist p3 p0 := putnam_2019_b1_sqDist_negPoint p3 p0
          _ = putnam_2019_b1_sqDist p0 p1 := h30
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_negPoint p0)
                (putnam_2019_b1_negPoint p1) := (putnam_2019_b1_sqDist_negPoint p0 p1).symm
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0)
                (putnam_2019_b1_negPoint p1) := by
                  rw [hC]
                  simp [putnam_2019_b1_negPoint, putnam_2019_b1_pt]
      · calc
          putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0)
              (putnam_2019_b1_negPoint p2) =
              putnam_2019_b1_sqDist (putnam_2019_b1_negPoint p0)
                (putnam_2019_b1_negPoint p2) := by
                  rw [hC]
                  simp [putnam_2019_b1_negPoint, putnam_2019_b1_pt]
          _ = putnam_2019_b1_sqDist p0 p2 := putnam_2019_b1_sqDist_negPoint p0 p2
          _ = putnam_2019_b1_sqDist p1 p3 := hdiag
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_negPoint p1)
                (putnam_2019_b1_negPoint p3) := (putnam_2019_b1_sqDist_negPoint p1 p3).symm
    apply putnam_2019_b1_smallSquares_of_map_neg_mem
    simpa [hC, putnam_2019_b1_negEmbedding, putnam_2019_b1_negPoint,
      putnam_2019_b1_pt] using hsmall
  · have h02' : putnam_2019_b1_rotCW p2 ≠ putnam_2019_b1_pt 1 0 := by
      intro h
      have hp2 : p2 = putnam_2019_b1_pt 0 1 := by
        calc
          p2 = putnam_2019_b1_rotCCW (putnam_2019_b1_rotCW p2) :=
            (putnam_2019_b1_rotCCW_rotCW p2).symm
          _ = putnam_2019_b1_rotCCW (putnam_2019_b1_pt 1 0) := by rw [h]
          _ = putnam_2019_b1_pt 0 1 := by
            simp [putnam_2019_b1_rotCCW, putnam_2019_b1_pt]
      exact h02 (hp2.trans hC.symm)
    have hsmall :
        ({putnam_2019_b1_pt 1 0, putnam_2019_b1_rotCW p1,
          putnam_2019_b1_rotCW p2, putnam_2019_b1_rotCW p3} :
          Finset (Fin 2 → ℤ)) ∈ putnam_2019_b1_smallSquares := by
      refine putnam_2019_b1_east_unit_vertices_mem_small
        (p1 := putnam_2019_b1_rotCW p1) (p2 := putnam_2019_b1_rotCW p2)
        (p3 := putnam_2019_b1_rotCW p3)
        (putnam_2019_b1_pointProp_rotCW hp2) h02' ?_ ?_ ?_ ?_
      · calc
          putnam_2019_b1_sqDist (putnam_2019_b1_rotCW p1) (putnam_2019_b1_rotCW p2) =
              putnam_2019_b1_sqDist p1 p2 := putnam_2019_b1_sqDist_rotCW p1 p2
          _ = putnam_2019_b1_sqDist p0 p1 := h12
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_rotCW p0) (putnam_2019_b1_rotCW p1) :=
                (putnam_2019_b1_sqDist_rotCW p0 p1).symm
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) (putnam_2019_b1_rotCW p1) := by
                rw [hC]
                simp [putnam_2019_b1_rotCW, putnam_2019_b1_pt]
      · calc
          putnam_2019_b1_sqDist (putnam_2019_b1_rotCW p2) (putnam_2019_b1_rotCW p3) =
              putnam_2019_b1_sqDist p2 p3 := putnam_2019_b1_sqDist_rotCW p2 p3
          _ = putnam_2019_b1_sqDist p0 p1 := h23
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_rotCW p0) (putnam_2019_b1_rotCW p1) :=
                (putnam_2019_b1_sqDist_rotCW p0 p1).symm
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) (putnam_2019_b1_rotCW p1) := by
                rw [hC]
                simp [putnam_2019_b1_rotCW, putnam_2019_b1_pt]
      · calc
          putnam_2019_b1_sqDist (putnam_2019_b1_rotCW p3) (putnam_2019_b1_pt 1 0) =
              putnam_2019_b1_sqDist (putnam_2019_b1_rotCW p3) (putnam_2019_b1_rotCW p0) := by
                rw [hC]
                simp [putnam_2019_b1_rotCW, putnam_2019_b1_pt]
          _ = putnam_2019_b1_sqDist p3 p0 := putnam_2019_b1_sqDist_rotCW p3 p0
          _ = putnam_2019_b1_sqDist p0 p1 := h30
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_rotCW p0) (putnam_2019_b1_rotCW p1) :=
                (putnam_2019_b1_sqDist_rotCW p0 p1).symm
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) (putnam_2019_b1_rotCW p1) := by
                rw [hC]
                simp [putnam_2019_b1_rotCW, putnam_2019_b1_pt]
      · calc
          putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) (putnam_2019_b1_rotCW p2) =
              putnam_2019_b1_sqDist (putnam_2019_b1_rotCW p0) (putnam_2019_b1_rotCW p2) := by
                rw [hC]
                simp [putnam_2019_b1_rotCW, putnam_2019_b1_pt]
          _ = putnam_2019_b1_sqDist p0 p2 := putnam_2019_b1_sqDist_rotCW p0 p2
          _ = putnam_2019_b1_sqDist p1 p3 := hdiag
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_rotCW p1) (putnam_2019_b1_rotCW p3) :=
                (putnam_2019_b1_sqDist_rotCW p1 p3).symm
    apply putnam_2019_b1_smallSquares_of_map_rotCW_mem
    simpa [hC, putnam_2019_b1_rotCWEmbedding, putnam_2019_b1_rotCW,
      putnam_2019_b1_pt] using hsmall
  · have h02' : putnam_2019_b1_rotCCW p2 ≠ putnam_2019_b1_pt 1 0 := by
      intro h
      have hp2 : p2 = putnam_2019_b1_pt 0 (-1) := by
        calc
          p2 = putnam_2019_b1_rotCW (putnam_2019_b1_rotCCW p2) :=
            (putnam_2019_b1_rotCW_rotCCW p2).symm
          _ = putnam_2019_b1_rotCW (putnam_2019_b1_pt 1 0) := by rw [h]
          _ = putnam_2019_b1_pt 0 (-1) := by
            simp [putnam_2019_b1_rotCW, putnam_2019_b1_pt]
      exact h02 (hp2.trans hC.symm)
    have hsmall :
        ({putnam_2019_b1_pt 1 0, putnam_2019_b1_rotCCW p1,
          putnam_2019_b1_rotCCW p2, putnam_2019_b1_rotCCW p3} :
          Finset (Fin 2 → ℤ)) ∈ putnam_2019_b1_smallSquares := by
      refine putnam_2019_b1_east_unit_vertices_mem_small
        (p1 := putnam_2019_b1_rotCCW p1) (p2 := putnam_2019_b1_rotCCW p2)
        (p3 := putnam_2019_b1_rotCCW p3)
        (putnam_2019_b1_pointProp_rotCCW hp2) h02' ?_ ?_ ?_ ?_
      · calc
          putnam_2019_b1_sqDist (putnam_2019_b1_rotCCW p1) (putnam_2019_b1_rotCCW p2) =
              putnam_2019_b1_sqDist p1 p2 := putnam_2019_b1_sqDist_rotCCW p1 p2
          _ = putnam_2019_b1_sqDist p0 p1 := h12
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_rotCCW p0) (putnam_2019_b1_rotCCW p1) :=
                (putnam_2019_b1_sqDist_rotCCW p0 p1).symm
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) (putnam_2019_b1_rotCCW p1) := by
                rw [hC]
                simp [putnam_2019_b1_rotCCW, putnam_2019_b1_pt]
      · calc
          putnam_2019_b1_sqDist (putnam_2019_b1_rotCCW p2) (putnam_2019_b1_rotCCW p3) =
              putnam_2019_b1_sqDist p2 p3 := putnam_2019_b1_sqDist_rotCCW p2 p3
          _ = putnam_2019_b1_sqDist p0 p1 := h23
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_rotCCW p0) (putnam_2019_b1_rotCCW p1) :=
                (putnam_2019_b1_sqDist_rotCCW p0 p1).symm
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) (putnam_2019_b1_rotCCW p1) := by
                rw [hC]
                simp [putnam_2019_b1_rotCCW, putnam_2019_b1_pt]
      · calc
          putnam_2019_b1_sqDist (putnam_2019_b1_rotCCW p3) (putnam_2019_b1_pt 1 0) =
              putnam_2019_b1_sqDist (putnam_2019_b1_rotCCW p3) (putnam_2019_b1_rotCCW p0) := by
                rw [hC]
                simp [putnam_2019_b1_rotCCW, putnam_2019_b1_pt]
          _ = putnam_2019_b1_sqDist p3 p0 := putnam_2019_b1_sqDist_rotCCW p3 p0
          _ = putnam_2019_b1_sqDist p0 p1 := h30
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_rotCCW p0) (putnam_2019_b1_rotCCW p1) :=
                (putnam_2019_b1_sqDist_rotCCW p0 p1).symm
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) (putnam_2019_b1_rotCCW p1) := by
                rw [hC]
                simp [putnam_2019_b1_rotCCW, putnam_2019_b1_pt]
      · calc
          putnam_2019_b1_sqDist (putnam_2019_b1_pt 1 0) (putnam_2019_b1_rotCCW p2) =
              putnam_2019_b1_sqDist (putnam_2019_b1_rotCCW p0) (putnam_2019_b1_rotCCW p2) := by
                rw [hC]
                simp [putnam_2019_b1_rotCCW, putnam_2019_b1_pt]
          _ = putnam_2019_b1_sqDist p0 p2 := putnam_2019_b1_sqDist_rotCCW p0 p2
          _ = putnam_2019_b1_sqDist p1 p3 := hdiag
          _ = putnam_2019_b1_sqDist (putnam_2019_b1_rotCCW p1) (putnam_2019_b1_rotCCW p3) :=
                (putnam_2019_b1_sqDist_rotCCW p1 p3).symm
    apply putnam_2019_b1_smallSquares_of_map_rotCCW_mem
    simpa [hC, putnam_2019_b1_rotCCWEmbedding, putnam_2019_b1_rotCCW,
      putnam_2019_b1_pt] using hsmall

private lemma putnam_2019_b1_squareFinset_mem_small_of_unit {n : ℕ}
    {s : Finset (Fin 2 → ℤ)} {p : Fin 2 → ℤ}
    (hs : s ∈ putnam_2019_b1_squareFinset (n + 1))
    (hpunit : p ∈ putnam_2019_b1_unitPoints) (hps : p ∈ s) :
    s ∈ putnam_2019_b1_smallSquares := by
  classical
  rw [putnam_2019_b1_squareFinset, Finset.mem_filter, Finset.mem_powersetCard] at hs
  rcases hs with ⟨⟨hsub, hcard⟩, hsquare⟩
  rcases hsquare with ⟨_hcard_square, p4, hrange, _hpos, hside, hdiag⟩
  have hp4mem : ∀ i : Fin 4, p4 i ∈ s := by
    intro i
    have hi : p4 i ∈ (s : Set (Fin 2 → ℤ)) := by
      rw [← hrange]
      exact ⟨i, rfl⟩
    simpa using hi
  have hp4point : ∀ i : Fin 4, putnam_2019_b1_pointProp (n + 1) (p4 i) := by
    intro i
    exact (putnam_2019_b1_mem_points_iff (n + 1) _).1 (hsub (hp4mem i))
  have hinj : Function.Injective p4 :=
    putnam_2019_b1_p4_injective_of_range_card hcard hrange
  have hs_eq : s = ({p4 0, p4 1, p4 2, p4 3} : Finset (Fin 2 → ℤ)) := by
    ext x
    constructor
    · intro hx
      have hxset : x ∈ (s : Set (Fin 2 → ℤ)) := by simpa using hx
      rw [← hrange] at hxset
      rcases hxset with ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact hp4mem _
  have hs1 : putnam_2019_b1_sqDist (p4 1) (p4 2) =
      putnam_2019_b1_sqDist (p4 0) (p4 1) := by
    simpa using hside (1 : Fin 4)
  have hs2 : putnam_2019_b1_sqDist (p4 2) (p4 3) =
      putnam_2019_b1_sqDist (p4 0) (p4 1) := by
    simpa using hside (2 : Fin 4)
  have hs3 : putnam_2019_b1_sqDist (p4 3) (p4 0) =
      putnam_2019_b1_sqDist (p4 0) (p4 1) := by
    simpa using hside (3 : Fin 4)
  have hpset : p ∈ (s : Set (Fin 2 → ℤ)) := by simpa using hps
  rw [← hrange] at hpset
  rcases hpset with ⟨i, hi⟩
  fin_cases i
  · have hunit0 : p4 0 ∈ putnam_2019_b1_unitPoints := by
      have hi0 : p4 0 = p := by simpa using hi
      rw [hi0]
      exact hpunit
    have hsmall :
        ({p4 0, p4 1, p4 2, p4 3} : Finset (Fin 2 → ℤ)) ∈
          putnam_2019_b1_smallSquares := by
      refine putnam_2019_b1_unit_vertices_mem_small hunit0 (hp4point 2)
        (by intro h; exact (by decide : (2 : Fin 4) ≠ 0) (hinj h)) ?_ ?_ ?_ ?_
      · simpa using hside 1
      · simpa using hside 2
      · simpa using hside 3
      · exact hdiag
    simpa [hs_eq] using hsmall
  · have hunit1 : p4 1 ∈ putnam_2019_b1_unitPoints := by
      have hi1 : p4 1 = p := by simpa using hi
      rw [hi1]
      exact hpunit
    have hs_eq1 : s = ({p4 1, p4 2, p4 3, p4 0} : Finset (Fin 2 → ℤ)) := by
      ext x
      constructor
      · intro hx
        have hxset : x ∈ (s : Set (Fin 2 → ℤ)) := by simpa using hx
        rw [← hrange] at hxset
        rcases hxset with ⟨j, rfl⟩
        fin_cases j <;> simp
      · intro hx
        simp at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact hp4mem _
    have hsmall :
        ({p4 1, p4 2, p4 3, p4 0} : Finset (Fin 2 → ℤ)) ∈
          putnam_2019_b1_smallSquares := by
      refine putnam_2019_b1_unit_vertices_mem_small hunit1 (hp4point 3)
        (by intro h; exact (by decide : (3 : Fin 4) ≠ 1) (hinj h)) ?_ ?_ ?_ ?_
      · rw [hs2, hs1]
      · rw [hs3, hs1]
      · exact hs1.symm
      · calc
          putnam_2019_b1_sqDist (p4 1) (p4 3) =
              putnam_2019_b1_sqDist (p4 0) (p4 2) := hdiag.symm
          _ = putnam_2019_b1_sqDist (p4 2) (p4 0) :=
              putnam_2019_b1_sqDist_comm (p4 0) (p4 2)
    simpa [hs_eq1] using hsmall
  · have hunit2 : p4 2 ∈ putnam_2019_b1_unitPoints := by
      have hi2 : p4 2 = p := by simpa using hi
      rw [hi2]
      exact hpunit
    have hs_eq2 : s = ({p4 2, p4 3, p4 0, p4 1} : Finset (Fin 2 → ℤ)) := by
      ext x
      constructor
      · intro hx
        have hxset : x ∈ (s : Set (Fin 2 → ℤ)) := by simpa using hx
        rw [← hrange] at hxset
        rcases hxset with ⟨j, rfl⟩
        fin_cases j <;> simp
      · intro hx
        simp at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact hp4mem _
    have hsmall :
        ({p4 2, p4 3, p4 0, p4 1} : Finset (Fin 2 → ℤ)) ∈
          putnam_2019_b1_smallSquares := by
      refine putnam_2019_b1_unit_vertices_mem_small hunit2 (hp4point 0)
        (by intro h; exact (by decide : (0 : Fin 4) ≠ 2) (hinj h)) ?_ ?_ ?_ ?_
      · rw [hs3, hs2]
      · exact hs2.symm
      · rw [hs1, hs2]
      · calc
          putnam_2019_b1_sqDist (p4 2) (p4 0) =
              putnam_2019_b1_sqDist (p4 0) (p4 2) :=
              putnam_2019_b1_sqDist_comm (p4 2) (p4 0)
          _ = putnam_2019_b1_sqDist (p4 1) (p4 3) := hdiag
          _ = putnam_2019_b1_sqDist (p4 3) (p4 1) :=
              putnam_2019_b1_sqDist_comm (p4 1) (p4 3)
    simpa [hs_eq2] using hsmall
  · have hunit3 : p4 3 ∈ putnam_2019_b1_unitPoints := by
      have hi3 : p4 3 = p := by simpa using hi
      rw [hi3]
      exact hpunit
    have hs_eq3 : s = ({p4 3, p4 0, p4 1, p4 2} : Finset (Fin 2 → ℤ)) := by
      ext x
      constructor
      · intro hx
        have hxset : x ∈ (s : Set (Fin 2 → ℤ)) := by simpa using hx
        rw [← hrange] at hxset
        rcases hxset with ⟨j, rfl⟩
        fin_cases j <;> simp
      · intro hx
        simp at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact hp4mem _
    have hsmall :
        ({p4 3, p4 0, p4 1, p4 2} : Finset (Fin 2 → ℤ)) ∈
          putnam_2019_b1_smallSquares := by
      refine putnam_2019_b1_unit_vertices_mem_small hunit3 (hp4point 1)
        (by intro h; exact (by decide : (1 : Fin 4) ≠ 3) (hinj h)) ?_ ?_ ?_ ?_
      · exact hs3.symm
      · rw [hs1, hs3]
      · rw [hs2, hs3]
      · calc
          putnam_2019_b1_sqDist (p4 3) (p4 1) =
              putnam_2019_b1_sqDist (p4 1) (p4 3) :=
              putnam_2019_b1_sqDist_comm (p4 3) (p4 1)
          _ = putnam_2019_b1_sqDist (p4 0) (p4 2) := hdiag.symm
    simpa [hs_eq3] using hsmall

private lemma putnam_2019_b1_square_grow {s : Finset (Fin 2 → ℤ)}
    (hs : putnam_2019_b1_square s) :
    putnam_2019_b1_square (s.map putnam_2019_b1_growEmbedding) := by
  classical
  rcases hs with ⟨hcard, p4, hrange, hpos, hside, hdiag⟩
  refine ⟨by simpa using hcard, fun i => putnam_2019_b1_grow (p4 i), ?_, ?_, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨i, rfl⟩
      simp [putnam_2019_b1_growEmbedding, ← hrange]
    · intro hp
      rcases (Finset.mem_map.mp hp) with ⟨q, hq, rfl⟩
      have hqset : q ∈ (s : Set (Fin 2 → ℤ)) := by simpa using hq
      rw [← hrange] at hqset
      rcases hqset with ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  · rw [putnam_2019_b1_sqDist_grow]
    nlinarith
  · intro i
    rw [putnam_2019_b1_sqDist_grow, putnam_2019_b1_sqDist_grow, hside i]
  · rw [putnam_2019_b1_sqDist_grow, putnam_2019_b1_sqDist_grow, hdiag]

private lemma putnam_2019_b1_square_iff
    {pZtoR : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2)}
    {sPnsquare : Finset (Fin 2 → ℤ) → Prop}
    (hpZtoR : ∀ p i, (pZtoR p) i = p i)
    (sPnsquare_def : ∀ sPn : Finset (Fin 2 → ℤ), sPnsquare sPn ↔
      (sPn.card = 4 ∧ ∃ p4 : Fin 4 → (Fin 2 → ℤ), Set.range p4 = sPn ∧
        (∃ s > 0, ∀ i : Fin 4,
          dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = s) ∧
        (dist (pZtoR (p4 0)) (pZtoR (p4 2)) =
          dist (pZtoR (p4 1)) (pZtoR (p4 3)))))
    (sPn : Finset (Fin 2 → ℤ)) :
    sPnsquare sPn ↔ putnam_2019_b1_square sPn := by
  rw [sPnsquare_def]
  constructor
  · rintro ⟨hcard, p4, hrange, ⟨side, hside_pos, hside⟩, hdiag⟩
    refine ⟨hcard, p4, hrange, ?_, ?_, ?_⟩
    · have h0 :
          dist (putnam_2019_b1_zToR (p4 0)) (putnam_2019_b1_zToR (p4 1)) =
            side := by
        rw [← putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 0),
          ← putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 1)]
        simpa using hside 0
      exact putnam_2019_b1_sqDist_pos_of_dist_pos (by
        rw [h0]
        exact hside_pos)
    · intro i
      apply putnam_2019_b1_dist_eq_iff_sqDist_eq (p4 i) (p4 (i + 1)) (p4 0) (p4 1) |>.1
      have hi :
          dist (putnam_2019_b1_zToR (p4 i)) (putnam_2019_b1_zToR (p4 (i + 1))) =
            side := by
        rw [← putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 i),
          ← putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 (i + 1))]
        exact hside i
      have h0 :
          dist (putnam_2019_b1_zToR (p4 0)) (putnam_2019_b1_zToR (p4 1)) =
            side := by
        rw [← putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 0),
          ← putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 1)]
        simpa using hside 0
      exact hi.trans h0.symm
    · apply putnam_2019_b1_dist_eq_iff_sqDist_eq (p4 0) (p4 2) (p4 1) (p4 3) |>.1
      rw [← putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 0),
        ← putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 2),
        ← putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 1),
        ← putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 3)]
      exact hdiag
  · rintro ⟨hcard, p4, hrange, hpos, hside, hdiag⟩
    refine ⟨hcard, p4, hrange, ?_, ?_⟩
    · refine ⟨dist (pZtoR (p4 0)) (pZtoR (p4 1)), ?_, ?_⟩
      · rw [putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 0),
          putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 1)]
        exact putnam_2019_b1_dist_pos_of_sqDist_pos hpos
      · intro i
        rw [putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 i),
          putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 (i + 1)),
          putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 0),
          putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 1)]
        exact (putnam_2019_b1_dist_eq_iff_sqDist_eq
          (p4 i) (p4 (i + 1)) (p4 0) (p4 1)).2 (hside i)
    · rw [putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 0),
        putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 2),
        putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 1),
        putnam_2019_b1_pZtoR_eq_zToR hpZtoR (p4 3)]
      exact (putnam_2019_b1_dist_eq_iff_sqDist_eq (p4 0) (p4 2) (p4 1) (p4 3)).2 hdiag

private lemma putnam_2019_b1_squareFinset_grow_mem {n : ℕ}
    {s : Finset (Fin 2 → ℤ)}
    (hs : s ∈ putnam_2019_b1_squareFinset n) :
    s.map putnam_2019_b1_growEmbedding ∈ putnam_2019_b1_squareFinset (n + 1) := by
  classical
  rw [putnam_2019_b1_squareFinset, Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
  rcases hs with ⟨⟨hsub, hcard⟩, hsquare⟩
  refine ⟨⟨?_, by simpa using hcard⟩, putnam_2019_b1_square_grow hsquare⟩
  intro p hp
  rcases (Finset.mem_map.mp hp) with ⟨q, hq, rfl⟩
  exact (putnam_2019_b1_mem_points_iff (n + 1) _).2
    (putnam_2019_b1_pointProp_grow
      ((putnam_2019_b1_mem_points_iff n q).1 (hsub hq)))

private lemma putnam_2019_b1_squareFinset_shrink_mem_of_no_unit {n : ℕ}
    {s : Finset (Fin 2 → ℤ)}
    (hs : s ∈ putnam_2019_b1_squareFinset (n + 1))
    (hno : ∀ p ∈ s, p ∉ putnam_2019_b1_unitPoints) :
    s.image putnam_2019_b1_shrink ∈ putnam_2019_b1_squareFinset n ∧
      (s.image putnam_2019_b1_shrink).map putnam_2019_b1_growEmbedding = s := by
  classical
  rw [putnam_2019_b1_squareFinset, Finset.mem_filter, Finset.mem_powersetCard] at hs
  rcases hs with ⟨⟨hsub, hcard⟩, hsquare⟩
  have hpre : ∀ p ∈ s,
      putnam_2019_b1_pointProp n (putnam_2019_b1_shrink p) ∧
        putnam_2019_b1_grow (putnam_2019_b1_shrink p) = p := by
    intro p hp
    exact putnam_2019_b1_pointProp_shrink_of_succ_not_unit
      ((putnam_2019_b1_mem_points_iff (n + 1) p).1 (hsub hp)) (hno p hp)
  have hmap :
      (s.image putnam_2019_b1_shrink).map putnam_2019_b1_growEmbedding = s := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
      change putnam_2019_b1_grow (putnam_2019_b1_shrink r) ∈ s
      rw [(hpre r hr).2]
      exact hr
    · intro hp
      exact Finset.mem_map.mpr
        ⟨putnam_2019_b1_shrink p, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
          (hpre p hp).2⟩
  have hcard_shrink : (s.image putnam_2019_b1_shrink).card = s.card := by
    have h : ((s.image putnam_2019_b1_shrink).map putnam_2019_b1_growEmbedding).card =
        (s.image putnam_2019_b1_shrink).card := Finset.card_map _
    rw [hmap] at h
    exact h.symm
  constructor
  · rw [putnam_2019_b1_squareFinset, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, hcard_shrink.trans hcard⟩, ?_⟩
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact (putnam_2019_b1_mem_points_iff n _).2 (hpre p hp).1
    · rcases hsquare with ⟨_hcard_square, p4, hrange, hpos, hside, hdiag⟩
      let q4 : Fin 4 → (Fin 2 → ℤ) := fun i => putnam_2019_b1_shrink (p4 i)
      have hp4mem : ∀ i : Fin 4, p4 i ∈ s := by
        intro i
        have hi : p4 i ∈ (s : Set (Fin 2 → ℤ)) := by
          rw [← hrange]
          exact ⟨i, rfl⟩
        simpa using hi
      have hg : ∀ i : Fin 4, putnam_2019_b1_grow (q4 i) = p4 i := by
        intro i
        exact (hpre (p4 i) (hp4mem i)).2
      refine ⟨hcard_shrink.trans hcard, q4, ?_, ?_, ?_, ?_⟩
      · ext q
        constructor
        · rintro ⟨i, rfl⟩
          exact Finset.mem_image.mpr ⟨p4 i, hp4mem i, rfl⟩
        · intro hq
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          have hpset : p ∈ (s : Set (Fin 2 → ℤ)) := by simpa using hp
          rw [← hrange] at hpset
          rcases hpset with ⟨i, rfl⟩
          exact ⟨i, rfl⟩
      · have hdist :
            putnam_2019_b1_sqDist (p4 0) (p4 1) =
              2 * putnam_2019_b1_sqDist (q4 0) (q4 1) := by
          rw [← hg 0, ← hg 1, putnam_2019_b1_sqDist_grow]
        nlinarith
      · intro i
        have hdisti :
            putnam_2019_b1_sqDist (p4 i) (p4 (i + 1)) =
              2 * putnam_2019_b1_sqDist (q4 i) (q4 (i + 1)) := by
          rw [← hg i, ← hg (i + 1), putnam_2019_b1_sqDist_grow]
        have hdist0 :
            putnam_2019_b1_sqDist (p4 0) (p4 1) =
              2 * putnam_2019_b1_sqDist (q4 0) (q4 1) := by
          rw [← hg 0, ← hg 1, putnam_2019_b1_sqDist_grow]
        have hsides := hside i
        nlinarith
      · have hdist02 :
            putnam_2019_b1_sqDist (p4 0) (p4 2) =
              2 * putnam_2019_b1_sqDist (q4 0) (q4 2) := by
          rw [← hg 0, ← hg 2, putnam_2019_b1_sqDist_grow]
        have hdist13 :
            putnam_2019_b1_sqDist (p4 1) (p4 3) =
              2 * putnam_2019_b1_sqDist (q4 1) (q4 3) := by
          rw [← hg 1, ← hg 3, putnam_2019_b1_sqDist_grow]
        nlinarith
  · exact hmap

private lemma putnam_2019_b1_squareFinset_succ_eq_union (n : ℕ) :
    putnam_2019_b1_squareFinset (n + 1) =
      (putnam_2019_b1_squareFinset n).image
        (fun s : Finset (Fin 2 → ℤ) => s.map putnam_2019_b1_growEmbedding) ∪
        putnam_2019_b1_smallSquares := by
  classical
  ext s
  constructor
  · intro hs
    by_cases hunit : ∃ p ∈ s, p ∈ putnam_2019_b1_unitPoints
    · rcases hunit with ⟨p, hps, hpunit⟩
      exact Finset.mem_union.mpr
        (Or.inr (putnam_2019_b1_squareFinset_mem_small_of_unit hs hpunit hps))
    · have hno : ∀ p ∈ s, p ∉ putnam_2019_b1_unitPoints := by
        intro p hp hpunit
        exact hunit ⟨p, hp, hpunit⟩
      rcases putnam_2019_b1_squareFinset_shrink_mem_of_no_unit hs hno with ⟨hmem, hmap⟩
      exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_image.mpr
          ⟨s.image putnam_2019_b1_shrink, hmem, hmap⟩))
  · intro hs
    rcases Finset.mem_union.mp hs with hgrown | hsmall
    · rcases Finset.mem_image.mp hgrown with ⟨t, ht, rfl⟩
      exact putnam_2019_b1_squareFinset_grow_mem ht
    · exact putnam_2019_b1_smallSquares_subset_squareFinset_succ n hsmall

private lemma putnam_2019_b1_squareFinset_image_disjoint_small (n : ℕ) :
    Disjoint
      ((putnam_2019_b1_squareFinset n).image
        (fun s : Finset (Fin 2 → ℤ) => s.map putnam_2019_b1_growEmbedding))
      putnam_2019_b1_smallSquares := by
  classical
  rw [Finset.disjoint_left]
  intro t htimg htsmall
  rcases Finset.mem_image.mp htimg with ⟨s, _hs, rfl⟩
  simp [putnam_2019_b1_smallSquares] at htsmall
  rcases htsmall with h | h | h | h | h
  · have hmem : putnam_2019_b1_pt 1 0 ∈ s.map putnam_2019_b1_growEmbedding := by
      rw [h]
      native_decide
    rcases Finset.mem_map.mp hmem with ⟨q, _hq, hq⟩
    exact putnam_2019_b1_grow_ne_unit (q := q) (u := putnam_2019_b1_pt 1 0)
      (by native_decide) hq
  · have hmem : putnam_2019_b1_pt 1 0 ∈ s.map putnam_2019_b1_growEmbedding := by
      rw [h]
      native_decide
    rcases Finset.mem_map.mp hmem with ⟨q, _hq, hq⟩
    exact putnam_2019_b1_grow_ne_unit (q := q) (u := putnam_2019_b1_pt 1 0)
      (by native_decide) hq
  · have hmem : putnam_2019_b1_pt (-1) 0 ∈ s.map putnam_2019_b1_growEmbedding := by
      rw [h]
      native_decide
    rcases Finset.mem_map.mp hmem with ⟨q, _hq, hq⟩
    exact putnam_2019_b1_grow_ne_unit (q := q) (u := putnam_2019_b1_pt (-1) 0)
      (by native_decide) hq
  · have hmem : putnam_2019_b1_pt (-1) 0 ∈ s.map putnam_2019_b1_growEmbedding := by
      rw [h]
      native_decide
    rcases Finset.mem_map.mp hmem with ⟨q, _hq, hq⟩
    exact putnam_2019_b1_grow_ne_unit (q := q) (u := putnam_2019_b1_pt (-1) 0)
      (by native_decide) hq
  · have hmem : putnam_2019_b1_pt 1 0 ∈ s.map putnam_2019_b1_growEmbedding := by
      rw [h]
      native_decide
    rcases Finset.mem_map.mp hmem with ⟨q, _hq, hq⟩
    exact putnam_2019_b1_grow_ne_unit (q := q) (u := putnam_2019_b1_pt 1 0)
      (by native_decide) hq

private lemma putnam_2019_b1_squareFinset_card_succ (n : ℕ) :
    (putnam_2019_b1_squareFinset (n + 1)).card =
      (putnam_2019_b1_squareFinset n).card + 5 := by
  classical
  rw [putnam_2019_b1_squareFinset_succ_eq_union n]
  rw [Finset.card_union_of_disjoint (putnam_2019_b1_squareFinset_image_disjoint_small n)]
  have himage :
      ((putnam_2019_b1_squareFinset n).image
        (fun s : Finset (Fin 2 → ℤ) => s.map putnam_2019_b1_growEmbedding)).card =
        (putnam_2019_b1_squareFinset n).card := by
    exact Finset.card_image_of_injective _ (Finset.map_injective putnam_2019_b1_growEmbedding)
  rw [himage, putnam_2019_b1_smallSquares_card]

private lemma putnam_2019_b1_squareFinset_zero_eq_singleton :
    putnam_2019_b1_squareFinset 0 = {putnam_2019_b1_axisSquare} := by
  classical
  ext s
  constructor
  · intro hs
    have hs_unpacked := hs
    rw [putnam_2019_b1_squareFinset, Finset.mem_filter, Finset.mem_powersetCard]
      at hs_unpacked
    rcases hs_unpacked with ⟨⟨hsub, hcard⟩, _hsquare⟩
    have hunit : ∃ p ∈ s, p ∈ putnam_2019_b1_unitPoints := by
      by_contra hnone
      push_neg at hnone
      have hsub_single : s ⊆ ({putnam_2019_b1_pt 0 0} : Finset (Fin 2 → ℤ)) := by
        intro p hp
        have hp_prop : putnam_2019_b1_pointProp 0 p :=
          (putnam_2019_b1_mem_points_iff 0 p).1 (hsub hp)
        rcases putnam_2019_b1_pointProp_zero_origin_or_unit hp_prop with hp0 | hpunit
        · simp [hp0]
        · exact False.elim (hnone p hp hpunit)
      have hcard_le := Finset.card_le_card hsub_single
      simp [hcard] at hcard_le
    rcases hunit with ⟨p, hps, hpunit⟩
    have hs_succ : s ∈ putnam_2019_b1_squareFinset (0 + 1) :=
      putnam_2019_b1_squareFinset_mono_succ hs
    have hsmall : s ∈ putnam_2019_b1_smallSquares :=
      putnam_2019_b1_squareFinset_mem_small_of_unit hs_succ hpunit hps
    simp [putnam_2019_b1_smallSquares] at hsmall
    rcases hsmall with haxis | hNE | hNW | hSW | hSE
    · simp [haxis]
    · exfalso
      have hdiag_mem : putnam_2019_b1_pt 1 1 ∈ s := by
        rw [hNE]
        native_decide
      have hdiag_prop : putnam_2019_b1_pointProp 0 (putnam_2019_b1_pt 1 1) :=
        (putnam_2019_b1_mem_points_iff 0 _).1 (hsub hdiag_mem)
      exact putnam_2019_b1_not_pointProp_zero_diag (by native_decide) hdiag_prop
    · exfalso
      have hdiag_mem : putnam_2019_b1_pt (-1) 1 ∈ s := by
        rw [hNW]
        native_decide
      have hdiag_prop : putnam_2019_b1_pointProp 0 (putnam_2019_b1_pt (-1) 1) :=
        (putnam_2019_b1_mem_points_iff 0 _).1 (hsub hdiag_mem)
      exact putnam_2019_b1_not_pointProp_zero_diag (by native_decide) hdiag_prop
    · exfalso
      have hdiag_mem : putnam_2019_b1_pt (-1) (-1) ∈ s := by
        rw [hSW]
        native_decide
      have hdiag_prop : putnam_2019_b1_pointProp 0 (putnam_2019_b1_pt (-1) (-1)) :=
        (putnam_2019_b1_mem_points_iff 0 _).1 (hsub hdiag_mem)
      exact putnam_2019_b1_not_pointProp_zero_diag (by native_decide) hdiag_prop
    · exfalso
      have hdiag_mem : putnam_2019_b1_pt 1 (-1) ∈ s := by
        rw [hSE]
        native_decide
      have hdiag_prop : putnam_2019_b1_pointProp 0 (putnam_2019_b1_pt 1 (-1)) :=
        (putnam_2019_b1_mem_points_iff 0 _).1 (hsub hdiag_mem)
      exact putnam_2019_b1_not_pointProp_zero_diag (by native_decide) hdiag_prop
  · intro hs
    simp at hs
    rw [hs]
    exact putnam_2019_b1_axis_mem_squareFinset 0

private lemma putnam_2019_b1_squareFinset_card_zero :
    (putnam_2019_b1_squareFinset 0).card = 1 := by
  rw [putnam_2019_b1_squareFinset_zero_eq_singleton]
  simp

private lemma putnam_2019_b1_squareFinset_card (n : ℕ) :
    (putnam_2019_b1_squareFinset n).card = 5 * n + 1 := by
  induction n with
  | zero =>
      rw [putnam_2019_b1_squareFinset_card_zero]
  | succ n ih =>
      rw [putnam_2019_b1_squareFinset_card_succ n, ih]
      omega

abbrev putnam_2019_b1_solution : ℕ → ℕ :=
  fun n => 5 * n + 1
-- (fun n : ℕ => 5 * n + 1)
/--
Denote by $\mathbb{Z}^2$ the set of all points $(x,y)$ in the plane with integer coordinates. For each integer $n \geq 0$, let $P_n$ be the subset of $\mathbb{Z}^2$ consisting of the point $(0,0)$ together with all points $(x,y)$ such that $x^2+y^2=2^k$ for some integer $k \leq n$. Determine, as a function of $n$, the number of four-point subsets of $P_n$ whose elements are the vertices of a square.
-/
theorem putnam_2019_b1
(n : ℕ)
(Pn : Set (Fin 2 → ℤ))
(pZtoR : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2))
(sPnsquare : Finset (Fin 2 → ℤ) → Prop)
(hPn : Pn = {p | (p 0 = 0 ∧ p 1 = 0) ∨ (∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = 2 ^ k)})
(hpZtoR : ∀ p i, (pZtoR p) i = p i)
(sPnsquare_def : ∀ sPn : Finset (Fin 2 → ℤ), sPnsquare sPn ↔ (sPn.card = 4 ∧ ∃ p4 : Fin 4 → (Fin 2 → ℤ), Set.range p4 = sPn ∧ (∃ s > 0, ∀ i : Fin 4, dist (pZtoR (p4 i) : EuclideanSpace ℝ (Fin 2)) (pZtoR (p4 (i + 1))) = s) ∧ (dist (pZtoR (p4 0)) (pZtoR (p4 2)) = dist (pZtoR (p4 1)) (pZtoR (p4 3)))))
: {sPn : Finset (Fin 2 → ℤ) | (sPn : Set (Fin 2 → ℤ)) ⊆ Pn ∧ sPnsquare sPn}.encard = putnam_2019_b1_solution n :=
by
  classical
  subst Pn
  have hsquare : ∀ s : Finset (Fin 2 → ℤ),
      sPnsquare s ↔ putnam_2019_b1_square s :=
    putnam_2019_b1_square_iff hpZtoR sPnsquare_def
  have hset :
      {sPn : Finset (Fin 2 → ℤ) |
          (sPn : Set (Fin 2 → ℤ)) ⊆
            {p |
              (p 0 = 0 ∧ p 1 = 0) ∨
                ∃ k ≤ n, (p 0) ^ 2 + (p 1) ^ 2 = (2 : ℤ) ^ k} ∧
          sPnsquare sPn} =
        (putnam_2019_b1_squareFinset n : Set (Finset (Fin 2 → ℤ))) := by
    ext s
    simp only [Set.mem_setOf_eq, Finset.mem_coe]
    rw [putnam_2019_b1_squareFinset, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hs⟩
      have hs' : putnam_2019_b1_square s := (hsquare s).1 hs
      refine ⟨⟨?_, hs'.1⟩, hs'⟩
      intro p hp
      exact (putnam_2019_b1_mem_points_iff n p).2
        ((putnam_2019_b1_pointProp_iff_original n p).2 (hsub hp))
    · rintro ⟨⟨hsub, _hcard⟩, hs⟩
      refine ⟨?_, (hsquare s).2 hs⟩
      intro p hp
      exact (putnam_2019_b1_pointProp_iff_original n p).1
        ((putnam_2019_b1_mem_points_iff n p).1 (hsub hp))
  rw [hset]
  have hencard :
      ((putnam_2019_b1_squareFinset n : Set (Finset (Fin 2 → ℤ))).encard) =
        ((putnam_2019_b1_squareFinset n).card : ℕ∞) := by
    rw [(Finset.finite_toSet (putnam_2019_b1_squareFinset n)).encard_eq_coe_toFinset_card]
    simp
  calc
    ((putnam_2019_b1_squareFinset n : Set (Finset (Fin 2 → ℤ))).encard) =
        ((putnam_2019_b1_squareFinset n).card : ℕ∞) := hencard
    _ = (putnam_2019_b1_solution n : ℕ∞) := by
      rw [putnam_2019_b1_squareFinset_card]
