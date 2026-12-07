import Mathlib

open Matrix

-- Note: This proof statement strays a bit from the problem statement since it manually checks a condition for acuteness based on side lengths.
/--
Let $d_1,d_2,\dots,d_{12}$ be real numbers in the open interval $(1,12)$. Show that there exist distinct indices $i,j,k$ such that $d_i,d_j,d_k$ are the side lengths of an acute triangle.
-/
theorem putnam_2012_a1
(d : Fin 12 → ℝ)
(hd : ∀ i, d i ∈ Set.Ioo 1 12)
: ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ d k ≥ d i ∧ d k ≥ d j ∧ (d i) ^ 2 + (d j) ^ 2 > (d k) ^ 2 :=
by
  by_contra hbad
  let key : Fin 12 ↪ (ℝ ×ₗ Fin 12) :=
    { toFun := fun i => toLex (d i, i)
      inj' := by
        intro i j hij
        have hsecond := congrArg (fun x : ℝ ×ₗ Fin 12 => (ofLex x).2) hij
        simpa using hsecond }
  have hkey_apply : ∀ i, key i = toLex (d i, i) := fun _ => rfl
  let s : Finset (ℝ ×ₗ Fin 12) := Finset.univ.map key
  have hcard : s.card = 12 := by
    simp [s]
  let ord : Fin 12 ↪o (ℝ ×ₗ Fin 12) := s.orderEmbOfFin hcard
  let idx : Fin 12 → Fin 12 := fun n => (ofLex (ord n)).2
  have hkey : ∀ n, key (idx n) = ord n := by
    intro n
    have hmem : ord n ∈ s := s.orderEmbOfFin_mem hcard n
    have hmem' : ord n ∈ Finset.univ.map key := by
      simpa [s] using hmem
    rw [Finset.mem_map] at hmem'
    rcases hmem' with ⟨i, _hi, hi⟩
    have hiidx : i = idx n := by
      have hsecond := congrArg (fun x : ℝ ×ₗ Fin 12 => (ofLex x).2) hi
      simpa [hkey_apply, idx] using hsecond
    simpa [hiidx] using hi
  have hfirst : ∀ n, (ofLex (ord n)).1 = d (idx n) := by
    intro n
    have h := congrArg (fun x : ℝ ×ₗ Fin 12 => (ofLex x).1) (hkey n)
    simpa [hkey_apply, idx] using h.symm
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    have hka := hkey a
    have hkb := hkey b
    have hord : ord a = ord b := by
      rw [← hka, ← hkb, hab]
    exact ord.injective hord
  have hmono : Monotone (fun n : Fin 12 => d (idx n)) := by
    intro a b hab
    have hproj :
        (ofLex (ord a)).1 ≤ (ofLex (ord b)).1 :=
      (Prod.Lex.monotone_fst_ofLex.comp ord.strictMono.monotone) hab
    simpa [hfirst a, hfirst b] using hproj
  have hne_of_ne :
      ∀ {a b : Fin 12}, (a : ℕ) ≠ (b : ℕ) → idx a ≠ idx b := by
    intro a b hab hidx
    exact hab (congrArg Fin.val (hidx_inj hidx))
  have hno :
      ∀ i j k : Fin 12, i ≠ j → i ≠ k → j ≠ k →
        d k ≥ d i → d k ≥ d j → (d i) ^ 2 + (d j) ^ 2 ≤ (d k) ^ 2 := by
    intro i j k hij hik hjk hki hkj
    by_contra hle
    exact hbad ⟨i, j, k, hij, hik, hjk, hki, hkj, lt_of_not_ge hle⟩
  have hrec :
      ∀ {a b c : Fin 12}, a ≤ c → b ≤ c →
        (a : ℕ) ≠ (b : ℕ) → (a : ℕ) ≠ (c : ℕ) → (b : ℕ) ≠ (c : ℕ) →
        (d (idx a)) ^ 2 + (d (idx b)) ^ 2 ≤ (d (idx c)) ^ 2 := by
    intro a b c hac hbc hab hacne hbcne
    exact hno (idx a) (idx b) (idx c)
      (hne_of_ne hab) (hne_of_ne hacne) (hne_of_ne hbcne)
      (hmono hac) (hmono hbc)
  have hsq_gt_one : ∀ n : Fin 12, 1 < (d (idx n)) ^ 2 := by
    intro n
    have hn : 1 < d (idx n) := (hd (idx n)).1
    nlinarith [sq_nonneg (d (idx n) - 1)]
  have hsq_lt_144 : ∀ n : Fin 12, (d (idx n)) ^ 2 < 144 := by
    intro n
    have hlt : d (idx n) < 12 := (hd (idx n)).2
    have hpos : 0 < d (idx n) := lt_trans zero_lt_one (hd (idx n)).1
    nlinarith [sq_nonneg (d (idx n) - 12)]
  let y0 : ℝ := (d (idx (0 : Fin 12))) ^ 2
  let y1 : ℝ := (d (idx (1 : Fin 12))) ^ 2
  let y2 : ℝ := (d (idx (2 : Fin 12))) ^ 2
  let y3 : ℝ := (d (idx (3 : Fin 12))) ^ 2
  let y4 : ℝ := (d (idx (4 : Fin 12))) ^ 2
  let y5 : ℝ := (d (idx (5 : Fin 12))) ^ 2
  let y6 : ℝ := (d (idx (6 : Fin 12))) ^ 2
  let y7 : ℝ := (d (idx (7 : Fin 12))) ^ 2
  let y8 : ℝ := (d (idx (8 : Fin 12))) ^ 2
  let y9 : ℝ := (d (idx (9 : Fin 12))) ^ 2
  let y10 : ℝ := (d (idx (10 : Fin 12))) ^ 2
  let y11 : ℝ := (d (idx (11 : Fin 12))) ^ 2
  have hy0 : 1 < y0 := by
    simpa [y0] using hsq_gt_one (0 : Fin 12)
  have hy1 : 1 < y1 := by
    simpa [y1] using hsq_gt_one (1 : Fin 12)
  have hrec2 : y0 + y1 ≤ y2 := by
    dsimp [y0, y1, y2]
    exact hrec (by decide) (by decide) (by decide) (by decide) (by decide)
  have hy2 : 2 < y2 := by
    linarith [hy0, hy1, hrec2]
  have hrec3 : y1 + y2 ≤ y3 := by
    dsimp [y1, y2, y3]
    exact hrec (by decide) (by decide) (by decide) (by decide) (by decide)
  have hy3 : 3 < y3 := by
    linarith [hy1, hy2, hrec3]
  have hrec4 : y2 + y3 ≤ y4 := by
    dsimp [y2, y3, y4]
    exact hrec (by decide) (by decide) (by decide) (by decide) (by decide)
  have hy4 : 5 < y4 := by
    linarith [hy2, hy3, hrec4]
  have hrec5 : y3 + y4 ≤ y5 := by
    dsimp [y3, y4, y5]
    exact hrec (by decide) (by decide) (by decide) (by decide) (by decide)
  have hy5 : 8 < y5 := by
    linarith [hy3, hy4, hrec5]
  have hrec6 : y4 + y5 ≤ y6 := by
    dsimp [y4, y5, y6]
    exact hrec (by decide) (by decide) (by decide) (by decide) (by decide)
  have hy6 : 13 < y6 := by
    linarith [hy4, hy5, hrec6]
  have hrec7 : y5 + y6 ≤ y7 := by
    dsimp [y5, y6, y7]
    exact hrec (by decide) (by decide) (by decide) (by decide) (by decide)
  have hy7 : 21 < y7 := by
    linarith [hy5, hy6, hrec7]
  have hrec8 : y6 + y7 ≤ y8 := by
    dsimp [y6, y7, y8]
    exact hrec (by decide) (by decide) (by decide) (by decide) (by decide)
  have hy8 : 34 < y8 := by
    linarith [hy6, hy7, hrec8]
  have hrec9 : y7 + y8 ≤ y9 := by
    dsimp [y7, y8, y9]
    exact hrec (by decide) (by decide) (by decide) (by decide) (by decide)
  have hy9 : 55 < y9 := by
    linarith [hy7, hy8, hrec9]
  have hrec10 : y8 + y9 ≤ y10 := by
    dsimp [y8, y9, y10]
    exact hrec (by decide) (by decide) (by decide) (by decide) (by decide)
  have hy10 : 89 < y10 := by
    linarith [hy8, hy9, hrec10]
  have hrec11 : y9 + y10 ≤ y11 := by
    dsimp [y9, y10, y11]
    exact hrec (by decide) (by decide) (by decide) (by decide) (by decide)
  have hy11 : 144 < y11 := by
    linarith [hy9, hy10, hrec11]
  have hy11_upper : y11 < 144 := by
    simpa [y11] using hsq_lt_144 (11 : Fin 12)
  linarith [hy11, hy11_upper]
