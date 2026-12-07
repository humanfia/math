import Mathlib

open EuclideanGeometry Filter Topology Set

/--
Show that there are no four consecutive binomial coefficients ${n \choose r}, {n \choose (r+1)}, {n \choose (r+2)}, {n \choose (r+3)}$ where $n,r$ are positive integers and $r+3 \leq n$, which are in arithmetic progression.
-/
theorem putnam_1972_a1
    (n : ℕ) (hn : n > 0)
    (fourAP : ℤ → ℤ → ℤ → ℤ → Prop)
    (hfourAP : ∀ n1 n2 n3 n4, fourAP n1 n2 n3 n4 ↔ n4-n3 = n3-n2 ∧ n3-n2 = n2-n1) :
    ¬ ∃ r : ℕ, r > 0 ∧ r + 3 ≤ n ∧ fourAP (n.choose r) (n.choose (r+1)) (n.choose (r+2)) (n.choose (r+3)) :=
  by
  have _ : n > 0 := hn
  intro h
  rcases h with ⟨r, hrpos, hrle, hAP⟩
  let m : ℕ := n - r
  let s : ℕ := r + 1
  let A : ℚ := n.choose r
  let B : ℚ := n.choose (r + 1)
  let C : ℚ := n.choose (r + 2)
  let D : ℚ := n.choose (r + 3)
  have hm3 : 3 ≤ m := by
    dsimp [m]
    omega
  have hspos : 0 < s := by
    dsimp [s]
    omega
  have hAne : A ≠ 0 := by
    dsimp [A]
    exact_mod_cast (Nat.choose_pos (by omega : r ≤ n)).ne'
  have hBne : B ≠ 0 := by
    dsimp [B]
    exact_mod_cast (Nat.choose_pos (by omega : r + 1 ≤ n)).ne'
  have hchoose (k : ℕ) :
      (n.choose (k + 1) : ℚ) * (((k + 1 : ℕ)) : ℚ) =
        (n.choose k : ℚ) * ((n - k : ℕ) : ℚ) := by
    exact_mod_cast (Nat.choose_succ_right_eq n k)
  have hrec1 : B * (s : ℚ) = A * (m : ℚ) := by
    dsimp [A, B, s, m]
    simpa using hchoose r
  have hrec2 : C * ((s + 1 : ℕ) : ℚ) = B * ((m - 1 : ℕ) : ℚ) := by
    have hsub : n - (r + 1) = m - 1 := by
      dsimp [m]
      omega
    dsimp [B, C, s]
    simpa [hsub, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hchoose (r + 1)
  have hrec3 : D * ((s + 2 : ℕ) : ℚ) = C * ((m - 2 : ℕ) : ℚ) := by
    have hsub : n - (r + 2) = m - 2 := by
      dsimp [m]
      omega
    dsimp [C, D, s]
    simpa [hsub, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hchoose (r + 2)
  have hAP' :=
    (hfourAP (n.choose r) (n.choose (r + 1)) (n.choose (r + 2))
      (n.choose (r + 3))).mp hAP
  have hAP1 : C - B = B - A := by
    dsimp [A, B, C]
    exact_mod_cast hAP'.2
  have hAP2 : D - C = C - B := by
    dsimp [B, C, D]
    exact_mod_cast hAP'.1
  have hsum1 : C + A = 2 * B := by
    linarith
  have hsum2 : D + B = 2 * C := by
    linarith
  have hpoly1 :
      (m : ℚ) * ((m - 1 : ℕ) : ℚ) + (s : ℚ) * ((s + 1 : ℕ) : ℚ) =
        2 * (m : ℚ) * ((s + 1 : ℕ) : ℚ) := by
    apply mul_left_cancel₀ hAne
    calc
      A * ((m : ℚ) * ((m - 1 : ℕ) : ℚ) + (s : ℚ) * ((s + 1 : ℕ) : ℚ))
          = B * (s : ℚ) * ((m - 1 : ℕ) : ℚ) +
              A * (s : ℚ) * ((s + 1 : ℕ) : ℚ) := by
            rw [hrec1]
            ring
      _ = (B * ((m - 1 : ℕ) : ℚ)) * (s : ℚ) +
              A * (s : ℚ) * ((s + 1 : ℕ) : ℚ) := by
            ring
      _ = (C * ((s + 1 : ℕ) : ℚ)) * (s : ℚ) +
              A * (s : ℚ) * ((s + 1 : ℕ) : ℚ) := by
            rw [← hrec2]
      _ = C * ((s + 1 : ℕ) : ℚ) * (s : ℚ) +
              A * (s : ℚ) * ((s + 1 : ℕ) : ℚ) := by
            ring
      _ = (C + A) * (s : ℚ) * ((s + 1 : ℕ) : ℚ) := by
            ring
      _ = (2 * B) * (s : ℚ) * ((s + 1 : ℕ) : ℚ) := by
            rw [hsum1]
      _ = 2 * (A * (m : ℚ)) * ((s + 1 : ℕ) : ℚ) := by
            rw [← hrec1]
            ring
      _ = A * (2 * (m : ℚ) * ((s + 1 : ℕ) : ℚ)) := by
            ring
  have hpoly2 :
      ((m - 1 : ℕ) : ℚ) * ((m - 2 : ℕ) : ℚ) +
          ((s + 1 : ℕ) : ℚ) * ((s + 2 : ℕ) : ℚ) =
        2 * ((m - 1 : ℕ) : ℚ) * ((s + 2 : ℕ) : ℚ) := by
    apply mul_left_cancel₀ hBne
    calc
      B * (((m - 1 : ℕ) : ℚ) * ((m - 2 : ℕ) : ℚ) +
            ((s + 1 : ℕ) : ℚ) * ((s + 2 : ℕ) : ℚ))
          = C * ((s + 1 : ℕ) : ℚ) * ((m - 2 : ℕ) : ℚ) +
              B * ((s + 1 : ℕ) : ℚ) * ((s + 2 : ℕ) : ℚ) := by
            rw [hrec2]
            ring
      _ = (C * ((m - 2 : ℕ) : ℚ)) * ((s + 1 : ℕ) : ℚ) +
              B * ((s + 1 : ℕ) : ℚ) * ((s + 2 : ℕ) : ℚ) := by
            ring
      _ = (D * ((s + 2 : ℕ) : ℚ)) * ((s + 1 : ℕ) : ℚ) +
              B * ((s + 1 : ℕ) : ℚ) * ((s + 2 : ℕ) : ℚ) := by
            rw [← hrec3]
      _ = D * ((s + 2 : ℕ) : ℚ) * ((s + 1 : ℕ) : ℚ) +
              B * ((s + 1 : ℕ) : ℚ) * ((s + 2 : ℕ) : ℚ) := by
            ring
      _ = (D + B) * ((s + 1 : ℕ) : ℚ) * ((s + 2 : ℕ) : ℚ) := by
            ring
      _ = (2 * C) * ((s + 1 : ℕ) : ℚ) * ((s + 2 : ℕ) : ℚ) := by
            rw [hsum2]
      _ = 2 * (B * ((m - 1 : ℕ) : ℚ)) * ((s + 2 : ℕ) : ℚ) := by
            rw [← hrec2]
            ring
      _ = B * (2 * ((m - 1 : ℕ) : ℚ) * ((s + 2 : ℕ) : ℚ)) := by
            ring
  have hm1_cast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    norm_num
  have hm2_cast : ((m - 2 : ℕ) : ℚ) = (m : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]
    norm_num
  have hs1_cast : ((s + 1 : ℕ) : ℚ) = (s : ℚ) + 1 := by
    norm_num
  have hs2_cast : ((s + 2 : ℕ) : ℚ) = (s : ℚ) + 2 := by
    norm_num
  have hpoly1' :
      (m : ℚ) ^ 2 - 2 * (m : ℚ) * (s : ℚ) + (s : ℚ) ^ 2 -
          3 * (m : ℚ) + (s : ℚ) = 0 := by
    have h := hpoly1
    rw [hm1_cast, hs1_cast] at h
    ring_nf at h ⊢
    linarith
  have hpoly2' :
      (m : ℚ) ^ 2 - 2 * (m : ℚ) * (s : ℚ) + (s : ℚ) ^ 2 -
          7 * (m : ℚ) + 5 * (s : ℚ) + 8 = 0 := by
    have h := hpoly2
    rw [hm1_cast, hm2_cast, hs1_cast, hs2_cast] at h
    ring_nf at h ⊢
    linarith
  have hms : (m : ℚ) = (s : ℚ) + 2 := by
    linarith
  have hs_neg : (s : ℚ) = -1 := by
    rw [hms] at hpoly1'
    ring_nf at hpoly1'
    linarith
  have hspos_q : (0 : ℚ) < s := by
    exact_mod_cast hspos
  linarith
