import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.GetD

namespace Submission.Helpers

def digitAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: digitAdd xs ys

def digitMul : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, ys =>
      digitAdd (ys.map (x * ·)) (0 :: digitMul xs ys)

def padDigits (n : Nat) (xs : List Nat) : List Nat :=
  xs.take n ++ List.replicate (n - (xs.take n).length) 0

lemma ofDigits_digitAdd (base : Nat) (xs ys : List Nat) :
    Nat.ofDigits base (digitAdd xs ys) =
      Nat.ofDigits base xs + Nat.ofDigits base ys := by
  induction xs generalizing ys with
  | nil => simp [digitAdd]
  | cons x xs ih =>
      cases ys with
      | nil => simp [digitAdd]
      | cons y ys =>
          simp only [digitAdd, Nat.ofDigits_cons]
          rw [ih]
          ring

lemma ofDigits_digitMul (base : Nat) (xs ys : List Nat) :
    Nat.ofDigits base (digitMul xs ys) =
      Nat.ofDigits base xs * Nat.ofDigits base ys := by
  induction xs with
  | nil => simp [digitMul]
  | cons x xs ih =>
      rw [digitMul, ofDigits_digitAdd]
      simp only [Nat.ofDigits_cons, zero_add]
      rw [ih, ← Nat.mul_ofDigits]
      ring

lemma getD_digitAdd (xs ys : List Nat) (n : Nat) :
    (digitAdd xs ys).getD n 0 = xs.getD n 0 + ys.getD n 0 := by
  induction xs generalizing ys n with
  | nil => simp [digitAdd]
  | cons x xs ih =>
      cases ys with
      | nil => simp [digitAdd]
      | cons y ys =>
          cases n with
          | zero => simp [digitAdd]
          | succ n => simpa [digitAdd] using ih ys n

lemma getD_digitMul (xs ys : List Nat) (n : Nat) :
    (digitMul xs ys).getD n 0 =
      ∑ k ∈ Finset.range (n + 1), xs.getD k 0 * ys.getD (n - k) 0 := by
  induction xs generalizing n with
  | nil => simp [digitMul]
  | cons x xs ih =>
      rw [digitMul, getD_digitAdd]
      have hmap :
          (ys.map (x * ·)).getD n 0 = x * ys.getD n 0 := by
        simpa using List.getD_map (l := ys) (d := 0) (f := fun y => x * y)
      rw [hmap]
      cases n with
      | zero => simp
      | succ n =>
          simp only [List.getD_cons_succ]
          rw [Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero]
          rw [ih]
          rw [add_comm (x * ys.getD (n + 1) 0)]
          apply congrArg (· + x * ys.getD (n + 1) 0)
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          congr 2
          omega

lemma mem_digitAdd_le {xs ys : List Nat} {a b z : Nat}
    (hxs : ∀ x ∈ xs, x ≤ a) (hys : ∀ y ∈ ys, y ≤ b)
    (hz : z ∈ digitAdd xs ys) :
    z ≤ a + b := by
  induction xs generalizing ys with
  | nil =>
      have := hys z (by simpa [digitAdd] using hz)
      omega
  | cons x xs ih =>
      cases ys with
      | nil =>
          have := hxs z (by simpa [digitAdd] using hz)
          omega
      | cons y ys =>
          simp only [digitAdd, List.mem_cons] at hz
          rcases hz with rfl | hz
          · have hx := hxs x (by simp)
            have hy := hys y (by simp)
            omega
          · exact ih
              (fun u hu => hxs u (by simp [hu]))
              (fun u hu => hys u (by simp [hu])) hz

lemma mem_digitMul_le {xs ys : List Nat} {a b z : Nat}
    (hxs : ∀ x ∈ xs, x ≤ a) (hys : ∀ y ∈ ys, y ≤ b)
    (hz : z ∈ digitMul xs ys) :
    z ≤ xs.length * a * b := by
  induction xs generalizing z with
  | nil => simp [digitMul] at hz
  | cons x xs ih =>
      have hx : x ≤ a := hxs x (by simp)
      have htail : ∀ u ∈ xs, u ≤ a :=
        fun u hu => hxs u (by simp [hu])
      have hscaled : ∀ u ∈ ys.map (x * ·), u ≤ a * b := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        exact Nat.mul_le_mul hx (hys v hv)
      have hshifted : ∀ u ∈ 0 :: digitMul xs ys,
          u ≤ xs.length * a * b := by
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · simp
        · exact ih htail hu
      have hsum := mem_digitAdd_le hscaled hshifted
        (by simpa only [digitMul] using hz)
      simpa only [List.length_cons] using
        (hsum.trans_eq (by ring : a * b + xs.length * a * b =
          (xs.length + 1) * a * b))

lemma length_padDigits (n : Nat) (xs : List Nat) :
    (padDigits n xs).length = n := by
  simp [padDigits]

lemma ofDigits_padDigits (base n : Nat) (xs : List Nat) :
    Nat.ofDigits base (padDigits n xs) =
      Nat.ofDigits base (xs.take n) := by
  simp [padDigits]

lemma mem_padDigits_lt {base n : Nat} {xs : List Nat}
    (hbase : 0 < base) (hxs : ∀ x ∈ xs, x < base)
    {z : Nat} (hz : z ∈ padDigits n xs) :
    z < base := by
  simp only [padDigits, List.mem_append, List.mem_replicate] at hz
  rcases hz with hz | ⟨_, rfl⟩
  · exact hxs z (List.mem_of_mem_take hz)
  · exact hbase

theorem digitMul_eq_of_kronecker
    (base n a b : Nat) (xs ys zs : List Nat)
    (hbase : 1 < base)
    (hxsLength : xs.length = n)
    (hzsLength : zs.length = n)
    (hxs : ∀ x ∈ xs, x ≤ a)
    (hys : ∀ y ∈ ys, y ≤ b)
    (hbound : n * a * b < base)
    (hzs : ∀ z ∈ zs, z < base)
    (hcertificate :
      (Nat.ofDigits base xs * Nat.ofDigits base ys) % base ^ n =
        Nat.ofDigits base zs) :
    padDigits n (digitMul xs ys) = zs := by
  have hproduct : ∀ z ∈ digitMul xs ys, z < base := by
    intro z hz
    exact lt_of_le_of_lt (mem_digitMul_le hxs hys hz)
      (by simpa [hxsLength] using hbound)
  have hmod := Nat.ofDigits_mod_pow_eq_ofDigits_take n
    (Nat.zero_lt_of_lt hbase) (digitMul xs ys) hproduct
  rw [ofDigits_digitMul] at hmod
  apply Nat.ofDigits_inj_of_len_eq hbase
  · rw [length_padDigits, hzsLength]
  · exact fun z hz => mem_padDigits_lt (Nat.zero_lt_of_lt hbase) hproduct hz
  · exact hzs
  · calc
      Nat.ofDigits base (padDigits n (digitMul xs ys)) =
          Nat.ofDigits base ((digitMul xs ys).take n) :=
        ofDigits_padDigits base n _
      _ = (Nat.ofDigits base xs * Nat.ofDigits base ys) % base ^ n := hmod.symm
      _ = Nat.ofDigits base zs := hcertificate

end Submission.Helpers
