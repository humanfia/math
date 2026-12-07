import Submission.QExpansion41Analytic

namespace Submission.Helpers

open Complex PowerSeries UpperHalfPlane
open scoped MatrixGroups ModularForm Real

noncomputable def chudnovskyClearedJ1Power (i : ℕ) :
    ModularForm ChudnovskyGamma0_41 504 :=
  if hi : i ≤ 42 then
    ModularForm.mcast (by push_cast; omega)
      ((chudnovskyE4At1.pow (3 * i)).mul
        (chudnovskyDeltaAt1.pow (42 - i)))
  else 0

noncomputable def chudnovskyClearedJ41Power (i : ℕ) :
    ModularForm ChudnovskyGamma0_41 504 :=
  if hi : i ≤ 42 then
    ModularForm.mcast (by push_cast; omega)
      ((chudnovskyE4At41.pow (3 * i)).mul
        (chudnovskyDeltaAt41.pow (42 - i)))
  else 0

noncomputable def chudnovskyClearedMonomial (i j : ℕ) :
    ModularForm ChudnovskyGamma0_41 1008 :=
  ModularForm.mcast (by norm_num)
    ((chudnovskyClearedJ1Power i).mul (chudnovskyClearedJ41Power j))

lemma chudnovskyClearedJ1Power_apply {i : ℕ} (hi : i ≤ 42) (z : ℍ) :
    chudnovskyClearedJ1Power i z =
      chudnovskyE4At1 z ^ (3 * i) * chudnovskyDeltaAt1 z ^ (42 - i) := by
  rw [chudnovskyClearedJ1Power, dif_pos hi]
  simp only [ModularForm.coe_mcast, ModularForm.coe_mul, ModularForm.coe_pow,
    Pi.mul_apply, Pi.pow_apply]

lemma chudnovskyClearedJ41Power_apply {i : ℕ} (hi : i ≤ 42) (z : ℍ) :
    chudnovskyClearedJ41Power i z =
      chudnovskyE4At41 z ^ (3 * i) * chudnovskyDeltaAt41 z ^ (42 - i) := by
  rw [chudnovskyClearedJ41Power, dif_pos hi]
  simp only [ModularForm.coe_mcast, ModularForm.coe_mul, ModularForm.coe_pow,
    Pi.mul_apply, Pi.pow_apply]

lemma chudnovskyClearedMonomial_apply {i j : ℕ}
    (hi : i ≤ 42) (hj : j ≤ 42) (z : ℍ) :
    chudnovskyClearedMonomial i j z =
      (chudnovskyE4At1 z ^ (3 * i) * chudnovskyDeltaAt1 z ^ (42 - i)) *
        (chudnovskyE4At41 z ^ (3 * j) *
          chudnovskyDeltaAt41 z ^ (42 - j)) := by
  change chudnovskyClearedJ1Power i z * chudnovskyClearedJ41Power j z = _
  rw [chudnovskyClearedJ1Power_apply hi,
    chudnovskyClearedJ41Power_apply hj]

def phi41Term {R : Type*} [CommRing R] (x y : R) (t : Phi41Coeff) : R :=
  t.c * if t.i = t.j then x ^ t.i * y ^ t.j
    else x ^ t.i * y ^ t.j + x ^ t.j * y ^ t.i

lemma phi41Eval_eq_foldl {R : Type*} [CommRing R] (x y : R) :
    phi41Eval x y =
      phi41Coeffs.foldl (fun s t ↦ s + phi41Term x y t)
        (x ^ 42 + y ^ 42) := by
  rfl

noncomputable def chudnovskyClearedTerm (t : Phi41Coeff) :
    ModularForm ChudnovskyGamma0_41 1008 :=
  (t.c : ℂ) • if t.i = t.j then chudnovskyClearedMonomial t.i t.j
    else chudnovskyClearedMonomial t.i t.j +
      chudnovskyClearedMonomial t.j t.i

noncomputable def chudnovskyPhi41Cleared :
    ModularForm ChudnovskyGamma0_41 1008 :=
  phi41Coeffs.foldl (fun s t ↦ s + chudnovskyClearedTerm t)
    (chudnovskyClearedMonomial 42 0 + chudnovskyClearedMonomial 0 42)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem phi41Coeffs_bounds :
    ∀ t ∈ phi41Coeffs, t.i ≤ 42 ∧ t.j ≤ 42 := by
  decide

lemma clear_div_power (a d : ℂ) (hd : d ≠ 0) {i : ℕ} (hi : i ≤ 42) :
    d ^ 42 * (a ^ 3 / d) ^ i = a ^ (3 * i) * d ^ (42 - i) := by
  rw [div_pow, pow_mul]
  field_simp [hd]
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  ring

lemma chudnovskyClearedMonomial_eq_denoms_mul {i j : ℕ}
    (hi : i ≤ 42) (hj : j ≤ 42) (z : ℍ) :
    chudnovskyClearedMonomial i j z =
      chudnovskyDeltaAt1 z ^ 42 * chudnovskyDeltaAt41 z ^ 42 *
        (chudnovskyJ1 z ^ i * chudnovskyJ41 z ^ j) := by
  rw [chudnovskyClearedMonomial_apply hi hj,
    chudnovskyJ1_apply, chudnovskyJ41_apply]
  rw [chudnovskyE4At1_apply, chudnovskyDeltaAt1_apply,
    chudnovskyE4At41_apply, chudnovskyDeltaAt41_apply]
  have h1 := clear_div_power (ModularForm.E₄ z)
    (CuspForm.discriminant z) (ModularForm.discriminant_ne_zero z) hi
  have h41 := clear_div_power
    (ModularForm.E₄ (chudnovskyScale41 • z))
    (CuspForm.discriminant (chudnovskyScale41 • z))
    (ModularForm.discriminant_ne_zero _) hj
  rw [← h1, ← h41]
  ring

lemma chudnovskyClearedTerm_apply (t : Phi41Coeff)
    (ht : t.i ≤ 42 ∧ t.j ≤ 42) (z : ℍ) :
    chudnovskyClearedTerm t z =
      chudnovskyDeltaAt1 z ^ 42 * chudnovskyDeltaAt41 z ^ 42 *
        phi41Term (chudnovskyJ1 z) (chudnovskyJ41 z) t := by
  unfold chudnovskyClearedTerm phi41Term
  split_ifs with hij
  · change (t.c : ℂ) * chudnovskyClearedMonomial t.i t.j z = _
    rw [chudnovskyClearedMonomial_eq_denoms_mul ht.1 ht.2]
    ring
  · change (t.c : ℂ) *
      (chudnovskyClearedMonomial t.i t.j z +
        chudnovskyClearedMonomial t.j t.i z) = _
    rw [chudnovskyClearedMonomial_eq_denoms_mul ht.1 ht.2,
      chudnovskyClearedMonomial_eq_denoms_mul ht.2 ht.1]
    ring

lemma foldl_chudnovskyClearedTerm_apply (l : List Phi41Coeff)
    (hl : ∀ t ∈ l, t.i ≤ 42 ∧ t.j ≤ 42)
    (s : ModularForm ChudnovskyGamma0_41 1008) (v : ℂ) (z : ℍ)
    (hsv : s z = chudnovskyDeltaAt1 z ^ 42 *
      chudnovskyDeltaAt41 z ^ 42 * v) :
    (l.foldl (fun r t ↦ r + chudnovskyClearedTerm t) s) z =
      chudnovskyDeltaAt1 z ^ 42 * chudnovskyDeltaAt41 z ^ 42 *
        l.foldl (fun r t ↦
          r + phi41Term (chudnovskyJ1 z) (chudnovskyJ41 z) t) v := by
  induction l generalizing s v with
  | nil => exact hsv
  | cons t l ih =>
      simp only [List.foldl_cons]
      apply ih
      · intro u hu
        exact hl u (by simp [hu])
      · change s z + chudnovskyClearedTerm t z =
          chudnovskyDeltaAt1 z ^ 42 * chudnovskyDeltaAt41 z ^ 42 *
            (v + phi41Term (chudnovskyJ1 z) (chudnovskyJ41 z) t)
        rw [hsv, chudnovskyClearedTerm_apply t (hl t (by simp))]
        ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chudnovskyPhi41Cleared_apply (z : ℍ) :
    chudnovskyPhi41Cleared z =
      chudnovskyDeltaAt1 z ^ 42 * chudnovskyDeltaAt41 z ^ 42 *
        phi41Eval (chudnovskyJ1 z) (chudnovskyJ41 z) := by
  rw [phi41Eval_eq_foldl]
  unfold chudnovskyPhi41Cleared
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  apply foldl_chudnovskyClearedTerm_apply
  · intro t ht
    exact phi41Coeffs_bounds t (by simpa using ht)
  · change chudnovskyClearedMonomial 42 0 z +
      chudnovskyClearedMonomial 0 42 z =
        chudnovskyDeltaAt1 z ^ 42 * chudnovskyDeltaAt41 z ^ 42 *
          (chudnovskyJ1 z ^ 42 + chudnovskyJ41 z ^ 42)
    rw [chudnovskyClearedMonomial_eq_denoms_mul (by norm_num) (by norm_num),
      chudnovskyClearedMonomial_eq_denoms_mul (by norm_num) (by norm_num)]
    simp
    ring

end Submission.Helpers
