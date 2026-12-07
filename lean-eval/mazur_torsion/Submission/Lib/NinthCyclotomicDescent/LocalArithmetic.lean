import Submission.Lib.NinthCyclotomicDescent.Cyclotomic
namespace Submission.Lib.NinthCyclotomicDescent
/-- Coefficients in the basis of powers of ζ₉ − 1, constant coefficient first. -/
structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
namespace Coeff
noncomputable def value (v : Coeff) : O :=
  v.a + uniformizer * (v.b + uniformizer * (v.c + uniformizer *
    (v.d + uniformizer * (v.e + uniformizer * v.f))))
def int (a : ℤ) : Coeff := ⟨a,0,0,0,0,0⟩
def add (u v : Coeff) : Coeff :=
  ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d,u.e+v.e,u.f+v.f⟩
def scale (s : ℤ) (v : Coeff) : Coeff := ⟨s*v.a,s*v.b,s*v.c,s*v.d,s*v.e,s*v.f⟩
def shift (v : Coeff) : Coeff :=
  ⟨-3*v.f,v.a-9*v.f,v.b-18*v.f,v.c-21*v.f,v.d-15*v.f,v.e-6*v.f⟩
def mul (u v : Coeff) : Coeff :=
  (v.scale u.a).add (shift <| (v.scale u.b).add (shift <| (v.scale u.c).add
    (shift <| (v.scale u.d).add (shift <| (v.scale u.e).add (shift <| v.scale u.f)))))
def pow (v : Coeff) : ℕ → Coeff
  | 0 => int 1
  | n+1 => (pow v n).mul v
@[simp] theorem value_int (a : ℤ) : (int a).value = a := by simp [value,int]
@[simp] theorem value_add (u v : Coeff) : (u.add v).value = u.value + v.value := by
  simp only [add,value,Int.cast_add]
  ring
@[simp] theorem value_scale (a : ℤ) (v : Coeff) : (v.scale a).value = a * v.value := by
  simp only [scale,value,Int.cast_mul]
  ring
@[simp] theorem value_shift (v : Coeff) : v.shift.value = uniformizer * v.value := by
  simp only [shift,value,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_sub]
  linear_combination -(v.f : O) * uniformizer_rel
@[simp] theorem value_mul (u v : Coeff) : (u.mul v).value = u.value * v.value := by
  unfold mul
  simp only [value_add,value_shift,value_scale]
  unfold value
  ring
@[simp] theorem value_pow (v : Coeff) (n : ℕ) : (v.pow n).value = v.value ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow,pow_succ,ih]
/-- Exact division by ζ₉ − 1 when 3 divides the constant coefficient. -/
def divPi (v : Coeff) : Coeff :=
  let q := v.a / 3
  ⟨v.b-9*q,v.c-18*q,v.d-21*q,v.e-15*q,v.f-6*q,-q⟩
private theorem value_divPi {v : Coeff} (h : 3 ∣ v.a) :
    uniformizer * v.divPi.value = v.value := by
  have hq : ((v.a : ℤ) : O) = 3 * ((v.a / 3 : ℤ) : O) := by
    exact_mod_cast (Int.mul_ediv_cancel' h).symm
  simp only [divPi,value,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_neg]
  linear_combination -((v.a / 3 : ℤ) : O) * uniformizer_rel - hq
def divTest : ℕ → Coeff → Bool
  | 0, _ => true
  | n+1, v => (v.a % 3 == 0) && divTest n v.divPi
theorem divTest_of_dvd {n : ℕ} {v : Coeff} (h : uniformizer ^ n ∣ v.value) :
    divTest n v = true := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have hd : uniformizer ∣ v.value := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans h
    have hn : uniformizer ∣ (v.a : O) := by
      unfold value at hd
      exact (dvd_add_left (dvd_mul_right _ _)).mp hd
    have ha := (uniformizer_dvd_int _).mp hn
    rw [← value_divPi ha,pow_succ'] at h
    simp only [divTest, Int.emod_eq_zero_of_dvd ha, beq_self_eq_true]
    exact ih ((mul_dvd_mul_iff_left uniformizer_prime.ne_zero).mp h)
end Coeff
end Submission.Lib.NinthCyclotomicDescent
