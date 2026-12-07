import Submission.Lib.NinthCyclotomicDescent.LocalArithmetic
namespace Submission.Lib.NinthCyclotomicDescent
/-- The plane cubic attached to the class of the ordinate on y(y+3x+b)=x³. -/
def hesse {R : Type*} [CommRing R] (b A x y w : R) : R :=
  y^3 - A^2*x^3 - 3*A*x*y*w - b*A*w^3
def chart {R S : Type*} (i : Fin 3) (o u v : R) (f : R → R → R → S) : S :=
  if i = 0 then f o u v else if i = 1 then f u o v else f u v o
namespace Coeff
def hesseCoeffs (b : ℤ) (A x y w : Coeff) : Coeff :=
  ((y.pow 3).add (((A.pow 2).mul (x.pow 3)).scale (-1))).add
    (((((A.mul x).mul y).mul w).scale (-3)).add ((A.mul (w.pow 3)).scale (-b)))
theorem value_hesse (b : ℤ) (A x y w : Coeff) :
    (hesseCoeffs b A x y w).value = hesse (b : O) A.value x.value y.value w.value := by
  simp [hesseCoeffs,hesse]
  ring
def precision (k : ℕ) : ℕ := min (3*k) (6+k)
def digits (p u : Coeff) : List Coeff := [u, u.add p, u.add (p.scale 2)]
/-- Search two coordinates one residue digit at a time. After k digits the
cubic terms are determined to precision min(3k,6+k), since 3 has valuation 6. -/
def liftTest (b : ℤ) (A : Coeff) (i : Fin 3) (k : ℕ) (p u v : Coeff) : ℕ → Bool
  | 0 => true
  | n+1 => (digits p u).any fun x => (digits p v).any fun y =>
      divTest (precision (k+1)) (chart i (int 1) x y (hesseCoeffs b A)) &&
      liftTest b A i (k+1) p.shift x y n
def zCoeffs : Coeff := ⟨1,1,0,0,0,0⟩
def rCoeffs : Coeff := zCoeffs.add (zCoeffs.pow 8)
def sCoeffs : Coeff := (zCoeffs.pow 2).add (zCoeffs.pow 7)
def unitCoeffs (i j k : Fin 3) : Coeff :=
  ((zCoeffs.pow i.val).mul (rCoeffs.pow j.val)).mul (sCoeffs.pow k.val)
theorem value_unitCoeffs (i j k : Fin 3) : (unitCoeffs i j k).value =
    zetaInt^i.val * rUnit^j.val * sUnit^k.val := by
  have hz : zCoeffs.value = zetaInt := by simp [zCoeffs,value,uniformizer]
  simp [unitCoeffs,rCoeffs,sCoeffs,hz,rUnit,sUnit]
set_option maxHeartbeats 4000000 in
theorem minus_two_test : ∀ i j k c : Fin 3,
    (i = 0 ∧ j = 0 ∧ k = 0) ∨
    liftTest (-2) (unitCoeffs i j k) c 0 (int 1) (int 0) (int 0) 5 = false := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem three_test : ∀ i j k c : Fin 3,
    (i = 0 ∧ (j.val+k.val)%3 = 0) ∨
    liftTest 3 (unitCoeffs i j k) c 0 (int 1) (int 0) (int 0) 5 = false := by
  decide +kernel
private theorem cube_diff {k : ℕ} {u v : O} (h : uniformizer^k ∣ u-v) :
    uniformizer^(precision k) ∣ u^3-v^3 := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := three_associated.symm.dvd
  rw [sub_eq_iff_eq_add.mp hd]
  have heq : (uniformizer^k*d+v)^3 - v^3 =
      uniformizer^(3*k)*d^3 + uniformizer^(6+k)*(e*d*v*(uniformizer^k*d+v)) := by
    rw [show 3*k=k*3 by omega,pow_mul,pow_add]
    linear_combination d*v*uniformizer^k*(uniformizer^k*d+v)*he
  rw [heq]
  exact dvd_add ((pow_dvd_pow _ (Nat.min_le_left ..)).trans (dvd_mul_right _ _))
    ((pow_dvd_pow _ (Nat.min_le_right ..)).trans (dvd_mul_right _ _))
theorem hesse_congr {k : ℕ} (b A : O) {x x' y y' w w' : O}
    (hx : uniformizer^k ∣ x-x') (hy : uniformizer^k ∣ y-y')
    (hw : uniformizer^k ∣ w-w') :
    uniformizer^(precision k) ∣ hesse b A x y w - hesse b A x' y' w' := by
  have hprod : uniformizer^k ∣ x*y*w - x'*y'*w' := by
    rw [show x*y*w - x'*y'*w' = (x-x')*(y*w) + (y-y')*(x'*w) + (w-w')*(x'*y') by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _))
      (dvd_mul_of_dvd_left hw _)
  have ht : uniformizer^(precision k) ∣ 3*(x*y*w-x'*y'*w') :=
    (pow_dvd_pow _ (Nat.min_le_right ..)).trans
      (pow_add uniformizer 6 k ▸ mul_dvd_mul three_associated.symm.dvd hprod)
  rw [show hesse b A x y w - hesse b A x' y' w' = (y^3-y'^3) - A^2*(x^3-x'^3) -
    A*(3*(x*y*w-x'*y'*w')) - (b*A)*(w^3-w'^3) by unfold hesse; ring]
  exact dvd_sub (dvd_sub (dvd_sub (cube_diff hy) (dvd_mul_of_dvd_right (cube_diff hx) _))
    (dvd_mul_of_dvd_right ht _)) (dvd_mul_of_dvd_right (cube_diff hw) _)
private theorem digit_step {k : ℕ} {p u : Coeff} (hp : p.value = uniformizer^k)
    {a : O} (ha : uniformizer^k ∣ a-u.value) :
    ∃ x ∈ digits p u, uniformizer^(k+1) ∣ a-x.value := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨i,m,hm⟩ := residue_digit d
  refine ⟨u.add (p.scale i.val), ?_,m,?_⟩
  · fin_cases i <;> simp [digits,scale,add]
  · simp only [value_add,value_scale,hp,Int.cast_natCast,pow_succ]
    linear_combination hd + uniformizer^k * hm
theorem liftTest_complete (b : ℤ) (A : Coeff) (c : Fin 3) {a d : O} {k n : ℕ}
    (h : uniformizer^(precision (k+n)) ∣ chart c 1 a d (hesse b A.value))
    {p u v : Coeff} (hp : p.value = uniformizer^k)
    (hu : uniformizer^k ∣ a-u.value) (hv : uniformizer^k ∣ d-v.value) :
    liftTest b A c k p u v n = true := by
  induction n generalizing k p u v with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x,hx,hdx⟩ := digit_step hp hu
    obtain ⟨y,hy,hdy⟩ := digit_step hp hv
    simp only [liftTest,List.any_eq_true,Bool.and_eq_true]
    refine ⟨x,hx,y,hy,divTest_of_dvd ?_,ih (k := k+1) (p := p.shift)
      (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
      (by simp [hp,pow_succ,mul_comm]) hdx hdy⟩
    have hl : precision (k+1) ≤ precision (k+(n+1)) := by unfold precision; omega
    have ha := (pow_dvd_pow uniformizer hl).trans h
    have hcong : uniformizer^(precision (k+1)) ∣ chart c 1 a d (hesse b A.value) -
        (chart c (int 1) x y (hesseCoeffs b A)).value := by
      unfold chart
      split <;> (try split) <;> simp only [value_hesse,value_int,Int.cast_one] <;>
        apply hesse_congr <;> first | assumption | simp
    exact (dvd_sub_right ha).mp hcong
end Coeff
end Submission.Lib.NinthCyclotomicDescent
