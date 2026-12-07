import Submission.Lib.LevelThirteenChartPairs
namespace Submission.Obl.Mazur__x13_affine_two_separation.Seed
open Polynomial Submission.Lib.LevelThirteenDescent Submission.Lib.LevelThirteenChartPairs
noncomputable section
variable {R : Type*} [CommRing R]
def backG (R : Type*) [CommRing R] : R[X] := X^4*(X+1)
def backH (R : Type*) [CommRing R] : R[X] := 1+X+X^3
abbrev Back (R : Type*) [CommRing R] := QuadraticAlgebra R[X] (backG R) (-backH R)
def Fits {a b : R[X]} (n : ℕ) (z : QuadraticAlgebra R[X] a b) : Prop :=
  z.re.natDegree ≤ n+3 ∧ z.im.natDegree ≤ n
theorem fits_some {a b : R[X]} (z : QuadraticAlgebra R[X] a b) : ∃ n, Fits n z :=
  ⟨max z.re.natDegree z.im.natDegree, by unfold Fits; omega⟩
theorem Fits.mono {a b : R[X]} {z : QuadraticAlgebra R[X] a b} {m n : ℕ}
    (he : Fits m z) (hmn : m ≤ n) : Fits n z := by unfold Fits at *; omega
private def flip {a b : R[X]} (a' b' : R[X]) (n : ℕ) (z : QuadraticAlgebra R[X] a b) :
    QuadraticAlgebra R[X] a' b' := ⟨reflect (n+3) z.re, reflect n z.im⟩
def toBack (n : ℕ) (z : Chart R) : Back R := flip _ _ n z
def toFront (n : ℕ) (z : Back R) : Chart R := flip _ _ n z
@[simp] theorem front_back (n : ℕ) (z : Chart R) : toFront n (toBack n z) = z := by
  apply QuadraticAlgebra.ext <;> simp [toFront,toBack,flip]
@[simp] theorem back_front (n : ℕ) (z : Back R) : toBack n (toFront n z) = z := by
  apply QuadraticAlgebra.ext <;> simp [toFront,toBack,flip]
private theorem fits_flip {a b a' b' : R[X]} {n : ℕ} {z : QuadraticAlgebra R[X] a b}
    (hz : Fits n z) : Fits n (flip a' b' n z) :=
  ⟨natDegree_reflect_le.trans (max_le le_rfl hz.1), natDegree_reflect_le.trans (max_le le_rfl hz.2)⟩
theorem fits_front {n : ℕ} {z : Back R} (hz : Fits n z) : Fits n (toFront n z) := fits_flip hz
theorem fits_back {n : ℕ} {z : Chart R} (hz : Fits n z) : Fits n (toBack n z) := fits_flip hz
lemma reflect_gPoly : reflect 6 (gPoly R) = backG R := by
  rw [gPoly, show (X:R[X])*(X+1) = X^2+X^1 by ring,reflect_add,reflect_monomial,
    reflect_monomial, revAt_le (by decide),revAt_le (by decide)]
  dsimp [backG]; ring
lemma reflect_hPoly : reflect 3 (-hPoly R) = -backH R := by
  rw [hPoly, show (X:R[X])^3+X^2+1 = X^3+X^2+X^0 by ring,reflect_neg,reflect_add,
    reflect_add,reflect_monomial, reflect_monomial, reflect_monomial,
    revAt_le (by decide),revAt_le (by decide),revAt_le (by decide)]
  simp [backH]
private lemma flip_mul {a b a' b' : R[X]} (ha : a.natDegree ≤ 6) (hb : b.natDegree ≤ 3)
    (ha' : reflect 6 a = a') (hb' : reflect 3 b = b') {m n : ℕ}
    {v w : QuadraticAlgebra R[X] a b} (hv : Fits m v) (hw : Fits n w) :
    flip a' b' (m+n+3) (v*w) = flip a' b' m v * flip a' b' n w := by
  have har : (a*v.im).natDegree ≤ 6+m := natDegree_mul_le.trans (Nat.add_le_add ha hv.2)
  have hbr : (b*v.im).natDegree ≤ 3+m := natDegree_mul_le.trans (Nat.add_le_add hb hv.2)
  apply QuadraticAlgebra.ext
  · change reflect (m+n+3+3) (v.re*w.re + a*v.im*w.im) = _
    rw [reflect_add,
      show m+n+3+3 = (m+3)+(n+3) by omega,reflect_mul _ _ hv.1 hw.1,
      show m+3+(n+3) = (6+m)+n by omega,reflect_mul _ _ har hw.2,
      reflect_mul _ _ ha hv.2,ha']; rfl
  · change reflect (m+n+3) (v.re*w.im+v.im*w.re+b*v.im*w.im) = _
    rw [reflect_add,reflect_add,show m+n+3 = (m+3)+n by omega,
      reflect_mul _ _ hv.1 hw.2,show m+3+n = m+(n+3) by omega,
      reflect_mul _ _ hv.2 hw.1, show m+(n+3) = 3+m+n by omega,
      reflect_mul _ _ hbr hw.2, reflect_mul _ _ hb hv.2,hb']; rfl
theorem front_mul {m n : ℕ} {v w : Back R} (hv : Fits m v) (hw : Fits n w) :
    toFront (m+n+3) (v*w) = toFront m v * toFront n w := by
  apply flip_mul _ _ _ _ hv hw
  · unfold backG; compute_degree; decide
  · rw [natDegree_neg]; unfold backH; compute_degree
  · rw [← reflect_gPoly,reflect_reflect]
  · rw [← reflect_hPoly,reflect_reflect]
theorem fits_mul {a b : R[X]} (ha : a.natDegree ≤ 6) (hb : b.natDegree ≤ 3)
    {m n : ℕ} {v w : QuadraticAlgebra R[X] a b} (hv : Fits m v) (hw : Fits n w) :
    Fits (m+n+3) (v*w) := by
  obtain ⟨vr,vi⟩ := hv
  obtain ⟨wr,wi⟩ := hw
  constructor
  · rw [QuadraticAlgebra.re_mul]
    apply (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) ?_)
    exact natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans (by omega))
  · rw [QuadraticAlgebra.im_mul]
    apply (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
        (natDegree_mul_le.trans (by omega)))
    · exact natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans (by omega))
private lemma reflect_pad {r : R[X]} {n : ℕ} (hr : r.natDegree ≤ n) (k : ℕ) :
    reflect (k+n) r = X^k * reflect n r := by
  simpa only [one_mul, reflect_one] using reflect_mul (1:R[X]) r (natDegree_one.le.trans (Nat.zero_le k)) hr
theorem front_pad {r : Back R} {n : ℕ} (hr : Fits n r) (k : ℕ) :
    toFront (k+n) r = algebraMap R[X] (Chart R) (X^k) * toFront n r := by
  apply QuadraticAlgebra.ext <;>
    simp only [toFront,flip,QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,zero_mul,mul_zero,add_zero,
      Nat.add_assoc,reflect_pad hr.1,reflect_pad hr.2]
def mapBack {S : Type*} [CommRing S] (f : R →+* S) : Back R →+* Back S where
  toFun u := ⟨u.re.map f, u.im.map f⟩
  map_zero' := by ext <;> simp
  map_one' := by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' u v := by ext <;> simp [Polynomial.map_add]
  map_mul' u v := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;>
      simp [backG, backH, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_neg,
        Polynomial.map_pow]
abbrev redA := mapChart (Int.castRingHom (ZMod 2))
abbrev redB := mapBack (Int.castRingHom (ZMod 2))
theorem redA_surjective : Function.Surjective redA := by
  intro z
  obtain ⟨a,ha⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod 2)) ZMod.intCast_surjective z.re
  obtain ⟨b,hb⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod 2)) ZMod.intCast_surjective z.im
  exact ⟨⟨a,b⟩, QuadraticAlgebra.ext ha hb⟩
theorem redB_surjective : Function.Surjective redB := by
  intro z
  obtain ⟨a,ha⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod 2)) ZMod.intCast_surjective z.re
  obtain ⟨b,hb⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod 2)) ZMod.intCast_surjective z.im
  exact ⟨⟨a,b⟩, QuadraticAlgebra.ext ha hb⟩
theorem red_front (n : ℕ) (z : Back ℤ) : redA (toFront n z) = toFront n (redB z) := by
  apply QuadraticAlgebra.ext <;> exact (reflect_map _ _ _).symm
theorem red_back (n : ℕ) (z : Chart ℤ) : redB (toBack n z) = toBack n (redA z) := by
  apply QuadraticAlgebra.ext <;> exact (reflect_map _ _ _).symm
theorem fits_redA {n : ℕ} {u : Chart ℤ} (hu : Fits n u) : Fits n (redA u) :=
  ⟨natDegree_map_le.trans hu.1,natDegree_map_le.trans hu.2⟩
theorem fits_redB {n : ℕ} {u : Back ℤ} (hu : Fits n u) : Fits n (redB u) :=
  ⟨natDegree_map_le.trans hu.1,natDegree_map_le.trans hu.2⟩
def frontIdeal (I : Ideal AffineRing) : Ideal (Chart ℤ) := Ideal.comap toAffine I
def backIdeal (I : Ideal AffineRing) : Ideal (Back ℤ) where
  carrier := {z | ∃ n, Fits n z ∧ toFront n z ∈ frontIdeal I}
  zero_mem' := ⟨0,by simp [Fits], by simp [toFront,flip]⟩
  add_mem' := by
    rintro u v ⟨m,hm,hu⟩ ⟨n,hn,hv⟩
    have e : toFront (m+n) (u+v) = toFront (m+n) u + toFront (m+n) v := by
      apply QuadraticAlgebra.ext <;> simp [toFront,flip]
    refine ⟨m+n,⟨(natDegree_add_le _ _).trans (max_le (hm.1.trans (by omega)) (hn.1.trans (by omega))),
      (natDegree_add_le _ _).trans (max_le (hm.2.trans (by omega)) (hn.2.trans (by omega)))⟩,?_⟩
    rw [e,front_pad hn,add_comm m n,front_pad hm]
    exact (frontIdeal I).add_mem ((frontIdeal I).mul_mem_left _ hu) ((frontIdeal I).mul_mem_left _ hv)
  smul_mem' := by
    rintro u v ⟨n,hn,hv⟩
    obtain ⟨m,hm⟩ := fits_some u
    refine ⟨m+n+3,fits_mul (a := backG ℤ) (by unfold backG; compute_degree; decide)
      (by rw [natDegree_neg]; unfold backH; compute_degree) hm hn,?_⟩
    change toFront _ (u*v) ∈ _
    rw [front_mul hm hn]
    exact (frontIdeal I).mul_mem_left _ hv
end
end Submission.Obl.Mazur__x13_affine_two_separation.Seed
