import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Contraction

namespace Submission.Obl.SphereFlow__PIC__null_mixed_sum

open Finset
open Submission.Obl.SphereFlow__PIC2__flat_extension_model

noncomputable def basis {n : ℕ} (a : Fin n) : Vec n := fun i => if i = a then 1 else 0

theorem contract_basis {n : ℕ} (R : Tensor n) (a b c d : Fin n) :
    contract R (basis a) (basis b) (basis c) (basis d) = R a b c d := by
  simp [contract, basis]

theorem dot_basis {n : ℕ} (a b : Fin n) :
    (∑ i, basis a i * basis b i) = if a = b then 1 else 0 := by
  simp [basis, eq_comm]

noncomputable def rotation {n : ℕ} (r : Fin 4 → Fin n) (q : Fin n)
    (a : Fin 4) (t : ℝ) : Fin 4 → Vec n := fun c =>
  if c = a then Real.cos t • basis (r c) + Real.sin t • basis q else basis (r c)

noncomputable def dot {n : ℕ} (x y : Vec n) : ℝ := ∑ i, x i * y i

theorem dot_add₁ {n : ℕ} (x y z : Vec n) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_add₂ {n : ℕ} (x y z : Vec n) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_smul₁ {n : ℕ} (a : ℝ) (x y : Vec n) : dot (a • x) y = a * dot x y := by
  simp [dot, mul_assoc, mul_sum]

theorem dot_smul₂ {n : ℕ} (a : ℝ) (x y : Vec n) : dot x (a • y) = a * dot x y := by
  simp [dot, mul_left_comm, mul_sum]

theorem rotation_ortho {n : ℕ} (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (q : Fin n) (hq : ∀ c, r c ≠ q) (a : Fin 4) (t : ℝ) :
    Ortho (rotation r q a t) := by
  intro c d
  change dot (rotation r q a t c) (rotation r q a t d) = _
  have hb (i j : Fin n) : dot (basis i) (basis j) = if i = j then 1 else 0 :=
    dot_basis i j
  by_cases hc : c = a <;> by_cases hd : d = a
  · subst c; subst d
    simp [rotation, dot_add₁, dot_add₂, dot_smul₁, dot_smul₂, hb, hq,
      Ne.symm (hq a), ← sq]
  · simp [rotation, hc, hd, dot_add₁, dot_smul₁, hb,
      hr.eq_iff, Ne.symm (hq d), Ne.symm hd]
  · simp [rotation, hc, hd, dot_add₂, dot_smul₂, hb, hr.eq_iff, hq]
  · simp [rotation, hc, hd, hb, hr.eq_iff]

@[simp] theorem rotation_zero {n : ℕ} (r : Fin 4 → Fin n) (q : Fin n)
    (a : Fin 4) : rotation r q a 0 = fun c => basis (r c) := by
  funext c i
  simp [rotation]

theorem rotation_hasDerivAt {n : ℕ} (r : Fin 4 → Fin n) (q : Fin n)
    (a c : Fin 4) (i : Fin n) :
    HasDerivAt (fun t => rotation r q a t c i) (if c = a then basis q i else 0) 0 := by
  by_cases hc : c = a
  · simpa [rotation, hc] using
      ((Real.hasDerivAt_cos 0).mul_const (basis (r c) i)).fun_add
        ((Real.hasDerivAt_sin 0).mul_const (basis q i))
  · simpa [rotation, hc] using hasDerivAt_const (0 : ℝ) (basis (r c) i)

theorem contract_hasDerivAt {n : ℕ} (R : Tensor n)
    (x y z w : ℝ → Vec n) (x' y' z' w' : Vec n) (t : ℝ)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (x' i) t)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (y' i) t)
    (hz : ∀ i, HasDerivAt (fun s => z s i) (z' i) t)
    (hw : ∀ i, HasDerivAt (fun s => w s i) (w' i) t) :
    HasDerivAt (fun s => contract R (x s) (y s) (z s) (w s))
      (contract R x' (y t) (z t) (w t) + contract R (x t) y' (z t) (w t) +
       contract R (x t) (y t) z' (w t) + contract R (x t) (y t) (z t) w') t := by
  unfold contract
  simp only [← sum_add_distrib]
  apply HasDerivAt.fun_sum; intro i _
  apply HasDerivAt.fun_sum; intro j _
  apply HasDerivAt.fun_sum; intro k _
  apply HasDerivAt.fun_sum; intro l _
  convert! ((((hx i).const_mul (R i j k l)).fun_mul (hy j)).fun_mul (hz k)).fun_mul (hw l) using 1
  ring

noncomputable def firstVariation {n : ℕ} (R : Tensor n) (e v : Fin 4 → Vec n) : ℝ :=
  (contract R (v 0) (e 2) (e 0) (e 2) + contract R (e 0) (v 2) (e 0) (e 2) +
   contract R (e 0) (e 2) (v 0) (e 2) + contract R (e 0) (e 2) (e 0) (v 2)) +
  (contract R (v 0) (e 3) (e 0) (e 3) + contract R (e 0) (v 3) (e 0) (e 3) +
   contract R (e 0) (e 3) (v 0) (e 3) + contract R (e 0) (e 3) (e 0) (v 3)) +
  (contract R (v 1) (e 2) (e 1) (e 2) + contract R (e 1) (v 2) (e 1) (e 2) +
   contract R (e 1) (e 2) (v 1) (e 2) + contract R (e 1) (e 2) (e 1) (v 2)) +
  (contract R (v 1) (e 3) (e 1) (e 3) + contract R (e 1) (v 3) (e 1) (e 3) +
   contract R (e 1) (e 3) (v 1) (e 3) + contract R (e 1) (e 3) (e 1) (v 3)) -
  2 * (contract R (v 0) (e 1) (e 2) (e 3) + contract R (e 0) (v 1) (e 2) (e 3) +
   contract R (e 0) (e 1) (v 2) (e 3) + contract R (e 0) (e 1) (e 2) (v 3))

theorem isotropic_hasDerivAt {n : ℕ} (R : Tensor n) (e : ℝ → Fin 4 → Vec n)
    (v : Fin 4 → Vec n) (t : ℝ)
    (he : ∀ c i, HasDerivAt (fun s => e s c i) (v c i) t) :
    HasDerivAt (fun s => isotropic R (e s)) (firstVariation R (e t) v) t := by
  have h (a b c d : Fin 4) := contract_hasDerivAt R
    (fun s => e s a) (fun s => e s b) (fun s => e s c) (fun s => e s d)
    (v a) (v b) (v c) (v d) t (he a) (he b) (he c) (he d)
  exact (((h 0 2 0 2).add (h 0 3 0 3)).add (h 1 2 1 2) |>.add (h 1 3 1 3)).sub
    ((h 0 1 2 3).const_mul 2)

theorem null_rotation_firstVariation {n : ℕ} (R : Tensor n) (hpic : PIC R)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hnull : isotropic R (fun c => basis (r c)) = 0)
    (q : Fin n) (hq : ∀ c, r c ≠ q) (a : Fin 4) :
    firstVariation R (fun c => basis (r c)) (fun c => if c = a then basis q else 0) = 0 := by
  have hd := isotropic_hasDerivAt R (rotation r q a)
    (fun c => if c = a then basis q else 0) 0 (by
      intro c i
      simpa only [ite_apply, Pi.zero_apply] using rotation_hasDerivAt r q a c i)
  have hm : IsLocalMin (fun t => isotropic R (rotation r q a t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [rotation_zero, hnull] using hpic _ (rotation_ortho r hr q hq a t)
  simpa only [rotation_zero] using hm.hasDerivAt_eq_zero hd

end Submission.Obl.SphereFlow__PIC__null_mixed_sum
