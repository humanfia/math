import Mathlib
namespace Submission.Obl.Mazur__geometric_seven_torsion_card
namespace Periodic
open Polynomial
noncomputable section
section homogeneous
variable {R : Type*} [CommRing R]
def form (a b u v : R) := u*v*(u^2+a*u*v+b*v^2)
def top (b u v : R) := (u^2-b*v^2)^2
def bot (a b u v : R) := 4*form a b u v
private def jac (a b u v : R) :=
  4*(u^2-b*v^2)*(u^4+2*a*u^3*v+6*b*u^2*v^2+2*a*b*u*v^3+b^2*v^4)
private theorem invariant (a b u v : R) :
    jac a b u v ^2 * form a b u v = 4*form a b (top b u v) (bot a b u v) := by
  dsimp [jac,form,top,bot]
  ring
end homogeneous
variable {F : Type*} [Field F] [CharZero F] (a b : F)
/-- Homogeneous coordinates of the x-map of multiplication by 2^n. -/
def iter : ℕ → F[X] × F[X]
  | 0 => (X,1)
  | n+1 =>
    let (u,v) := iter n
    (top (C b) u v,bot (C a) (C b) u v)
omit [CharZero F] in
theorem iter_succ (n : ℕ) : iter a b (n+1) =
    (top (C b) (iter a b n).1 (iter a b n).2,bot (C a) (C b) (iter a b n).1 (iter a b n).2) := rfl
private def wronskian (u v : F[X]) := derivative u*v-u*derivative v
omit [CharZero F] in
private theorem chain (u v : F[X]) :
    wronskian (top (C b) u v) (bot (C a) (C b) u v) =
      jac (C a) (C b) u v * wronskian u v := by
  unfold wronskian top bot form jac
  simp only [derivative_mul,derivative_add,derivative_sub,derivative_C,derivative_ofNat,derivative_pow,
    Nat.cast_ofNat,map_ofNat]
  ring
omit [CharZero F] in
private theorem iter_invariant (n : ℕ) :
    wronskian (iter a b n).1 (iter a b n).2 ^ 2 * form (C a) (C b) X 1 =
      4^n * form (C a) (C b) (iter a b n).1 (iter a b n).2 := by
  induction n with
  | zero => simp [iter,wronskian]
  | succ n ih =>
    rw [iter_succ]
    dsimp only
    rw [chain,mul_pow,mul_assoc,ih,pow_succ (4 : F[X]) n]
    linear_combination (4:F[X])^n * invariant (C a) (C b) (iter a b n).1 (iter a b n).2
theorem no_base_point (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) {u v : F} (h : u ≠ 0 ∨ v ≠ 0) :
    top b u v ≠ 0 ∨ bot a b u v ≠ 0 := by
  by_contra! hf
  have ht : u^2=b*v^2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hf.1)
  have hv : v ≠ 0 := fun hv => (h.resolve_right (not_not_intro hv))
    (sq_eq_zero_iff.mp (by simpa [hv] using ht))
  have hu : u ≠ 0 := fun hu => (mul_ne_zero hb (pow_ne_zero 2 hv)) (by simpa [hu,eq_comm] using ht)
  have hs : u^2+a*u*v+b*v^2 = 0 := by simpa [bot,form,hu,hv] using hf.2
  have hlin : a*u = -2*b*v := by
    apply mul_right_cancel₀ hv
    linear_combination hs-ht
  have hsq := congrArg (fun t : F ↦ t^2) hlin
  change (a*u)^2 = (-2*b*v)^2 at hsq
  rw [mul_pow,ht] at hsq
  apply (mul_ne_zero (mul_ne_zero hb (pow_ne_zero 2 hv)) hd)
  linear_combination hsq
private theorem iter_nonzero (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (x : F) (n : ℕ) :
    (iter a b n).1.eval x ≠ 0 ∨ (iter a b n).2.eval x ≠ 0 := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter_succ]
    simpa [top,bot,form] using no_base_point a b hb hd ih
omit [CharZero F] in
private theorem nonzero_predecessor (x : F) (n : ℕ) (hn : (iter a b (n+1)).2.eval x ≠ 0) :
    (iter a b n).2.eval x ≠ 0 := by
  rw [iter_succ] at hn
  intro hz
  simp [bot,form,hz] at hn
def fixed (n : ℕ) := (iter a b n).1-X*(iter a b n).2
theorem regular_root (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) {x : F} (hx : (fixed a b 3).eval x = 0) :
    (iter a b 3).2.eval x ≠ 0 ∧ form a b x 1 ≠ 0 ∧ (fixed a b 3).derivative.eval x ≠ 0 := by
  let U := (iter a b 3).1
  let V := (iter a b 3).2
  have h : U.eval x = x*V.eval x := sub_eq_zero.mp (by simpa [fixed,U,V] using hx)
  have hv : V.eval x ≠ 0 := by
    intro hz
    exact (iter_nonzero a b hb hd x 3).elim (fun h' => h' (by simpa [hz] using h)) (fun h' => h' hz)
  have h1 := nonzero_predecessor a b x 1 (nonzero_predecessor a b x 2 hv)
  have hf : form a b x 1 ≠ 0 := by
    intro hh
    have hh' : x*(x^2+a*x+b)=0 := by simpa [form] using hh
    simp [iter,bot,form,hh'] at h1
  refine ⟨hv,hf,?_⟩
  intro he
  have hh : U.derivative.eval x = V.eval x+x*V.derivative.eval x := by
    apply sub_eq_zero.mp
    simpa [fixed,derivative_mul,U,V] using he
  have hW : (wronskian U V).eval x = (V.eval x)^2 := by simp [wronskian,h,hh]; ring
  have hi := congrArg (eval x) (iter_invariant a b 3)
  change (eval x) (wronskian U V ^ 2 * form (C a) (C b) X 1) =
    (eval x) (4^3*form (C a) (C b) U V) at hi
  simp only [eval_mul,eval_pow,eval_ofNat,hW,form,eval_C,eval_X,eval_one,eval_add,h] at hi
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (63:F)≠0) (pow_ne_zero 4 hv)) hf) (by
    unfold form
    linear_combination -hi)
private structure Lead (f : F[X]) (n : ℕ) (c : F) : Prop where
  bound : f.natDegree ≤ n
  coeff : f.coeff n = c
section coefficients
omit [CharZero F]
variable {p q : F[X]} {n m : ℕ} {c d : F}
private theorem Lead.raise (h : Lead p n c) (hm : n < m) : Lead p m 0 :=
  ⟨h.bound.trans hm.le,coeff_eq_zero_of_natDegree_lt (h.bound.trans_lt hm)⟩
private theorem Lead.mul (hp : Lead p n c) (hq : Lead q m d) : Lead (p*q) (n+m) (c*d) :=
  ⟨natDegree_mul_le_of_le hp.bound hq.bound,by rw [coeff_mul_add_eq_of_natDegree_le hp.bound hq.bound,hp.coeff,hq.coeff]⟩
private theorem Lead.pow (hp : Lead p n c) (k : ℕ) : Lead (p^k) (k*n) (c^k) :=
  ⟨natDegree_pow_le_of_le k hp.bound,by rw [coeff_pow_of_natDegree_le hp.bound,hp.coeff]⟩
private theorem Lead.add (hp : Lead p n c) (hq : Lead q n d) : Lead (p+q) n (c+d) :=
  ⟨by simpa using natDegree_add_le_of_le hp.bound hq.bound,by rw [coeff_add,hp.coeff,hq.coeff]⟩
private theorem Lead.sub (hp : Lead p n c) (hq : Lead q n d) : Lead (p-q) n (c-d) :=
  ⟨by simpa using natDegree_sub_le_of_le hp.bound hq.bound,by rw [coeff_sub,hp.coeff,hq.coeff]⟩
private theorem const_lead (c : F) : Lead (C c) 0 c := ⟨by simp,by simp⟩
private theorem step_lead (hu : Lead p (n+1) 1) (hv : Lead q n c) :
    Lead (top (C b) p q) (4*(n+1)) 1 ∧ Lead (bot (C a) (C b) p q) (4*n+3) (4*c) := by
  have hp := hu.pow 2
  have hb := ((const_lead b).mul (hv.pow 2)).raise (show 0+2*n < 2*(n+1) by omega)
  have ha := (((const_lead a).mul hu).mul hv).raise (show 0+(n+1)+n<2*(n+1) by omega)
  constructor
  · simpa [top, ← Nat.mul_assoc] using (hp.sub hb).pow 2
  · have h4 : Lead (4:F[X]) 0 4 := by simpa only [map_ofNat] using const_lead (4:F)
    have h' := h4.mul ((hu.mul hv).mul ((hp.add ha).add hb))
    convert h' using 1 <;> first | rfl | omega | ring
end coefficients
theorem degree_fixed : (fixed a b 3).natDegree = 64 := by
  have hX : Lead (X : F[X]) 1 1 := ⟨by simp,by simp⟩
  have hO : Lead (1 : F[X]) 0 1 := ⟨by simp,by simp⟩
  have h1 := step_lead a b (n := 0) hX hO
  change Lead (iter a b 1).1 4 1 ∧ Lead (iter a b 1).2 3 (4*1) at h1
  have h2 := step_lead a b (n := 3) h1.1 h1.2
  change Lead (iter a b 2).1 16 1 ∧ Lead (iter a b 2).2 15 (4*(4*1)) at h2
  have h3 := step_lead a b (n := 15) h2.1 h2.2
  change Lead (iter a b 3).1 64 1 ∧ Lead (iter a b 3).2 63 (4*(4*(4*1))) at h3
  have hh := h3.1.sub (hX.mul h3.2)
  exact natDegree_eq_of_le_of_coeff_ne_zero hh.bound (by unfold fixed; rw [hh.coeff]; norm_num)
theorem roots_card [IsAlgClosed F] [DecidableEq F] (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    (fixed a b 3).roots.toFinset.card = 64 := by
  have hsep : (fixed a b 3).Separable := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F _ _).mpr
    intro x
    simp only [aeval_def,Algebra.algebraMap_self,eval₂_id]
    by_cases h : (fixed a b 3).eval x = 0
    · exact Or.inr (regular_root a b hb hd h).2.2
    · exact Or.inl h
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), ← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  exact degree_fixed a b
end
end Periodic
end Submission.Obl.Mazur__geometric_seven_torsion_card
