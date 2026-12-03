import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Submission.Obl.hs304_as_polyhedral_refinement

open Function

/-- Alexander--Spanier cochains, indexed by the number of arguments. -/
abbrev Cochain (X : Type*) (n : ℕ) := (Fin n → X) → ℚ

/-- The alternating deletion differential, including arity zero. -/
def cob {X : Type*} {n : ℕ} (c : Cochain X n) : Cochain X (n + 1) :=
  fun v => ∑ i : Fin (n + 1), (-1 : ℚ) ^ i.val * c (v ∘ i.succAbove)

theorem cob_cons {X : Type*} {n : ℕ} (c : Cochain X (n + 1))
    (x : X) (v : Fin (n + 1) → X) :
    cob c (Fin.cons x v) = c v - cob (fun w => c (Fin.cons x w)) v := by
  unfold cob
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul,
    Fin.val_succ, pow_succ, mul_neg_one, neg_mul, Fin.cons_comp_succ_succAbove,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 1

theorem cob_sub {X : Type*} {n : ℕ} (c e : Cochain X n) :
    cob (c - e) = cob c - cob e := by
  funext v
  simp [cob, mul_sub, Finset.sum_sub_distrib]

theorem cob_add {X : Type*} {n : ℕ} (c e : Cochain X n) :
    cob (c + e) = cob c + cob e := by
  funext v
  simp [cob, mul_add, Finset.sum_add_distrib]

theorem cob_pull {X Y : Type*} {n : ℕ} (f : X → Y) (c : Cochain Y n) :
    cob (fun v => c (f ∘ v)) = fun v => cob c (f ∘ v) := by
  rfl

/-- The cochain prism between two arbitrary functions. Continuity is not needed. -/
def prism {X Y : Type*} (f g : X → Y) :
    (n : ℕ) → Cochain Y (n + 1) → Cochain X n
  | 0, _, _ => 0
  | n + 1, c, v =>
    c (Fin.cons (f (v 0)) (g ∘ v)) -
      prism f g n (fun w => c (Fin.cons (f (v 0)) w)) (Fin.tail v)

theorem prism_cons {X Y : Type*} (f g : X → Y) (n : ℕ)
    (c : Cochain Y (n + 2)) (x : X) (v : Fin n → X) :
    prism f g (n + 1) c (Fin.cons x v) =
      c (Fin.cons (f x) (g ∘ Fin.cons x v)) -
        prism f g n (fun w => c (Fin.cons (f x) w)) v := by
  simp only [prism, Fin.cons_zero, Fin.tail_cons]

theorem prism_sub {X Y : Type*} (f g : X → Y) (n : ℕ)
    (c e : Cochain Y (n + 1)) :
    prism f g n (c - e) = prism f g n c - prism f g n e := by
  induction n with
  | zero => funext v; simp [prism]
  | succ n ih =>
    funext v
    simp only [prism, Pi.sub_apply]
    rw [show (fun w => c (Fin.cons (f (v 0)) w) - e (Fin.cons (f (v 0)) w)) =
      (fun w => c (Fin.cons (f (v 0)) w)) -
        (fun w => e (Fin.cons (f (v 0)) w)) from rfl, ih]
    simp only [Pi.sub_apply]
    ring

/-- The algebraic prism identity on the full, augmented cochain complex. -/
theorem cob_prism {X Y : Type*} (f g : X → Y) (n : ℕ)
    (c : Cochain Y (n + 1)) (v : Fin (n + 1) → X) :
    cob (prism f g n c) v + prism f g (n + 1) (cob c) v =
      c (g ∘ v) - c (f ∘ v) := by
  induction n with
  | zero =>
    have hf : Fin.cons (f (v 0)) (Fin.tail (g ∘ v)) = f ∘ v := by
      ext i
      have hi : i = 0 := by apply Fin.ext; omega
      subst i
      rfl
    simp [cob, prism, Fin.sum_univ_succ, hf, sub_eq_add_neg]
  | succ n ih =>
    obtain ⟨x, w, rfl⟩ := Fin.exists_cons v
    let e : Cochain Y (n + 1) := fun z => c (Fin.cons (f x) z)
    have hg : g ∘ Fin.cons x w = Fin.cons (g x) (g ∘ w) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have hf : f ∘ Fin.cons x w = Fin.cons (f x) (f ∘ w) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have h₁ : (fun z => prism f g (n + 1) c (Fin.cons x z)) =
        (fun z => e (Fin.cons (g x) (g ∘ z))) - prism f g n e := by
      funext z
      simp [prism_cons, e, Fin.comp_cons]
    have h₂ : (fun z => cob c (Fin.cons (f x) z)) = c - cob e := by
      funext z
      exact cob_cons c (f x) z
    rw [cob_cons, h₁, cob_sub]
    rw [prism_cons, h₂, prism_sub, cob_cons]
    change prism f g (n + 1) c w -
        (cob (fun z => e (Fin.cons (g x) (g ∘ z))) w - cob (prism f g n e) w) +
        (c (g ∘ Fin.cons x w) - cob e (g ∘ Fin.cons x w) -
          (prism f g (n + 1) c w - prism f g (n + 1) (cob e) w)) = _
    rw [hg, cob_cons]
    have hp := cob_pull g (fun z => e (Fin.cons (g x) z))
    rw [hp]
    have hi := ih e w
    rw [hf]
    change _ = c (Fin.cons (g x) (g ∘ w)) - e (f ∘ w)
    linarith

theorem prism_eq_zero_on {X Y : Type*} (f g : X → Y) (n : ℕ)
    (c : Cochain Y (n + 1)) (U : Set X) (V : Set Y)
    (hf : Set.MapsTo f U V) (hg : Set.MapsTo g U V)
    (hc : ∀ w, (∀ i, w i ∈ V) → c w = 0)
    (v : Fin n → X) (hv : ∀ i, v i ∈ U) : prism f g n c v = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hfirst : c (Fin.cons (f (v 0)) (g ∘ v)) = 0 := by
      apply hc
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hf (hv 0)
      · exact hg (hv j)
    have hrest : prism f g n (fun w => c (Fin.cons (f (v 0)) w)) (Fin.tail v) = 0 := by
      apply ih
      · intro w hw
        apply hc
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hf (hv 0)
        · exact hw j
      · intro i
        exact hv i.succ
    simp only [prism, hfirst, hrest, sub_self]

end Submission.Obl.hs304_as_polyhedral_refinement
