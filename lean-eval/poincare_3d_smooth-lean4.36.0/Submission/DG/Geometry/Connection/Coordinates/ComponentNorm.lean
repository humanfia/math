-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/Coordinates/CovariantDerivativeLinear.lean, DifferentialGeometry/Geometry/Connection/Coordinates/CovariantDerivativeContraction.lean, DifferentialGeometry/Geometry/Connection/Coordinates/ComponentNorm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.Coordinates.CovariantDerivativeComponents

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/Coordinates/CovariantDerivativeLinear.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped BigOperators

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [DecidableEq Idx] in
theorem covDerivStepComp_add {r : ℕ}
    (extA extB : (Fin r → Idx) → Idx → Real)
    (chr : Idx → Idx → Idx → Real)
    (A B : (Fin r → Idx) → Real) (n : Fin (r + 1) → Idx) :
    covDerivStepComp (fun m d => extA m d + extB m d) chr
        (fun k => A k + B k) n =
      covDerivStepComp extA chr A n + covDerivStepComp extB chr B n := by
  classical
  unfold covDerivStepComp
  have hsum :
      (∑ s : Fin r, ∑ p : Idx,
          chr (n 0) (Fin.tail n s) p *
            (A (Function.update (Fin.tail n) s p) + B (Function.update (Fin.tail n) s p))) =
        (∑ s : Fin r, ∑ p : Idx,
            chr (n 0) (Fin.tail n s) p * A (Function.update (Fin.tail n) s p)) +
          (∑ s : Fin r, ∑ p : Idx,
            chr (n 0) (Fin.tail n s) p * B (Function.update (Fin.tail n) s p)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hsum]
  ring

omit [DecidableEq Idx] in
theorem covDerivStepComp_smul {r : ℕ} (c : Real)
    (ext : (Fin r → Idx) → Idx → Real)
    (chr : Idx → Idx → Idx → Real)
    (A : (Fin r → Idx) → Real) (n : Fin (r + 1) → Idx) :
    covDerivStepComp (fun m d => c * ext m d) chr (fun k => c * A k) n =
      c * covDerivStepComp ext chr A n := by
  classical
  unfold covDerivStepComp
  have hsum :
      (∑ s : Fin r, ∑ p : Idx,
          chr (n 0) (Fin.tail n s) p * (c * A (Function.update (Fin.tail n) s p))) =
        c * ∑ s : Fin r, ∑ p : Idx,
          chr (n 0) (Fin.tail n s) p * A (Function.update (Fin.tail n) s p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hsum]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Coordinates/CovariantDerivativeLinear.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Coordinates/CovariantDerivativeContraction.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped BigOperators

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def contrTail {p q : ℕ}
    (A : (Fin (p + 1) → Idx) → Real) (B : (Fin (q + 1) → Idx) → Real) :
    (Fin (p + q) → Idx) → Real :=
  fun idx =>
    ∑ c : Idx,
      A (Fin.snoc (fun i : Fin p => idx (Fin.castAdd q i)) c) *
        B (Fin.snoc (fun j : Fin q => idx (Fin.natAdd p j)) c)

omit [DecidableEq Idx] in
@[simp] theorem contrTail_apply {p q : ℕ}
    (A : (Fin (p + 1) → Idx) → Real) (B : (Fin (q + 1) → Idx) → Real)
    (idx : Fin (p + q) → Idx) :
    contrTail A B idx =
      ∑ c : Idx,
        A (Fin.snoc (fun i : Fin p => idx (Fin.castAdd q i)) c) *
          B (Fin.snoc (fun j : Fin q => idx (Fin.natAdd p j)) c) := rfl

omit [Fintype Idx] [DecidableEq Idx] in
private theorem castAdd_append {p q : ℕ} (aPart : Fin p → Idx) (bPart : Fin q → Idx)
    (i : Fin p) : (Fin.append aPart bPart) (Fin.castAdd q i) = aPart i := by
  simp [Fin.append_left]

omit [Fintype Idx] [DecidableEq Idx] in
private theorem natAdd_append {p q : ℕ} (aPart : Fin p → Idx) (bPart : Fin q → Idx)
    (j : Fin q) : (Fin.append aPart bPart) (Fin.natAdd p j) = bPart j := by
  simp [Fin.append_right]

private theorem castAdd_ne_natAdd {p q : ℕ} (i : Fin p) (j : Fin q) :
    Fin.castAdd q i ≠ Fin.natAdd p j := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_castAdd, Fin.val_natAdd] at hv
  have := i.isLt
  omega

omit [Fintype Idx] [DecidableEq Idx] in
private theorem update_append_castAdd {p q : ℕ} (aPart : Fin p → Idx) (bPart : Fin q → Idx)
    (i : Fin p) (v : Idx) :
    Function.update (Fin.append aPart bPart) (Fin.castAdd q i) v =
      Fin.append (Function.update aPart i v) bPart := by
  funext k
  refine Fin.addCases (fun i' => ?_) (fun j' => ?_) k
  · rw [Fin.append_left]
    rcases eq_or_ne i' i with rfl | h
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun he => h (Fin.castAdd_injective _ _ he)),
        Fin.append_left, Function.update_of_ne h]
  · rw [Fin.append_right, Function.update_of_ne (castAdd_ne_natAdd i j').symm, Fin.append_right]

omit [Fintype Idx] [DecidableEq Idx] in
private theorem update_append_natAdd {p q : ℕ} (aPart : Fin p → Idx) (bPart : Fin q → Idx)
    (j : Fin q) (v : Idx) :
    Function.update (Fin.append aPart bPart) (Fin.natAdd p j) v =
      Fin.append aPart (Function.update bPart j v) := by
  funext k
  refine Fin.addCases (fun i' => ?_) (fun j' => ?_) k
  · rw [Fin.append_left, Function.update_of_ne (castAdd_ne_natAdd i' j), Fin.append_left]
  · rw [Fin.append_right]
    rcases eq_or_ne j' j with rfl | h
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun he => h (Fin.natAdd_injective _ _ he)),
        Fin.append_right, Function.update_of_ne h]

omit [Fintype Idx] [DecidableEq Idx] in
private theorem snoc_cons_zero {p : ℕ} (d : Idx) (Y : Fin p → Idx) (c : Idx) :
    (Fin.snoc (Fin.cons d Y : Fin (p + 1) → Idx) c : Fin (p + 2) → Idx) 0 = d := by
  rw [show (0 : Fin (p + 2)) = Fin.castSucc 0 from by simp, Fin.snoc_castSucc, Fin.cons_zero]

omit [Fintype Idx] [DecidableEq Idx] in
private theorem tail_snoc_cons {p : ℕ} (d : Idx) (Y : Fin p → Idx) (c : Idx) :
    Fin.tail (Fin.snoc (Fin.cons d Y : Fin (p + 1) → Idx) c : Fin (p + 2) → Idx) =
      (Fin.snoc Y c : Fin (p + 1) → Idx) := by
  funext i
  change (Fin.snoc (Fin.cons d Y : Fin (p + 1) → Idx) c : Fin (p + 2) → Idx) i.succ =
    (Fin.snoc Y c : Fin (p + 1) → Idx) i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]

omit [Fintype Idx] [DecidableEq Idx] in
private theorem update_snoc_last {p : ℕ} (Y : Fin p → Idx) (c a : Idx) :
    Function.update (Fin.snoc Y c : Fin (p + 1) → Idx) (Fin.last p) a =
      (Fin.snoc Y a : Fin (p + 1) → Idx) := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Function.update_self, Fin.snoc_last]

omit [Fintype Idx] [DecidableEq Idx] in
private theorem update_snoc_castSucc {p : ℕ} (Y : Fin p → Idx) (c a : Idx) (j : Fin p) :
    Function.update (Fin.snoc Y c : Fin (p + 1) → Idx) (Fin.castSucc j) a =
      (Fin.snoc (Function.update Y j a) c : Fin (p + 1) → Idx) := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
  · rw [Fin.snoc_castSucc]
    rcases eq_or_ne k j with rfl | hkj
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h => hkj (Fin.castSucc_injective _ h)),
        Function.update_of_ne hkj, Fin.snoc_castSucc]
  · rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne', Fin.snoc_last, Fin.snoc_last]

def covDerivStepCompU {p : ℕ}
    (ext : (Fin (p + 1) → Idx) → Idx → Real)
    (chr : Idx → Idx → Idx → Real)
    (A : (Fin (p + 1) → Idx) → Real) : (Fin (p + 2) → Idx) → Real :=
  fun n =>
    ext (Fin.tail n) (n 0) -
      (∑ j : Fin p, ∑ a : Idx,
        chr (n 0) (Fin.tail n (Fin.castSucc j)) a *
          A (Function.update (Fin.tail n) (Fin.castSucc j) a)) +
      (∑ a : Idx,
        chr (n 0) a (Fin.tail n (Fin.last p)) *
          A (Function.update (Fin.tail n) (Fin.last p) a))

omit [DecidableEq Idx] in
theorem contrTail_contracted_cancel {p q : ℕ}
    (chr : Idx → Idx → Idx → Real) (d : Idx)
    (A : (Fin (p + 1) → Idx) → Real) (B : (Fin (q + 1) → Idx) → Real)
    (aPart : Fin p → Idx) (bPart : Fin q → Idx) :
    (∑ c : Idx, (∑ a : Idx, chr d a c * A (Fin.snoc aPart a)) * B (Fin.snoc bPart c)) =
      ∑ c : Idx, A (Fin.snoc aPart c) *
        (∑ e : Idx, chr d c e * B (Fin.snoc bPart e)) := by
  classical
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

omit [DecidableEq Idx] in
theorem covDerivStepCompU_contrTail_leibniz {p q : ℕ}
    (extA : (Fin (p + 1) → Idx) → Idx → Real)
    (extB : (Fin (q + 1) → Idx) → Idx → Real)
    (ext : (Fin (p + q) → Idx) → Idx → Real)
    (chr : Idx → Idx → Idx → Real)
    (A : (Fin (p + 1) → Idx) → Real) (B : (Fin (q + 1) → Idx) → Real)
    (hext : ∀ (idx : Fin (p + q) → Idx) (d : Idx),
      ext idx d =
        ∑ c : Idx,
          (extA (Fin.snoc (fun i : Fin p => idx (Fin.castAdd q i)) c) d *
              B (Fin.snoc (fun j : Fin q => idx (Fin.natAdd p j)) c) +
            A (Fin.snoc (fun i : Fin p => idx (Fin.castAdd q i)) c) *
              extB (Fin.snoc (fun j : Fin q => idx (Fin.natAdd p j)) c) d))
    (d : Idx) (aPart : Fin p → Idx) (bPart : Fin q → Idx) :
    covDerivStepComp ext chr (contrTail A B) (Fin.cons d (Fin.append aPart bPart)) =
      contrTail (covDerivStepCompU extA chr A) B
          (Fin.append (Fin.cons d aPart) bPart) +
        contrTail A (covDerivStepComp extB chr B)
          (Fin.append aPart (Fin.cons d bPart)) := by
  classical
  simp only [covDerivStepComp, covDerivStepCompU, contrTail, Fin.tail_cons, Fin.cons_zero,
    castAdd_append, natAdd_append, snoc_cons_zero, tail_snoc_cons,
    Fin.snoc_castSucc, Fin.snoc_last, update_snoc_castSucc, update_snoc_last]
  rw [hext]
  simp only [castAdd_append, natAdd_append]
  rw [Fin.sum_univ_add]
  simp only [castAdd_append, natAdd_append, update_append_castAdd, update_append_natAdd,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, update_snoc_castSucc, update_snoc_last]
  have hA :
      (∑ x : Fin p, ∑ x_1 : Idx, chr d (aPart x) x_1 *
          ∑ x_2 : Idx, A (Fin.snoc (Function.update aPart x x_1) x_2) * B (Fin.snoc bPart x_2)) =
        ∑ x : Idx, (∑ x_1 : Fin p, ∑ x_2 : Idx, chr d (aPart x_1) x_2 *
            A (Fin.snoc (Function.update aPart x_1 x_2) x)) * B (Fin.snoc bPart x) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm (f := fun x_1 x_2 =>
      chr d (aPart x) x_1 * (A (Fin.snoc (Function.update aPart x x_1) x_2) * B
        (Fin.snoc bPart x_2))),
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun xs _ =>
      Finset.sum_congr rfl fun x1 _ => by ring
  have hB :
      (∑ x : Fin q, ∑ x_1 : Idx, chr d (bPart x) x_1 *
          ∑ x_2 : Idx, A (Fin.snoc aPart x_2) * B (Fin.snoc (Function.update bPart x x_1) x_2)) =
        ∑ x : Idx, A (Fin.snoc aPart x) *
          ∑ x_1 : Fin q, ∑ x_2 : Idx, chr d (bPart x_1) x_2 *
            B (Fin.snoc (Function.update bPart x_1 x_2) x) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm (f := fun x_1 x_2 =>
      chr d (bPart x) x_1 * (A (Fin.snoc aPart x_2) * B
        (Fin.snoc (Function.update bPart x x_1) x_2))),
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun xs _ =>
      Finset.sum_congr rfl fun x1 _ => by ring
  have hcancel := contrTail_contracted_cancel (Idx := Idx) chr d A B aPart bPart
  rw [hA, hB]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
    mul_sub, mul_add, sub_mul, add_mul]
  simp only [← Finset.sum_mul, ← Finset.mul_sum] at hcancel ⊢
  linarith [hcancel]

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Coordinates/CovariantDerivativeContraction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Coordinates/ComponentNorm.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open scoped BigOperators

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

def compL2Sq {r : ℕ} (T : (Fin r → Idx) → Real) : Real :=
  ∑ idx : Fin r → Idx, (T idx) ^ 2

omit [DecidableEq Idx] in
theorem compL2Sq_nonneg {r : ℕ} (T : (Fin r → Idx) → Real) : 0 ≤ compL2Sq T :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq Idx] in
private theorem sum_snoc_split {p : ℕ} (F : (Fin (p + 1) → Idx) → Real) :
    (∑ f : Fin (p + 1) → Idx, F f) =
      ∑ g : Fin p → Idx, ∑ c : Idx, F (Fin.snoc g c) := by
  classical
  let e : (Fin (p + 1) → Idx) ≃ (Fin p → Idx) × Idx :=
    { toFun := fun f => (Fin.init f, f (Fin.last p))
      invFun := fun gc => Fin.snoc gc.1 gc.2
      left_inv := fun f => Fin.snoc_init_self f
      right_inv := fun gc => by simp [Fin.init_snoc, Fin.snoc_last] }
  rw [show (∑ g : Fin p → Idx, ∑ c : Idx, F (Fin.snoc g c))
      = ∑ gc : (Fin p → Idx) × Idx, F (Fin.snoc gc.1 gc.2) from
    (Fintype.sum_prod_type (fun gc : (Fin p → Idx) × Idx => F (Fin.snoc gc.1 gc.2))).symm]
  exact Fintype.sum_equiv e F (fun gc => F (Fin.snoc gc.1 gc.2))
    (fun f => by simp only [e, Equiv.coe_fn_mk, Fin.snoc_init_self])

omit [DecidableEq Idx] in
private theorem sum_append_split {p q : ℕ} (F : (Fin (p + q) → Idx) → Real) :
    (∑ idx : Fin (p + q) → Idx, F idx) =
      ∑ a : Fin p → Idx, ∑ b : Fin q → Idx, F (Fin.append a b) := by
  classical
  rw [show (∑ a : Fin p → Idx, ∑ b : Fin q → Idx, F (Fin.append a b))
      = ∑ ab : (Fin p → Idx) × (Fin q → Idx), F (Fin.append ab.1 ab.2) from
    (Fintype.sum_prod_type (fun ab => F (Fin.append ab.1 ab.2))).symm]
  refine Fintype.sum_equiv
    { toFun := fun idx => (fun i => idx (Fin.castAdd q i), fun j => idx (Fin.natAdd p j))
      invFun := fun ab => Fin.append ab.1 ab.2
      left_inv := fun idx => by
        funext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun ab => by
        refine Prod.ext ?_ ?_
        · funext i; simp [Fin.append_left]
        · funext j; simp [Fin.append_right] } F (fun ab => F (Fin.append ab.1 ab.2)) ?_
  intro idx
  congr 1
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

omit [DecidableEq Idx] in
theorem compL2Sq_contrTail_le {p q : ℕ}
    (A : (Fin (p + 1) → Idx) → Real) (B : (Fin (q + 1) → Idx) → Real) :
    compL2Sq (contrTail A B) ≤ compL2Sq A * compL2Sq B := by
  classical
  have hcs : ∀ idx : Fin (p + q) → Idx,
      (contrTail A B idx) ^ 2 ≤
        (∑ c : Idx, A (Fin.snoc (fun i : Fin p => idx (Fin.castAdd q i)) c) ^ 2) *
          (∑ c : Idx, B (Fin.snoc (fun j : Fin q => idx (Fin.natAdd p j)) c) ^ 2) := by
    intro idx
    rw [contrTail_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc
    compL2Sq (contrTail A B)
        = ∑ idx : Fin (p + q) → Idx, (contrTail A B idx) ^ 2 := rfl
    _ ≤ ∑ idx : Fin (p + q) → Idx,
          (∑ c : Idx, A (Fin.snoc (fun i : Fin p => idx (Fin.castAdd q i)) c) ^ 2) *
            (∑ c : Idx, B (Fin.snoc (fun j : Fin q => idx (Fin.natAdd p j)) c) ^ 2) :=
          Finset.sum_le_sum fun idx _ => hcs idx
    _ = (∑ a : Fin p → Idx, ∑ c : Idx, A (Fin.snoc a c) ^ 2) *
          (∑ b : Fin q → Idx, ∑ c : Idx, B (Fin.snoc b c) ^ 2) := by
          rw [sum_append_split
            (F := fun idx =>
              (∑ c : Idx, A (Fin.snoc (fun i : Fin p => idx (Fin.castAdd q i)) c) ^ 2) *
                (∑ c : Idx, B (Fin.snoc (fun j : Fin q => idx (Fin.natAdd p j)) c) ^ 2))]
          simp only [Fin.append_left, Fin.append_right]
          rw [← Finset.sum_mul_sum]
    _ = compL2Sq A * compL2Sq B := by
          rw [compL2Sq, compL2Sq, sum_snoc_split (F := fun f => A f ^ 2),
            sum_snoc_split (F := fun f => B f ^ 2)]

def compL2 {r : ℕ} (T : (Fin r → Idx) → Real) : Real := Real.sqrt (compL2Sq T)

omit [DecidableEq Idx] in
theorem compL2_nonneg {r : ℕ} (T : (Fin r → Idx) → Real) : 0 ≤ compL2 T :=
  Real.sqrt_nonneg _

omit [DecidableEq Idx] in
theorem compL2_sq {r : ℕ} (T : (Fin r → Idx) → Real) : compL2 T ^ 2 = compL2Sq T := by
  rw [compL2, Real.sq_sqrt (compL2Sq_nonneg T)]

omit [DecidableEq Idx] in
theorem compL2Sq_comp_equiv {r r' : ℕ} (T : (Fin r → Idx) → Real) (e : Fin r ≃ Fin r') :
    compL2Sq (fun idx : Fin r' → Idx => T (fun i => idx (e i))) = compL2Sq T := by
  classical
  simp only [compL2Sq]
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Idx))
    (fun idx : Fin r' → Idx => T (fun i => idx (e i)) ^ 2)
    (fun g : Fin r → Idx => T g ^ 2) ?_
  intro idx
  have hfun : (e.symm.arrowCongr (Equiv.refl Idx)) idx = fun i => idx (e i) := by
    funext i
    simp [Equiv.arrowCongr_apply, Equiv.symm_symm]
  rw [hfun]

omit [DecidableEq Idx] in
theorem compL2_comp_equiv {r r' : ℕ} (T : (Fin r → Idx) → Real) (e : Fin r ≃ Fin r') :
    compL2 (fun idx : Fin r' → Idx => T (fun i => idx (e i))) = compL2 T := by
  rw [compL2, compL2, compL2Sq_comp_equiv]

omit [DecidableEq Idx] in
theorem compL2_contrTail_le {p q : ℕ}
    (A : (Fin (p + 1) → Idx) → Real) (B : (Fin (q + 1) → Idx) → Real) :
    compL2 (contrTail A B) ≤ compL2 A * compL2 B := by
  rw [compL2, compL2, compL2, ← Real.sqrt_mul (compL2Sq_nonneg A)]
  exact Real.sqrt_le_sqrt (compL2Sq_contrTail_le A B)

omit [DecidableEq Idx] in
theorem compL2_add_le {r : ℕ} (T U : (Fin r → Idx) → Real) :
    compL2 (fun idx => T idx + U idx) ≤ compL2 T + compL2 U := by
  have hCS : (∑ idx : Fin r → Idx, T idx * U idx) ≤ compL2 T * compL2 U := by
    have hle : (∑ idx : Fin r → Idx, T idx * U idx)
        ≤ Real.sqrt ((∑ idx : Fin r → Idx, T idx * U idx) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
    calc ∑ idx : Fin r → Idx, T idx * U idx
        ≤ Real.sqrt ((∑ idx : Fin r → Idx, T idx * U idx) ^ 2) := hle
      _ ≤ Real.sqrt (compL2Sq T * compL2Sq U) :=
            Real.sqrt_le_sqrt
              (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun idx => T idx) (fun idx => U idx))
      _ = compL2 T * compL2 U := by rw [compL2, compL2, Real.sqrt_mul (compL2Sq_nonneg T)]
  have hsq : compL2Sq (fun idx => T idx + U idx) ≤ (compL2 T + compL2 U) ^ 2 := by
    have hexp : compL2Sq (fun idx => T idx + U idx)
        = compL2Sq T + 2 * (∑ idx : Fin r → Idx, T idx * U idx) + compL2Sq U := by
      simp only [compL2Sq]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => by ring
    rw [hexp]
    have h1 := compL2_sq T
    have h2 := compL2_sq U
    nlinarith [hCS, compL2_nonneg T, compL2_nonneg U]
  rw [compL2]
  calc Real.sqrt (compL2Sq (fun idx => T idx + U idx))
      ≤ Real.sqrt ((compL2 T + compL2 U) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = compL2 T + compL2 U :=
          Real.sqrt_sq (add_nonneg (compL2_nonneg T) (compL2_nonneg U))

omit [DecidableEq Idx] in
theorem compL2_neg {r : ℕ} (T : (Fin r → Idx) → Real) :
    compL2 (fun idx => -T idx) = compL2 T := by
  simp only [compL2, compL2Sq]
  congr 1
  exact Finset.sum_congr rfl fun idx _ => by ring

omit [DecidableEq Idx] in
theorem compL2_sub_le {r : ℕ} (T U : (Fin r → Idx) → Real) :
    compL2 (fun idx => T idx - U idx) ≤ compL2 T + compL2 U := by
  have h := compL2_add_le T (fun idx => -U idx)
  rw [compL2_neg] at h
  simpa only [sub_eq_add_neg] using h

omit [DecidableEq Idx] in
theorem compL2_smul {r : ℕ} (c : Real) (T : (Fin r → Idx) → Real) :
    compL2 (fun idx => c * T idx) = |c| * compL2 T := by
  rw [compL2, compL2,
    show compL2Sq (fun idx => c * T idx) = c ^ 2 * compL2Sq T from by
      simp only [compL2Sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun idx _ => by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.CheegerGromovCompactness

open scoped BigOperators

theorem pascal_sum (m : ℕ) (g : ℕ → ℝ) :
    (∑ c ∈ Finset.range (m + 1), (m.choose c : ℝ) * g (c + 1)) +
        (∑ c ∈ Finset.range (m + 1), (m.choose c : ℝ) * g c)
      = ∑ c ∈ Finset.range (m + 2), ((m + 1).choose c : ℝ) * g c := by
  rw [Finset.sum_range_succ' (fun c => ((m + 1).choose c : ℝ) * g c) (m + 1),
    Finset.sum_range_succ' (fun c => (m.choose c : ℝ) * g c) m]
  simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_zero_right, Nat.cast_one,
    add_mul, one_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun c => (m.choose (c + 1) : ℝ) * g (c + 1)) m,
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  ring

theorem pascal_sum_notop (m : ℕ) (g : ℕ → ℝ) :
    (∑ c ∈ Finset.range m, (m.choose c : ℝ) * g (c + 1)) +
        (∑ c ∈ Finset.range (m + 1), (m.choose c : ℝ) * g c)
      = ∑ c ∈ Finset.range (m + 1), ((m + 1).choose c : ℝ) * g c := by
  have h := pascal_sum m g
  rw [Finset.sum_range_succ (fun c => (m.choose c : ℝ) * g (c + 1)) m,
    show m + 2 = m + 1 + 1 from rfl,
    Finset.sum_range_succ (fun c => ((m + 1).choose c : ℝ) * g c) (m + 1),
    Nat.choose_self, Nat.choose_self] at h
  simp only [Nat.cast_one, one_mul] at h
  linarith

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Coordinates/ComponentNorm.lean ======
