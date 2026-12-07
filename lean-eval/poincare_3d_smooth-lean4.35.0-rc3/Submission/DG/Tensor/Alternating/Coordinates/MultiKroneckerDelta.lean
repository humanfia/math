-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Tensor/Alternating/Reindexing/FiniteEquivalence.lean, DifferentialGeometry/Tensor/Alternating/Reindexing/Permutation.lean, DifferentialGeometry/Tensor/Alternating/Coordinates/MultiKroneckerDelta.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.WellFounded
import Mathlib.LinearAlgebra.Alternating.DomCoprod

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Tensor/Alternating/Reindexing/FiniteEquivalence.lean ======
section


namespace Fin

variable {m n o : ℕ}

def finAssoc {m n p : ℕ} : Fin (m + n + p) ≃ Fin (m + (n + p)) :=
  finCongr <| Nat.add_assoc m n p

def finAddFlipAssoc {m n p : ℕ} : Fin (m + p + n) ≃ Fin (m + (n + p)) := by
  refine finCongr ?eq
  rw [Nat.add_right_comm]
  exact Nat.add_assoc m n p

theorem finAddFlip_finSumFinEquiv {m n : ℕ} (a : Fin m ⊕ Fin n) :
    finAddFlip (finSumFinEquiv a) = finSumFinEquiv (Equiv.sumComm _ _ a)  := by
  refine Eq.symm (DFunLike.congr_arg finSumFinEquiv ?h₂)
  rw [Equiv.congr_arg rfl]
  refine (Equiv.apply_eq_iff_eq (Equiv.sumComm (Fin m) (Fin n))).mpr ?h₂.a
  rw [Equiv.symm_apply_apply]

def finAddCongr : Fin (m + n) ≃ Fin (n + m) := finCongr (add_comm m n)

@[simp]
lemma finAddCongr_finAddCongr (i : Fin (m + n)) :
    finAddCongr (finAddCongr i) = i :=
  rfl

@[simp]
lemma finAddCongr_symm_finAddCongr_symm (i : Fin (m + n)) :
    finAddCongr.symm (finAddCongr.symm i) = i :=
  rfl

def finSumCongr : Fin m ⊕ Fin n ≃ Fin n ⊕ Fin m where
  toFun x := x.swap
  invFun x := x.swap
  left_inv := Sum.swap_swap
  right_inv := Sum.swap_swap

@[simp]
lemma finSumCongr_symm_inl_inr (x : Fin m) :
    finSumCongr.symm (Sum.inl x) = (Sum.inr x : Fin n ⊕ Fin m)
  := rfl

@[simp]
lemma finSumCongr_symm_inr_inl (x : Fin n) :
    finSumCongr.symm (Sum.inr x) = (Sum.inl x : Fin n ⊕ Fin m)
  := rfl

private theorem addCases_succAbove_castAdd_assoc {α : Type*} {m' n' : ℕ}
    (f : Fin (m' + 1) → α) (g : Fin (n' + 1) → α) (i : Fin (m' + 1))
    (k : Fin (m' + (n' + 1))) :
    (Fin.addCases f g : Fin ((m' + 1) + (n' + 1)) → α)
      ((Fin.castAdd (n' + 1) i).succAbove
        (Fin.cast (show m' + (n' + 1) = m' + 1 + n' from by omega) k)) =
    (Fin.addCases (fun a => f (i.succAbove a)) g : Fin (m' + (n' + 1)) → α) k := by
  have hleft : forall a : Fin m',
      (Fin.addCases f g : Fin ((m' + 1) + (n' + 1)) → α)
        ((Fin.castAdd (n' + 1) i).succAbove
          (Fin.cast (show m' + (n' + 1) = m' + 1 + n' from by omega)
            (Fin.castAdd (n' + 1) a))) =
      (Fin.addCases (fun a => f (i.succAbove a)) g : Fin (m' + (n' + 1)) → α)
        (Fin.castAdd (n' + 1) a) := by
    intro a
    by_cases h : a.castSucc < i
    case pos =>
      have hlt : (Fin.cast (show m' + (n' + 1) = m' + 1 + n' from by omega)
          (Fin.castAdd (n' + 1) a)).castSucc < Fin.castAdd (n' + 1) i := by
        apply Fin.lt_def.mpr
        simpa [Fin.val_castAdd, Fin.val_cast, Fin.val_castSucc] using! h
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      rw [show (Fin.cast (show m' + (n' + 1) = m' + 1 + n' from by omega)
          (Fin.castAdd (n' + 1) a)).castSucc = Fin.castAdd (n' + 1) a.castSucc by
        ext
        simp]
      simp [Fin.addCases_left, Fin.succAbove_of_castSucc_lt _ _ h]
    case neg =>
      have hle : Fin.castAdd (n' + 1) i <=
          (Fin.cast (show m' + (n' + 1) = m' + 1 + n' from by omega)
            (Fin.castAdd (n' + 1) a)).castSucc := by
        apply Fin.le_def.mpr
        have ha : i.val <= a.val := Fin.le_def.mp (Fin.not_lt.mp h)
        simp [Fin.val_castAdd, Fin.val_cast, Fin.val_castSucc]
        omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      rw [show (Fin.cast (show m' + (n' + 1) = m' + 1 + n' from by omega)
          (Fin.castAdd (n' + 1) a)).succ = Fin.castAdd (n' + 1) a.succ by
        ext
        simp]
      simp [Fin.addCases_left, Fin.succAbove_of_le_castSucc _ _ (Fin.not_lt.mp h)]
  have hright : forall b : Fin (n' + 1),
      (Fin.addCases f g : Fin ((m' + 1) + (n' + 1)) → α)
        ((Fin.castAdd (n' + 1) i).succAbove
          (Fin.cast (show m' + (n' + 1) = m' + 1 + n' from by omega)
            (Fin.natAdd m' b))) =
      (Fin.addCases (fun a => f (i.succAbove a)) g : Fin (m' + (n' + 1)) → α)
        (Fin.natAdd m' b) := by
    intro b
    have hle : Fin.castAdd (n' + 1) i <=
        (Fin.cast (show m' + (n' + 1) = m' + 1 + n' from by omega)
          (Fin.natAdd m' b)).castSucc := by
      apply Fin.le_def.mpr
      simp [Fin.val_castAdd, Fin.val_cast, Fin.val_natAdd, Fin.val_castSucc]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    rw [show (Fin.cast (show m' + (n' + 1) = m' + 1 + n' from by omega)
        (Fin.natAdd m' b)).succ = Fin.natAdd (m' + 1) b by
      ext
      simp [Fin.val_natAdd]
      omega]
    simp [Fin.addCases_right]
  exact Fin.addCases (motive := fun k =>
      (Fin.addCases f g : Fin ((m' + 1) + (n' + 1)) → α)
        ((Fin.castAdd (n' + 1) i).succAbove
          (Fin.cast (show m' + (n' + 1) = m' + 1 + n' from by omega) k)) =
      (Fin.addCases (fun a => f (i.succAbove a)) g : Fin (m' + (n' + 1)) → α) k)
    hleft hright k

theorem addCases_succAbove_castAdd {α : Type*} {m' n' : ℕ}
    (f : Fin (m' + 1) → α) (g : Fin (n' + 1) → α) (i : Fin (m' + 1))
    (k : Fin (m' + n' + 1)) :
    (Fin.addCases f g : Fin ((m' + 1) + (n' + 1)) → α)
      ((Fin.castAdd (n' + 1) i).succAbove
        (Fin.cast (show m' + n' + 1 = m' + 1 + n' from by omega) k)) =
    (Fin.addCases (f ∘ i.succAbove) g : Fin (m' + (n' + 1)) → α) k := by
  simpa using! addCases_succAbove_castAdd_assoc (m' := m') (n' := n') f g i k

theorem addCases_succAbove_natAdd {α : Type*} {m' n' : ℕ}
    (f : Fin (m' + 1) → α) (g : Fin (n' + 1) → α) (j : Fin (n' + 1))
    (k : Fin (m' + 1 + n')) :
    (Fin.addCases f g : Fin ((m' + 1) + (n' + 1)) → α)
      ((Fin.natAdd (m' + 1) j).succAbove k) =
    (Fin.addCases f (g ∘ j.succAbove) : Fin ((m' + 1) + n') → α) k := by
  have hleft : forall a : Fin (m' + 1),
      (Fin.addCases f g : Fin ((m' + 1) + (n' + 1)) → α)
        ((Fin.natAdd (m' + 1) j).succAbove (Fin.castAdd n' a)) =
      (Fin.addCases f (fun a => g (j.succAbove a)) : Fin ((m' + 1) + n') → α)
        (Fin.castAdd n' a) := by
    intro a
    have hlt : (Fin.castAdd n' a).castSucc < Fin.natAdd (m' + 1) j := by
      apply Fin.lt_def.mpr
      simp [Fin.val_natAdd]
      omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rw [show (Fin.castAdd n' a).castSucc = Fin.castAdd (n' + 1) a by
      ext
      simp]
    simp [Fin.addCases_left]
  have hright : forall b : Fin n',
      (Fin.addCases f g : Fin ((m' + 1) + (n' + 1)) → α)
        ((Fin.natAdd (m' + 1) j).succAbove (Fin.natAdd (m' + 1) b)) =
      (Fin.addCases f (fun a => g (j.succAbove a)) : Fin ((m' + 1) + n') → α)
        (Fin.natAdd (m' + 1) b) := by
    intro b
    simp only [Fin.addCases_right]
    by_cases h : b.castSucc < j
    case pos =>
      rw [Fin.succAbove_of_castSucc_lt]
      case h =>
        apply Fin.lt_def.mpr
        simpa [Fin.val_natAdd, Fin.val_castSucc] using! h
      rw [show (Fin.natAdd (m' + 1) b).castSucc =
          Fin.natAdd (m' + 1) b.castSucc by
        ext
        simp]
      rw [Fin.addCases_right]
      rw [Fin.succAbove_of_castSucc_lt _ _ h]
    case neg =>
      rw [Fin.succAbove_of_le_castSucc]
      case h =>
        apply Fin.le_def.mpr
        have hb : j.val <= b.val := Fin.le_def.mp (Fin.not_lt.mp h)
        simp [Fin.val_natAdd, Fin.val_castSucc]
        omega
      rw [show (Fin.natAdd (m' + 1) b).succ = Fin.natAdd (m' + 1) b.succ by
        ext
        simp
        omega]
      rw [Fin.addCases_right]
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.not_lt.mp h)]
  exact Fin.addCases (motive := fun k =>
      (Fin.addCases f g : Fin ((m' + 1) + (n' + 1)) → α)
        ((Fin.natAdd (m' + 1) j).succAbove k) =
      (Fin.addCases f (fun a => g (j.succAbove a)) : Fin ((m' + 1) + n') → α) k)
    hleft hright k

lemma det_subst_eq {R : Type*} [CommRing R] {a b : ℕ} (h : a = b)
    (f : Fin a → Fin a → R) (g : Fin b → Fin b → R)
    (hfg : ∀ i j, f (Fin.cast h.symm i) (Fin.cast h.symm j) = g i j) :
    Matrix.det f = Matrix.det g := by
  subst h; exact congr_arg _ (funext fun i => funext fun j => hfg i j)

end Fin
end
-- ====== end DifferentialGeometry/Tensor/Alternating/Reindexing/FiniteEquivalence.lean ======

-- ====== begin DifferentialGeometry/Tensor/Alternating/Reindexing/Permutation.lean ======
section


namespace Equiv.Perm

open Fin

variable {m n p k : ℕ}

@[simps!]
def addAssocPerm : Equiv.Perm ((Fin m ⊕ Fin n) ⊕ Fin p) ≃ Equiv.Perm (Fin m ⊕ Fin n ⊕ Fin p) :=
    Equiv.permCongr (Equiv.sumAssoc (Fin m) (Fin n) (Fin p))

lemma addAssocPerm_symm_addAssocPerm (σ₁ : Equiv.Perm ((Fin m ⊕ Fin n) ⊕ Fin p)) :
    addAssocPerm.symm (addAssocPerm σ₁) = σ₁ := by
  exact Equiv.symm_apply_apply addAssocPerm σ₁

@[simp]
lemma sign_addAssocPerm (σ₁ : Equiv.Perm ((Fin m ⊕ Fin n) ⊕ Fin p)) :
    Equiv.Perm.sign (addAssocPerm σ₁) = Equiv.Perm.sign σ₁ := by
  simp only [addAssocPerm, Equiv.Perm.sign_permCongr]

def addCongrPerm : Equiv.Perm (Fin (m + n)) ≃ Equiv.Perm (Fin (n + m)) :=
  Equiv.permCongr finAddCongr

def sumCongrPerm : Equiv.Perm (Fin m ⊕ Fin n) ≃ Equiv.Perm (Fin n ⊕ Fin m) :=
  Equiv.permCongr finSumCongr

@[simp]
lemma sumCongrPerm_sumCongrPerm (σ₁ : Equiv.Perm (Fin m ⊕ Fin n)) :
    sumCongrPerm (sumCongrPerm σ₁) = σ₁ := by
  ext i
  simp [sumCongrPerm, finSumCongr]

open Equiv.Perm in
lemma sumCongrPerm_spec (a b : Equiv.Perm (Fin m ⊕ Fin n))
    (h : (QuotientGroup.leftRel (Equiv.Perm.sumCongrHom (Fin m) (Fin n)).range) a b) :
    (Quot.mk (QuotientGroup.leftRel (sumCongrHom (Fin n) (Fin m)).range) ∘ sumCongrPerm) a =
      (Quot.mk (QuotientGroup.leftRel (sumCongrHom (Fin n) (Fin m)).range) ∘ sumCongrPerm) b := by
  apply Quot.sound
  rw [@QuotientGroup.leftRel_apply] at h ⊢
  simp only [sumCongrPerm, Equiv.permCongr_def]
  rw [inv_def, Equiv.Perm.mul_def]
  simp only [MonoidHom.mem_range, sumCongrHom_apply, Prod.exists] at h
  rcases h with ⟨ σ, τ, h ⟩
  simp only [MonoidHom.mem_range, sumCongrHom_apply, Prod.exists]
  use τ , σ
  ext (x | y)
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.symm_apply_apply, Equiv.symm_symm]
    apply_fun (fun f => f (Sum.inr x)) at h
    simp only [Equiv.sumCongr_apply, Sum.map_inr, inv_def, coe_mul, Function.comp_apply] at h
    rw [← Equiv.symm_apply_eq, finSumCongr_symm_inl_inr, finSumCongr_symm_inl_inr, h]
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.symm_apply_apply, Equiv.symm_symm]
    apply_fun (fun f => f (Sum.inl y)) at h
    simp only [Equiv.sumCongr_apply, Sum.map_inl, inv_def, coe_mul, Function.comp_apply] at h
    rw [← Equiv.symm_apply_eq, finSumCongr_symm_inr_inl, finSumCongr_symm_inr_inl, h]

@[simp]
lemma sign_sumCongrPerm (σ₁ : Equiv.Perm (Fin m ⊕ Fin n)) :
    Equiv.Perm.sign (sumCongrPerm σ₁) = Equiv.Perm.sign σ₁ := by
  simp only [sumCongrPerm, Equiv.Perm.sign_permCongr]

open Equiv.Perm in
@[simps!]
def finAddCongrEquiv : ModSumCongr (Fin m) (Fin n) ≃ ModSumCongr (Fin n) (Fin m) where
  toFun := Quot.lift (Quot.mk _ ∘ Perm.sumCongrPerm) Perm.sumCongrPerm_spec
  invFun := Quot.lift (Quot.mk _ ∘ Perm.sumCongrPerm) Perm.sumCongrPerm_spec
  left_inv := by
    intro x
    rcases x with ⟨σ₁⟩
    change Quot.mk _ (Perm.sumCongrPerm (Perm.sumCongrPerm σ₁)) = Quot.mk _ σ₁
    rw [Perm.sumCongrPerm_sumCongrPerm]
  right_inv := by
    intro x
    rcases x with ⟨σ₁⟩
    change Quot.mk _ (Perm.sumCongrPerm (Perm.sumCongrPerm σ₁)) = Quot.mk _ σ₁
    rw [Perm.sumCongrPerm_sumCongrPerm]

@[simps!]
def sumCommPerm : Equiv.Perm (Fin m ⊕ Fin n) ≃ Equiv.Perm (Fin n ⊕ Fin m) :=
  Equiv.permCongr (Equiv.sumComm (Fin m) (Fin n))

@[simp]
lemma sumCommPerm_sumCommPerm (σ₁ : Equiv.Perm (Fin m ⊕ Fin n)) :
    sumCommPerm (sumCommPerm σ₁) = σ₁ := by
  ext i
  simp

open Equiv.Perm in
lemma sumCommPerm_spec (a b : Equiv.Perm (Fin m ⊕ Fin n))
    (h : (QuotientGroup.leftRel (Equiv.Perm.sumCongrHom (Fin m) (Fin n)).range) a b) :
    (Quot.mk (QuotientGroup.leftRel (sumCongrHom (Fin n) (Fin m)).range) ∘ sumCommPerm) a =
      (Quot.mk (QuotientGroup.leftRel (sumCongrHom (Fin n) (Fin m)).range) ∘ sumCommPerm) b := by
  apply Quot.sound
  rw [@QuotientGroup.leftRel_apply] at h ⊢
  simp only [sumCommPerm, Equiv.permCongr_def]
  rw [inv_def, Equiv.Perm.mul_def]
  simp only [MonoidHom.mem_range, sumCongrHom_apply, Prod.exists] at h
  rcases h with ⟨ σ, τ, h ⟩
  simp only [Equiv.sumComm_symm, MonoidHom.mem_range, sumCongrHom_apply, Prod.exists]
  use τ , σ
  ext (x | y)
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, Equiv.sumComm_apply,
    Sum.swap_inl, Equiv.symm_trans_apply, Equiv.sumComm_symm, Sum.swap_swap]
    apply_fun (fun f => f (Sum.inr x)) at h
    simp only [Equiv.sumCongr_apply, Sum.map_inr, inv_def, coe_mul, Function.comp_apply] at h
    rw[← h]
    rfl
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.trans_apply, Equiv.sumComm_apply,
    Sum.swap_inr, Equiv.symm_trans_apply, Equiv.sumComm_symm, Sum.swap_swap]
    apply_fun (fun f => f (Sum.inl y)) at h
    simp only [Equiv.sumCongr_apply, Sum.map_inl, inv_def, coe_mul, Function.comp_apply] at  h
    rw[← h]
    rfl

@[simp]
lemma sign_sumCommPerm (σ₁ : Equiv.Perm (Fin m ⊕ Fin n)) :
    Equiv.Perm.sign (sumCommPerm σ₁) = Equiv.Perm.sign σ₁ := by
  simp only [sumCommPerm, Equiv.Perm.sign_permCongr]

@[simps!]
def finAddFlipEquiv : ModSumCongr (Fin m) (Fin n) ≃ ModSumCongr (Fin n) (Fin m) where
  toFun := Quot.lift (Quot.mk _ ∘ sumCommPerm) sumCommPerm_spec
  invFun := Quot.lift (Quot.mk _ ∘ sumCommPerm) sumCommPerm_spec
  left_inv := by
    intro x
    rcases x with ⟨σ₁⟩
    change Quot.mk _ (sumCommPerm (sumCommPerm σ₁)) = Quot.mk _ σ₁
    rw [sumCommPerm_sumCommPerm]
  right_inv := by
    intro x
    rcases x with ⟨σ₁⟩
    change Quot.mk _ (sumCommPerm (sumCommPerm σ₁)) = Quot.mk _ σ₁
    rw [sumCommPerm_sumCommPerm]

@[simps!]
def sumCommPermEqFin : Equiv.Perm (Fin m ⊕ Fin m) ≃ Equiv.Perm (Fin m ⊕ Fin m) :=
  MulAut.conj (Equiv.sumComm (Fin m) (Fin m))

@[simp]
lemma sumComm_inv : (Equiv.sumComm (Fin m) (Fin m))⁻¹ = (Equiv.sumComm (Fin m) (Fin m)) := by
  ext i
  simp [Equiv.Perm.inv_def]

@[simp]
lemma sumCommPerm_eqFin_sumCommPerm_eqFin (σ₁ : Equiv.Perm (Fin m ⊕ Fin m)) :
    sumCommPermEqFin (sumCommPermEqFin σ₁) = σ₁ := by
  ext i
  simp

lemma sumCommPerm_eqFin_spec (a b : Equiv.Perm (Fin m ⊕ Fin m))
    (h : (QuotientGroup.leftRel (Equiv.Perm.sumCongrHom (Fin m) (Fin m)).range) a b) :
      (Quot.mk (QuotientGroup.leftRel (sumCongrHom (Fin m) (Fin m)).range) ∘ sumCommPermEqFin) a =
      (Quot.mk (QuotientGroup.leftRel (sumCongrHom (Fin m) (Fin m)).range) ∘ sumCommPermEqFin) b
    := by
  apply Quot.sound
  rw [@QuotientGroup.leftRel_apply] at h ⊢
  simp only [sumCommPermEqFin, EquivLike.coe_coe, MulAut.conj_apply, sumComm_inv,
    mul_assoc, mul_inv_rev]
  have this (c) : Equiv.sumComm (Fin m) (Fin m) * (Equiv.sumComm (Fin m) (Fin m) * c) = c := by
    ext
    simp [mul_def]
  rw[this]
  simp only [MonoidHom.mem_range, sumCongrHom_apply, Prod.exists] at h
  rcases h with ⟨σ, τ, h⟩
  rw[← mul_assoc _ b, ← h]
  simp only [MonoidHom.mem_range, sumCongrHom_apply, Prod.exists]
  use τ, σ
  ext (x|y) <;> simp

@[simp]
lemma sign_sumCommPerm_eqFin (σ₁ : Equiv.Perm (Fin m ⊕ Fin m)) :
    Equiv.Perm.sign (sumCommPermEqFin σ₁) = Equiv.Perm.sign σ₁ := by
  simp only [sumCommPermEqFin, EquivLike.coe_coe, MulAut.conj_apply, sumComm_inv,
    Equiv.Perm.sign_mul]
  rw[mul_comm, ← mul_assoc]
  simp

open Equiv.Perm in
@[simps]
def finAddFlipEquivEqFin : ModSumCongr (Fin m) (Fin m) ≃ ModSumCongr (Fin m) (Fin m) where
  toFun := Quot.lift (Quot.mk _ ∘ sumCommPermEqFin) sumCommPerm_eqFin_spec
  invFun := Quot.lift (Quot.mk _ ∘ sumCommPermEqFin) sumCommPerm_eqFin_spec
  left_inv := by
    intro x
    rcases x with ⟨σ₁⟩
    change Quot.mk _ (sumCommPermEqFin (sumCommPermEqFin σ₁)) = Quot.mk _ σ₁
    rw [sumCommPerm_eqFin_sumCommPerm_eqFin]
  right_inv := by
    intro x
    rcases x with ⟨σ₁⟩
    change Quot.mk _ (sumCommPermEqFin (sumCommPermEqFin σ₁)) = Quot.mk _ σ₁
    rw [sumCommPerm_eqFin_sumCommPerm_eqFin]

noncomputable instance instFintypeOrderEmbeddingFinDifferentialGeometry :
    Fintype (Fin k ↪o Fin n) :=
  Fintype.ofEquiv _
    (Set.powersetCard.ofFinEmbEquiv
      (I := Fin n) (n := k)).symm

theorem orderEmb_eq_of_range_eq
    {I J : Fin k ↪o Fin n}
    (h : Set.range (⇑I) = Set.range (⇑J)) : I = J :=
  DFunLike.ext'
    ((I.strictMono.range_inj_of_wellFoundedLT J.strictMono).mp h)

theorem orderEmb_ne_comp_perm
    {I J : Fin k ↪o Fin n} (hIJ : I ≠ J)
    (σ : Equiv.Perm (Fin k)) :
    (⇑I : Fin k → Fin n) ≠ ⇑J ∘ ⇑σ := by
  intro heq; apply hIJ; apply orderEmb_eq_of_range_eq
  rw [heq, Set.range_comp,
    Equiv.range_eq_univ, Set.image_univ]

def addCasesSwapPerm (m n : ℕ) : Equiv.Perm (Fin (m + n)) where
  toFun i := if h : i.val < n then ⟨m + i.val, by omega⟩
    else ⟨i.val - n, by omega⟩
  invFun i := if h : i.val < m then ⟨n + i.val, by omega⟩
    else ⟨i.val - m, by omega⟩
  left_inv := fun ⟨i, hi⟩ => by
    ext
    by_cases h1 : i < n
    · simp only [h1, dite_true]
      have h2 : ¬(m + i < m) := by omega
      simp only [h2, dite_false]
      omega
    · simp only [h1, dite_false]
      have h2 : i - n < m := by omega
      simp only [h2, dite_true]
      omega
  right_inv := fun ⟨i, hi⟩ => by
    ext
    by_cases h1 : i < m
    · simp only [h1, dite_true]
      have h2 : ¬(n + i < n) := by omega
      simp only [h2, dite_false]
      omega
    · simp only [h1, dite_false]
      have h2 : i - m < n := by omega
      simp only [h2, dite_true]
      omega

lemma finRotate_pow_apply {s : ℕ} (hs : s ≠ 0) (k' : ℕ) (j : Fin s) :
    ((finRotate s ^ k') j : ℕ) = (j.val + k') % s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
  induction k' generalizing j with
  | zero =>
    simp only [pow_zero, Nat.add_zero]
    exact (Nat.mod_eq_of_lt j.isLt).symm
  | succ k' ih =>
    rw [pow_succ, Equiv.Perm.mul_apply]
    have h_rot : ∀ x : Fin (k + 1), (finRotate (k + 1) x : ℕ) = (x.val + 1) % (k + 1) := by
      intro x
      by_cases hx : x.val < k
      · have hx' : x ≠ Fin.last k := by
          intro contra
          have hc : (Fin.last k).val = k := rfl
          rw [contra, hc] at hx
          omega
        rw [coe_finRotate_of_ne_last hx']
        exact (Nat.mod_eq_of_lt (show x.val + 1 < k + 1 by omega)).symm
      · have hx' : x = Fin.last k := by apply Fin.ext; have hc : (Fin.last k).val = k := rfl; omega
        rw [hx', coe_finRotate, ite_eq_left rfl]
        have eq1 : (Fin.last k).val = k := rfl
        rw [eq1]
        have eq2 : k + 1 = 0 + (k + 1) := by omega
        rw [eq2, Nat.mod_self]
    have ih' := ih (finRotate (k + 1) j)
    rw [ih', h_rot j]
    have eq_mod : ((j.val + 1) % (k + 1) + k') % (k + 1) = (j.val + 1 + k') % (k + 1) := by
      apply Nat.ModEq.symm
      calc j.val + 1 + k'
        _ ≡ (j.val + 1) + k' [MOD k + 1] := Nat.ModEq.refl _
        _ ≡ (j.val + 1) % (k + 1) + k' [MOD k + 1] :=
          Nat.ModEq.add_right k' (Nat.mod_modEq (j.val + 1) (k + 1)).symm
    rw [eq_mod]
    congr 1
    omega

lemma addCasesSwapPerm_eq_finRotate (hm : m + n ≠ 0) :
    addCasesSwapPerm m n = (finRotate (m + n)) ^ m := by
  ext ⟨i, hi⟩
  simp only [addCasesSwapPerm, Equiv.coe_fn_mk]
  have h_pow := finRotate_pow_apply hm m ⟨i, hi⟩
  by_cases h_lt : i < n
  · simp only [h_lt, dite_true]
    have eq1 : ((finRotate (m + n) ^ m) ⟨i, hi⟩ : ℕ) = (i + m) % (m + n) := h_pow
    have eq2 : (i + m) % (m + n) = i + m := by
      apply Nat.mod_eq_of_lt
      omega
    rw [eq1, eq2, add_comm]
  · simp only [h_lt, dite_false]
    have eq1 : ((finRotate (m + n) ^ m) ⟨i, hi⟩ : ℕ) = (i + m) % (m + n) := h_pow
    have eq2 : (i + m) % (m + n) = i - n := by
      calc (i + m) % (m + n)
        _ = (i + m - (m + n)) % (m + n) := Nat.mod_eq_sub_mod (by omega)
        _ = i + m - (m + n) := Nat.mod_eq_of_lt (by omega)
        _ = i - n := by omega
    rw [eq1, eq2]

theorem addCasesSwapPerm_sign (m n : ℕ) :
    Equiv.Perm.sign (addCasesSwapPerm m n) = (-1) ^ (m * n) := by
  by_cases hm : m + n = 0
  · have h1 : m = 0 := by omega
    have h2 : n = 0 := by omega
    subst h1
    subst h2
    rfl
  · have hm_ne : m + n ≠ 0 := hm
    rw [addCasesSwapPerm_eq_finRotate hm_ne]
    rw [map_pow]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have h_sign : Equiv.Perm.sign (finRotate (m + n)) = (-1) ^ (m + n - 1) := by
      rw [hk]
      exact sign_finRotate k.succ
    rw [h_sign, ← pow_mul]
    have e1 : (-1 : ℤˣ) ^ ((m + n - 1) * m) = (-1 : ℤˣ) ^ (((m + n - 1) * m) % 2) :=
      Int.units_pow_eq_pow_mod_two (-1 : ℤˣ) ((m + n - 1) * m)
    have e2 : (-1 : ℤˣ) ^ (m * n) = (-1 : ℤˣ) ^ ((m * n) % 2) :=
      Int.units_pow_eq_pow_mod_two (-1 : ℤˣ) (m * n)
    rw [e1, e2]
    congr 1
    have h1 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases h1 with h_m | h_m
    · obtain ⟨c, hc⟩ : ∃ c, m = 2 * c := ⟨m / 2, by omega⟩
      subst hc
      have e3 : (2 * c + n - 1) * (2 * c) = 2 * ((2 * c + n - 1) * c) := by ring
      have e4 : 2 * c * n = 2 * (c * n) := by ring
      rw [e3, e4]
      simp
    · obtain ⟨c, hc⟩ : ∃ c, m = 2 * c + 1 := ⟨m / 2, by omega⟩
      subst hc
      have e3 : (2 * c + 1 + n - 1) * (2 * c + 1) = (2 * c + n) * (2 * c + 1) := by
        congr 1
        omega
      have e4 : (2 * c + n) * (2 * c + 1) = 2 * ((2 * c + n) * c + c) + n := by ring
      rw [e3, e4]
      have e5 : (2 * c + 1) * n = 2 * (c * n) + n := by ring
      rw [e5]
      rw [Nat.add_mod, show 2 * ((2 * c + n) * c + c) % 2 = 0 by simp]
      simp [Nat.add_mod]

noncomputable def blockPerm
    {m p : ℕ} (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin p)) :
    Equiv.Perm (Fin (m + p)) :=
  Equiv.permCongr finSumFinEquiv (α.sumCongr β)

theorem blockPerm_castAdd
    {m p : ℕ} (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin p))
    (i : Fin m) : blockPerm α β (Fin.castAdd p i) = Fin.castAdd p (α i) := by
  simp [blockPerm, Equiv.permCongr_apply, Sum.map]

theorem blockPerm_natAdd
    {m p : ℕ} (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin p))
    (j : Fin p) : blockPerm α β (Fin.natAdd m j) = Fin.natAdd m (β j) := by
  simp [blockPerm, Equiv.permCongr_apply, Sum.map]

theorem sign_blockPerm
    {m p : ℕ} (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin p)) :
    Equiv.Perm.sign (blockPerm α β) = Equiv.Perm.sign α * Equiv.Perm.sign β := by
  simp [blockPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

variable {𝕜 : Type*} [Field 𝕜]

theorem sum_sign_prod_eq
    {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) (γ : Equiv.Perm (Fin n)) :
    ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : 𝕜) * ∏ k, M (γ k) (σ k) =
    (Equiv.Perm.sign γ : 𝕜) * M.det := by
  have h_prod : ∀ σ : Equiv.Perm (Fin n),
      ∏ k : Fin n, M (γ k) (σ k) =
      ∏ k, (M.submatrix (⇑γ) id).transpose (σ k) k := by
    intro σ; apply Finset.prod_congr rfl; intro k _
    simp [Matrix.submatrix, Matrix.transpose_apply]
  simp_rw [h_prod,
    show ∀ (σ : Equiv.Perm (Fin n)) (x : 𝕜),
      (↑↑(Equiv.Perm.sign σ) : 𝕜) * x = Equiv.Perm.sign σ • x from
      fun _ _ => by simp [Units.smul_def, zsmul_eq_mul],
    ← Matrix.det_apply, Matrix.det_transpose, Matrix.det_permute]
  simp [Units.smul_def, zsmul_eq_mul]

theorem inner_sum_eq_det
    {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜)
    (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin p)) :
    ∑ σ : Equiv.Perm (Fin (m + p)),
        (Equiv.Perm.sign σ : 𝕜) *
          ((∏ i : Fin m, M (Fin.castAdd p (α i)) (σ (Fin.castAdd p i))) *
           (∏ j : Fin p, M (Fin.natAdd m (β j)) (σ (Fin.natAdd m j)))) =
    (Equiv.Perm.sign α : 𝕜) * (Equiv.Perm.sign β : 𝕜) * M.det := by
  have h_comb : ∀ σ : Equiv.Perm (Fin (m + p)),
      (∏ i : Fin m, M (Fin.castAdd p (α i)) (σ (Fin.castAdd p i))) *
      (∏ j : Fin p, M (Fin.natAdd m (β j)) (σ (Fin.natAdd m j))) =
      ∏ k : Fin (m + p), M (blockPerm α β k) (σ k) := by
    intro σ; symm; rw [Fin.prod_univ_add]
    congr 1
    · apply Finset.prod_congr rfl; intro i _; rw [blockPerm_castAdd]
    · apply Finset.prod_congr rfl; intro j _; rw [blockPerm_natAdd]
  simp_rw [h_comb]
  rw [sum_sign_prod_eq M (blockPerm α β), sign_blockPerm]
  push_cast; ring

end Perm
end Equiv
end
-- ====== end DifferentialGeometry/Tensor/Alternating/Reindexing/Permutation.lean ======

-- ====== begin DifferentialGeometry/Tensor/Alternating/Coordinates/MultiKroneckerDelta.lean ======
section


open Equiv.Perm

namespace Fin


noncomputable def multiKroneckerDelta {R : Type*} [CommRing R] {k n : ℕ}
    (I J : Fin k → Fin n) : R :=
  Matrix.det (fun i j : Fin k => if I i = J j then 1 else 0)

variable {R : Type*} [CommRing R] {k n : ℕ}

theorem multiKroneckerDelta_comp_perm
    {J : Fin k → Fin n} (hJ : Function.Injective J)
    (σ : Equiv.Perm (Fin k)) :
    multiKroneckerDelta (R := R) (J ∘ ⇑σ) J = (Equiv.Perm.sign σ : R) := by
  unfold multiKroneckerDelta
  simp only [Function.comp, hJ.eq_iff]
  rw [show (fun i j : Fin k => if σ i = j then (1 : R) else 0) =
    (1 : Matrix (Fin k) (Fin k) R).submatrix (⇑σ) id from by
    ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply]]
  rw [Matrix.det_permute, Matrix.det_one, mul_one]

theorem multiKroneckerDelta_eq_zero_of_not_injective_left
    {I J : Fin k → Fin n} (hI : ¬Function.Injective I) :
    multiKroneckerDelta (R := R) I J = 0 := by
  unfold multiKroneckerDelta
  obtain ⟨i₁, i₂, heq, hne⟩ := Function.not_injective_iff.mp hI
  exact Matrix.det_zero_of_row_eq hne (funext fun j => by rw [heq])

theorem multiKroneckerDelta_eq_zero_of_not_injective_right
    {I J : Fin k → Fin n} (hJ : ¬Function.Injective J) :
    multiKroneckerDelta (R := R) I J = 0 := by
  unfold multiKroneckerDelta
  obtain ⟨j₁, j₂, heq, hne⟩ := Function.not_injective_iff.mp hJ
  exact Matrix.det_zero_of_column_eq hne (fun r => by rw [heq])

theorem multiKroneckerDelta_eq_zero
    {I J : Fin k → Fin n}
    (h : ∀ σ : Equiv.Perm (Fin k), I ≠ J ∘ ⇑σ) :
    multiKroneckerDelta (R := R) I J = 0 := by
  by_cases hI : Function.Injective I
  · by_cases hJ : Function.Injective J
    · have ⟨i, hi⟩ : ∃ i, ∀ j, I i ≠ J j := by
        by_contra hall
        push Not at hall
        choose f hf using hall
        have hf_inj : Function.Injective f :=
          fun a b hab => hI (by rw [hf a, hf b, hab])
        exact h (Equiv.ofBijective f
          ((Fintype.bijective_iff_injective_and_card f).mpr
            ⟨hf_inj, rfl⟩)) (funext hf)
      unfold multiKroneckerDelta
      exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => ite_eq_right (hi j))
    · exact multiKroneckerDelta_eq_zero_of_not_injective_right hJ
  · exact multiKroneckerDelta_eq_zero_of_not_injective_left hI

theorem multiKroneckerDelta_symm (I J : Fin k → Fin n) :
    multiKroneckerDelta (R := R) I J = multiKroneckerDelta J I := by
  unfold multiKroneckerDelta
  conv_lhs => erw [← Matrix.det_transpose]
  congr 1; ext i j
  change (if I j = J i then (1 : R) else 0) =
    (if J i = I j then 1 else 0)
  by_cases h : I j = J i
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (mt Eq.symm h)]

theorem multiKroneckerDelta_comp_perm_left
    (I : Fin k → Fin n) (J : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    multiKroneckerDelta (R := R) (I ∘ ⇑σ) J =
    (Equiv.Perm.sign σ : R) * multiKroneckerDelta I J := by
  unfold multiKroneckerDelta
  set M : Matrix (Fin k) (Fin k) R := fun i j => if I i = J j then 1 else 0
  have : (fun i j : Fin k => if (I ∘ ⇑σ) i = J j then (1 : R) else 0) = M.submatrix σ id := by
    ext i j
    rfl
  rw [this, Matrix.det_permute]

theorem multiKroneckerDelta_addCases_comm
    {d m n : ℕ} (I : Fin m → Fin d) (J : Fin n → Fin d)
    (v : Fin (m + n) → Fin d) :
    multiKroneckerDelta (R := R) (Fin.addCases J I)
      (v ∘ ⇑Fin.finAddCongr) =
    (-1 : R) ^ (m * n) *
      multiKroneckerDelta (Fin.addCases I J) v := by
  simp only [multiKroneckerDelta]
  erw [← Matrix.det_reindex_self Fin.finAddCongr]
  set τ := addCasesSwapPerm m n
  set M : Matrix (Fin (m + n)) (Fin (m + n)) R :=
    fun i j => if Fin.addCases I J i = v j then 1 else 0
  have h_eq : (Matrix.reindex Fin.finAddCongr Fin.finAddCongr)
      (fun i j =>
        if Fin.addCases J I i =
          (v ∘ ⇑Fin.finAddCongr) j then (1 : R) else 0) =
      M.submatrix τ id := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [      Function.comp_apply, M]
    have h_idx : @Fin.addCases n m (fun _ => Fin d) J I ((@Fin.finAddCongr n m).symm ⟨i, hi⟩) =
        @Fin.addCases m n (fun _ => Fin d) I J (τ ⟨i, hi⟩) := by
      unfold Fin.addCases Fin.finAddCongr finCongr τ addCasesSwapPerm
      simp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      by_cases h1 : i < n
      · simp only [h1, dite_true]
        have h2 : ¬(m + i < m) := by omega
        simp_all
      · simp only [h1, dite_false]
        have h2 : i - n < m := by omega
        simp_all
    change (if Fin.addCases J I (Fin.finAddCongr.symm ⟨i, hi⟩) = v ⟨j, hj⟩
      then (1 : R) else 0) =
      (if Fin.addCases I J (τ ⟨i, hi⟩) = v ⟨j, hj⟩ then 1 else 0)
    rw [h_idx]
  rw [h_eq, Matrix.det_permute]
  have h_sign : (↑(Equiv.Perm.sign τ) : R) = (-1 : R) ^ (m * n) := by
    rw [addCasesSwapPerm_sign]
    push_cast
    rfl
  rw [h_sign]

theorem multiKroneckerDelta_addCases_assoc
    {d m n p : ℕ} (I : Fin m → Fin d) (J : Fin n → Fin d) (K : Fin p → Fin d)
    (v : Fin (m + n + p) → Fin d) :
    multiKroneckerDelta (R := R)
      (fun i => Fin.addCases I (fun j => Fin.addCases J K j) i)
      (v ∘ ⇑Fin.finAssoc.symm) =
    multiKroneckerDelta
      (fun i => Fin.addCases (fun j => Fin.addCases I J j) K i) v := by
  have h_add (i : Fin (m + n + p)) :
      @Fin.addCases m (n + p) (fun _ => Fin d) I
          (fun j => @Fin.addCases n p (fun _ => Fin d) J K j)
          (@Fin.finAssoc m n p i) =
        @Fin.addCases (m + n) p (fun _ => Fin d)
          (fun j => @Fin.addCases m n (fun _ => Fin d) I J j) K i := by
    refine Fin.addCases ?_ ?_ i
    · intro q
      refine Fin.addCases ?_ ?_ q
      · intro a
        have h : @Fin.finAssoc m n p (Fin.castAdd p (Fin.castAdd n a)) =
            Fin.castAdd (n + p) a := by
          apply Fin.ext
          rfl
        rw [h]
        exact (@Fin.addCases_left m (n + p) (fun _ => Fin d) I
          (fun j => @Fin.addCases n p (fun _ => Fin d) J K j) a).trans
          ((@Fin.addCases_left m n (fun _ => Fin d) I J a).symm.trans
            (@Fin.addCases_left (m + n) p (fun _ => Fin d)
              (fun j => @Fin.addCases m n (fun _ => Fin d) I J j)
              K (Fin.castAdd n a)).symm)
      · intro b
        have h : @Fin.finAssoc m n p (Fin.castAdd p (Fin.natAdd m b)) =
            Fin.natAdd m (Fin.castAdd p b) := by
          apply Fin.ext
          rfl
        rw [h]
        exact (@Fin.addCases_right m (n + p) (fun _ => Fin d) I
          (fun j => @Fin.addCases n p (fun _ => Fin d) J K j)
          (Fin.castAdd p b)).trans
          ((@Fin.addCases_left n p (fun _ => Fin d) J K b).trans
            ((@Fin.addCases_right m n (fun _ => Fin d) I J b).symm.trans
              (@Fin.addCases_left (m + n) p (fun _ => Fin d)
                (fun j => @Fin.addCases m n (fun _ => Fin d) I J j)
                K (Fin.natAdd m b)).symm))
    · intro c
      have h : @Fin.finAssoc m n p (Fin.natAdd (m + n) c) =
          Fin.natAdd m (Fin.natAdd n c) := by
        apply Fin.ext
        change (m + n) + c = m + (n + c)
        omega
      rw [h]
      exact (@Fin.addCases_right m (n + p) (fun _ => Fin d) I
        (fun j => @Fin.addCases n p (fun _ => Fin d) J K j)
        (Fin.natAdd n c)).trans
        ((@Fin.addCases_right n p (fun _ => Fin d) J K c).trans
          (@Fin.addCases_right (m + n) p (fun _ => Fin d)
            (fun j => @Fin.addCases m n (fun _ => Fin d) I J j) K c).symm)
  simp only [multiKroneckerDelta]
  erw [← Matrix.det_reindex_self Fin.finAssoc]
  congr 1
  ext i j
  change
    (if Fin.addCases I (fun q => Fin.addCases J K q) i =
        v ((@Fin.finAssoc m n p).symm j) then (1 : R) else 0) =
      (if Fin.addCases (fun q => Fin.addCases I J q) K
          ((@Fin.finAssoc m n p).symm i) =
        v ((@Fin.finAssoc m n p).symm j) then 1 else 0)
  rw [← h_add ((@Fin.finAssoc m n p).symm i), Equiv.apply_symm_apply]

variable {𝕜 : Type*} [Field 𝕜]

open Classical in
theorem multiKroneckerDelta_cauchyBinet [CharZero 𝕜]
    {d m p : ℕ} (I : Fin m → Fin d) (J : Fin p → Fin d) (v : Fin (m + p) → Fin d) :
    ((↑(m.factorial * p.factorial) : 𝕜))⁻¹ •
      ∑ σ : Equiv.Perm (Fin (m + p)),
        Equiv.Perm.sign σ • (multiKroneckerDelta (R := 𝕜) I (v ∘ ⇑σ ∘ Fin.castAdd p) *
          multiKroneckerDelta (R := 𝕜) J (v ∘ ⇑σ ∘ Fin.natAdd m)) =
    multiKroneckerDelta (Fin.addCases I J) v := by
  have h_ne : (↑(m.factorial * p.factorial) : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos p)).ne'
  rw [inv_smul_eq_iff₀ h_ne]
  let A (σ : Equiv.Perm (Fin (m + p))) : Matrix (Fin m) (Fin m) 𝕜 :=
    fun i j => if I i = v (σ (Fin.castAdd p j)) then 1 else 0
  let B (σ : Equiv.Perm (Fin (m + p))) : Matrix (Fin p) (Fin p) 𝕜 :=
    fun i j => if J i = v (σ (Fin.natAdd m j)) then 1 else 0
  set M : Matrix (Fin (m + p)) (Fin (m + p)) 𝕜 :=
    fun a b => if Fin.addCases I J a = v b then 1 else 0 with hM_def
  change
    ∑ σ : Equiv.Perm (Fin (m + p)),
        Equiv.Perm.sign σ • (Matrix.det (A σ) * Matrix.det (B σ)) =
      (↑(m.factorial * p.factorial) : 𝕜) • Matrix.det M
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul,
    Nat.cast_smul_eq_nsmul 𝕜, nsmul_eq_mul]
  have h1 : ∀ (α : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin (m + p))) (i : Fin m),
      A σ (α i) i =
      M (Fin.castAdd p (α i)) (σ (Fin.castAdd p i)) :=
    fun _ _ _ => by simp [A, hM_def, Fin.addCases_left]
  have h2 : ∀ (β : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin (m + p))) (j : Fin p),
      B σ (β j) j =
      M (Fin.natAdd m (β j)) (σ (Fin.natAdd m j)) :=
    fun _ _ _ => by simp [B, hM_def, Fin.addCases_right]
  simp_rw [h1, h2]
  have h_inner : ∀ α : Equiv.Perm (Fin m), ∀ β : Equiv.Perm (Fin p),
      ∀ σ : Equiv.Perm (Fin (m + p)),
      ↑↑(Equiv.Perm.sign σ) * (↑↑(Equiv.Perm.sign α) *
        ∏ i, M (Fin.castAdd p (α i)) (σ (Fin.castAdd p i))) *
      (↑↑(Equiv.Perm.sign β) *
        ∏ i, M (Fin.natAdd m (β i)) (σ (Fin.natAdd m i))) =
      ↑↑(Equiv.Perm.sign α) * ↑↑(Equiv.Perm.sign β) *
      (↑↑(Equiv.Perm.sign σ) *
        ((∏ i, M (Fin.castAdd p (α i)) (σ (Fin.castAdd p i))) *
         (∏ i, M (Fin.natAdd m (β i)) (σ (Fin.natAdd m i))))) := by
    intros; ring
  have h_sum : ∀ α : Equiv.Perm (Fin m), ∀ β : Equiv.Perm (Fin p),
      ∑ σ : Equiv.Perm (Fin (m + p)),
        ↑↑(Equiv.Perm.sign σ) * (↑↑(Equiv.Perm.sign α) *
          ∏ i, M (Fin.castAdd p (α i)) (σ (Fin.castAdd p i))) *
        (↑↑(Equiv.Perm.sign β) *
          ∏ i, M (Fin.natAdd m (β i)) (σ (Fin.natAdd m i))) =
      M.det := by
    intro α β
    simp_rw [h_inner α β, ← Finset.mul_sum, inner_sum_eq_det M α β]
    have hsα : (↑↑(Equiv.Perm.sign α) : 𝕜) * ↑↑(Equiv.Perm.sign α) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign α) with h | h <;> simp [h]
    have hsβ : (↑↑(Equiv.Perm.sign β) : 𝕜) * ↑↑(Equiv.Perm.sign β) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign β) with h | h <;> simp [h]
    calc ↑↑(Equiv.Perm.sign α) * ↑↑(Equiv.Perm.sign β) *
          (↑↑(Equiv.Perm.sign α) * ↑↑(Equiv.Perm.sign β) * M.det)
        = (↑↑(Equiv.Perm.sign α) * ↑↑(Equiv.Perm.sign α)) *
          ((↑↑(Equiv.Perm.sign β) * ↑↑(Equiv.Perm.sign β)) * M.det) := by ring
      _ = 1 * (1 * M.det) := by rw [hsα, hsβ]
      _ = M.det := by ring
  simp_rw [Fintype.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Equiv.Perm (Fin (m + p))))]
  simp_rw [show ∀ α : Equiv.Perm (Fin m),
    ∑ σ : Equiv.Perm (Fin (m + p)), ∑ β : Equiv.Perm (Fin p),
      ↑↑(Equiv.Perm.sign σ) *
        ((↑↑(Equiv.Perm.sign α) * ∏ i, M (Fin.castAdd p (α i)) (σ (Fin.castAdd p i))) *
          (↑↑(Equiv.Perm.sign β) * ∏ i, M (Fin.natAdd m (β i)) (σ (Fin.natAdd m i)))) =
    ∑ β : Equiv.Perm (Fin p), ∑ σ : Equiv.Perm (Fin (m + p)),
      ↑↑(Equiv.Perm.sign σ) *
        ((↑↑(Equiv.Perm.sign α) * ∏ i, M (Fin.castAdd p (α i)) (σ (Fin.castAdd p i))) *
          (↑↑(Equiv.Perm.sign β) * ∏ i, M (Fin.natAdd m (β i)) (σ (Fin.natAdd m i))))
    from fun _ => Finset.sum_comm]
  simp_rw [show ∀ (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin p))
    (σ : Equiv.Perm (Fin (m + p))),
    ↑↑(Equiv.Perm.sign σ) *
      ((↑↑(Equiv.Perm.sign α) * ∏ i, M (Fin.castAdd p (α i)) (σ (Fin.castAdd p i))) *
        (↑↑(Equiv.Perm.sign β) * ∏ i, M (Fin.natAdd m (β i)) (σ (Fin.natAdd m i)))) =
    ↑↑(Equiv.Perm.sign σ) * (↑↑(Equiv.Perm.sign α) *
      ∏ i, M (Fin.castAdd p (α i)) (σ (Fin.castAdd p i))) *
    (↑↑(Equiv.Perm.sign β) *
      ∏ i, M (Fin.natAdd m (β i)) (σ (Fin.natAdd m i))) from fun _ _ _ => by ring,
    h_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [show M.det = ∑ σ, ↑↑(Equiv.Perm.sign σ) *
    ∏ i, (if Fin.addCases I J (σ i) = v i then (1 : 𝕜) else 0) from by
      rw [Matrix.det_apply]; congr 1; ext σ
      simp [Units.smul_def, zsmul_eq_mul, hM_def]]
  simp only [Finset.smul_sum, nsmul_eq_mul, Nat.cast_mul]
  congr 1; ext σ; ring

end Fin
end
-- ====== end DifferentialGeometry/Tensor/Alternating/Coordinates/MultiKroneckerDelta.lean ======
