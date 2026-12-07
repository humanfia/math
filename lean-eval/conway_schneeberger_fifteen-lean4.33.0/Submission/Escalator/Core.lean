import Submission.Helpers

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

open Submission.Helpers

def gram {n r : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  Bᵀ * Q * B

theorem evalQ_eq_dotProduct_mulVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ℤ) : evalQ Q x = x ⬝ᵥ (Q *ᵥ x) := by
  classical
  simp only [evalQ, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem evalQ_gram {n r : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin r) ℤ) (x : Fin r → ℤ) :
    evalQ (gram Q B) x = evalQ Q (B *ᵥ x) := by
  rw [evalQ_eq_dotProduct_mulVec, evalQ_eq_dotProduct_mulVec]
  calc
    x ⬝ᵥ (gram Q B *ᵥ x) =
        x ⬝ᵥ (Bᵀ *ᵥ (Q *ᵥ (B *ᵥ x))) := by simp [gram, Matrix.mul_assoc]
    _ = (Q *ᵥ (B *ᵥ x)) ⬝ᵥ (B *ᵥ x) :=
      Matrix.dotProduct_transpose_mulVec B x (Q *ᵥ (B *ᵥ x))
    _ = (B *ᵥ x) ⬝ᵥ (Q *ᵥ (B *ᵥ x)) := dotProduct_comm _ _

theorem gram_mul {n r s : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin r) ℤ) (C : Matrix (Fin r) (Fin s) ℤ) :
    gram (gram Q B) C = gram Q (B * C) := by
  simp only [gram, Matrix.transpose_mul, Matrix.mul_assoc]

theorem gram_posDef {n r : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin n) (Fin r) ℤ} (hQ : Q.PosDef)
    (hB : Function.Injective B.mulVec) : (gram Q B).PosDef := by
  simpa [gram] using hQ.conjTranspose_mul_mul_same hB

theorem gram_posSemidef {n r : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (B : Matrix (Fin n) (Fin r) ℤ) (hQ : Q.PosDef) : (gram Q B).PosSemidef := by
  simpa [gram] using hQ.posSemidef.conjTranspose_mul_mul_same B

theorem mulVec_injective_of_gram_mulVec_injective {n r : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℤ) (basis : Matrix (Fin n) (Fin r) ℤ)
    (hinjective : Function.Injective (gram Q basis).mulVec) :
    Function.Injective basis.mulVec := by
  intro x y hxy
  apply hinjective
  simpa only [gram, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using
    congrArg (fun z => (basisᵀ * Q) *ᵥ z) hxy

theorem posSemidef_offDiag_sq_le {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hQ : Q.PosSemidef) {i j : Fin n} (hii : 0 < Q i i) :
    Q i j ^ 2 ≤ Q i i * Q j j := by
  let e : Fin 2 → Fin n := ![i, j]
  have hsub : (Q.submatrix e e).PosSemidef := hQ.submatrix e
  have hsymm : Q j i = Q i j := by
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M j i) hQ.isHermitian
    simpa using hentry.symm
  let x : Fin 2 → ℤ := ![Q i j, -Q i i]
  have hnonnegative := hsub.dotProduct_mulVec_nonneg x
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hnonnegative
  simp [e, x, hsymm] at hnonnegative
  nlinarith

theorem posDef_offDiag_sq_lt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hQ : Q.PosDef) {i j : Fin n} (hij : i ≠ j) :
    Q i j ^ 2 < Q i i * Q j j := by
  let e : Fin 2 → Fin n := ![i, j]
  have he : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [e]
  have hsub : (Q.submatrix e e).PosDef := hQ.submatrix he
  have hii : 0 < Q i i := by
    simpa [e] using hsub.diag_pos (i := (0 : Fin 2))
  have hsymm : Q j i = Q i j := by
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M j i) hQ.isHermitian
    simpa using hentry.symm
  let x : Fin 2 → ℤ := ![Q i j, -Q i i]
  have hx : x ≠ 0 := by
    intro hx
    have hxone := congrFun hx 1
    simp [x] at hxone
    omega
  have hpositive := hsub.dotProduct_mulVec_pos hx
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hpositive
  simp [e, x, hsymm] at hpositive
  nlinarith

theorem represents_of_gram {n r : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin n) (Fin r) ℤ} {m : ℤ} (h : Represents (gram Q B) m) :
    Represents Q m := by
  obtain ⟨x, hx⟩ := h
  exact ⟨B *ᵥ x, (evalQ_gram Q B x).symm.trans hx⟩

theorem represents_gram_iff_of_surjective {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : Function.Surjective B.mulVec) {m : ℤ} :
    Represents (gram Q B) m ↔ Represents Q m := by
  constructor
  · exact represents_of_gram
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hB x
    exact ⟨y, (evalQ_gram Q B y).trans hx⟩

theorem represents_gram_iff_of_isUnit {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsUnit B) {m : ℤ} :
    Represents (gram Q B) m ↔ Represents Q m :=
  represents_gram_iff_of_surjective (Matrix.mulVec_surjective_iff_isUnit.mpr hB)

theorem universal_gram_iff_of_isUnit {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsUnit B) :
    IsUniversal (gram Q B) ↔ IsUniversal Q := by
  simp only [IsUniversal, represents_gram_iff_of_isUnit hB]

structure EmbeddedNode {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (r : ℕ) where
  basis : Matrix (Fin n) (Fin r) ℤ
  injective : Function.Injective basis.mulVec

def EmbeddedNode.form {n r : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (node : EmbeddedNode Q r) : Matrix (Fin r) (Fin r) ℤ :=
  gram Q node.basis

def EmbeddedNode.rebase {n r : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (node : EmbeddedNode Q r) (change : Matrix (Fin r) (Fin r) ℤ)
    (hchange : Function.Injective change.mulVec) : EmbeddedNode Q r where
  basis := node.basis * change
  injective x y hxy := by
    apply hchange
    apply node.injective
    simpa only [Matrix.mulVec_mulVec] using hxy

theorem EmbeddedNode.rebase_form {n r : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (node : EmbeddedNode Q r) (change : Matrix (Fin r) (Fin r) ℤ)
    (hchange : Function.Injective change.mulVec) :
    (node.rebase change hchange).form = gram node.form change := by
  simp only [EmbeddedNode.form, EmbeddedNode.rebase, gram_mul]

theorem EmbeddedNode.exists_normalized_rebase {n r : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (node : EmbeddedNode Q r)
    (canonical : Matrix (Fin r) (Fin r) ℤ) (change : Matrix (Fin r) (Fin r) ℤ)
    (hchange : IsUnit change) (hform : gram canonical change = node.form) :
    ∃ normalized : EmbeddedNode Q r, normalized.form = canonical := by
  have hchangeDet : IsUnit change.det := (Matrix.isUnit_iff_isUnit_det change).mp hchange
  have hchangeInv : IsUnit change⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hchange
  let normalized := node.rebase change⁻¹ (Matrix.mulVec_injective_of_isUnit hchangeInv)
  refine ⟨normalized, ?_⟩
  change (node.rebase change⁻¹ _).form = canonical
  rw [node.rebase_form, ← hform, gram_mul, change.mul_nonsing_inv hchangeDet]
  simp [gram]

theorem EmbeddedNode.rebase_universal_iff_of_isUnit {n r : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (node : EmbeddedNode Q r)
    (change : Matrix (Fin r) (Fin r) ℤ) (hchange : IsUnit change) :
    IsUniversal (node.rebase change
      (Matrix.mulVec_injective_of_isUnit hchange)).form ↔ IsUniversal node.form := by
  rw [node.rebase_form]
  exact universal_gram_iff_of_isUnit hchange

theorem EmbeddedNode.posDef {n r : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (node : EmbeddedNode Q r) (hQ : Q.PosDef) : node.form.PosDef :=
  gram_posDef hQ node.injective

theorem EmbeddedNode.represents_ambient {n r : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (node : EmbeddedNode Q r) {m : ℤ} (h : Represents node.form m) : Represents Q m :=
  represents_of_gram h

theorem EmbeddedNode.universal_ambient {n r : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (node : EmbeddedNode Q r) (h : IsUniversal node.form) : IsUniversal Q := by
  intro m hm
  exact node.represents_ambient (h m hm)

theorem EmbeddedNode.truant_le_ambient {n r : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (node : EmbeddedNode Q r) (hnode : ¬ IsUniversal node.form)
    (hQ : ¬ IsUniversal Q) : truant node.form hnode ≤ truant Q hQ := by
  classical
  apply Nat.find_min' (exists_missing_of_not_universal hnode)
  exact ⟨truant_pos hQ, fun hrep => truant_not_represents hQ (node.represents_ambient hrep)⟩

theorem EmbeddedNode.represents_truant_ambient_of_lt {n r : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (node : EmbeddedNode Q r)
    (hnode : ¬ IsUniversal node.form) (hQ : ¬ IsUniversal Q)
    (hlt : truant node.form hnode < truant Q hQ) :
    Represents Q (truant node.form hnode : ℤ) :=
  represents_of_lt_truant hQ (truant_pos hnode) hlt

end Submission.Escalator
