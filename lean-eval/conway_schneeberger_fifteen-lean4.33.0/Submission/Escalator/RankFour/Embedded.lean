import Submission.Escalator.RankFour

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem
open scoped Matrix

namespace Submission.Escalator

def appendVector {n : ℕ} (basis : Matrix (Fin n) (Fin 3) ℤ)
    (vector : Fin n → ℤ) : Matrix (Fin n) (Fin 4) ℤ :=
  fun i j => ![basis i 0, basis i 1, basis i 2, vector i] j

theorem appendVector_mulVec {n : ℕ} (basis : Matrix (Fin n) (Fin 3) ℤ)
    (vector : Fin n → ℤ) (coefficients : Fin 4 → ℤ) :
    appendVector basis vector *ᵥ coefficients =
      basis *ᵥ ![coefficients 0, coefficients 1, coefficients 2] +
        coefficients 3 • vector := by
  ext i
  simp [appendVector, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

theorem gram_appendVector_top {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (basis : Matrix (Fin n) (Fin 3) ℤ) (vector : Fin n → ℤ) (i j : Fin 3) :
    gram Q (appendVector basis vector) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      gram Q basis i j := by
  fin_cases i <;> fin_cases j <;>
    simp [gram, appendVector, Matrix.mul_apply]

theorem gram_appendVector_last {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (basis : Matrix (Fin n) (Fin 3) ℤ) (vector : Fin n → ℤ) :
    gram Q (appendVector basis vector) 3 3 = evalQ Q vector := by
  simp [gram, appendVector, Matrix.mul_apply, evalQ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

def appendVectorCross {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (basis : Matrix (Fin n) (Fin 3) ℤ) (vector : Fin n → ℤ) : Fin 3 → ℤ :=
  fun i => gram Q (appendVector basis vector) ⟨i.val, by omega⟩ 3

theorem gram_appendVector_eq_extension {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hQ : Q.PosDef) (node : EmbeddedNode Q 3) (index : Fin 9)
    (hform : node.form = ternaryEscalatorForm index) (vector : Fin n → ℤ)
    (hnorm : evalQ Q vector = (ternaryEscalatorTruant index : ℤ)) :
    gram Q (appendVector node.basis vector) =
      rankFourExtensionForm index (appendVectorCross Q node.basis vector) := by
  have hsemidef : (gram Q (appendVector node.basis vector)).PosSemidef :=
    gram_posSemidef (appendVector node.basis vector) hQ
  have hsymm (i : Fin 3) :
      gram Q (appendVector node.basis vector) 3 ⟨i.val, by omega⟩ =
        gram Q (appendVector node.basis vector) ⟨i.val, by omega⟩ 3 := by
    have hentry := congrArg
      (fun M : Matrix (Fin 4) (Fin 4) ℤ => M 3 ⟨i.val, by omega⟩)
      hsemidef.isHermitian
    simpa using hentry.symm
  have htop (i j : Fin 3) :
      gram Q (appendVector node.basis vector) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
        ternaryEscalatorForm index i j := by
    rw [gram_appendVector_top]
    exact congrFun (congrFun hform i) j
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · change gram Q (appendVector node.basis vector) 0 0 = ternaryEscalatorForm index 0 0
    exact htop 0 0
  · change gram Q (appendVector node.basis vector) 0 1 = ternaryEscalatorForm index 0 1
    exact htop 0 1
  · change gram Q (appendVector node.basis vector) 0 2 = ternaryEscalatorForm index 0 2
    exact htop 0 2
  · change gram Q (appendVector node.basis vector) 0 3 =
      gram Q (appendVector node.basis vector) 0 3
    rfl
  · change gram Q (appendVector node.basis vector) 1 0 = ternaryEscalatorForm index 1 0
    exact htop 1 0
  · change gram Q (appendVector node.basis vector) 1 1 = ternaryEscalatorForm index 1 1
    exact htop 1 1
  · change gram Q (appendVector node.basis vector) 1 2 = ternaryEscalatorForm index 1 2
    exact htop 1 2
  · change gram Q (appendVector node.basis vector) 1 3 =
      gram Q (appendVector node.basis vector) 1 3
    rfl
  · change gram Q (appendVector node.basis vector) 2 0 = ternaryEscalatorForm index 2 0
    exact htop 2 0
  · change gram Q (appendVector node.basis vector) 2 1 = ternaryEscalatorForm index 2 1
    exact htop 2 1
  · change gram Q (appendVector node.basis vector) 2 2 = ternaryEscalatorForm index 2 2
    exact htop 2 2
  · change gram Q (appendVector node.basis vector) 2 3 =
      gram Q (appendVector node.basis vector) 2 3
    rfl
  · change gram Q (appendVector node.basis vector) 3 0 =
      gram Q (appendVector node.basis vector) 0 3
    exact hsymm 0
  · change gram Q (appendVector node.basis vector) 3 1 =
      gram Q (appendVector node.basis vector) 1 3
    exact hsymm 1
  · change gram Q (appendVector node.basis vector) 3 2 =
      gram Q (appendVector node.basis vector) 2 3
    exact hsymm 2
  · change gram Q (appendVector node.basis vector) 3 3 =
      (ternaryEscalatorTruant index : ℤ)
    exact (gram_appendVector_last Q node.basis vector).trans hnorm

theorem embeddedTruantExtension_cross_bound_le {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (node : EmbeddedNode Q 3)
    (index : Fin 9) (hform : node.form = ternaryEscalatorForm index)
    (vector : Fin n → ℤ)
    (hnorm : evalQ Q vector = (ternaryEscalatorTruant index : ℤ)) :
    ∀ i, appendVectorCross Q node.basis vector i ^ 2 ≤
      ternaryEscalatorForm index i i * ternaryEscalatorTruant index := by
  have hextension := gram_appendVector_eq_extension hQ node index hform vector hnorm
  have hsemidef := gram_posSemidef (appendVector node.basis vector) hQ
  rw [hextension] at hsemidef
  have hparent := node.posDef hQ
  rw [hform] at hparent
  intro i
  let i4 : Fin 4 := ⟨i.val, by omega⟩
  have hdiag : 0 < rankFourExtensionForm index
      (appendVectorCross Q node.basis vector) i4 i4 := by
    fin_cases i <;> simpa [rankFourExtensionForm, i4] using hparent.diag_pos
  have hbound := posSemidef_offDiag_sq_le hsemidef
    (i := i4) (j := (3 : Fin 4)) hdiag
  fin_cases i <;> simpa [rankFourExtensionForm, i4] using hbound

theorem appendVector_injective_of_truant {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (node : EmbeddedNode Q 3)
    (index : Fin 9) (hform : node.form = ternaryEscalatorForm index)
    (vector : Fin n → ℤ)
    (hnorm : evalQ Q vector = (ternaryEscalatorTruant index : ℤ)) :
    Function.Injective (appendVector node.basis vector).mulVec := by
  let cross := appendVectorCross Q node.basis vector
  have hbound : ∀ i, cross i ^ 2 ≤
      ternaryEscalatorForm index i i * ternaryEscalatorTruant index :=
    embeddedTruantExtension_cross_bound_le hQ node index hform vector hnorm
  have hdisc := rankFourExtension_discriminant_ne_zero_of_weak_bound index cross hbound
  have hinjective := rankFourExtension_mulVec_injective index cross hdisc
  have hextension := gram_appendVector_eq_extension hQ node index hform vector hnorm
  intro x y hxy
  apply hinjective
  rw [← hextension]
  simpa only [gram, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using
    congrArg (fun z => ((appendVector node.basis vector)ᵀ * Q) *ᵥ z) hxy

theorem embeddedTruantExtension_normalizes {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hQ : Q.PosDef) (node : EmbeddedNode Q 3) (index : Fin 9)
    (hform : node.form = ternaryEscalatorForm index) (vector : Fin n → ℤ)
    (hnorm : evalQ Q vector = (ternaryEscalatorTruant index : ℤ)) :
    ∃ certificate ∈ ternaryEscalatorCertificates,
      ∃ change : Matrix (Fin 4) (Fin 4) ℤ, IsUnit change ∧
        gram certificate.quaternaryForm change =
          gram Q (appendVector node.basis vector) := by
  have hinjective := appendVector_injective_of_truant hQ node index hform vector hnorm
  have hextension := gram_appendVector_eq_extension hQ node index hform vector hnorm
  have hpos := gram_posDef hQ hinjective
  rw [hextension] at hpos
  obtain ⟨certificate, hcertificate, change, hchange, hnormalized⟩ :=
    rankFourExtension_normalizes index (appendVectorCross Q node.basis vector) hpos
  exact ⟨certificate, hcertificate, change, hchange, hnormalized.trans hextension.symm⟩

theorem embeddedTruantExtension_certifiedNode {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (node : EmbeddedNode Q 3)
    (index : Fin 9) (hform : node.form = ternaryEscalatorForm index)
    (vector : Fin n → ℤ)
    (hnorm : evalQ Q vector = (ternaryEscalatorTruant index : ℤ)) :
    ∃ certificate ∈ ternaryEscalatorCertificates,
      ∃ normalized : EmbeddedNode Q 4, normalized.form = certificate.quaternaryForm := by
  obtain ⟨certificate, hcertificate, change, hchange, hnormalized⟩ :=
    embeddedTruantExtension_normalizes hQ node index hform vector hnorm
  have hinjective := appendVector_injective_of_truant hQ node index hform vector hnorm
  let extension : EmbeddedNode Q 4 := ⟨appendVector node.basis vector, hinjective⟩
  have hchangeDet : IsUnit change.det := (Matrix.isUnit_iff_isUnit_det change).mp hchange
  have hchangeInv : IsUnit change⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hchange
  let normalized := extension.rebase change⁻¹ (Matrix.mulVec_injective_of_isUnit hchangeInv)
  refine ⟨certificate, hcertificate, normalized, ?_⟩
  change (extension.rebase change⁻¹ _).form = certificate.quaternaryForm
  rw [extension.rebase_form]
  change gram (gram Q (appendVector node.basis vector)) change⁻¹ = _
  rw [← hnormalized, gram_mul, change.mul_nonsing_inv hchangeDet]
  simp [gram]

theorem embeddedTruantExtension_universal_iff_certificate {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (node : EmbeddedNode Q 3)
    (index : Fin 9) (hform : node.form = ternaryEscalatorForm index)
    (vector : Fin n → ℤ)
    (hnorm : evalQ Q vector = (ternaryEscalatorTruant index : ℤ)) :
    ∃ certificate ∈ ternaryEscalatorCertificates,
      IsUniversal (gram Q (appendVector node.basis vector)) ↔
        IsUniversal certificate.quaternaryForm := by
  obtain ⟨certificate, hcertificate, change, hchange, hnormalized⟩ :=
    embeddedTruantExtension_normalizes hQ node index hform vector hnorm
  refine ⟨certificate, hcertificate, ?_⟩
  rw [← hnormalized]
  exact universal_gram_iff_of_isUnit hchange

end Submission.Escalator
