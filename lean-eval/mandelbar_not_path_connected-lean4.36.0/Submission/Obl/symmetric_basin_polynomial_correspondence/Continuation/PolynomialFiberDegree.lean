import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.TantibarContinuation

open Set Filter Function Topology
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- The number of distinct points in a polynomial fiber is at most its degree. -/
theorem polynomial_fiber_finset_bound (p : Polynomial ℂ) (hp : p.natDegree ≠ 0)
    (y : ℂ) (K : Finset ℂ) (hK : ∀ x ∈ K, p.eval x = y) : K.card ≤ p.natDegree := by
  have hpc : p - Polynomial.C y ≠ 0 := by
    intro he
    have hd := Polynomial.natDegree_sub_C (p := p) (a := y)
    rw [he] at hd
    exact hp hd.symm
  have hroots : K.val ⊆ (p - Polynomial.C y).roots := by
    intro x hx
    apply (Polynomial.mem_roots hpc).mpr
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, hK x hx, sub_self]
  simpa only [Polynomial.natDegree_sub_C] using Polynomial.card_le_degree_of_subset_roots hroots

/-- The degree bound multiplies for a product of two polynomial maps. -/
theorem polynomial_product_fiber_finset_bound (p q : Polynomial ℂ)
    (hp : p.natDegree ≠ 0) (hq : q.natDegree ≠ 0)
    (y : ℂ × ℂ) (K : Finset (ℂ × ℂ))
    (hK : ∀ x ∈ K, (p.eval x.1, q.eval x.2) = y) :
    K.card ≤ p.natDegree * q.natDegree := by
  classical
  have hpK : (K.image Prod.fst).card ≤ p.natDegree := polynomial_fiber_finset_bound p hp y.1 _ (by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact congrArg Prod.fst (hK w hw))
  have hqK : (K.image Prod.snd).card ≤ q.natDegree := polynomial_fiber_finset_bound q hq y.2 _ (by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact congrArg Prod.snd (hK w hw))
  have hsub : K ⊆ (K.image Prod.fst) ×ˢ (K.image Prod.snd) := by
    intro x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
  calc K.card ≤ ((K.image Prod.fst) ×ˢ (K.image Prod.snd)).card := Finset.card_le_card hsub
       _ = (K.image Prod.fst).card * (K.image Prod.snd).card := Finset.card_product _ _
       _ ≤ p.natDegree * q.natDegree := Nat.mul_le_mul hpK hqK

/-- The product of the two degree-1024 return maps has uniformly bounded fibers. -/
theorem tantibar_return_product_fiber_bound (c : ℂ) (y : ℂ × ℂ) (K : Finset (ℂ × ℂ))
    (hK : ∀ x ∈ K, Prod.map ((Tantibar c)^[10]) ((Tantibar (conj c))^[10]) x = y) :
    K.card ≤ 1024 * 1024 := by
  let p := Submission.Obl.equal_degree_semiconjugacy_rigidity.returnPoly c
  let q := Submission.Obl.equal_degree_semiconjugacy_rigidity.returnPoly (conj c)
  have hp : p.natDegree = 1024 := Submission.Obl.equal_degree_semiconjugacy_rigidity.natDegree_returnPoly c
  have hq : q.natDegree = 1024 := Submission.Obl.equal_degree_semiconjugacy_rigidity.natDegree_returnPoly (conj c)
  have h := polynomial_product_fiber_finset_bound p q (by rw [hp]; norm_num)
    (by rw [hq]; norm_num) y K (by
      intro x hx
      have he := hK x hx
      change ((Tantibar c)^[10] x.1, (Tantibar (conj c))^[10] x.2) = y at he
      simpa only [p, q, Submission.Obl.equal_degree_semiconjugacy_rigidity.eval_returnPoly,
        Prod.map_apply] using he)
  simpa only [hp, hq] using h

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
