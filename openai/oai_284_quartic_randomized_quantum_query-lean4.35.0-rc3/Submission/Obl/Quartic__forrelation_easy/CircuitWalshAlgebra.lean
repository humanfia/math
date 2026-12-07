import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_easy
namespace WeightedChain

variable {α R : Type*} [Fintype α] [CommSemiring R]

/-- A sum over tuples can be split into its first coordinate and its tail. -/
theorem sum_cons {r : ℕ} (f : (Fin (r + 1) → α) → R) :
    (∑ p, f p) = ∑ i, ∑ p : Fin r → α, f (Fin.cons i p) := by
  rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => α)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

/-- The product of the vertex weights and edge weights on a path. -/
def weight {r : ℕ} (K : α → α → R) (z : Fin (r + 1) → α → R)
    (p : Fin (r + 1) → α) : R :=
  (∏ h, z h (p h)) * (∏ h : Fin r, K (p h.castSucc) (p h.succ))

/-- Recursive diagonal multiplication followed by a kernel multiplication. -/
def vector (K : α → α → R) : (r : ℕ) → (Fin (r + 1) → α → R) → α → R
  | 0, z, i => z 0 i
  | r + 1, z, i => z 0 i * ∑ j, K i j * vector K r (fun h => z h.succ) j

omit [Fintype α] in
theorem weight_cons {r : ℕ} (K : α → α → R) (z : Fin (r + 2) → α → R)
    (i : α) (p : Fin (r + 1) → α) :
    weight K z (Fin.cons i p) =
      z 0 i * K i (p 0) * weight K (fun h => z h.succ) p := by
  simp only [weight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.castSucc_zero, Fin.castSucc_succ]
  ac_rfl

/-- Expanding a chain of diagonal and kernel multiplications gives the path sum.
The arbitrary starting weight lets the induction retain the first edge. -/
theorem sum_vector (K : α → α → R) (r : ℕ) (z : Fin (r + 1) → α → R)
    (start : α → R) :
    (∑ i, start i * vector K r z i) =
      ∑ p : Fin (r + 1) → α, start (p 0) * weight K z p := by
  induction r generalizing start with
  | zero =>
      rw [sum_cons]
      simp [vector, weight]
  | succ r ih =>
      calc
        _ = ∑ i, ∑ j, (start i * z 0 i * K i j) *
            vector K r (fun h => z h.succ) j := by
          simp only [vector, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ac_rfl
        _ = ∑ i, ∑ p : Fin (r + 1) → α,
            (start i * z 0 i * K i (p 0)) * weight K (fun h => z h.succ) p := by
          apply Finset.sum_congr rfl
          intro i _
          exact ih (fun h => z h.succ) (fun j => start i * z 0 i * K i j)
        _ = ∑ i, ∑ p : Fin (r + 1) → α,
            start i * weight K z (Fin.cons i p) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro p _
          rw [weight_cons]
          ac_rfl
        _ = _ := by
          rw [sum_cons]
          simp only [Fin.cons_zero]

theorem path_sum (K : α → α → R) (r : ℕ) (z : Fin (r + 1) → α → R) :
    (∑ p : Fin (r + 1) → α,
      (∏ h, z h (p h)) * (∏ h : Fin r, K (p h.castSucc) (p h.succ))) =
      ∑ i, vector K r z i := by
  simpa only [one_mul, weight] using (sum_vector K r z (fun _ => 1)).symm


/-- Scaling the kernel scales a chain by one copy of the scalar per edge. -/
theorem vector_scale_kernel (K : α → α → R) (c : R) (r : ℕ)
    (z : Fin (r + 1) → α → R) (i : α) :
    vector (fun a b => c * K a b) r z i = c ^ r * vector K r z i := by
  induction r generalizing i with
  | zero => simp [vector]
  | succ r ih =>
      simp only [vector, ih]
      calc
        _ = (c * c ^ r) * (z 0 i * ∑ j, K i j * vector K r (fun h => z h.succ) j) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ac_rfl
        _ = _ := by rw [pow_succ']

/-- The normalized kernel has the same explicit path expansion with the
normalizing scalar factored out. -/
theorem normalized_path_sum (K : α → α → R) (c : R) (r : ℕ)
    (z : Fin (r + 1) → α → R) :
    (∑ i, vector (fun a b => c * K a b) r z i) =
      c ^ r * ∑ p : Fin (r + 1) → α, weight K z p := by
  simp only [vector_scale_kernel, ← Finset.mul_sum]
  rw [← path_sum]
  rfl

/-- Ring homomorphisms commute with the exact finite calculation. -/
theorem map_vector {S : Type*} [CommSemiring S] (f : R →+* S)
    (K : α → α → R) (r : ℕ) (z : Fin (r + 1) → α → R) (i : α) :
    f (vector K r z i) =
      vector (fun a b => f (K a b)) r (fun h a => f (z h a)) i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp [vector, ih, map_sum]

end WeightedChain
end Submission.Obl.Quartic__forrelation_easy
