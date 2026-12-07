import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.ScalarJets

/-! The first and second jets of a tensor reconstructed from scalar unknowns.

The decoder is S-transpose times V times S. Its second derivative is the
decoded second derivative of V plus an explicit polynomial in V and its first
derivatives. This isolates the diagonal principal part in a redundant frame.
-/

open Set
open scoped ContDiff BigOperators

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorJet

open ScalarJet

variable {κ ι ν : Type*} [Fintype κ]

def decode0 (S : κ → ι → ℝ) (V : κ → κ → ℝ) (i j : ι) : ℝ :=
  ∑ a, ∑ b, S a i * V a b * S b j

def decode1 (S : κ → ι → ℝ) (S1 : ν → κ → ι → ℝ)
    (V : κ → κ → ℝ) (V1 : ν → κ → κ → ℝ) (r : ν) (i j : ι) : ℝ :=
  ∑ a, ∑ b, (S1 r a i * V a b * S b j + S a i * V1 r a b * S b j +
    S a i * V a b * S1 r b j)

def decode2Lower (S : κ → ι → ℝ) (S1 : ν → κ → ι → ℝ)
    (S2 : ν → ν → κ → ι → ℝ) (V : κ → κ → ℝ) (V1 : ν → κ → κ → ℝ)
    (r s : ν) (i j : ι) : ℝ :=
  ∑ a, ∑ b,
    (S2 r s a i * V a b * S b j + S a i * V a b * S2 r s b j +
      S1 s a i * V1 r a b * S b j + S1 r a i * V1 s a b * S b j +
      S1 s a i * V a b * S1 r b j + S1 r a i * V a b * S1 s b j +
      S a i * V1 s a b * S1 r b j + S a i * V1 r a b * S1 s b j)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} (hU : IsOpen U)
  (S : X → κ → ι → ℝ) (V : X → κ → κ → ℝ)
  (hS : ∀ a i, ContDiffOn ℝ ∞ (fun x => S x a i) U)
  (hV : ∀ a b, ContDiffOn ℝ ∞ (fun x => V x a b) U)
  (dir : ν → X)

include hS hV in
lemma decode0_smooth (i j : ι) :
    ContDiffOn ℝ ∞ (fun x => decode0 (S x) (V x) i j) U :=
  smooth_sum _ (fun a => smooth_sum _ (fun b => ((hS a i).mul (hV a b)).mul (hS b j)))

include hU hS hV

/-- Exact first jet of the scalar decoder. -/
lemma decode0_first (r : ν) (i j : ι) :
    EqOn (D (dir r) (fun x => decode0 (S x) (V x) i j))
      (fun x => decode1 (S x) (fun s a k => D (dir s) (fun y => S y a k) x)
        (V x) (fun s a b => D (dir s) (fun y => V y a b) x) r i j) U := by
  intro x hx
  unfold decode0
  rw [D_sum hU _ (fun a => smooth_sum _
    (fun b => ((hS a i).mul (hV a b)).mul (hS b j))) (dir r) hx]
  dsimp only
  unfold decode1
  apply Finset.sum_congr rfl
  intro a _
  rw [D_sum hU _ (fun b => ((hS a i).mul (hV a b)).mul (hS b j)) (dir r) hx]
  dsimp only
  apply Finset.sum_congr rfl
  intro b _
  exact D_mul_three hU (hS a i) (hV a b) (hS b j) (dir r) hx

/-- Exact second jet. The first summand contains all second derivatives of
the unknown; the remainder only sees its zeroth and first jets. -/
lemma decode0_second (r s : ν) (i j : ι) :
    EqOn (D (dir r) (D (dir s) (fun x => decode0 (S x) (V x) i j)))
      (fun x =>
        decode0 (S x) (fun a b => D (dir r) (D (dir s) (fun y => V y a b)) x) i j +
        decode2Lower (S x) (fun q a k => D (dir q) (fun y => S y a k) x)
          (fun q q' a k => D (dir q) (D (dir q') (fun y => S y a k)) x)
          (V x) (fun q a b => D (dir q) (fun y => V y a b) x) r s i j) U := by
  intro x hx
  unfold decode0
  rw [DD_sum hU _ (fun a => smooth_sum _
    (fun b => ((hS a i).mul (hV a b)).mul (hS b j))) (dir s) (dir r) hx]
  dsimp only
  unfold decode2Lower
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [DD_sum hU _ (fun b => ((hS a i).mul (hV a b)).mul (hS b j)) (dir s) (dir r) hx]
  dsimp only
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  exact DD_mul_three hU (hS a i) (hV a b) (hS b j) (dir s) (dir r) hx

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TensorJet
