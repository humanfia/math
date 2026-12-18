import Submission.Lib.CliffordPolynomial

/-! # Simultaneous polynomial collocation on the compact section

A finite array has columns N through n. All rows sample the operator at
positive parameters. At refinement n the last column has extra jet bounds,
allowing it to converge smoothly as n grows.
-/
open CliffordGaussianReturn Filter
open Submission.Lib.CliffordProfile Submission.Lib.CliffordPolynomial
open scoped Topology

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordCollocation

structure Estimates where
  full : ℕ → ℝ
  fixed : ℕ → ℕ → ℝ
  interior : ℕ → ℕ → ℝ
  width : ℕ → ℝ
  tends : Tendsto width atTop (𝓝 0)

/-- The fixed columns may have different high derivative bounds at the rim. -/
structure Control (b : Estimates) (N n : ℕ) (P : ℕ → X → ℝ) : Prop where
  signed : ∀ k, N ≤ k → k ≤ n → ∃ d, SignedPoly d (P k)
  low : ∀ k, N ≤ k → k ≤ n → Bounds b.full 3 (P k)
  high : ∀ k, N ≤ k → k ≤ n → Bounds (b.fixed k) n (P k)
  diagonal : Bounds b.full n (P n)
  inside : ∀ k, N ≤ k → k ≤ n → ∀ r : ℕ, r ≤ n → ∀ j : ℕ, j ≤ n →
    ∀ y : X, dot y y ≤ 1 - error r → ‖iteratedFDeriv ℝ j (P k) y‖ ≤ b.interior r j
  close : ∀ k, N ≤ k → k ≤ n → ∀ y : X, dot y y ≤ 2 → |P k y - P n y| ≤ b.width k

def Pin (δ : ℝ) (n : ℕ) (P : X → ℝ) : Prop :=
  ∃ y ∈ Submission.Lib.CliffordPolynomial.disk, |P y| ≤ error n ∧
    δ ≤ |y 4| ∧ δ ≤ 1 - dot y y

def Margin (δ C : ℝ) (n : ℕ) (P : X → ℝ) (u : X) : Prop :=
  let g := gx (lift P) (embed u)
  let slack := C * |P u| + error n
  δ ≤ dot g g + slack ∧ δ * dot u u ≤ dot u u * dot g g - dot u g ^ 2 + slack

/-- Each point of the unit ball has a nearby sample with both margins
and the equation controlled by the value of the defining polynomial. -/
structure Sampled (δ C : ℝ) (n : ℕ) (l : ℝ) (P : X → ℝ) : Prop where
  signed : ∃ d, SignedPoly d P
  pin : Pin δ n P
  mesh : ∀ y ∈ Submission.Lib.CliffordPolynomial.disk, ∃ u ∈ Submission.Lib.CliffordPolynomial.disk,
    ‖u - y‖ ≤ error n ∧ Margin δ C n P u ∧ |equation l (lift P) (embed u)| ≤ C * |P u|

abbrev Cube (m : ℕ) := Fin m → Set.Icc (-1 : ℝ) 1

def trial {m : ℕ} (U : ℕ → X → ℝ) (V : ℕ → Fin m → X → ℝ)
    (z : Cube m) (k : ℕ) (y : X) : ℝ :=
  U k y + ∑ j, (z j : ℝ) * V k j y

def defects {r : ℕ} (k : Fin r → ℕ) (u : Fin r → X) (c : Fin r → ℝ)
    (P : ℕ → X → ℝ) (i : Fin r) : ℝ :=
  equation (scale (k i)) (lift (P (k i))) (embed (u i)) - c i * P (k i) (u i)

/-- The nodes, bounded multipliers and separating linear map are fixed
on the whole cube. The only residual inequalities are on its faces. -/
def HasBox (δ C : ℝ) (b : Estimates) (N n : ℕ) : Prop :=
  ∃ (m r : ℕ) (U : ℕ → X → ℝ) (V : ℕ → Fin m → X → ℝ)
    (k : Fin r → ℕ) (u : Fin r → X) (c : Fin r → ℝ)
    (L : (Fin r → ℝ) →ₗ[ℝ] (Fin m → ℝ)),
    Function.Injective L ∧
    (∀ i, N ≤ k i ∧ k i ≤ n ∧ dot (u i) (u i) < 1 ∧ |c i| ≤ C) ∧
    (∀ a, N ≤ a → a ≤ n → ∀ y ∈ Submission.Lib.CliffordPolynomial.disk,
      ∃ i, k i = a ∧ ‖u i - y‖ ≤ error n) ∧
    (∀ z, Control b N n (trial U V z)) ∧
    (∀ z a, N ≤ a → a ≤ n → Pin δ n (trial U V z a)) ∧
    (∀ z i, Margin δ C n (trial U V z (k i)) (u i)) ∧
    (∀ z j, let R := L (defects k u c (trial U V z))
            ((z j : ℝ) = -1 → R j ≤ 0) ∧ ((z j : ℝ) = 1 → 0 ≤ R j))

/-- A neighborhood of the unit ball is included for the stability of
radius-preserving charts through the boundary. -/
def SectionLimit (P : ℕ → X → ℝ) (F : X → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 2 → TendstoUniformlyOn (fun k => iteratedFDeriv ℝ j (P k))
    (iteratedFDeriv ℝ j F) atTop {y | dot y y ≤ 2}

end Submission.Lib.CliffordCollocation
