import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Ring

/-!
# Definitions for Hamilton's pinching estimates

Tensor calculus over a commutative `ℝ`-algebra `R` with operators `d : Fin n → R → R`
(partial derivatives), reusing the curvature formulas `chrisK`, `christ`, `riemLow`, `ricci`,
`scal`, `lap`, `ricSq` of the accepted module
`Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime`.

* Generic contractions of tensors with an inverse metric `P` (`upOf`, `mulOf`, `trOf`, `sqOf`,
  `sq3Of`, `ricOf`, `rmOf`, `quadF`), over any commutative ring (they are used both in the
  abstract ring and for real numbers at a point).
* Covariant derivatives of `(0,2)`- and `(0,3)`-tensors (`cov2`, `cov3`), the rough Laplacian of a
  `(0,2)`-tensor (`lap2`), and of a vector field (`covV`, `lapV`).
* The curvature expressions of the evolution equations: `rmRic`, `ric2`, `covRicSq`, `rmRicRic`.

Conventions: `riemLow i j k l = ⟪R(∂ᵢ, ∂ⱼ) ∂ₖ, ∂ₗ⟫` with `R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X,Y]} Z`,
`ricci j k = Σᵢₗ Pⁱˡ riemLow i j k l`. Under the Ricci flow `∂ₜ g = -2 Ric`:
`∂ₜ Ric = Δ Ric + 2 Rm * Ric - 2 Ric²` where `(Rm * Ric)ⱼₖ = Σₐₚ riemLow a j k p Ric^{ap}`.
-/

namespace Submission.Obl.SphereFlow__ThreeD__ricci_pinching

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

section Contractions

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Raise both indices: `(upOf P A)^{ab} = Pᵃⁱ Aᵢⱼ Pʲᵇ`. -/
def upOf (P A : Fin n → Fin n → R) (a b : Fin n) : R :=
  ∑ i, ∑ j, P a i * A i j * P j b

/-- Product of two `(0,2)`-tensors through `P`: `(mulOf P A B)ⱼₖ = Aⱼₐ Pᵃᵇ Bᵦₖ`. -/
def mulOf (P A B : Fin n → Fin n → R) (j k : Fin n) : R :=
  ∑ a, ∑ b, A j a * P a b * B b k

/-- Metric trace: `trOf P A = Pʲᵏ Aⱼₖ`. -/
def trOf (P A : Fin n → Fin n → R) : R :=
  ∑ j, ∑ k, P j k * A j k

/-- Squared norm of a `(0,2)`-tensor: `sqOf P A = Pⁱᵃ Pʲᵇ Aᵢⱼ Aₐᵦ`. -/
def sqOf (P A : Fin n → Fin n → R) : R :=
  ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * A i j * A a b

/-- Squared norm of a `(0,3)`-tensor. -/
def sq3Of (P : Fin n → Fin n → R) (X : Fin n → Fin n → Fin n → R) : R :=
  ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, P a b * P i k * P j l * X a i j * X b k l

/-- Ricci contraction of a `(0,4)`-tensor: `(ricOf P Rm)ⱼₖ = Pⁱˡ Rmᵢⱼₖₗ`. -/
def ricOf (P : Fin n → Fin n → R) (Rm : Fin n → Fin n → Fin n → Fin n → R) (j k : Fin n) : R :=
  ∑ i, ∑ l, P i l * Rm i j k l

/-- `(rmOf P Rm A)ⱼₖ = Σₐₚ Rmₐⱼₖₚ A^{ap}`. -/
def rmOf (P : Fin n → Fin n → R) (Rm : Fin n → Fin n → Fin n → Fin n → R)
    (A : Fin n → Fin n → R) (j k : Fin n) : R :=
  ∑ a, ∑ p, Rm a j k p * upOf P A a p

/-- The quadratic form `quadF A v w = Aⱼₖ vʲ wᵏ`. -/
def quadF (A : Fin n → Fin n → R) (v w : Fin n → R) : R :=
  ∑ j, ∑ k, A j k * v j * w k

theorem upOf_map {R' : Type*} [CommRing R'] (φ : R →+* R') (P A : Fin n → Fin n → R) (a b : Fin n) :
    φ (upOf P A a b) = upOf (fun i j => φ (P i j)) (fun i j => φ (A i j)) a b := by
  simp [upOf, map_sum, map_mul]

theorem mulOf_map {R' : Type*} [CommRing R'] (φ : R →+* R') (P A B : Fin n → Fin n → R)
    (j k : Fin n) :
    φ (mulOf P A B j k) =
      mulOf (fun i j => φ (P i j)) (fun i j => φ (A i j)) (fun i j => φ (B i j)) j k := by
  simp [mulOf, map_sum, map_mul]

theorem trOf_map {R' : Type*} [CommRing R'] (φ : R →+* R') (P A : Fin n → Fin n → R) :
    φ (trOf P A) = trOf (fun i j => φ (P i j)) (fun i j => φ (A i j)) := by
  simp [trOf, map_sum, map_mul]

theorem sqOf_map {R' : Type*} [CommRing R'] (φ : R →+* R') (P A : Fin n → Fin n → R) :
    φ (sqOf P A) = sqOf (fun i j => φ (P i j)) (fun i j => φ (A i j)) := by
  simp [sqOf, map_sum, map_mul]

theorem sq3Of_map {R' : Type*} [CommRing R'] (φ : R →+* R') (P : Fin n → Fin n → R)
    (X : Fin n → Fin n → Fin n → R) :
    φ (sq3Of P X) = sq3Of (fun i j => φ (P i j)) (fun a i j => φ (X a i j)) := by
  simp [sq3Of, map_sum, map_mul]

theorem ricOf_map {R' : Type*} [CommRing R'] (φ : R →+* R') (P : Fin n → Fin n → R)
    (Rm : Fin n → Fin n → Fin n → Fin n → R) (j k : Fin n) :
    φ (ricOf P Rm j k) = ricOf (fun i j => φ (P i j)) (fun i j k l => φ (Rm i j k l)) j k := by
  simp [ricOf, map_sum, map_mul]

theorem rmOf_map {R' : Type*} [CommRing R'] (φ : R →+* R') (P : Fin n → Fin n → R)
    (Rm : Fin n → Fin n → Fin n → Fin n → R) (A : Fin n → Fin n → R) (j k : Fin n) :
    φ (rmOf P Rm A j k) = rmOf (fun i j => φ (P i j)) (fun i j k l => φ (Rm i j k l))
      (fun i j => φ (A i j)) j k := by
  simp [rmOf, upOf, map_sum, map_mul]

theorem quadF_map {R' : Type*} [CommRing R'] (φ : R →+* R') (A : Fin n → Fin n → R)
    (v w : Fin n → R) :
    φ (quadF A v w) = quadF (fun i j => φ (A i j)) (fun i => φ (v i)) (fun i => φ (w i)) := by
  simp [quadF, map_sum, map_mul]

end Contractions

section Abstract

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-- Covariant derivative of a `(0,2)`-tensor:
`(∇ₐT)ᵢⱼ = ∂ₐTᵢⱼ - Γᵐₐᵢ Tₘⱼ - Γᵐₐⱼ Tᵢₘ`. -/
noncomputable def cov2 (d : Fin n → R → R) (g P : Fin n → Fin n → R) (T : Fin n → Fin n → R)
    (a i j : Fin n) : R :=
  d a (T i j) - ∑ m, (christ d g P m a i * T m j + christ d g P m a j * T i m)

/-- Covariant derivative of a `(0,3)`-tensor:
`(∇ₐT)ᵦᵢⱼ = ∂ₐTᵦᵢⱼ - Γᵐₐᵦ Tₘᵢⱼ - Γᵐₐᵢ Tᵦₘⱼ - Γᵐₐⱼ Tᵦᵢₘ`. -/
noncomputable def cov3 (d : Fin n → R → R) (g P : Fin n → Fin n → R)
    (T : Fin n → Fin n → Fin n → R) (a b i j : Fin n) : R :=
  d a (T b i j) - ∑ m, (christ d g P m a b * T m i j + christ d g P m a i * T b m j
    + christ d g P m a j * T b i m)

/-- The rough Laplacian of a `(0,2)`-tensor: `(ΔT)ᵢⱼ = Pᵃᵇ (∇²T)ₐᵦᵢⱼ`. -/
noncomputable def lap2 (d : Fin n → R → R) (g P : Fin n → Fin n → R) (T : Fin n → Fin n → R)
    (i j : Fin n) : R :=
  ∑ a, ∑ b, P a b * cov3 d g P (cov2 d g P T) a b i j

/-- Covariant derivative of a vector field: `(∇ₐV)ⁱ = ∂ₐVⁱ + Γⁱₐₘ Vᵐ`. -/
noncomputable def covV (d : Fin n → R → R) (g P : Fin n → Fin n → R) (V : Fin n → R)
    (a i : Fin n) : R :=
  d a (V i) + ∑ m, christ d g P i a m * V m

/-- The rough Laplacian of a vector field:
`(ΔV)ⁱ = Pᵃᵇ (∂ₐ(∇ᵦV)ⁱ - Γᵐₐᵦ (∇ₘV)ⁱ + Γⁱₐₘ (∇ᵦV)ᵐ)`. -/
noncomputable def lapV (d : Fin n → R → R) (g P : Fin n → Fin n → R) (V : Fin n → R)
    (i : Fin n) : R :=
  ∑ a, ∑ b, P a b * (d a (covV d g P V b i) - ∑ m, christ d g P m a b * covV d g P V m i
    + ∑ m, christ d g P i a m * covV d g P V b m)

/-- `(Rm * Ric)ⱼₖ = Σₐₚ riemLow a j k p Ric^{ap}`. -/
noncomputable def rmRic (d : Fin n → R → R) (g P : Fin n → Fin n → R) (j k : Fin n) : R :=
  rmOf P (riemLow d g P) (ricci d g P) j k

/-- `(Ric²)ⱼₖ = Ricⱼₐ Pᵃᵇ Ricᵦₖ`. -/
noncomputable def ric2 (d : Fin n → R → R) (g P : Fin n → Fin n → R) (j k : Fin n) : R :=
  mulOf P (ricci d g P) (ricci d g P) j k

/-- `|∇ Ric|²`. -/
noncomputable def covRicSq (d : Fin n → R → R) (g P : Fin n → Fin n → R) : R :=
  sq3Of P (cov2 d g P (ricci d g P))

/-- `⟪Ric, Rm * Ric⟫ = Ric^{jk} (Rm * Ric)ⱼₖ`. -/
noncomputable def rmRicRic (d : Fin n → R → R) (g P : Fin n → Fin n → R) : R :=
  ∑ j, ∑ k, upOf P (ricci d g P) j k * rmRic d g P j k

theorem ricci_eq_ricOf (d : Fin n → R → R) (g P : Fin n → Fin n → R) (j k : Fin n) :
    ricci d g P j k = ricOf P (riemLow d g P) j k := rfl

theorem scal_eq_trOf (d : Fin n → R → R) (g P : Fin n → Fin n → R) :
    scal d g P = trOf P (ricci d g P) := rfl

theorem ricSq_eq_sqOf (d : Fin n → R → R) (g P : Fin n → Fin n → R) :
    ricSq d g P = sqOf P (ricci d g P) := rfl

end Abstract

end Submission.Obl.SphereFlow__ThreeD__ricci_pinching
