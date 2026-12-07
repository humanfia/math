import Mathlib

/-!
# The Ricci–DeTurck operator on 2-jets (definitions)

Coordinate formulas, as polynomial expressions in the entries of a 2-jet of a matrix-valued
function and of the inverse matrix, for the Ricci–DeTurck operator
`RDF(H) = -2 Ric(H) + L_W H`, `W^k = Σ_{ij} H^{ij} (Γ(H)^k_ij − Γ(B)^k_ij)` (DeTurck vector field
relative to a background metric `B`).

Conventions (all indices in `Fin d`):
* `H0 i j = H_ij(z)`, `H1 a i j = ∂_a H_ij(z)`, `H2 a b i j = ∂_a ∂_b H_ij(z)`;
* `P = inv H0` is the inverse matrix (`Matrix.inv`, junk if `H0` is singular);
* `chrK H1 i j l = ½ (∂_i H_jl + ∂_j H_il − ∂_l H_ij)` (Christoffel symbols of the first kind,
  as `chrisK` in o039's `Defs.lean`), `chr2 P H1 k i j = Σ_l P k l * chrK H1 i j l`;
* `riemJ` is o039's `riemLow` with `d i (chrisK d g j k l)` replaced by `dchrK H2 i j k l`;
  `ricJ` is o039's `ricci`;
* `deT` is the DeTurck vector, `ddeT r k = ∂_r W^k`, `lieJ` is `(L_W H)_jk`, `rdfJ` the operator.
-/

open scoped BigOperators

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF

variable {d : ℕ}

/-- The inverse matrix, as a function of the entries. -/
noncomputable def inv (H0 : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => (Matrix.of H0)⁻¹ i j

/-- Christoffel symbols of the first kind from the first derivatives. -/
noncomputable def chrK (H1 : Fin d → Fin d → Fin d → ℝ) (i j l : Fin d) : ℝ :=
  (1 / 2 : ℝ) * (H1 i j l + H1 j i l - H1 l i j)

/-- Christoffel symbols of the second kind, `Γ^k_ij = Σ_l P k l K i j l`. -/
noncomputable def chr2 (P : Fin d → Fin d → ℝ) (H1 : Fin d → Fin d → Fin d → ℝ)
    (k i j : Fin d) : ℝ :=
  ∑ l, P k l * chrK H1 i j l

/-- The derivative `∂_r K i j l` of the Christoffel symbols of the first kind. -/
noncomputable def dchrK (H2 : Fin d → Fin d → Fin d → Fin d → ℝ) (r i j l : Fin d) : ℝ :=
  (1 / 2 : ℝ) * (H2 r i j l + H2 r j i l - H2 r l i j)

/-- The Riemann tensor with all indices down, `⟪R(∂ᵢ, ∂ⱼ) ∂ₖ, ∂ₗ⟫` (o039's `riemLow`). -/
noncomputable def riemJ (P : Fin d → Fin d → ℝ) (H1 : Fin d → Fin d → Fin d → ℝ)
    (H2 : Fin d → Fin d → Fin d → Fin d → ℝ) (i j k l : Fin d) : ℝ :=
  dchrK H2 i j k l - dchrK H2 j i k l
    - ∑ a, ∑ b, P a b * chrK H1 j k a * chrK H1 i l b
    + ∑ a, ∑ b, P a b * chrK H1 i k a * chrK H1 j l b

/-- The Ricci tensor `Ric(∂ⱼ, ∂ₖ) = Σ_{i,l} P i l * riemJ i j k l` (o039's `ricci`). -/
noncomputable def ricJ (P : Fin d → Fin d → ℝ) (H1 : Fin d → Fin d → Fin d → ℝ)
    (H2 : Fin d → Fin d → Fin d → Fin d → ℝ) (j k : Fin d) : ℝ :=
  ∑ i, ∑ l, P i l * riemJ P H1 H2 i j k l

/-- The derivative of the inverse matrix, `∂_r P = − P (∂_r H) P`. -/
noncomputable def dinv (P : Fin d → Fin d → ℝ) (H1 : Fin d → Fin d → Fin d → ℝ)
    (r i j : Fin d) : ℝ :=
  -∑ a, ∑ b, P i a * H1 r a b * P b j

/-- The derivative `∂_r Γ^k_ij`. -/
noncomputable def dchr2 (P : Fin d → Fin d → ℝ) (H1 : Fin d → Fin d → Fin d → ℝ)
    (H2 : Fin d → Fin d → Fin d → Fin d → ℝ) (r k i j : Fin d) : ℝ :=
  ∑ l, (dinv P H1 r k l * chrK H1 i j l + P k l * dchrK H2 r i j l)

/-- The DeTurck vector `W^k = Σ_{ij} P^{ij} (Γ^k_ij − Γ̄^k_ij)` (`Pb`, `B1`: background). -/
noncomputable def deT (P : Fin d → Fin d → ℝ) (H1 : Fin d → Fin d → Fin d → ℝ)
    (Pb : Fin d → Fin d → ℝ) (B1 : Fin d → Fin d → Fin d → ℝ) (k : Fin d) : ℝ :=
  ∑ i, ∑ j, P i j * (chr2 P H1 k i j - chr2 Pb B1 k i j)

/-- The derivative `∂_r W^k` of the DeTurck vector. -/
noncomputable def ddeT (P : Fin d → Fin d → ℝ) (H1 : Fin d → Fin d → Fin d → ℝ)
    (H2 : Fin d → Fin d → Fin d → Fin d → ℝ) (Pb : Fin d → Fin d → ℝ)
    (B1 : Fin d → Fin d → Fin d → ℝ) (B2 : Fin d → Fin d → Fin d → Fin d → ℝ)
    (r k : Fin d) : ℝ :=
  ∑ i, ∑ j, (dinv P H1 r i j * (chr2 P H1 k i j - chr2 Pb B1 k i j) +
    P i j * (dchr2 P H1 H2 r k i j - dchr2 Pb B1 B2 r k i j))

/-- The Lie derivative of a metric along a vector field, in coordinates:
`(L_W H)_jk = Σ_r W^r ∂_r H_jk + Σ_r H_rk ∂_j W^r + Σ_r H_jr ∂_k W^r`
(`dW j r = ∂_j W^r`). -/
noncomputable def lieJ (H0 : Fin d → Fin d → ℝ) (H1 : Fin d → Fin d → Fin d → ℝ)
    (W : Fin d → ℝ) (dW : Fin d → Fin d → ℝ) (j k : Fin d) : ℝ :=
  ∑ r, W r * H1 r j k + ∑ r, H0 r k * dW j r + ∑ r, H0 j r * dW k r

/-- The Ricci–DeTurck operator on 2-jets, relative to the background 2-jet `(B0, B1, B2)`. -/
noncomputable def rdfJ (H0 : Fin d → Fin d → ℝ) (H1 : Fin d → Fin d → Fin d → ℝ)
    (H2 : Fin d → Fin d → Fin d → Fin d → ℝ) (B0 : Fin d → Fin d → ℝ)
    (B1 : Fin d → Fin d → Fin d → ℝ) (B2 : Fin d → Fin d → Fin d → Fin d → ℝ)
    (j k : Fin d) : ℝ :=
  -2 * ricJ (inv H0) H1 H2 j k +
    lieJ H0 H1 (deT (inv H0) H1 (inv B0) B1) (ddeT (inv H0) H1 H2 (inv B0) B1 B2) j k

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF
