import Mathlib

namespace Submission.Obl.br3_selected_profile_affine_block_laws

/-- A finite affine law with products, all-scale grouped caps and support
bounds, parameter caps, and the tied joint parameter child bounds. -/
def FiniteAffineBlockLaw (n : ℕ) (r : Fin 4 → Fin n) (A : Fin n → ℝ)
    (s σ ρ κ : ℝ) : Prop :=
  ∃(N M:ℕ) (π:Fin N→Fin M→ℝ) (y:Fin N→Fin 4→ℝ) (g e ν:Fin M→ℝ) (o:Fin N→Fin M→Fin 4→ℝ),(∀a k,0 ≤ π a k∧π a k ≤ ρ^(-κ)*(∑k',π a k')*ν k)∧∑a,∑k,π a k=1∧(∀k,ν k=∑a,π a k)∧(∀a j,|y a j| ≤ 1/4)∧(∀k,|g k| ≤ 1/4∧|e k| ≤ 1/4)∧(∀a k,o a k=![y a 0,y a 1+g k*y a 0,y a 2+e k*y a 0,y a 3+g k*y a 2+e k*y a 1+g k*e k*y a 0])∧(∀k,0 < ν k→(∀t:Fin 4→ℤ,(∑a∈Finset.univ.filter (fun a=>∀j,⌊o a k j/ρ⌋=t j),π a k)*ν k^(n-1) ≤ ρ^(-κ)*∏i,∑a∈Finset.univ.filter (fun a=>∀j,r j=i→⌊o a k j/ρ⌋=t j),π a k)∧∀i ℓ,ρ ≤ ℓ→(∀t:Fin 4→ℝ,∑a∈Finset.univ.filter (fun a=>∀j,r j=i→|o a k j-t j| ≤ ℓ),π a k ≤ ρ^(-κ)*ℓ^A i*ν k)∧(ℓ ≤ 1→(((Finset.univ.filter (fun a=>0 < π a k)).image (fun a j=>if r j=i then ⌊o a k j/ℓ⌋ else 0)).card:ℝ) ≤ ρ^(-κ)*ℓ^(-A i)))∧(∀t ℓ,ρ ≤ ℓ→∑k∈Finset.univ.filter (fun k=>|g k-t| ≤ ℓ),ν k ≤ ρ^(-κ)*ℓ^s∧∑k∈Finset.univ.filter (fun k=>|e k-t| ≤ ℓ),ν k ≤ ρ^(-κ)*ℓ^σ)∧(r 1=r 2→∀k (b₀ b₁:ℕ),b₀ ≤ b₁→ρ*2^b₁ ≤ 1→∑k'∈Finset.univ.filter (fun k'=>⌊g k'*2^b₁⌋=⌊g k*2^b₁⌋∧⌊e k'*2^b₁⌋=⌊e k*2^b₁⌋),ν k' ≤ ρ^(-κ)*2^(s*(b₀-b₁:ℝ))*∑k'∈Finset.univ.filter (fun k'=>⌊g k'*2^b₀⌋=⌊g k*2^b₀⌋∧⌊e k'*2^b₀⌋=⌊e k*2^b₀⌋),ν k')

/-- The exact block-law family required by o210, for one grouped affine tuple. -/
def AffineBlockLaws (n : ℕ) (r : Fin 4 → Fin n) (A : Fin n → ℝ) (s σ : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ ρ₁ : ℝ, 0 < ρ₁ →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ ∧ FiniteAffineBlockLaw n r A s σ ρ κ

end Submission.Obl.br3_selected_profile_affine_block_laws
