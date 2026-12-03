import Mathlib
import ChallengeDeps
import Submission.Obl.br3_affine_block_law_closure_rules.Completion
set_option linter.unusedVariables false

/-!
# `Submission.br3_affine_block_law_closure_rules`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_affine_block_law_closure_rules`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_affine_block_law_closure_rules/`
belong to this obligation.
-/

theorem Submission.br3_affine_block_law_closure_rules : (∀d s α:ℝ,0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < α → ∃η ρ₁:ℝ,0 < η ∧ 0 < ρ₁ ∧ ∀ρ:ℝ,0 < ρ → ρ < ρ₁ → ∀(X:Finset (EuclideanSpace ℝ (Fin 2))) (μ:EuclideanSpace ℝ (Fin 2) → ℝ) (B:Finset ℕ) (ν a:ℕ → ℝ) (G:Finset (EuclideanSpace ℝ (Fin 2) × ℕ)) (M:ℕ),(∀x ∈ X,0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1) → ∑ x ∈ X,μ x = 1 → (∀b ∈ B,0 ≤ ν b ∧ |a b| ≤ 1) → ∑ b ∈ B,ν b = 1 → (∀(z:EuclideanSpace ℝ (Fin 2)) (r:ℝ),ρ ≤ r → r ≤ 1 → ∑ x ∈ X.filter (fun x => dist x z ≤ r),μ x ≤ ρ^(-η)*r^d) → (∀t r:ℝ,ρ ≤ r → r ≤ 1 → ∑ b ∈ B.filter (fun b => |a b - t| ≤ r),ν b ≤ ρ^(-η)*r^s) → ρ^η ≤ ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B),μ p.1*ν p.2 → (∀b ∈ B,∃S:Finset ℝ,S.card ≤ M ∧ ∀x ∈ X,(x,b) ∈ G → ∃c ∈ S,|x 1 - a b*x 0 - c| ≤ ρ) → ρ^(-(min 1 (min d ((d+s) / 2)))+α) ≤ (M:ℝ)) → ∀(m:ℝ) (n:ℕ) (v:Fin n → ℝ) (r:Fin 4 → Fin n) (A:Fin n → ℝ) (s σ:ℝ),0 < m → StrictMono v → (∀j,v (r j)=![0,1,m,1+m] j) → (∀i,∃j,r j=i) → (∀i,0 ≤ A i ∧ A i ≤ ∑j:Fin 4,if r j=i then (1:ℝ) else 0) → 0 < s → s ≤ 1 → 0 < σ → σ ≤ 1 → (∀κ:ℝ,0 < κ → ∀ρ₁:ℝ,0 < ρ₁ → ∃ρ:ℝ,0 < ρ ∧ ρ < ρ₁ ∧ ∃(N M:ℕ) (π:Fin N → Fin M → ℝ) (y:Fin N → Fin 4 → ℝ) (g e ν:Fin M → ℝ) (o:Fin N → Fin M → Fin 4 → ℝ),(∀a k,0 ≤ π a k ∧ π a k ≤ ρ^(-κ)*(∑k',π a k')*ν k) ∧ ∑a,∑k,π a k=1 ∧ (∀k,ν k=∑a,π a k) ∧ (∀a j,|y a j| ≤ 1/4) ∧ (∀k,|g k| ≤ 1/4 ∧ |e k| ≤ 1/4) ∧ (∀a k,o a k=![y a 0,y a 1+g k*y a 0,y a 2+e k*y a 0,y a 3+g k*y a 2+e k*y a 1+g k*e k*y a 0]) ∧ (∀k,0 < ν k → (∀t:Fin 4 → ℤ,(∑a∈Finset.univ.filter (fun a=>∀j,⌊o a k j/ρ⌋=t j),π a k)*ν k^(n-1) ≤ ρ^(-κ)*∏i,∑a∈Finset.univ.filter (fun a=>∀j,r j=i → ⌊o a k j/ρ⌋=t j),π a k) ∧ ∀i ℓ,ρ ≤ ℓ → (∀t:Fin 4 → ℝ,∑a∈Finset.univ.filter (fun a=>∀j,r j=i → |o a k j-t j| ≤ ℓ),π a k ≤ ρ^(-κ)*ℓ^A i*ν k) ∧ (ℓ ≤ 1 → (((Finset.univ.filter (fun a=>0 < π a k)).image (fun a j=>if r j=i then ⌊o a k j/ℓ⌋ else 0)).card:ℝ) ≤ ρ^(-κ)*ℓ^(-A i))) ∧ (∀t ℓ,ρ ≤ ℓ → ∑k∈Finset.univ.filter (fun k=>|g k-t| ≤ ℓ),ν k ≤ ρ^(-κ)*ℓ^s ∧ ∑k∈Finset.univ.filter (fun k=>|e k-t| ≤ ℓ),ν k ≤ ρ^(-κ)*ℓ^σ) ∧ (r 1=r 2 → ∀k (b₀ b₁:ℕ),b₀ ≤ b₁ → ρ*2^b₁ ≤ 1 → ∑k'∈Finset.univ.filter (fun k'=>⌊g k'*2^b₁⌋=⌊g k*2^b₁⌋ ∧ ⌊e k'*2^b₁⌋=⌊e k*2^b₁⌋),ν k' ≤ ρ^(-κ)*2^(s*(b₀-b₁:ℝ))*∑k'∈Finset.univ.filter (fun k'=>⌊g k'*2^b₀⌋=⌊g k*2^b₀⌋ ∧ ⌊e k'*2^b₀⌋=⌊e k*2^b₀⌋),ν k')) → ∀L x z B F:ℝ,L=1+m → x=A (r 0) → z=A (r 3) → B=(∑j,A j)-2 → F=(∑j,v j*A j)-m → (0 < x → z < 1 → 1+s ≤ F-L/2*B) ∧ (0 < x → 1+s ≤ F+L*(1-z)) ∧ (z < 1 → 1+s ≤ F-L*B+L*x) ∧ (0 < x → z < 1 → ∀t:ℝ,0 ≤ t → t ≤ L/2 → 1+s ≤ F-t*B+(L-t)*(1-z)) := by
  intro H m n v r A s σ hm hv hc hr hA hs hs1 hσ hσ1 hfam
  have family : Submission.Obl.br3_affine_block_law_closure_rules.BlockLawFamily r A s σ := by
    intro κ hκ ρ₁ hρ₁
    obtain ⟨ρ, hρ, hρlt, N, M, π, y, g, e, ν, o, hpair, htotal, hmarginal,
      hdata, hparameter, hshear, hcoordinate, hcaps, hchild⟩ := hfam κ hκ ρ₁ hρ₁
    exact ⟨ρ, hρ, hρlt, ⟨{
      N := N
      M := M
      π := π
      y := y
      g := g
      e := e
      ν := ν
      o := o
      pair := hpair
      total := htotal
      marginal := hmarginal
      data_bound := hdata
      parameter_bound := hparameter
      shear := hshear
      coordinate := hcoordinate
      parameter_caps := hcaps
      joint_child := hchild }⟩⟩
  exact Submission.Obl.br3_affine_block_law_closure_rules.frozenClosure_of_tied_endpoint_tests H
    (fun x q z s σ hx hx1 hq hq2 hz hz1 hs hs1 hσ hσ1 family =>
      Submission.Obl.br3_affine_block_law_closure_rules.tied_xz H
        hx hx1 hq hq2 hz hz1 hs hs1 hσ hσ1 family)
    (fun x q z s σ hx hx1 hq hq2 hz hz1 hs hs1 hσ hσ1 family =>
      Submission.Obl.br3_affine_block_law_closure_rules.tied_zq H
        hx hx1 hq hq2 hz hz1 hs hs1 hσ hσ1 family)
    hm hv hc hr hA hs hs1 hσ hσ1 family
