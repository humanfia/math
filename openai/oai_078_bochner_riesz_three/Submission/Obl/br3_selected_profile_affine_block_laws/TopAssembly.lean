/-
Written by session x0839 for o210 (Mathlib and this obligation's relocated modules).

The top-level assembly: the frozen o210 statement follows from the affine block-law
families of every mixed selected mesh profile. The critical-aspect hypotheses are the
frozen form of `FiniteBound` (`finiteBound_iff_expanded`), the profile comes from
`exists_mixed_selected_mesh_profile`, its non-block fields from `profileData`, and the
frozen format from `frozen_of_profileData`.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ProfileConstruction
import Submission.Obl.br3_selected_profile_affine_block_laws.FrozenPackaging

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Submission.Lib.BR3RateModel

/-- The affine block families of every mixed selected profile (the one open input). -/
def AllAffineBlocks : Prop :=
  ∀ {γ β m : ℝ} (A : MixedSelectedMeshProfile γ β m) (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β)
    (hm : 0 < m) (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E),
    (A.profileData hγ hγ1 hβ hm Hbase).HasAffineBlocks

/-- The frozen o210 statement from the affine block families of the selected profile. -/
theorem frozen_of_allAffineBlocks (hblocks : AllAffineBlocks) :
    ∀γ:ℝ,0 < γ→γ < 1→∀U:ℝ→ℝ→Prop,(∀β E:ℝ,U β E ↔ ∀κ:ℝ,0 < κ→∃ρ₀:ℝ,0 < ρ₀∧∀ρ:ℝ,0 < ρ→ρ < min ρ₀ 1→∀a:ℝ,0 ≤ a→a ≤ E→∀n m:ℕ,∀(p:Fin n→Fin m→ℝ) (μ:Fin n→ℝ) (ν:Fin m→ℝ) (V A₀:Fin n→ℂ) (c:Fin m→ℝ) (r z w:Fin m→ℂ) (h:ℝ),(∀i j,0 ≤ p i j)→(∑ i,∑ j,p i j) = 1→(∀i,μ i = ∑ j,p i j)→(∀j,ν j = ∑ i,p i j)→(∀i,‖V i‖ ≤ 2∧‖A₀ i‖ ≤ 2)→(∀j,c j ∈ Set.Icc (0:ℝ) 1∧‖r j‖ = 1)→(∀j k,c j ≠ c k→ρ ≤ |c j - c k|)→(∀i j,0 < p i j→|((V i - z j)*r j).re| ≤ 1∧|((V i - z j)*r j).im| ≤ ρ^a∧|((A₀ i+c j • V i - w j)*r j).re| ≤ ρ∧|((A₀ i+c j • V i - w j)*r j).im| ≤ ρ^(a+1))→(∀B A:ℝ,∀R Z W:ℂ,0 ≤ B→B ≤ A→A ≤ 1+a→‖R‖ = 1→∑ i ∈ Finset.univ.filter (fun i => |((V i - Z)*R).re| ≤ ρ^B∧|((V i - Z)*R).im| ≤ ρ^A∧|((A₀ i - W)*R).re| ≤ ρ^B∧|((A₀ i - W)*R).im| ≤ ρ^A),μ i ≤ ρ^((1+γ)*B+(1 - γ)*A - h))→(1 - γ)*a - (∑ i,∑ j,p i j*(Real.log (p i j / (μ i*ν j))+2*Real.log ((∑ k,if c k = c j then p i k else 0) / μ i))) / Real.log (1 / ρ) ≤ h+β+κ)→∀β:ℝ,γ < β→β ≤ 2→(∀E:ℝ,0 ≤ E→U β E)→∀m:ℝ,0 < m→(∀δ:ℝ,0 < δ→¬ U (β - δ) m)→(∀E:ℝ,0 ≤ E→E < m→∃δ:ℝ,0 < δ∧U (β - δ) E)→∀(L:ℝ) (c:Fin 4→ℝ) (W:Set (ℝ × ℝ)),L = 1+m→c = ![0,1,m,L]→W = {q|q.2 ∈ Set.Ioo 0 1}→∃(n:ℕ) (v:Fin n→ℝ) (E:Finset (Fin n × Fin n)) (d:Fin (n+1)→ℝ) (r:Fin 4→Fin n) (w:Fin 4→ℝ) (K:NNReal) (f:(Fin (n+1)→ℝ)→ℝ) (b S:ℝ→ℝ) (τ:ℝ) (C Dm:Set (Fin (n+1)→ℝ)) (P:(ℝ × ℝ)→Fin (n+1)→ℝ), 2 ≤ n∧StrictMono v∧(∀e∈E,e.1 < e.2)∧(∀j,0 ≤ d j)∧(∀j,0 ≤ w j∧w j*d (r j).castSucc ≤ 1∧v (r j)=c j)∧(∀k,(∑ j:Fin 4,if r j=k then w j else 0)=1)∧w 0=1∧w 3=1∧C={z|∀j k:Fin n,(j,k)∈E→z k.castSucc-z j.castSucc ≤ (v k-v j)*z (Fin.last n)}∧Dm={z|z∈C∧z (Fin.last n)∈Set.Ioo (0:ℝ) 1}∧P=(fun q=>Fin.snoc (fun j=>q.1+v j*q.2) q.2)∧LipschitzWith K f∧LipschitzWith K b∧LipschitzWith K S∧(∀z j t,z∈Dm→0 ≤ t→z+t • Pi.single j 1∈Dm→0 ≤ f (z+t • Pi.single j 1)-f z∧f (z+t • Pi.single j 1)-f z ≤ d j*t)∧(∀z j k (t s:ℝ),j ≠ k→0 ≤ t→0 ≤ s→z∈Dm→z+t • Pi.single j 1∈Dm→z+s • Pi.single k 1∈Dm→z+t • Pi.single j 1+s • Pi.single k 1∈Dm→f (z+t • Pi.single j 1+s • Pi.single k 1)-f (z+t • Pi.single j 1)-f (z+s • Pi.single k 1)+f z ≤ 0)∧(∀u∈Set.Ioo (0:ℝ) 1,0 ≤ b u∧b u+L*u ≤ L)∧(∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) 1),0 ≤ -deriv b u∧-deriv b u ≤ L∧0 < deriv S u∧deriv S u ≤ 1)∧(∀q∈W,0 ≤ q.1→q.1+L*q.2 ≤ L→2*q.1+(1-γ)*m*q.2+2*S q.2-β*q.2 ≤ f (P q)+τ)∧(∀u∈Set.Ioo (0:ℝ) 1,f (P (b u,u))+τ=2*b u+(1-γ)*m*u+2*S u-β*u)∧(∃σ:ℝ,0 < σ∧σ ≤ 1∧∀ᵐ q ∂MeasureTheory.volume.restrict W,0 < q.1→q.1+L*q.2 < L→∀(h:ℕ→ℝ) (A:Fin n→ℝ) (D:ℝ),(∀l,0 < h l)→Filter.Tendsto h Filter.atTop (nhds (0:ℝ))→(∀R ε:ℝ,0 < R→0 < ε→∀ᶠ l in Filter.atTop,∀ξ∈C,‖ξ‖ ≤ R→|(f (P q+h l • ξ)-f (P q))/h l-((∑ j,A j*ξ j.castSucc)+D*ξ (Fin.last n))| ≤ ε)→(∀i,0 ≤ A i∧A i ≤ ∑j:Fin 4,if r j=i then (1:ℝ) else 0)∧∀κ:ℝ,0 < κ→∀ρ₁:ℝ,0 < ρ₁→∃ρ:ℝ,0 < ρ∧ρ < ρ₁∧∃(N M:ℕ) (π:Fin N→Fin M→ℝ) (y:Fin N→Fin 4→ℝ) (g e ν:Fin M→ℝ) (o:Fin N→Fin M→Fin 4→ℝ),(∀a k,0 ≤ π a k∧π a k ≤ ρ^(-κ)*(∑k',π a k')*ν k)∧∑a,∑k,π a k=1∧(∀k,ν k=∑a,π a k)∧(∀a j,|y a j| ≤ 1/4)∧(∀k,|g k| ≤ 1/4∧|e k| ≤ 1/4)∧(∀a k,o a k=![y a 0,y a 1+g k*y a 0,y a 2+e k*y a 0,y a 3+g k*y a 2+e k*y a 1+g k*e k*y a 0])∧(∀k,0 < ν k→(∀t:Fin 4→ℤ,(∑a∈Finset.univ.filter (fun a=>∀j,⌊o a k j/ρ⌋=t j),π a k)*ν k^(n-1) ≤ ρ^(-κ)*∏i,∑a∈Finset.univ.filter (fun a=>∀j,r j=i→⌊o a k j/ρ⌋=t j),π a k)∧∀i ℓ,ρ ≤ ℓ→(∀t:Fin 4→ℝ,∑a∈Finset.univ.filter (fun a=>∀j,r j=i→|o a k j-t j| ≤ ℓ),π a k ≤ ρ^(-κ)*ℓ^A i*ν k)∧(ℓ ≤ 1→(((Finset.univ.filter (fun a=>0 < π a k)).image (fun a j=>if r j=i then ⌊o a k j/ℓ⌋ else 0)).card:ℝ) ≤ ρ^(-κ)*ℓ^(-A i)))∧(∀t ℓ,ρ ≤ ℓ→∑k∈Finset.univ.filter (fun k=>|g k-t| ≤ ℓ),ν k ≤ ρ^(-κ)*ℓ^deriv S q.2∧∑k∈Finset.univ.filter (fun k=>|e k-t| ≤ ℓ),ν k ≤ ρ^(-κ)*ℓ^σ)∧(r 1=r 2→∀k (b₀ b₁:ℕ),b₀ ≤ b₁→ρ*2^b₁ ≤ 1→∑k'∈Finset.univ.filter (fun k'=>⌊g k'*2^b₁⌋=⌊g k*2^b₁⌋∧⌊e k'*2^b₁⌋=⌊e k*2^b₁⌋),ν k' ≤ ρ^(-κ)*2^(deriv S q.2*(b₀-b₁:ℝ))*∑k'∈Finset.univ.filter (fun k'=>⌊g k'*2^b₀⌋=⌊g k*2^b₀⌋∧⌊e k'*2^b₀⌋=⌊e k*2^b₀⌋),ν k'))∧(∀u∈Set.Ioo (0:ℝ) 1,∃μ:ℝ,0 < μ∧∀t:ℝ,0 ≤ t→t ≤ μ→γ*t ≤ f (P (b u,u)+t • Pi.single (r 0).castSucc 1)-f (P (b u,u))) := by
  intro γ hγ hγ1 U hU β hγβ hβ2 hUβ m hm hcrit hbelow L c W hL hc hW
  have hFB : ∀ β E : ℝ, U β E ↔ FiniteBound γ β E :=
    fun β E => (hU β E).trans (finiteBound_iff_expanded γ β E).symm
  have Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E := fun E hE => (hFB β E).mp (hUβ E hE)
  have Hcritical : ∀ δ : ℝ, 0 < δ → ¬ FiniteBound γ (β - δ) m :=
    fun δ hδ h => hcrit δ hδ ((hFB (β - δ) m).mpr h)
  have Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E := by
    intro E hE hEm
    obtain ⟨δ, hδ, h⟩ := hbelow E hE hEm
    exact ⟨δ, hδ, (hFB (β - δ) E).mp h⟩
  have hβ0 : 0 ≤ β := by linarith only [hγ, hγβ]
  obtain ⟨A⟩ := exists_mixed_selected_mesh_profile hγ hγ1 hβ0 hm Hbase Hcritical Hbelow
  exact frozen_of_profileData (A.profileData hγ hγ1 hβ0 hm Hbase) (hblocks A hγ hγ1 hβ0 hm Hbase)
    L c W hL hc hW

end Submission.Obl.br3_selected_profile_affine_block_laws
