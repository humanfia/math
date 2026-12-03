import Submission.Obl.br3_selected_profile_affine_block_laws.ProfileData

/-!
Frozen-format packaging, following the same tree's o134/x0484 Glue.lean.
The closure-rule field is replaced here by the exact affine block families.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open MeasureTheory Filter Set AnalyticCertificate
open scoped Topology

/-- The constructed profile and its block families give the exact frozen conclusion. -/
theorem frozen_of_profileData {γ β m : ℝ} (Pr : ProfileData γ β m)
    (hblocks : Pr.HasAffineBlocks)
    (L : ℝ) (c : Fin 4 → ℝ) (W : Set (ℝ × ℝ))
    (hL : L = 1 + m) (hc : c = ![0, 1, m, L]) (hW : W = {q | q.2 ∈ Ioo 0 1}) :
    ∃(n:ℕ) (v:Fin n→ℝ) (E:Finset (Fin n × Fin n)) (d:Fin (n+1)→ℝ) (r:Fin 4→Fin n) (w:Fin 4→ℝ) (K:NNReal) (f:(Fin (n+1)→ℝ)→ℝ) (b S:ℝ→ℝ) (τ:ℝ) (C Dm:Set (Fin (n+1)→ℝ)) (P:(ℝ × ℝ)→Fin (n+1)→ℝ), 2 ≤ n∧StrictMono v∧(∀e∈E,e.1 < e.2)∧(∀j,0 ≤ d j)∧(∀j,0 ≤ w j∧w j*d (r j).castSucc ≤ 1∧v (r j)=c j)∧(∀k,(∑ j:Fin 4,if r j=k then w j else 0)=1)∧w 0=1∧w 3=1∧C={z|∀j k:Fin n,(j,k)∈E→z k.castSucc-z j.castSucc ≤ (v k-v j)*z (Fin.last n)}∧Dm={z|z∈C∧z (Fin.last n)∈Set.Ioo (0:ℝ) 1}∧P=(fun q=>Fin.snoc (fun j=>q.1+v j*q.2) q.2)∧LipschitzWith K f∧LipschitzWith K b∧LipschitzWith K S∧(∀z j t,z∈Dm→0 ≤ t→z+t • Pi.single j 1∈Dm→0 ≤ f (z+t • Pi.single j 1)-f z∧f (z+t • Pi.single j 1)-f z ≤ d j*t)∧(∀z j k (t s:ℝ),j ≠ k→0 ≤ t→0 ≤ s→z∈Dm→z+t • Pi.single j 1∈Dm→z+s • Pi.single k 1∈Dm→z+t • Pi.single j 1+s • Pi.single k 1∈Dm→f (z+t • Pi.single j 1+s • Pi.single k 1)-f (z+t • Pi.single j 1)-f (z+s • Pi.single k 1)+f z ≤ 0)∧(∀u∈Set.Ioo (0:ℝ) 1,0 ≤ b u∧b u+L*u ≤ L)∧(∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioo (0:ℝ) 1),0 ≤ -deriv b u∧-deriv b u ≤ L∧0 < deriv S u∧deriv S u ≤ 1)∧(∀q∈W,0 ≤ q.1→q.1+L*q.2 ≤ L→2*q.1+(1-γ)*m*q.2+2*S q.2-β*q.2 ≤ f (P q)+τ)∧(∀u∈Set.Ioo (0:ℝ) 1,f (P (b u,u))+τ=2*b u+(1-γ)*m*u+2*S u-β*u)∧(∃σ:ℝ,0 < σ∧σ ≤ 1∧∀ᵐ q ∂MeasureTheory.volume.restrict W,0 < q.1→q.1+L*q.2 < L→∀(h:ℕ→ℝ) (A:Fin n→ℝ) (D:ℝ),(∀l,0 < h l)→Filter.Tendsto h Filter.atTop (nhds (0:ℝ))→(∀R ε:ℝ,0 < R→0 < ε→∀ᶠ l in Filter.atTop,∀ξ∈C,‖ξ‖ ≤ R→|(f (P q+h l • ξ)-f (P q))/h l-((∑ j,A j*ξ j.castSucc)+D*ξ (Fin.last n))| ≤ ε)→(∀i,0 ≤ A i∧A i ≤ ∑j:Fin 4,if r j=i then (1:ℝ) else 0)∧∀κ:ℝ,0 < κ→∀ρ₁:ℝ,0 < ρ₁→∃ρ:ℝ,0 < ρ∧ρ < ρ₁∧∃(N M:ℕ) (π:Fin N→Fin M→ℝ) (y:Fin N→Fin 4→ℝ) (g e ν:Fin M→ℝ) (o:Fin N→Fin M→Fin 4→ℝ),(∀a k,0 ≤ π a k∧π a k ≤ ρ^(-κ)*(∑k',π a k')*ν k)∧∑a,∑k,π a k=1∧(∀k,ν k=∑a,π a k)∧(∀a j,|y a j| ≤ 1/4)∧(∀k,|g k| ≤ 1/4∧|e k| ≤ 1/4)∧(∀a k,o a k=![y a 0,y a 1+g k*y a 0,y a 2+e k*y a 0,y a 3+g k*y a 2+e k*y a 1+g k*e k*y a 0])∧(∀k,0 < ν k→(∀t:Fin 4→ℤ,(∑a∈Finset.univ.filter (fun a=>∀j,⌊o a k j/ρ⌋=t j),π a k)*ν k^(n-1) ≤ ρ^(-κ)*∏i,∑a∈Finset.univ.filter (fun a=>∀j,r j=i→⌊o a k j/ρ⌋=t j),π a k)∧∀i ℓ,ρ ≤ ℓ→(∀t:Fin 4→ℝ,∑a∈Finset.univ.filter (fun a=>∀j,r j=i→|o a k j-t j| ≤ ℓ),π a k ≤ ρ^(-κ)*ℓ^A i*ν k)∧(ℓ ≤ 1→(((Finset.univ.filter (fun a=>0 < π a k)).image (fun a j=>if r j=i then ⌊o a k j/ℓ⌋ else 0)).card:ℝ) ≤ ρ^(-κ)*ℓ^(-A i)))∧(∀t ℓ,ρ ≤ ℓ→∑k∈Finset.univ.filter (fun k=>|g k-t| ≤ ℓ),ν k ≤ ρ^(-κ)*ℓ^deriv S q.2∧∑k∈Finset.univ.filter (fun k=>|e k-t| ≤ ℓ),ν k ≤ ρ^(-κ)*ℓ^σ)∧(r 1=r 2→∀k (b₀ b₁:ℕ),b₀ ≤ b₁→ρ*2^b₁ ≤ 1→∑k'∈Finset.univ.filter (fun k'=>⌊g k'*2^b₁⌋=⌊g k*2^b₁⌋∧⌊e k'*2^b₁⌋=⌊e k*2^b₁⌋),ν k' ≤ ρ^(-κ)*2^(deriv S q.2*(b₀-b₁:ℝ))*∑k'∈Finset.univ.filter (fun k'=>⌊g k'*2^b₀⌋=⌊g k*2^b₀⌋∧⌊e k'*2^b₀⌋=⌊e k*2^b₀⌋),ν k'))∧(∀u∈Set.Ioo (0:ℝ) 1,∃μ:ℝ,0 < μ∧∀t:ℝ,0 ≤ t→t ≤ μ→γ*t ≤ f (P (b u,u)+t • Pi.single (r 0).castSucc 1)-f (P (b u,u))) := by
  classical
  subst L c W
  refine ⟨Pr.σ.n, Pr.σ.c, Pr.σ.E, Pr.σ.d, Pr.σ.ι, Pr.σ.ω, Pr.K,
    Pr.f, Pr.b, Pr.S, 0, Pr.σ.cone, Pr.σ.domain, Pr.σ.plane,
    Pr.σ.two_le, Pr.σ.mono, Pr.σ.E_lt, Pr.σ.d_nonneg, ?_, ?_,
    Pr.σ.first_weight, Pr.σ.last_weight, rfl, rfl, rfl,
    Pr.lip_f, Pr.lip_b, Pr.lip_S, Pr.inc, Pr.mix, Pr.b_range,
    Pr.derivative, ?_, ?_, ?_, Pr.xgain⟩
  · intro j
    exact ⟨Pr.σ.weight_nonneg j, Pr.σ.weight_cap j, Pr.σ.clock j⟩
  · intro k
    simpa only [Finset.sum_filter] using Pr.σ.weight_sum k
  · simpa only [add_zero, strip] using Pr.obstacle
  · simpa only [add_zero] using Pr.contact
  · obtain ⟨σ, hσ, hσ1, H⟩ := hblocks
    refine ⟨σ, hσ, hσ1, ?_⟩
    have hstrip : MeasurableSet strip := measurableSet_Ioo.preimage measurable_snd
    filter_upwards [ae_restrict_mem hstrip, H] with q hq hqblock
    intro hx ht h A D hh hlim haff
    have hb : IsBlowup Pr.σ Pr.f (Pr.σ.plane q) A D := ⟨h, hh, hlim, haff⟩
    exact ⟨Pr.affine_capacity hq hb, hqblock hx ht A D hb⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
