import Mathlib
import ChallengeDeps
import Submission.Obl.br3_packet_preliminary_rate.Main
set_option linter.unusedVariables false

/-!
# `Submission.br3_packet_preliminary_rate`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_packet_preliminary_rate`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_packet_preliminary_rate/`
belong to this obligation.
-/

theorem Submission.br3_packet_preliminary_rate : (match Fin with | F=>match Real.log with | ℒ=>(fun (G:ℝ→ℝ→Prop)=>∀γ:ℝ,0<γ→γ<1→G γ 1) (fun γ β=>(match EuclideanSpace ℝ (F 2) with | E=>(match fun (U:E→ₗᵢ[ℝ] E) (z:E) (w₀ w₁:ℝ) (v:E)=>|(U (v-z)) 0|≤w₀∧|(U (v-z)) 1|≤w₁ with | Ξ=>(match fun (a₀ a₁:ℝ) (A:ℕ→ℝ) (σ:ℝ) (ζ:E→E→E) (Φ:ℝ→E→E→ℝ)=>(σ=1∨σ=-1)∧ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (Function.uncurry (fun c=>Function.uncurry (Φ c)))∧ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (Function.uncurry ζ)∧(∀v p u w,inner ℝ (fderiv ℝ (ζ v) p u) w=inner ℝ u (fderiv ℝ (ζ v) p w))∧(∀v p u,a₀*‖u‖^2≤σ*inner ℝ (fderiv ℝ (ζ v) p u) u∧σ*inner ℝ (fderiv ℝ (ζ v) p u) u≤a₁*‖u‖^2)∧(∀(k:ℕ) (q:E×E),‖iteratedFDeriv ℝ k (Function.uncurry (fun v=>fderiv ℝ (ζ v))) q‖≤A k)∧(∀c∈Set.Icc (0:ℝ) 1,∀x v,HasGradientAt (Φ c x) (ζ v (x-c•v)) v) with | Θ=>(match fun (R:ℝ) (M:ℕ→ℝ) (ψ:E→ℂ)=>ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) ψ∧(∀v,ψ v≠0→‖v‖≤R)∧∀k v,‖iteratedFDeriv ℝ k ψ v‖≤M k with | Ω=>(match fun (n k:ℕ) (q:F n→F k→ℝ) (ω:F n→ℝ) (ℓ:ℝ) (b a:F k→ℝ)=>(∑i,Real.negMulLog (∑j,q i j))+(1/2:ℝ)*(∑i,∑j,q i j*ℒ ((∑l,q l j)/q i j))+(3/2:ℝ)*(∑i,∑j,q i j*ℒ (ω i))+(ℓ/2)*(∑i,∑j,q i j*((1+γ)*b j+(1-γ)*a j)) with | S=>∀(R a₀ a₁:ℝ) (A M:ℕ→ℝ) (J:ℕ) (H₀ H₁ τ:ℝ),(0<a₀∧0<τ∧τ≤H₀∧H₀≤H₁∧1≤R∧0<J∧∃A₀:ℝ,1≤A₀∧∀k,A k≤A₀^(k+1)*(Nat.factorial k:ℝ)^3)→∀ν:ℝ,0<ν→∃e₀:ℝ,0<e₀∧∀(e Λ t σ:ℝ) (ζ:E→E→E) (Φ:ℝ→E→E→ℝ),(match ℒ (1/e) with | ℓ=>(match ℒ Λ/ℓ with | H=>(match Λ^(-(1:ℝ)/2) with | s=>(match s*e^(-(t/2)) with | ρ=>(match s*e^(t/2) with | ς=>(match (⌈t*Real.logb 2 (1/e)⌉₊:ℕ) with | N=>(match fun x:ℝ=> min ⌊x*2^N⌋ (2^N-1:ℤ) with | B=>(match fun k:ℤ=>((k:ℝ)+1/2)/2^N with | C=>∀(n:ℕ) (V X:F n→E) (η:F n→E→ℂ) (u:F n→ℂ) (χ:F n→ℕ) (m:ℕ) (c:F m→ℝ) (W Y:F m→E) (ψ:F m→E→ℂ) (χ':F m→ℕ),(match fun O=>Y O+(C (B (c O))-c O)•W O with | pos=>(match fun v=>∑i,u i*((s⁻¹:ℝ):ℂ)*η i (s⁻¹•(v-V i))*Complex.exp (-(Complex.I*((Λ*Φ (1/2) (X i) v:ℝ):ℂ))) with | f=>(match fun O=>‖((ρ⁻¹:ℝ):ℂ)*∫v,Complex.exp (Complex.I*((Λ*Φ (c O) (Y O) v:ℝ):ℂ))*ψ O (ρ⁻¹•(v-W O))*f v‖^2 with | ω=>(0<e∧e<1∧1<Λ∧H₀≤H∧H≤H₁∧τ≤t∧t≤H∧Θ a₀ a₁ A σ ζ Φ∧(∀i,χ i<J)∧(∀i j,i≠j→χ i=χ j→s≤‖V i-V j‖∨s≤‖X i-X j‖)∧(∀i,‖V i‖≤R∧‖X i‖≤R∧Ω R M (η i))∧(∀O,χ' O<J)∧(∀O O',O≠O'→χ' O=χ' O'→B (c O)=B (c O')→ρ≤‖W O-W O'‖∨ς≤‖pos O-pos O'‖)∧(∀O,c O∈Set.Icc (0:ℝ) 1∧‖W O‖≤R∧‖Y O‖≤R∧Ω R M (ψ O)))→e<e₀→∀K:ℝ,((∀(k:ℕ) (q:F n→F k→ℝ) (U:F k→(E→ₗᵢ[ℝ] E)) (z w:F k→E) (b a:F k→ℝ),(∀i j,0≤q i j)→(∑i,∑j,q i j)=1→(∀j,0≤b j∧b j≤a j∧a j≤H/2)→(∀i j,0<q i j→u i≠0∧Ξ (U j) (z j) (e^b j) (e^a j) (V i)∧Ξ (U j) (w j) (e^b j) (e^a j) (X i))→S n k q (fun i=>‖u i‖^2) ℓ b a≤K*ℓ)∧(3/2:ℝ)*ℒ (∑i,‖u i‖^2)≤K*ℓ)→∀(k:ℕ) (π:F m→F k→ℝ) (dk:F k→ℤ) (U:F k→(E→ₗᵢ[ℝ] E)) (z w:F k→E) (b a:F k→ℝ),((∀O j,0≤π O j)∧(∑O,∑j,π O j)=1∧∀O j,0<π O j→(0≤b j∧b j≤a j∧a j≤(H-t)/2)∧(B (c O)=dk j∧Ξ (U j) (z j) (e^b j) (e^a j) (W O)∧Ξ (U j) (w j) (e^(b j+t)) (e^(a j+t)) (pos O))∧0<ω O)→S m k π ω ℓ b a≤(K+(β+ν)*t)*ℓ)))))))))))))))))) := by
  exact (show ∀ γ : ℝ, 0 < γ → γ < 1 →
      Submission.Obl.br3_packet_preliminary_rate.RawPacketGrowth γ 1 from
    fun γ hγ hγ1 => (Submission.Obl.br3_packet_preliminary_rate.rawPacketGrowth_iff γ 1).mpr
      (Submission.Obl.br3_packet_preliminary_rate.prelimGrowth γ hγ hγ1))
