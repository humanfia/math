import Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence.Bridge
import Submission.Obl.br3_forced_root_gap_rate_improvement
import Submission.Obl.br3_critical_packet_forced_root_reduction
set_option linter.unusedVariables false

/-!
# `Submission.br3_critical_rate_exclusion_of_moving_coherence`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/`
belong to this obligation.
-/

theorem Submission.br3_critical_rate_exclusion_of_moving_coherence : match Fin with|F=>match Real.log with|ℒ=>match EuclideanSpace ℝ (F 2) with|E=>match E→ₗᵢ[ℝ] E with|L=>match fun (U:L) z w₀ w₁ (v:E)=>|(U (v-z)) 0|≤w₀∧|(U (v-z)) 1|≤w₁ with|Ξ=>match fun a₀ a₁ (A:ℕ→ℝ) σ (ζ:E→E→E) (Φ:ℝ→E→E→ℝ)=>match fun v p=>fderiv ℝ (ζ v) p with|D=>(σ=1∨σ=-1)∧ContDiff ℝ (⊤:ℕ∞) (fun q:ℝ×E×E=>Φ q.1 q.2.1 q.2.2)∧ContDiff ℝ (⊤:ℕ∞) (Function.uncurry ζ)∧(∀v p u w,inner ℝ (D v p u) w=inner ℝ u (D v p w))∧(∀v p u,a₀*‖u‖^2≤σ*inner ℝ (D v p u) u∧σ*inner ℝ (D v p u) u≤a₁*‖u‖^2)∧(∀k (q:E×E),‖iteratedFDeriv ℝ k (Function.uncurry D) q‖≤A k)∧(∀c∈Set.Icc 0 1,∀x v,HasGradientAt (Φ c x) (ζ v (x-c•v)) v) with|Θ=>match fun R (M:ℕ→ℝ) (ψ:E→ℂ)=>ContDiff ℝ (⊤:ℕ∞) ψ∧(∀v,ψ v≠0→‖v‖≤R)∧∀k v,‖iteratedFDeriv ℝ k ψ v‖≤M k with|Ω=>match (fun γ β=>match fun (n k:ℕ) (q:F n→F k→ℝ) (ω:_→ℝ) (ℓ:ℝ) (b a:_→ℝ)=>(∑i,Real.negMulLog (∑j,q i j))+(1/2)*(∑i,∑j,q i j*ℒ ((∑l,q l j)/q i j))+(3/2)*(∑i,∑j,q i j*ℒ (ω i))+(ℓ/2)*(∑i,∑j,q i j*((1+γ)*b j+(1-γ)*a j)) with|S=>∀R a₀ a₁ A M J H₀ H₁ τ ,(0<a₀∧0<τ∧τ≤H₀∧H₀≤H₁∧1≤R∧0<J∧∃A₀,1≤A₀∧∀k,A k≤A₀^(k+1)*(Nat.factorial k:ℝ)^3)→∀ν,0<ν→∃e₀,0<e₀∧∀e Λ t σ ζ Φ ,match ℒ (1/e) with|ℓ=>match ℒ Λ/ℓ with|H=>match Λ^(-(1:ℝ)/2) with|s=>match s*e^(-(t/2)) with|ρ=>match s*e^(t/2) with|ς=>match ⌈t*Real.logb 2 (1/e)⌉₊ with|N=>match fun x:ℝ=> min ⌊x*2^N⌋ (2^N-1:ℤ) with|B=>match fun k:ℤ=>((k:ℝ)+1/2)/2^N with|C=>∀n (V X:_→E) (η:_→E→ℂ) (u:_→ℂ) (χ:_→ℕ) m (c:_→ℝ) (W Y:_→E) (ψ:_→E→ℂ) (χ':_→ℕ),match fun O=>Y O+(C (B (c O))-c O)•W O with|pos=>match fun v=>∑i,u i*↑(s⁻¹)*η i (s⁻¹•(v-V i))*Complex.exp (-(Complex.I*↑(Λ*Φ (1/2) (X i) v))) with|f=>match fun O=>‖↑(ρ⁻¹)*∫v,Complex.exp (Complex.I*↑(Λ*Φ (c O) (Y O) v))*ψ O (ρ⁻¹•(v-W O))*f v‖^2 with|ω=>(0<e∧e<1∧1<Λ∧H₀≤H∧H≤H₁∧τ≤t∧t≤H∧Θ a₀ a₁ A σ ζ Φ∧(∀i,χ i<J)∧(∀i j,i≠j→χ i=χ j→s≤‖V i-V j‖∨s≤‖X i-X j‖)∧(∀i,‖V i‖≤R∧‖X i‖≤R∧Ω R M (η i))∧(∀O,χ' O<J)∧(∀O O',O≠O'→χ' O=χ' O'→B (c O)=B (c O')→ρ≤‖W O-W O'‖∨ς≤‖pos O-pos O'‖)∧(∀O,c O∈Set.Icc 0 1∧‖W O‖≤R∧‖Y O‖≤R∧Ω R M (ψ O)))→e<e₀→∀K,((∀k (q:F n→F k→ℝ) (U:_→L) (z w:_→E) (b a:_→ℝ),(∀i j,0≤q i j)→(∑i,∑j,q i j)=1→(∀j,0≤b j∧b j≤a j∧a j≤H/2)→(∀i j,0<q i j→u i≠0∧Ξ (U j) (z j) (e^b j) (e^a j) (V i)∧Ξ (U j) (w j) (e^b j) (e^a j) (X i))→S n k q (fun i=>‖u i‖^2) ℓ b a≤K*ℓ)∧(3/2)*ℒ (∑i,‖u i‖^2)≤K*ℓ)→∀k (π:F m→F k→ℝ) (dk:F k→ℤ) (U:_→L) (z w:_→E) (b a:_→ℝ),((∀O j,0≤π O j)∧(∑O,∑j,π O j)=1∧∀O j,0<π O j→(0≤b j∧b j≤a j∧a j≤(H-t)/2)∧(B (c O)=dk j∧Ξ (U j) (z j) (e^b j) (e^a j) (W O)∧Ξ (U j) (w j) (e^(b j+t)) (e^(a j+t)) (pos O))∧0<ω O)→S m k π ω ℓ b a≤(K+(β+ν)*t)*ℓ) with|G=>(∀R a₀ a₁ A M J ,1≤R→0<a₀→0<J→∃C,0<C∧∀σ ζ Φ ,Θ a₀ a₁ A σ ζ Φ→∀s ρ c₀ U V X f (d:ℕ),0<s→s≤ρ→ρ≤1→c₀∈Set.Icc 0 1→d≤2→MeasureTheory.MemLp f 2→(∀v,f v≠0→‖v-V‖≤R*ρ∧(d≠0→|(U (v-V)) 1| ≤ s)∧(d=2→‖v-V‖≤ s))→∀m (c:_→ℝ)(W Y:_→E)(ψ:_→E→ℂ)(χ:F m→F J),match s^2/ρ with|δ=>match fun O=>Y O+(c₀-c O)•W O with|P=>(∀O,c O∈Set.Icc 0 1∧|c O-c₀| ≤ (s/ρ)^2∧‖W O-V‖≤R*ρ∧Ω R M (ψ O)∧(d≠0→Ξ U X (if d=1 then s else δ) δ (P O)))→(∀O O',O≠O'→χ O=χ O'→ρ≤‖W O-W O'‖∨δ≤‖P O-P O'‖)→(∑O,‖↑(ρ⁻¹)*∫v,Complex.exp (Complex.I*↑(s^(-2:ℤ)*Φ (c O) (Y O) v))*ψ O (ρ⁻¹•(v-W O))*f v‖^2)≤C*(s/ρ)^d*(∫v,‖f v‖^2))→(∀γ κ K τ D,0<γ→γ<1→0<κ→0<τ→τ≤K→1≤D→∃e₀,0<e₀∧∀e,0<e→e< min e₀ 1→∀t L,τ≤t→t≤L→L≤K→∀n m,∀(p:F n→F m→ℝ) (μ:_→ℝ) (ν:_→ℝ) (V A:_→ℂ) (b a c:_→ℝ) (r z w:_→ℂ) h ,(∀i j,0≤p i j)→(∑i,∑j,p i j)=1→(∀i,μ i=∑j,p i j)→(∀j,ν j=∑i,p i j)→(∀i,‖V i‖≤D∧‖A i‖≤D)→(∀j,0≤b j∧b j≤a j∧a j+t≤L∧c j∈Set.Icc 0 1∧‖r j‖=1)→(∀j k,c j≠c k→e^t≤|c j-c k|)→(∀i j,0<p i j→|((V i-z j)*r j).re| ≤ e^b j∧|((V i-z j)*r j).im| ≤ e^a j∧|((A i+c j•V i-w j)*r j).re| ≤ e^(b j+t)∧|((A i+c j•V i-w j)*r j).im| ≤ e^(a j+t))→(∀k,∀(q:F n→F k→ℝ) (b a:_→ℝ) (r z w:_→ℂ),(∀i j,0≤q i j)→(∀i,∑j,q i j=μ i)→(∀j,0≤b j∧b j≤a j∧a j≤L∧‖r j‖=1)→(∀i j,0<q i j→|((V i-z j)*r j).re| ≤ e^b j∧|((V i-z j)*r j).im| ≤ e^a j∧|((A i-w j)*r j).re| ≤ e^b j∧|((A i-w j)*r j).im| ≤ e^a j)→(∑i,∑j,q i j*((1+γ)*b j+(1-γ)*a j-ℒ (q i j/(μ i*∑l,q l j))/ℒ (1/e)))≤h)→(∑j,ν j*((1+γ)*b j+(1-γ)*a j))-(∑i,∑j,p i j*(ℒ (p i j/(μ i*ν j))+2*ℒ ((∑k,if c k=c j then p i k else 0)/μ i)))/ℒ (1/e)≤h+γ*t+κ)→∀γ β,0<γ→γ<1→0≤β→β≤1→G γ β→(∀Δ,0<Δ→¬G γ (β-Δ))→γ/2<β→False := by
  dsimp only
  intro hphysical htransport γ β hγ hγ1 hβ0 hβ1 hgrowth hleast hstrict
  have ht : Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence.Transport := by
    simpa only [Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence.Transport, and_assoc]
      using htransport
  have hg : Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence.GapGrowth 0 γ β :=
    (Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence.gapGrowth_zero_iff γ β).mpr hgrowth
  have hl : ∀ Δ : ℝ, 0 < Δ →
      ¬ Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence.GapGrowth 0 γ (β - Δ) := by
    intro Δ hΔ h
    exact hleast Δ hΔ
      ((Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence.gapGrowth_zero_iff γ (β - Δ)).mp h)
  have himprove : ∀ δ : ℝ, 0 < δ → ∃ Δ : ℝ, 0 < Δ ∧
      Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence.GapGrowth δ γ (β - Δ) :=
    Submission.br3_forced_root_gap_rate_improvement hphysical ht γ β
      hγ hγ1 hβ1 hg hstrict
  have hforced : Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence.Forced γ β :=
    Submission.br3_critical_packet_forced_root_reduction hphysical ht γ β
      hγ hγ1 hβ1 hg hl hstrict
  obtain ⟨δ, hδ, hfail⟩ := hforced
  obtain ⟨Δ, hΔ, hvalid⟩ := himprove δ hδ
  exact hfail Δ hΔ hvalid
