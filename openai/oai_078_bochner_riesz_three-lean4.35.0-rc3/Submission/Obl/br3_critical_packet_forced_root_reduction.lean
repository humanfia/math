import Mathlib
import ChallengeDeps
import Submission.Obl.br3_critical_packet_forced_root_reduction.GapGrowth
import Submission.Obl.br3_critical_packet_forced_root_reduction.CapExcess
import Submission.Obl.br3_critical_packet_forced_root_reduction.Global.Isotropic
import Submission.Obl.br3_critical_packet_forced_root_reduction.GapFrozen
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PhysicalHelpers
import Submission.Obl.br3_critical_packet_forced_root_reduction.FiniteCut.Helpers
import Submission.Obl.br3_critical_packet_forced_root_reduction.HighOutput
import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicTest
import Submission.Obl.br3_critical_packet_forced_root_reduction.TimeFloor
import Submission.Obl.br3_critical_packet_forced_root_reduction.PhysicalFloor
import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicState
import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicStart
import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicChain
import Submission.Obl.br3_critical_packet_forced_root_reduction.UniformIsotropicStep
import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicGeometry
import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicBuffer
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.LocalPrepared
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.Repayment
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.OutgoingCredit
import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicRowCredit
import Submission.Obl.br3_critical_packet_forced_root_reduction.SampleSelection
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedClassSites
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedErrors
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedOutgoing
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedContinuation
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedEvents
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CurrentBenchmark
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.CurrentRepayment
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.PreparedBridge
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.NaturalRadii
import Submission.Obl.br3_critical_packet_forced_root_reduction.CurrentScore
set_option linter.unusedVariables false

/-!
# `Submission.br3_critical_packet_forced_root_reduction`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_critical_packet_forced_root_reduction`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_critical_packet_forced_root_reduction/`
belong to this obligation.
-/

theorem Submission.br3_critical_packet_forced_root_reduction : match Fin with|F=>(λ ℒ=>match EuclideanSpace ℝ (F 2) with|E=>match E→ₗᵢ[ℝ] E with|L=>(λ Ξ=>(λ Θ=>(λ Ω=>match λ Λ (Φ:ℝ→E→E→ℝ) c Y W (ψ:E→ℂ) ρ (f:E→ℂ)=>↑(ρ⁻¹)*∫v,Complex.exp (Complex.I*↑(Λ*Φ c Y v))*ψ (ρ⁻¹•(v-W))*f v with|𝒜=>(λ Ψ=>(λ G=>(∀R a₀ a₁ A M J,1≤R→0<a₀→0<J→∃C,0<C∧∀σ ζ Φ,Θ a₀ a₁ A σ ζ Φ→∀s ρ c₀ U V X f (d:ℕ),0<s→s≤ρ→ρ≤1→c₀∈Set.Icc 0 1→d≤2→MeasureTheory.MemLp f 2→(∀v,f v≠0→‖v-V‖≤R*ρ∧(d≠0→|(U (v-V)) 1|≤ s)∧(d=2→‖v-V‖≤ s))→∀m (c:_→ℝ)(W Y:_→E)(ψ:_→E→ℂ)(χ:F m→F J),(λ δ=>(λ P=>(∀O,c O∈Set.Icc 0 1∧|c O-c₀|≤(s/ρ)^2∧‖W O-V‖≤R*ρ∧Ω R M (ψ O)∧(d≠0→Ξ U X (if d=1 then s else δ) δ (P O)))→(∀O O',O≠O'→χ O=χ O'→ρ≤‖W O-W O'‖∨δ≤‖P O-P O'‖)→(∑O,‖𝒜 (s^(-2:ℤ)) Φ (c O) (Y O) (W O) (ψ O) ρ f‖^2)≤C*(s/ρ)^d*(∫v,‖f v‖^2)) (λ O=>Y O+(c₀-c O)•W O)) (s^2/ρ))→(∀γ κ K τ D,0<γ→γ<1→0<κ→0<τ→τ≤K→1≤D→∃e₀,0<e₀∧∀e,0<e→e< min e₀ 1→∀t L,τ≤t→t≤L→L≤K→∀n m (p:F n→F m→ℝ) (μ:_→ℝ) (ν:_→ℝ) (V A:_→ℂ) (b a c:_→ℝ) (r z w:_→ℂ) h,(∀i j,0≤p i j)→(∑i,∑j,p i j)=1→(∀i,μ i=∑j,p i j)→(∀j,ν j=∑i,p i j)→(∀i,‖V i‖≤D∧‖A i‖≤D)→(∀j,0≤b j∧b j≤a j∧a j+t≤L∧c j∈Set.Icc 0 1∧‖r j‖=1)→(∀j k,c j≠c k→e^t≤|c j-c k|)→(∀i j,0<p i j→Ψ (r j) (z j) (e^b j) (e^a j) (V i)∧Ψ (r j) (w j) (e^(b j+t)) (e^(a j+t)) (A i+c j•V i))→(∀k (q:F n→F k→ℝ) (b a:_→ℝ) (r z w:_→ℂ),(∀i j,0≤q i j)→(∀i,∑j,q i j=μ i)→(∀j,0≤b j∧b j≤a j∧a j≤L∧‖r j‖=1)→(∀i j,0<q i j→Ψ (r j) (z j) (e^b j) (e^a j) (V i)∧Ψ (r j) (w j) (e^b j) (e^a j) (A i))→(∑i,∑j,q i j*((1+γ)*b j+(1-γ)*a j-ℒ (q i j/(μ i*∑l,q l j))/ℒ (1/e)))≤h)→(∑j,ν j*((1+γ)*b j+(1-γ)*a j))-(∑i,∑j,p i j*(ℒ (p i j/(μ i*ν j))+2*ℒ ((∑k,if c k=c j then p i k else 0)/μ i)))/ℒ (1/e)≤h+γ*t+κ)→∀γ β,0<γ→γ<1→β≤1→G 0 γ β→(∀Δ,0<Δ→¬G 0 γ (β-Δ))→γ/2<β→(∃κ,0<κ∧∀Δ,0<Δ→¬G κ γ (β-Δ))) ((λ κ γ β=>(λ S=>∀R a₀ a₁ A M J H₀ H₁ τ,(0<a₀∧0<τ∧τ≤H₀∧H₀≤H₁∧1≤R∧0<J∧∃A₀,1≤A₀∧∀k,A k≤A₀^(k+1)*(Nat.factorial k:ℝ)^3)→∀ν,0<ν→∃e₀,0<e₀∧∀e Λ t σ ζ Φ,(λ ℓ=>(λ H=>(λ s=>(λ ρ=>(λ ς=>(λ N=>(λ B=>(λ C=>∀n (V X:_→E) (η:_→E→ℂ) (u:_→ℂ) (χ:_→ℕ) m (c:_→ℝ) (W Y:_→E) (ψ:_→E→ℂ) (χ':_→ℕ),(λ pos=>(λ f=>(λ ω=>(0<e∧e<1∧1<Λ∧H₀≤H∧H≤H₁∧τ≤t∧t≤H∧Θ a₀ a₁ A σ ζ Φ∧(∀i,χ i<J)∧(∀i j,i≠j→χ i=χ j→s≤‖V i-V j‖∨s≤‖X i-X j‖)∧(∀i,‖V i‖≤R∧‖X i‖≤R∧Ω R M (η i))∧(∀O,χ' O<J)∧(∀O O',O≠O'→χ' O=χ' O'→B (c O)=B (c O')→ρ≤‖W O-W O'‖∨ς≤‖pos O-pos O'‖)∧(∀O,c O∈Set.Icc 0 1∧‖W O‖≤R∧‖Y O‖≤R∧Ω R M (ψ O)))→e<e₀→∀K,(λ Q=>(λ D=>D K→(κ=0∨(∀y,D y→K≤y)∧Q (H/2-κ*t) (K-κ*t))→∀k (π:F m→F k→ℝ) (dk:F k→ℤ) (U:_→L) (z w:_→E) (b a:_→ℝ),((∀O j,0≤π O j)∧(∑O,∑j,π O j)=1∧∀O j,0<π O j→(0≤b j∧b j≤a j∧a j≤(H-t)/2)∧(B (c O)=dk j∧Ξ (U j) (z j) (e^b j) (e^a j) (W O)∧Ξ (U j) (w j) (e^(b j+t)) (e^(a j+t)) (pos O))∧0<ω O)→S m k π ω ℓ b a≤(K+(β+ν)*t)*ℓ) (λ y=>Q 0 y∧(3/2)*ℒ (∑i,‖u i‖^2)≤y*ℓ)) (λ x y=>∀k (q:F n→F k→ℝ) (U:_→L) (z w:_→E) (b a:_→ℝ),(∀i j,0≤q i j)→(∑i,∑j,q i j)=1→(∀j,0≤b j∧b j≤a j∧a j≤H/2)→(∀i j,0<q i j→u i≠0∧Ξ (U j) (z j) (e^b j) (e^a j) (V i)∧Ξ (U j) (w j) (e^b j) (e^a j) (X i))→(∀i j,0<q i j→x≤b j)→S n k q (λ i=>‖u i‖^2) ℓ b a≤y*ℓ)) (λ O=>‖𝒜 Λ Φ (c O) (Y O) (W O) (ψ O) ρ f‖^2)) (λ v=>∑i,u i*↑(s⁻¹)*η i (s⁻¹•(v-V i))*Complex.exp (-(Complex.I*↑(Λ*Φ (1/2) (X i) v))))) (λ O=>Y O+(C (B (c O))-c O)•W O)) (λ k:ℤ=>((k:ℝ)+1/2)/2^N)) (λ x:ℝ=> min ⌊x*2^N⌋ (2^N-1:ℤ))) (⌈t*Real.logb 2 (1/e)⌉₊)) (s*e^(t/2))) (s*e^(-(t/2)))) (Λ^(-(1:ℝ)/2))) (ℒ Λ/ℓ)) (ℒ (1/e))) (λ (n k:ℕ) (q:F n→F k→ℝ) (ω:_→ℝ) (ℓ:ℝ) (b a:_→ℝ)=>(∑i,Real.negMulLog (∑j,q i j))+(1/2)*(∑i,∑j,q i j*ℒ ((∑l,q l j)/q i j))+(3/2)*(∑i,∑j,q i j*ℒ (ω i))+(ℓ/2)*(∑i,∑j,q i j*((1+γ)*b j+(1-γ)*a j)))))) (λ (r z:ℂ) b a (v:ℂ)=>|((v-z)*r).re|≤b∧|((v-z)*r).im|≤a)) (λ R (M:ℕ→ℝ) (ψ:E→ℂ)=>ContDiff ℝ (⊤:ℕ∞) ψ∧(∀v,ψ v≠0→‖v‖≤R)∧∀k v,‖iteratedFDeriv ℝ k ψ v‖≤M k)) (λ a₀ a₁ (A:ℕ→ℝ) σ (ζ:E→E→E) (Φ:ℝ→E→E→ℝ)=>match λ v p=>fderiv ℝ (ζ v) p with|D=>(σ=1∨σ=-1)∧ContDiff ℝ (⊤:ℕ∞) (λ q:ℝ×E×E=>Φ q.1 q.2.1 q.2.2)∧ContDiff ℝ (⊤:ℕ∞) (Function.uncurry ζ)∧(∀v p u w,inner ℝ (D v p u) w=inner ℝ u (D v p w))∧(∀v p u,a₀*‖u‖^2≤σ*inner ℝ (D v p u) u∧σ*inner ℝ (D v p u) u≤a₁*‖u‖^2)∧(∀k (q:E×E),‖iteratedFDeriv ℝ k (Function.uncurry D) q‖≤A k)∧(∀c∈Set.Icc 0 1,∀x v,HasGradientAt (Φ c x) (ζ v (x-c•v)) v))) (λ (U:L) z w₀ w₁ (v:E)=>|(U (v-z)) 0|≤w₀∧|(U (v-z)) 1|≤w₁)) (Real.log) := by
  dsimp only
  intro hcoherence htransport γ β hγ hγ1 hβ1 hG hleast hβ
  change Submission.Obl.br3_critical_packet_forced_root_reduction.RawGapGrowth 0 γ β at hG
  change (∀ Δ : ℝ, 0 < Δ →
    ¬ Submission.Obl.br3_critical_packet_forced_root_reduction.RawGapGrowth 0 γ (β - Δ)) at hleast
  change ∃ κ : ℝ, 0 < κ ∧ ∀ Δ : ℝ, 0 < Δ →
    ¬ Submission.Obl.br3_critical_packet_forced_root_reduction.RawGapGrowth κ γ (β - Δ)
  apply (Submission.Obl.br3_critical_packet_forced_root_reduction.forcedSaturation_iff_raw_failure
    hγ.le).mp
  have hvalid :=
    (Submission.Obl.br3_critical_packet_forced_root_reduction.rawGapGrowth_zero_iff γ β).mp hG
  have hminimal : ∀ Δ : ℝ, 0 < Δ →
      ¬ Submission.Obl.br3_packet_preliminary_rate.PacketGrowth γ (β - Δ) := by
    intro Δ hΔ hbound
    exact hleast Δ hΔ
      ((Submission.Obl.br3_critical_packet_forced_root_reduction.rawGapGrowth_zero_iff γ (β - Δ)).mpr
        hbound)
  by_contra hnotForced
  have htransport' : Submission.Lib.BR3PacketCredit.PositiveTransport := by
    simpa only [Submission.Lib.BR3PacketCredit.PositiveTransport, and_assoc] using htransport
  have hβpos : 0 < β := by linarith
  have hrate :=
    Submission.Obl.br3_critical_packet_forced_root_reduction.isotropic_chain_of_no_forced
      hnotForced hvalid hminimal hγ.le hγ1.le hβpos
      (fun h t hh hh1 hrmin htmax ε hε outTol hout =>
        Submission.Obl.br3_critical_packet_forced_root_reduction.uniform_isotropic_step
          hcoherence htransport' hnotForced hvalid hγ hγ1 hβpos
          hh hh1 hrmin htmax hε hout)
  exact (not_le_of_gt hβ) hrate
