import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.ForcedStart
import Submission.Obl.br3_forced_root_gap_rate_improvement.GapBridge
import Submission.Obl.br3_forced_root_gap_rate_improvement.Hypotheses
import Submission.Obl.br3_forced_root_gap_rate_improvement.Frozen
import Submission.Lib.BR3PacketFinite.Repayment
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.ForcedComposition

/-!
# The top-level reduction of o149

The frozen theorem follows from two physical constructions, stated here as explicit
contracts:

* `CompositionRelForcedContract γ` (paper Proposition 10.1 at positive cuts, with the
  off-boundary transport bound of Lemma 10.3);
* `ForcedChainContract γ β` (paper Proposition 11.4, iterated): starting from the
  accurate early forced tests of `exists_forced_boundary_start` (elongated with
  probability at least `1/2`), finite repayment chains of every length, in exactly the
  form consumed by `finite_repayment_chain_of_uniform_cuts`.

Everything else (frozen bridge, forced-saturation criterion, early root gap and
boundary start, finite schedule, scalar chain closure) is proved.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

/-- The accurate canonical early forced tests at time `r` for the step `h`
(the conclusion of `exists_forced_boundary_start`). -/
def ForcedStartTests (γ β α κ r h : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ B : ClassBounds, B.Valid ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T : ScoreTest,
      T.Valid B γ ∧ T.system.ε < ε₀ ∧ T.system.t = r ∧
      T.rootBound = PacketSystem.rootLevel T.system γ ∧
      T.deficit γ β ≤ η ∧ PacketSystem.RootGap T.system γ α κ ∧
      (1 / 2 : ℝ) ≤ T.eventProb (fun _ j =>
        (T.system.HP - T.system.t) / 2 - 2 * h ≤ (T.aperture j).a ∧
        (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 ∧
        α / 4 ≤ (T.aperture j).a - (T.aperture j).b)

/-- The finite backward schedule of `exists_forced_boundary_start`. -/
def ForcedSchedule (γ α κ M : ℝ) (q : ℕ) (r h : ℝ) : Prop :=
  0 < r ∧ r < min α (κ / 4) ∧ r < 1 / 4 ∧ 0 < h ∧ h ≤ α / 16 ∧ M * h / γ ≤ α / 4 ∧
    ∀ i : ℕ, i ≤ q → 2 * h < r - 2 * (i : ℝ) * h ∧ r - 2 * (i : ℝ) * h ≤ α ∧
      h < (1 - (r - 2 * (i : ℝ) * h)) / 2

/-- **The prepared repayment chain contract.** For a forced root window/gap `(α, κ)`
and every chain length `q`, some eccentricity constant `M` works for every step `h` of
the schedule: from the early forced tests one builds the states of a uniformly
controlled finite repayment chain (incoming credit zero, gain `(4β - 2γ) h` per cut up
to any prescribed error, final capacity `2h`). -/
def ForcedChainContract (γ β : ℝ) : Prop :=
  ∀ α κ : ℝ, 0 < α → 0 < κ → κ ≤ 3 → ∀ q : ℕ, ∃ M : ℝ, 0 ≤ M ∧
    ∀ r h : ℝ, ForcedSchedule γ α κ M q r h → ForcedStartTests γ β α κ r h →
    ∃ (State : Type) (good : ℕ → ℝ → State → Prop) (credit : State → ℝ),
      (∀ η : ℝ, 0 < η → ∃ s : State, good 0 η s ∧ credit s = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ i < q, ∀ outTol : ℝ, 0 < outTol →
        ∃ inTol : ℝ, 0 < inTol ∧ ∀ s : State, good i inTol s →
          ∃ s' : State, good (i + 1) outTol s' ∧
            credit s + (4 * β - 2 * γ) * h - ε ≤ credit s') ∧
      (∀ η : ℝ, 0 < η → ∀ s : State, good q η s → credit s ≤ 2 * h + η)

/-- **No forced saturation** above `γ/2`, from the two physical contracts. -/
theorem not_forcedSaturation_of_contracts {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : γ / 2 < β) (hG : PacketGrowth γ β) (hC : CompositionRelForcedContract γ)
    (hP : ForcedChainContract γ β) : ¬ ForcedSaturation γ β := by
  intro hforced
  obtain ⟨α, κ, hα, hκ, hκ3, hstart⟩ := exists_forced_boundary_start hγ hγ1 hβ hG hC hforced
  have hcpos : 0 < 4 * β - 2 * γ := by linarith
  obtain ⟨q, hq⟩ := exists_nat_gt (3 / (4 * β - 2 * γ))
  have hqc : 3 < (q : ℝ) * (4 * β - 2 * γ) := (div_lt_iff₀ hcpos).mp hq
  obtain ⟨M, hM, hchain⟩ := hP α κ hα hκ hκ3 q
  obtain ⟨r, h, hr, hrα, hr4, hh, hhα, hMh, hsched, htests⟩ := hstart q M hM
  obtain ⟨State, good, credit, hinit, hstep, hcap⟩ :=
    hchain r h ⟨hr, hrα, hr4, hh, hhα, hMh, hsched⟩ htests
  obtain ⟨k, err, E, hk0, hkstep, hkq, herr⟩ :=
    finite_repayment_chain_of_uniform_cuts good credit q β γ h hh hinit hstep hcap
  have hlt : h < ((q : ℝ) * (4 * β - 2 * γ) - 2) * h := by nlinarith
  exact Submission.Lib.BR3PacketFinite.repayment_chain_impossible q k err (4 * β - 2 * γ) h E
    hk0 hkstep hkq (by linarith)

/-- **The improvement**, for each positive gap parameter, from the two contracts. -/
theorem restricted_improvement_of_contracts {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : γ / 2 < β) (hG : PacketGrowth γ β) (hC : CompositionRelForcedContract γ)
    (hP : ForcedChainContract γ β) {κ : ℝ} (hκ : 0 < κ) :
    ∃ Δ : ℝ, 0 < Δ ∧ RestrictedGrowth κ γ (β - Δ) :=
  restricted_improvement_of_no_forced hγ.le
    (not_forcedSaturation_of_contracts hγ hγ1 hβ hG hC hP) hκ

/-- **o149 from the two physical contracts.** The frozen statement, with the
positive-cut composition and the prepared repayment chain supplied as functions of the
frozen analytic premises. -/
theorem frozen_of_contracts :
    (∀ γ : ℝ, 0 < γ → γ < 1 → MovingCoherence → PositiveTransport →
      CompositionRelForcedContract γ) →
    (∀ γ β : ℝ, 0 < γ → γ < 1 → β ≤ 1 → MovingCoherence → PositiveTransport →
      PacketGrowth γ β → γ / 2 < β → ForcedChainContract γ β) →
    match Fin with|F=>(λ ℒ=>match EuclideanSpace ℝ (F 2) with|E=>match E→ₗᵢ[ℝ] E with|L=>(λ Ξ=>(λ Θ=>(λ Ω=>match λ Λ (Φ:ℝ→E→E→ℝ) c Y W (ψ:E→ℂ) ρ (f:E→ℂ)=>↑(ρ⁻¹)*∫v,Complex.exp (Complex.I*↑(Λ*Φ c Y v))*ψ (ρ⁻¹•(v-W))*f v with|𝒜=>(λ Ψ=>(λ G=>(∀R a₀ a₁ A M J,1≤R→0<a₀→0<J→∃C,0<C∧∀σ ζ Φ,Θ a₀ a₁ A σ ζ Φ→∀s ρ c₀ U V X f (d:ℕ),0<s→s≤ρ→ρ≤1→c₀∈Set.Icc 0 1→d≤2→MeasureTheory.MemLp f 2→(∀v,f v≠0→‖v-V‖≤R*ρ∧(d≠0→|(U (v-V)) 1|≤ s)∧(d=2→‖v-V‖≤ s))→∀m (c:_→ℝ)(W Y:_→E)(ψ:_→E→ℂ)(χ:F m→F J),(λ δ=>(λ P=>(∀O,c O∈Set.Icc 0 1∧|c O-c₀|≤(s/ρ)^2∧‖W O-V‖≤R*ρ∧Ω R M (ψ O)∧(d≠0→Ξ U X (if d=1 then s else δ) δ (P O)))→(∀O O',O≠O'→χ O=χ O'→ρ≤‖W O-W O'‖∨δ≤‖P O-P O'‖)→(∑O,‖𝒜 (s^(-2:ℤ)) Φ (c O) (Y O) (W O) (ψ O) ρ f‖^2)≤C*(s/ρ)^d*(∫v,‖f v‖^2)) (λ O=>Y O+(c₀-c O)•W O)) (s^2/ρ))→(∀γ κ K τ D,0<γ→γ<1→0<κ→0<τ→τ≤K→1≤D→∃e₀,0<e₀∧∀e,0<e→e< min e₀ 1→∀t L,τ≤t→t≤L→L≤K→∀n m (p:F n→F m→ℝ) (μ:_→ℝ) (ν:_→ℝ) (V A:_→ℂ) (b a c:_→ℝ) (r z w:_→ℂ) h,(∀i j,0≤p i j)→(∑i,∑j,p i j)=1→(∀i,μ i=∑j,p i j)→(∀j,ν j=∑i,p i j)→(∀i,‖V i‖≤D∧‖A i‖≤D)→(∀j,0≤b j∧b j≤a j∧a j+t≤L∧c j∈Set.Icc 0 1∧‖r j‖=1)→(∀j k,c j≠c k→e^t≤|c j-c k|)→(∀i j,0<p i j→Ψ (r j) (z j) (e^b j) (e^a j) (V i)∧Ψ (r j) (w j) (e^(b j+t)) (e^(a j+t)) (A i+c j•V i))→(∀k (q:F n→F k→ℝ) (b a:_→ℝ) (r z w:_→ℂ),(∀i j,0≤q i j)→(∀i,∑j,q i j=μ i)→(∀j,0≤b j∧b j≤a j∧a j≤L∧‖r j‖=1)→(∀i j,0<q i j→Ψ (r j) (z j) (e^b j) (e^a j) (V i)∧Ψ (r j) (w j) (e^b j) (e^a j) (A i))→(∑i,∑j,q i j*((1+γ)*b j+(1-γ)*a j-ℒ (q i j/(μ i*∑l,q l j))/ℒ (1/e)))≤h)→(∑j,ν j*((1+γ)*b j+(1-γ)*a j))-(∑i,∑j,p i j*(ℒ (p i j/(μ i*ν j))+2*ℒ ((∑k,if c k=c j then p i k else 0)/μ i)))/ℒ (1/e)≤h+γ*t+κ)→∀γ β,0<γ→γ<1→β≤1→G 0 γ β→γ/2<β→∀κ,0<κ→∃Δ,0<Δ∧G κ γ (β-Δ)) ((λ κ γ β=>(λ S=>∀R a₀ a₁ A M J H₀ H₁ τ,(0<a₀∧0<τ∧τ≤H₀∧H₀≤H₁∧1≤R∧0<J∧∃A₀,1≤A₀∧∀k,A k≤A₀^(k+1)*(Nat.factorial k:ℝ)^3)→∀ν,0<ν→∃e₀,0<e₀∧∀e Λ t σ ζ Φ,(λ ℓ=>(λ H=>(λ s=>(λ ρ=>(λ ς=>(λ N=>(λ B=>(λ C=>∀n (V X:_→E) (η:_→E→ℂ) (u:_→ℂ) (χ:_→ℕ) m (c:_→ℝ) (W Y:_→E) (ψ:_→E→ℂ) (χ':_→ℕ),(λ pos=>(λ f=>(λ ω=>(0<e∧e<1∧1<Λ∧H₀≤H∧H≤H₁∧τ≤t∧t≤H∧Θ a₀ a₁ A σ ζ Φ∧(∀i,χ i<J)∧(∀i j,i≠j→χ i=χ j→s≤‖V i-V j‖∨s≤‖X i-X j‖)∧(∀i,‖V i‖≤R∧‖X i‖≤R∧Ω R M (η i))∧(∀O,χ' O<J)∧(∀O O',O≠O'→χ' O=χ' O'→B (c O)=B (c O')→ρ≤‖W O-W O'‖∨ς≤‖pos O-pos O'‖)∧(∀O,c O∈Set.Icc 0 1∧‖W O‖≤R∧‖Y O‖≤R∧Ω R M (ψ O)))→e<e₀→∀K,(λ Q=>(λ D=>D K→(κ=0∨(∀y,D y→K≤y)∧Q (H/2-κ*t) (K-κ*t))→∀k (π:F m→F k→ℝ) (dk:F k→ℤ) (U:_→L) (z w:_→E) (b a:_→ℝ),((∀O j,0≤π O j)∧(∑O,∑j,π O j)=1∧∀O j,0<π O j→(0≤b j∧b j≤a j∧a j≤(H-t)/2)∧(B (c O)=dk j∧Ξ (U j) (z j) (e^b j) (e^a j) (W O)∧Ξ (U j) (w j) (e^(b j+t)) (e^(a j+t)) (pos O))∧0<ω O)→S m k π ω ℓ b a≤(K+(β+ν)*t)*ℓ) (λ y=>Q 0 y∧(3/2)*ℒ (∑i,‖u i‖^2)≤y*ℓ)) (λ x y=>∀k (q:F n→F k→ℝ) (U:_→L) (z w:_→E) (b a:_→ℝ),(∀i j,0≤q i j)→(∑i,∑j,q i j)=1→(∀j,0≤b j∧b j≤a j∧a j≤H/2)→(∀i j,0<q i j→u i≠0∧Ξ (U j) (z j) (e^b j) (e^a j) (V i)∧Ξ (U j) (w j) (e^b j) (e^a j) (X i))→(∀i j,0<q i j→x≤b j)→S n k q (λ i=>‖u i‖^2) ℓ b a≤y*ℓ)) (λ O=>‖𝒜 Λ Φ (c O) (Y O) (W O) (ψ O) ρ f‖^2)) (λ v=>∑i,u i*↑(s⁻¹)*η i (s⁻¹•(v-V i))*Complex.exp (-(Complex.I*↑(Λ*Φ (1/2) (X i) v))))) (λ O=>Y O+(C (B (c O))-c O)•W O)) (λ k:ℤ=>((k:ℝ)+1/2)/2^N)) (λ x:ℝ=> min ⌊x*2^N⌋ (2^N-1:ℤ))) (⌈t*Real.logb 2 (1/e)⌉₊)) (s*e^(t/2))) (s*e^(-(t/2)))) (Λ^(-(1:ℝ)/2))) (ℒ Λ/ℓ)) (ℒ (1/e))) (λ (n k:ℕ) (q:F n→F k→ℝ) (ω:_→ℝ) (ℓ:ℝ) (b a:_→ℝ)=>(∑i,Real.negMulLog (∑j,q i j))+(1/2)*(∑i,∑j,q i j*ℒ ((∑l,q l j)/q i j))+(3/2)*(∑i,∑j,q i j*ℒ (ω i))+(ℓ/2)*(∑i,∑j,q i j*((1+γ)*b j+(1-γ)*a j)))))) (λ (r z:ℂ) b a (v:ℂ)=>|((v-z)*r).re|≤b∧|((v-z)*r).im|≤a)) (λ R (M:ℕ→ℝ) (ψ:E→ℂ)=>ContDiff ℝ (⊤:ℕ∞) ψ∧(∀v,ψ v≠0→‖v‖≤R)∧∀k v,‖iteratedFDeriv ℝ k ψ v‖≤M k)) (λ a₀ a₁ (A:ℕ→ℝ) σ (ζ:E→E→E) (Φ:ℝ→E→E→ℝ)=>match λ v p=>fderiv ℝ (ζ v) p with|D=>(σ=1∨σ=-1)∧ContDiff ℝ (⊤:ℕ∞) (λ q:ℝ×E×E=>Φ q.1 q.2.1 q.2.2)∧ContDiff ℝ (⊤:ℕ∞) (Function.uncurry ζ)∧(∀v p u w,inner ℝ (D v p u) w=inner ℝ u (D v p w))∧(∀v p u,a₀*‖u‖^2≤σ*inner ℝ (D v p u) u∧σ*inner ℝ (D v p u) u≤a₁*‖u‖^2)∧(∀k (q:E×E),‖iteratedFDeriv ℝ k (Function.uncurry D) q‖≤A k)∧(∀c∈Set.Icc 0 1,∀x v,HasGradientAt (Φ c x) (ζ v (x-c•v)) v))) (λ (U:L) z w₀ w₁ (v:E)=>|(U (v-z)) 0|≤w₀∧|(U (v-z)) 1|≤w₁)) (Real.log) := by
  intro hC hP
  dsimp only
  intro hPhys hPT γ β hγ hγ1 hβ1 hG0 hβ κ hκ
  have hPhys' : MovingCoherence := hPhys
  have hPT' : PositiveTransport := rawPositiveTransport_iff.mp hPT
  have hG : PacketGrowth γ β :=
    (restrictedGrowth_zero_iff γ β).mp ((rawRestrictedGrowth_iff 0 γ β).mp hG0)
  obtain ⟨Δ, hΔ, hgrowth⟩ := restricted_improvement_of_contracts hγ hγ1.le hβ hG
    (hC γ hγ hγ1 hPhys' hPT') (hP γ β hγ hγ1 hβ1 hPhys' hPT' hG hβ) hκ
  exact ⟨Δ, hΔ, (rawRestrictedGrowth_iff κ γ (β - Δ)).mpr hgrowth⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement
