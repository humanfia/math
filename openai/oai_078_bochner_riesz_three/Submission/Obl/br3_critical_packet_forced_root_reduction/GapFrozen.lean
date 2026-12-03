import Submission.Obl.br3_critical_packet_forced_root_reduction.RestrictedGrowth
import Submission.Obl.br3_packet_preliminary_rate.Frozen

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

/-- The literal growth predicate appearing in o150, with its abbreviations
replaced by the accepted packet model's definitions. -/
def RawGapGrowth (κ γ β : ℝ) : Prop :=
  let F := Fin
  let ℒ := Real.log
  let E := E2
  let L := E →ₗᵢ[ℝ] E
  let Ξ := InRect
  let Θ := PhaseClass
  let Ω := fun R (M : ℕ → ℝ) (ψ : E → ℂ) =>
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) ∧
      ∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤ M k
  let 𝒜 := fun Λ (Φ : ℝ → E → E → ℝ) c Y W (ψ : E → ℂ) ρ (f : E → ℂ) =>
    ((ρ⁻¹ : ℝ) : ℂ) * ∫ v, Complex.exp (Complex.I * ((Λ * Φ c Y v : ℝ) : ℂ)) *
      ψ (ρ⁻¹ • (v - W)) * f v
  ((λ κ γ β=>(λ S=>∀R a₀ a₁ A M J H₀ H₁ τ,(0<a₀∧0<τ∧τ≤H₀∧H₀≤H₁∧1≤R∧0<J∧∃A₀,1≤A₀∧∀k,A k≤A₀^(k+1)*(Nat.factorial k:ℝ)^3)→∀ν,0<ν→∃e₀,0<e₀∧∀e Λ t σ ζ Φ,(λ ℓ=>(λ H=>(λ s=>(λ ρ=>(λ ς=>(λ N=>(λ B=>(λ C=>∀n (V X:_→E) (η:_→E→ℂ) (u:_→ℂ) (χ:_→ℕ) m (c:_→ℝ) (W Y:_→E) (ψ:_→E→ℂ) (χ':_→ℕ),(λ pos=>(λ f=>(λ ω=>(0<e∧e<1∧1<Λ∧H₀≤H∧H≤H₁∧τ≤t∧t≤H∧Θ a₀ a₁ A σ ζ Φ∧(∀i,χ i<J)∧(∀i j,i≠j→χ i=χ j→s≤‖V i-V j‖∨s≤‖X i-X j‖)∧(∀i,‖V i‖≤R∧‖X i‖≤R∧Ω R M (η i))∧(∀O,χ' O<J)∧(∀O O',O≠O'→χ' O=χ' O'→B (c O)=B (c O')→ρ≤‖W O-W O'‖∨ς≤‖pos O-pos O'‖)∧(∀O,c O∈Set.Icc 0 1∧‖W O‖≤R∧‖Y O‖≤R∧Ω R M (ψ O)))→e<e₀→∀K,(λ Q=>(λ D=>D K→(κ=0∨(∀y,D y→K≤y)∧Q (H/2-κ*t) (K-κ*t))→∀k (π:F m→F k→ℝ) (dk:F k→ℤ) (U:_→L) (z w:_→E) (b a:_→ℝ),((∀O j,0≤π O j)∧(∑O,∑j,π O j)=1∧∀O j,0<π O j→(0≤b j∧b j≤a j∧a j≤(H-t)/2)∧(B (c O)=dk j∧Ξ (U j) (z j) (e^b j) (e^a j) (W O)∧Ξ (U j) (w j) (e^(b j+t)) (e^(a j+t)) (pos O))∧0<ω O)→S m k π ω ℓ b a≤(K+(β+ν)*t)*ℓ) (λ y=>Q 0 y∧(3/2)*ℒ (∑i,‖u i‖^2)≤y*ℓ)) (λ x y=>∀k (q:F n→F k→ℝ) (U:_→L) (z w:_→E) (b a:_→ℝ),(∀i j,0≤q i j)→(∑i,∑j,q i j)=1→(∀j,0≤b j∧b j≤a j∧a j≤H/2)→(∀i j,0<q i j→u i≠0∧Ξ (U j) (z j) (e^b j) (e^a j) (V i)∧Ξ (U j) (w j) (e^b j) (e^a j) (X i))→(∀i j,0<q i j→x≤b j)→S n k q (λ i=>‖u i‖^2) ℓ b a≤y*ℓ)) (λ O=>‖𝒜 Λ Φ (c O) (Y O) (W O) (ψ O) ρ f‖^2)) (λ v=>∑i,u i*↑(s⁻¹)*η i (s⁻¹•(v-V i))*Complex.exp (-(Complex.I*↑(Λ*Φ (1/2) (X i) v))))) (λ O=>Y O+(C (B (c O))-c O)•W O)) (λ k:ℤ=>((k:ℝ)+1/2)/2^N)) (λ x:ℝ=> min ⌊x*2^N⌋ (2^N-1:ℤ))) (⌈t*Real.logb 2 (1/e)⌉₊)) (s*e^(t/2))) (s*e^(-(t/2)))) (Λ^(-(1:ℝ)/2))) (ℒ Λ/ℓ)) (ℒ (1/e))) (λ (n k:ℕ) (q:F n→F k→ℝ) (ω:_→ℝ) (ℓ:ℝ) (b a:_→ℝ)=>(∑i,Real.negMulLog (∑j,q i j))+(1/2)*(∑i,∑j,q i j*ℒ ((∑l,q l j)/q i j))+(3/2)*(∑i,∑j,q i j*ℒ (ω i))+(ℓ/2)*(∑i,∑j,q i j*((1+γ)*b j+(1-γ)*a j))))) κ γ β

/-- Flattening preserves the least-certificate and occupied-depth restrictions. -/
theorem rawGapGrowth_iff (κ γ β : ℝ) :
    RawGapGrowth κ γ β ↔ RestrictedGrowth κ γ β := by
  constructor
  · intro h B hB ν hν
    obtain ⟨e₀, he₀, H⟩ := h B.R B.a₀ B.a₁ B.A B.M B.J B.Hlo B.Hhi B.tlo hB ν hν
    refine ⟨e₀, he₀, ?_⟩
    intro S hS he K hK hgap k π D hπ
    exact H S.ε S.lam S.t S.σ S.ζ S.Φ S.n S.V S.X S.η S.co S.col
      S.m S.c S.W S.Y S.ψ S.scol hS he K hK hgap k π
      (fun j => (D j).k) (fun j => (D j).U) (fun j => (D j).z) (fun j => (D j).w)
      (fun j => (D j).b) (fun j => (D j).a) hπ
  · intro h R a₀ a₁ A M J Hlo Hhi tlo hB ν hν
    let B : ClassBounds := ⟨a₀, a₁, A, R, M, J, Hlo, Hhi, tlo⟩
    obtain ⟨e₀, he₀, H⟩ := h B hB ν hν
    refine ⟨e₀, he₀, ?_⟩
    intro e Λ t σ ζ Φ
    dsimp only
    intro n V X η u χ m c W Y ψ χ' hS he K hK hgap k π dk U z w b a hπ
    let S : PacketSystem := ⟨e, Λ, t, σ, ζ, Φ, n, V, X, η, u, χ, m, c, W, Y, ψ, χ'⟩
    exact H S hS he K hK hgap k π (fun j => ⟨dk j, U j, z j, w j, b j, a j⟩) hπ

theorem rawGapGrowth_zero_iff (γ β : ℝ) :
    RawGapGrowth 0 γ β ↔ PacketGrowth γ β :=
  (rawGapGrowth_iff 0 γ β).trans (restrictedGrowth_zero_iff γ β)

theorem rawGapGrowth_pos_iff {κ γ β : ℝ} (hκ : κ ≠ 0) (hγ : 0 ≤ γ) :
    RawGapGrowth κ γ β ↔ GapRestrictedGrowth γ β κ :=
  (rawGapGrowth_iff κ γ β).trans (restrictedGrowth_pos_iff hκ hγ)

/-- The conclusion of o150 is exactly the forced-root saturation alternative. -/
theorem forcedSaturation_iff_raw_failure {γ β : ℝ} (hγ : 0 ≤ γ) :
    ForcedSaturation γ β ↔
      ∃ κ : ℝ, 0 < κ ∧ ∀ Δ : ℝ, 0 < Δ → ¬ RawGapGrowth κ γ (β - Δ) := by
  rw [forcedSaturation_iff_restricted_failure hγ]
  constructor
  · rintro ⟨κ, hκ, hf⟩
    exact ⟨κ, hκ, fun Δ hΔ hu => hf Δ hΔ ((rawGapGrowth_pos_iff hκ.ne' hγ).mp hu)⟩
  · rintro ⟨κ, hκ, hf⟩
    exact ⟨κ, hκ, fun Δ hΔ hu => hf Δ hΔ ((rawGapGrowth_pos_iff hκ.ne' hγ).mpr hu)⟩

end Submission.Obl.br3_critical_packet_forced_root_reduction
