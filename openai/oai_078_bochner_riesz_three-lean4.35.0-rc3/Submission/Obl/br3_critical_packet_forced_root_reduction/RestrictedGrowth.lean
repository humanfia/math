import Submission.Obl.br3_critical_packet_forced_root_reduction.GapGrowth

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace PacketSystem

/-- A coefficient-root upper bound restricted by the smaller occupied depth. -/
def RootQuery (S : PacketSystem) (γ x y : ℝ) : Prop :=
  ∀ (k : ℕ) (q : Fin S.n → Fin k → ℝ)
    (U : Fin k → E2 →ₗᵢ[ℝ] E2) (z w : Fin k → E2) (b a : Fin k → ℝ),
    (∀ i j, 0 ≤ q i j) → (∑ i, ∑ j, q i j) = 1 →
    (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ S.HP / 2) →
    (∀ i j, 0 < q i j → S.co i ≠ 0 ∧
      InRect (U j) (z j) (S.ε ^ b j) (S.ε ^ a j) (S.V i) ∧
      InRect (U j) (w j) (S.ε ^ b j) (S.ε ^ a j) (S.X i)) →
    (∀ i j, 0 < q i j → x ≤ b j) →
    rootScoreNat q S.co γ S.ℓ b a ≤ y * S.ℓ

def RootCertificate (S : PacketSystem) (γ K : ℝ) : Prop :=
  RootQuery S γ 0 K ∧ (3 / 2 : ℝ) * Real.log (∑ i, ‖S.co i‖ ^ 2) ≤ K * S.ℓ

theorem rootCertificate_iff (S : PacketSystem) (γ K : ℝ) :
    RootCertificate S γ K ↔ S.RootBoundedS γ K := by
  constructor
  · rintro ⟨hq, hn⟩
    refine ⟨?_, hn⟩
    intro k q U z w b a hq0 hq1 hd hs
    exact hq k q U z w b a hq0 hq1 hd hs (fun i j _ => (hd j).1)
  · rintro ⟨hq, hn⟩
    exact ⟨fun k q U z w b a hq0 hq1 hd hs _ =>
      hq k q U z w b a hq0 hq1 hd hs, hn⟩

theorem rootQuery_gap_iff {S : PacketSystem} {γ α κ : ℝ} :
    RootQuery S γ (S.HP / 2 - α) (rootLevel S γ - κ) ↔ RootGap S γ α κ := by
  constructor
  · intro h Q hQ hw
    exact h Q.k Q.q Q.U Q.z Q.w Q.b Q.a hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2 hw
  · intro h k q U z w b a hq0 hq1 hd hs hw
    exact h ⟨k, q, U, z, w, b, a⟩ ⟨hq0, hq1, hd, hs⟩ hw

end PacketSystem

/-- The structured form of the exact predicate in the frozen statement. -/
def RestrictedGrowth (κ γ β : ℝ) : Prop :=
  ∀ B : ClassBounds, B.Valid → ∀ ν : ℝ, 0 < ν → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ → ∀ K : ℝ,
      PacketSystem.RootCertificate S γ K →
      (κ = 0 ∨ (∀ y, PacketSystem.RootCertificate S γ y → K ≤ y) ∧
        PacketSystem.RootQuery S γ (S.HP / 2 - κ * S.t) (K - κ * S.t)) →
      ∀ (k : ℕ) (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture),
        S.EndpointLaw π D → S.scoreNat γ π D ≤ (K + (β + ν) * S.t) * S.ℓ

theorem restrictedGrowth_zero_iff (γ β : ℝ) :
    RestrictedGrowth 0 γ β ↔ PacketGrowth γ β := by
  constructor
  · intro h B hB ν hν
    obtain ⟨ε₀, hε₀, hu⟩ := h B hB ν hν
    refine ⟨ε₀, hε₀, ?_⟩
    intro S hS hε K hK k π D hπ
    exact hu S hS hε K ((PacketSystem.rootCertificate_iff S γ K).mpr hK)
      (Or.inl rfl) k π D hπ
  · intro h B hB ν hν
    obtain ⟨ε₀, hε₀, hu⟩ := h B hB ν hν
    refine ⟨ε₀, hε₀, ?_⟩
    intro S hS hε K hK _ k π D hπ
    exact hu S hS hε K ((PacketSystem.rootCertificate_iff S γ K).mp hK) k π D hπ

theorem restrictedGrowth_pos_iff {κ γ β : ℝ} (hκ : κ ≠ 0) (hγ : 0 ≤ γ) :
    RestrictedGrowth κ γ β ↔ GapRestrictedGrowth γ β κ := by
  constructor
  · intro h B hB ν hν
    obtain ⟨ε₀, hε₀, hu⟩ := h B hB ν hν
    refine ⟨ε₀, hε₀, ?_⟩
    intro T hT hε hcan hgap
    have hℓ := PacketSystem.ℓ_pos_of_inClass hT.1
    apply hu T.system hT.1 hε T.rootBound
      ((PacketSystem.rootCertificate_iff _ _ _).mpr hT.2.1) ?_
      T.labels T.law T.aperture hT.2.2
    refine Or.inr ⟨?_, ?_⟩
    · intro y hy
      exact (PacketSystem.rootBound_least_iff hγ hℓ hT.2.1).mp hcan y
        ((PacketSystem.rootCertificate_iff _ _ _).mp hy)
    · rw [hcan]
      exact PacketSystem.rootQuery_gap_iff.mpr hgap
  · intro h B hB ν hν
    obtain ⟨ε₀, hε₀, hu⟩ := h B hB ν hν
    refine ⟨ε₀, hε₀, ?_⟩
    intro S hS hε K hK hrestrict k π D hπ
    have hK' := (PacketSystem.rootCertificate_iff _ _ _).mp hK
    obtain hzero | ⟨hleast, hquery⟩ := hrestrict
    · exact (hκ hzero).elim
    have hcan : K = PacketSystem.rootLevel S γ :=
      (PacketSystem.rootBound_least_iff hγ (PacketSystem.ℓ_pos_of_inClass hS) hK').mpr
        (fun y hy => hleast y ((PacketSystem.rootCertificate_iff _ _ _).mpr hy))
    have hgap : PacketSystem.RootGap S γ (κ * S.t) (κ * S.t) := by
      apply PacketSystem.rootQuery_gap_iff.mp
      rwa [hcan] at hquery
    exact hu ⟨S, K, k, π, D⟩ ⟨hS, hK', hπ⟩ hε hcan hgap

end Submission.Obl.br3_critical_packet_forced_root_reduction
