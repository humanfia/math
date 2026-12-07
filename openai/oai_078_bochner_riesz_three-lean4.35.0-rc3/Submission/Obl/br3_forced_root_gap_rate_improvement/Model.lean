import Submission.Obl.br3_packet_preliminary_rate.Systems

/-!
The restricted growth predicate uses the accepted o110 packet system. The root
certificate includes the norm option; the extra gap bounds actual root tests.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

export Submission.Obl.br3_packet_preliminary_rate
  (E2 InRect apWeight rootScoreNat synth PhaseClass ClassBounds PacketSystem Aperture PacketGrowth)

namespace ClassBounds
export Submission.Obl.br3_packet_preliminary_rate.ClassBounds (Valid)
end ClassBounds

namespace PacketSystem
export Submission.Obl.br3_packet_preliminary_rate.PacketSystem
  (ℓ HP ρ0 ρt σt nt box boxCenter input pairing mass refPos InClass Admissible Compat
    EndpointLaw scoreNat RootBoundedS)

/-- The actual coefficient-root tests, with an occupied smaller-depth threshold. -/
def RootWindowBound (S : PacketSystem) (γ x y : ℝ) : Prop :=
  ∀ (k : ℕ) (q : Fin S.n → Fin k → ℝ) (U : Fin k → (E2 →ₗᵢ[ℝ] E2))
      (z w : Fin k → E2) (b a : Fin k → ℝ),
    (∀ i j, 0 ≤ q i j) → (∑ i, ∑ j, q i j) = 1 →
    (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ S.HP / 2) →
    (∀ i j, 0 < q i j → S.co i ≠ 0 ∧
      InRect (U j) (z j) (S.ε ^ b j) (S.ε ^ a j) (S.V i) ∧
      InRect (U j) (w j) (S.ε ^ b j) (S.ε ^ a j) (S.X i)) →
    (∀ i j, 0 < q i j → x ≤ b j) →
    rootScoreNat q S.co γ S.ℓ b a ≤ y * S.ℓ

/-- The occupied-width condition at depth zero is already part of admissibility. -/
theorem rootBoundedS_iff_window_zero (S : PacketSystem) (γ K : ℝ) :
    S.RootBoundedS γ K ↔ RootWindowBound S γ 0 K ∧
      (3 / 2 : ℝ) * Real.log (∑ i, ‖S.co i‖ ^ 2) ≤ K * S.ℓ := by
  constructor
  · rintro ⟨hroot, hnorm⟩
    exact ⟨fun k q U z w b a hq hprob hshape hsupp _ =>
      hroot k q U z w b a hq hprob hshape hsupp, hnorm⟩
  · rintro ⟨hroot, hnorm⟩
    refine ⟨?_, hnorm⟩
    intro k q U z w b a hq hprob hshape hsupp
    exact hroot k q U z w b a hq hprob hshape hsupp (fun _ j _ => (hshape j).1)

/-- At zero no extra restriction is imposed. At a positive parameter the
certificate is least, and actual nearly isotropic tests have the stated gap. -/
def GapCondition (S : PacketSystem) (κ γ K : ℝ) : Prop :=
  κ = 0 ∨
    (∀ y : ℝ, S.RootBoundedS γ y → K ≤ y) ∧
    RootWindowBound S γ (S.HP / 2 - κ * S.t) (K - κ * S.t)

theorem logPrecision_pos {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B) :
    0 < S.ℓ :=
  Real.log_pos ((one_lt_div hS.1).mpr hS.2.1)

theorem duration_pos {S : PacketSystem} {B : ClassBounds}
    (hB : B.Valid) (hS : S.InClass B) : 0 < S.t :=
  hB.2.1.trans_le hS.2.2.2.2.2.1

end PacketSystem

/-- Growth on the duration-normalized root-gap class of the frozen theorem. -/
def RestrictedGrowth (κ γ β : ℝ) : Prop :=
  ∀ B : ClassBounds, B.Valid → ∀ ν : ℝ, 0 < ν → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ → ∀ K : ℝ,
      S.RootBoundedS γ K → PacketSystem.GapCondition S κ γ K →
      ∀ (k : ℕ) (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture),
        S.EndpointLaw π D → S.scoreNat γ π D ≤ (K + (β + ν) * S.t) * S.ℓ

theorem restrictedGrowth_zero_iff (γ β : ℝ) :
    RestrictedGrowth 0 γ β ↔ PacketGrowth γ β := by
  constructor
  · intro h B hB ν hν
    obtain ⟨ε₀, hε₀, H⟩ := h B hB ν hν
    exact ⟨ε₀, hε₀, fun S hS hε K hK => H S hS hε K hK (Or.inl rfl)⟩
  · intro h B hB ν hν
    obtain ⟨ε₀, hε₀, H⟩ := h B hB ν hν
    exact ⟨ε₀, hε₀, fun S hS hε K hK _ => H S hS hε K hK⟩

theorem PacketGrowth.restricted {γ β : ℝ} (h : PacketGrowth γ β) (κ : ℝ) :
    RestrictedGrowth κ γ β := by
  intro B hB ν hν
  obtain ⟨ε₀, hε₀, H⟩ := h B hB ν hν
  exact ⟨ε₀, hε₀, fun S hS hε K hK _ => H S hS hε K hK⟩

theorem RestrictedGrowth.mono_rate {κ γ β β' : ℝ}
    (h : RestrictedGrowth κ γ β) (hle : β ≤ β') : RestrictedGrowth κ γ β' := by
  intro B hB ν hν
  obtain ⟨ε₀, hε₀, H⟩ := h B hB ν hν
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS hε K hK hgap k π D hπ
  apply (H S hS hε K hK hgap k π D hπ).trans
  apply mul_le_mul_of_nonneg_right _ (PacketSystem.logPrecision_pos hS).le
  nlinarith [PacketSystem.duration_pos hB hS]

end Submission.Obl.br3_forced_root_gap_rate_improvement
