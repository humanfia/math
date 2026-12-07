import Submission.Obl.br3_gevrey_unit_population_moment.Packet.Systems

-- Adapted from this tree's obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- branch x0229, commit 6748492, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Growth.lean
-- (session x0229). Only the namespace and the module paths were changed.

/-!
# The growth rate as an infimum

`PacketGrowth γ β` is monotone in `β` and closed under limits from above.  Hence, if
the preliminary rate `1` is valid (paper, Proposition 9.6) and every valid rate above
`γ/2` can be improved (the contradiction argument of Sections 10-11, with the
saturating systems supplied by the failure of every smaller rate), then the rate `γ/2`
is valid.  This replaces the supremum `β_q` of the paper by the infimum of the valid
rates; the two arguments are the same.
-/

namespace Submission.Obl.br3_gevrey_unit_population_moment

open scoped BigOperators

namespace PacketSystem

variable {S : PacketSystem} {B : ClassBounds}

theorem t_pos_of_inClass (hB : B.Valid) (hS : S.InClass B) : 0 < S.t :=
  lt_of_lt_of_le hB.2.1 hS.2.2.2.2.2.1

theorem ℓ_pos_of_inClass (hS : S.InClass B) : 0 < S.ℓ := by
  have h0 := hS.1
  have h1 := hS.2.1
  unfold ℓ
  apply Real.log_pos
  rw [lt_div_iff₀ h0]
  linarith

end PacketSystem

/-- Monotonicity of the valid rates. -/
theorem PacketGrowth.mono {γ β β' : ℝ} (h : PacketGrowth γ β) (hle : β ≤ β') :
    PacketGrowth γ β' := by
  intro B hB ν hν
  obtain ⟨ε₀, hε₀, H⟩ := h B hB ν hν
  refine ⟨ε₀, hε₀, fun S hS hε K hK k π D hπ => ?_⟩
  have h1 := H S hS hε K hK k π D hπ
  have ht := PacketSystem.t_pos_of_inClass hB hS
  have hℓ := PacketSystem.ℓ_pos_of_inClass hS
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_right _ hℓ.le
  nlinarith

/-- A rate is valid if every larger rate is. -/
theorem PacketGrowth.of_forall_gt {γ β : ℝ} (h : ∀ β', β < β' → PacketGrowth γ β') :
    PacketGrowth γ β := by
  intro B hB ν hν
  obtain ⟨ε₀, hε₀, H⟩ := h (β + ν / 2) (by linarith) B hB (ν / 2) (by linarith)
  refine ⟨ε₀, hε₀, fun S hS hε K hK k π D hπ => ?_⟩
  have h1 := H S hS hε K hK k π D hπ
  have : β + ν / 2 + ν / 2 = β + ν := by ring
  rwa [this] at h1

/-- **The infimum argument.**  The preliminary rate and the improvement of every valid
rate above `γ/2` give the rate `γ/2`. -/
theorem packetGrowth_half_of_improvement {γ : ℝ} (hγ : γ < 2) (h1 : PacketGrowth γ 1)
    (himp : ∀ β, γ / 2 < β → PacketGrowth γ β → ∃ Δ, 0 < Δ ∧ PacketGrowth γ (β - Δ)) :
    PacketGrowth γ (γ / 2) := by
  set T : Set ℝ := {β : ℝ | γ / 2 ≤ β ∧ PacketGrowth γ β} with hT
  have hne : (1 : ℝ) ∈ T := ⟨by linarith, h1⟩
  have hbdd : BddBelow T := ⟨γ / 2, fun β hβ => hβ.1⟩
  set β₀ := sInf T with hβ₀def
  have hβ₀ : γ / 2 ≤ β₀ := le_csInf ⟨1, hne⟩ (fun β hβ => hβ.1)
  have hgrow : PacketGrowth γ β₀ := by
    apply PacketGrowth.of_forall_gt
    intro β' hβ'
    obtain ⟨β'', hβ''T, hβ''lt⟩ := exists_lt_of_csInf_lt ⟨1, hne⟩ hβ'
    exact hβ''T.2.mono hβ''lt.le
  rcases hβ₀.eq_or_lt with heq | hlt
  · rw [heq]
    exact hgrow
  · obtain ⟨Δ, hΔ, hgΔ⟩ := himp β₀ hlt hgrow
    have hmem : max (β₀ - Δ) (γ / 2) ∈ T := ⟨le_max_right _ _, hgΔ.mono (le_max_left _ _)⟩
    have hle := csInf_le hbdd hmem
    have hlt' : max (β₀ - Δ) (γ / 2) < β₀ := max_lt (by linarith) hlt
    linarith

/-- Proposition 9.6: the preliminary growth rate `1`. -/
def PrelimGrowth : Prop := ∀ γ : ℝ, 0 < γ → γ < 1 → PacketGrowth γ 1

/-- Sections 10-11: every valid rate above `γ/2` can be improved.  (Under the frozen
positive-transport hypothesis; see `Main.lean`.) -/
def GrowthImprovement : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ β, γ / 2 < β → PacketGrowth γ β →
    ∃ Δ, 0 < Δ ∧ PacketGrowth γ (β - Δ)

/-- The packet growth theorem (paper, Theorem 9.1) from its two halves. -/
theorem packetGrowth_half (hpre : PrelimGrowth) (himp : GrowthImprovement) :
    ∀ γ : ℝ, 0 < γ → γ < 1 → PacketGrowth γ (γ / 2) := fun γ hγ hγ1 =>
  packetGrowth_half_of_improvement (by linarith) (hpre γ hγ hγ1) (himp γ hγ hγ1)

end Submission.Obl.br3_gevrey_unit_population_moment
