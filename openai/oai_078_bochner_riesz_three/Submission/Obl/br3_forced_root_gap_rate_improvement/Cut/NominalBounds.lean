-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalBounds.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 4aa12881fed00aaddda58f2018e8681590c62b22, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalBounds.lean.
The packet model is imported from accepted o110 via aliases.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalCutLaw

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

/-- A fixed class containing all nominal localized cuts with one fixed
positive remaining-duration floor. All fields precede the systems/laws. -/
noncomputable def ClassBounds.nominalCutBounds (B : ClassBounds) (A₀ D τ : ℝ) (J : ℕ) : ClassBounds where
  a₀ := B.a₀
  a₁ := B.a₁
  A := fun k => (4 * A₀) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3
  R := max B.R (max D 100)
  M := fun k => max (B.M k) (D ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5)
  J := 4 * (B.J * 104976 + 1) + J
  Hlo := τ
  Hhi := B.Hhi
  tlo := τ

theorem ClassBounds.valid_nominalCutBounds {B : ClassBounds} (hB : B.Valid)
    {A₀ τ : ℝ} (hA₀ : 1 ≤ A₀) (hτ : 0 < τ) (hτH : τ ≤ B.Hhi) (D : ℝ) (J : ℕ) :
    ((ClassBounds.nominalCutBounds B) A₀ D τ J).Valid := by
  refine ⟨hB.1, hτ, le_rfl, hτH, hB.2.2.2.2.1.trans (le_max_left _ _), ?_,
    4 * A₀, by linarith, fun _ => le_rfl⟩
  dsimp [nominalCutBounds]
  omega

/-- The specialized fixed bounds discharge every envelope/radius/color
guard of the exact nominal class constructor. -/
theorem PacketSystem.exists_nominalLocalize_in_fixed_class {S : PacketSystem} {B : ClassBounds}
    (hB : B.Valid) (hS : S.InClass B) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (henv : ∀ k, B.A k ≤ A₀ ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3)
    (D τ : ℝ) (J : ℕ) (r bstar Cr : ℝ) (V X : E2) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (hCr : Cr ∈ Set.Icc (S.ε ^ r / 2) (1 - S.ε ^ r / 2))
    (hbHP : 2 * bstar ≤ S.HP - S.t)
    (hlam : 1 < S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) (htlo : τ ≤ S.t - r)
    {m : ℕ} (obs : Fin m → Fin S.m) (hobs : Function.Injective obs) (R : NominalRootData)
    (hroot : R.AtomsIn ((ClassBounds.nominalCutBounds B) A₀ D τ J)
      ((S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2)))
    (hc : ∀ O, nominalLocalTime (S.ε ^ r) Cr (S.c (obs O)) ∈ Set.Icc (0 : ℝ) 1)
    (hW : ∀ O, ‖nominalLocalVelocity (S.ε ^ bstar) V (S.W (obs O))‖ ≤ max B.R (max D 100))
    (hY : ∀ O, ‖nominalLocalPosition (S.ε ^ bstar) (S.ε ^ r) Cr V X
      (S.c (obs O)) (S.Y (obs O))‖ ≤ max B.R (max D 100)) :
    ∃ g : Fin m → Fin (4 * (B.J * 104976 + 1)),
      ((PacketSystem.nominalLocalize S) r bstar Cr V X obs R (fun O => (g O).val)).InClass
        ((ClassBounds.nominalCutBounds B) A₀ D τ J) := by
  exact PacketSystem.exists_nominalLocalize_inClass S (B' := (ClassBounds.nominalCutBounds B) A₀ D τ J)
    hB hS hA₀ henv (fun _ => le_rfl) le_rfl le_rfl
    (by dsimp [ClassBounds.nominalCutBounds]; omega) (le_max_left _ _)
    (fun _ => le_max_left _ _) r bstar Cr V X hr hb hCr hbHP hlam
    (by change τ ≤ _; linarith only [htlo, hbHP])
    (by change _ ≤ B.Hhi; linarith only [hS.2.2.2.2.1, hr, hb]) htlo
    obs hobs R hroot hc hW hY

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
