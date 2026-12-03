/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Reclock.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/Reclock.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Saturation

/-!
Changing the precision from `e` to `e ^ d` divides all depths by `d`.
The actual atoms, output tests, time boxes, and scores are preserved.
This is a change of units, before any physical localization is performed.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators

namespace PacketSystem

/-- Express the same physical system in depth units `d` times as large. -/
noncomputable abbrev reclock (S : PacketSystem) (d : ℝ) : PacketSystem :=
  { S with ε := S.ε ^ d, t := S.t / d }

theorem ℓ_reclock (S : PacketSystem) {d : ℝ} (he : 0 < S.ε) :
    ((PacketSystem.reclock S) d).ℓ = d * S.ℓ := by
  simp only [ℓ, one_div, Real.log_inv, Real.log_rpow he]
  ring

theorem HP_reclock (S : PacketSystem) {d : ℝ} (he : 0 < S.ε) :
    ((PacketSystem.reclock S) d).HP = S.HP / d := by
  rw [HP, ℓ_reclock S he]
  dsimp only [reclock, HP]
  ring

theorem depth_reclock (S : PacketSystem) {d : ℝ} (he : 0 < S.ε)
    (hd : d ≠ 0) (a : ℝ) :
    ((PacketSystem.reclock S) d).ε ^ (a / d) = S.ε ^ a := by
  dsimp only [reclock]
  rw [← Real.rpow_mul he.le]
  congr 1
  field_simp

theorem ρ0_reclock (S : PacketSystem) (d : ℝ) :
    ((PacketSystem.reclock S) d).ρ0 = S.ρ0 := rfl

theorem ρt_reclock (S : PacketSystem) {d : ℝ} (he : 0 < S.ε)
    (hd : d ≠ 0) : ((PacketSystem.reclock S) d).ρt = S.ρt := by
  dsimp only [ρt, reclock]
  rw [← Real.rpow_mul he.le]
  congr 2
  field_simp

theorem σt_reclock (S : PacketSystem) {d : ℝ} (he : 0 < S.ε)
    (hd : d ≠ 0) : ((PacketSystem.reclock S) d).σt = S.σt := by
  dsimp only [σt, reclock]
  rw [← Real.rpow_mul he.le]
  congr 2
  field_simp

theorem nt_reclock (S : PacketSystem) {d : ℝ} (he : 0 < S.ε)
    (hd : d ≠ 0) : ((PacketSystem.reclock S) d).nt = S.nt := by
  unfold nt
  congr 1
  dsimp only [reclock]
  rw [Real.logb, Real.logb]
  simp only [one_div, Real.log_inv, Real.log_rpow he]
  field_simp

theorem box_reclock (S : PacketSystem) {d : ℝ} (he : 0 < S.ε)
    (hd : d ≠ 0) (x : ℝ) : ((PacketSystem.reclock S) d).box x = S.box x := by
  simp only [box, nt_reclock S he hd]

theorem boxCenter_reclock (S : PacketSystem) {d : ℝ} (he : 0 < S.ε)
    (hd : d ≠ 0) (k : ℤ) : ((PacketSystem.reclock S) d).boxCenter k = S.boxCenter k := by
  simp only [boxCenter, nt_reclock S he hd]

theorem refPos_reclock (S : PacketSystem) {d : ℝ} (he : 0 < S.ε)
    (hd : d ≠ 0) (O : Fin S.m) : ((PacketSystem.reclock S) d).refPos O = S.refPos O := by
  simp only [refPos, box_reclock S he hd, boxCenter_reclock S he hd]

theorem input_reclock (S : PacketSystem) (d : ℝ) :
    ((PacketSystem.reclock S) d).input = S.input := rfl

theorem pairing_reclock (S : PacketSystem) {d : ℝ} (he : 0 < S.ε)
    (hd : d ≠ 0) (O : Fin S.m) (f : E2 → ℂ) :
    ((PacketSystem.reclock S) d).pairing O f = S.pairing O f := by
  simp only [pairing, ρt_reclock S he hd]

theorem mass_reclock (S : PacketSystem) {d : ℝ} (he : 0 < S.ε)
    (hd : d ≠ 0) (O : Fin S.m) : ((PacketSystem.reclock S) d).mass O = S.mass O := by
  simp only [mass, input_reclock, pairing_reclock S he hd]

end PacketSystem

namespace Aperture

/-- The aperture expressed in the new depth units. -/
noncomputable abbrev reclock (D : Aperture) (d : ℝ) : Aperture :=
  { D with b := D.b / d, a := D.a / d }

end Aperture

namespace PacketSystem

theorem admissible_reclock_iff (S : PacketSystem) {d : ℝ}
    (he : 0 < S.ε) (hd : 0 < d) (D : Aperture) :
    ((PacketSystem.reclock S) d).Admissible ((Aperture.reclock D) d) ↔ S.Admissible D := by
  simp only [Admissible]
  rw [HP_reclock S he]
  rw [show (S.HP / d - S.t / d) / 2 = ((S.HP - S.t) / 2) / d by ring]
  rw [le_div_iff₀ hd]
  simp only [zero_mul, div_le_div_iff_of_pos_right hd]

theorem compat_reclock_iff (S : PacketSystem) {d : ℝ}
    (he : 0 < S.ε) (hd : 0 < d) (O : Fin S.m) (D : Aperture) :
    ((PacketSystem.reclock S) d).Compat O ((Aperture.reclock D) d) ↔ S.Compat O D := by
  have hb := (PacketSystem.depth_reclock S) he hd.ne' D.b
  have ha := (PacketSystem.depth_reclock S) he hd.ne' D.a
  have hbt := (PacketSystem.depth_reclock S) he hd.ne' (D.b + S.t)
  have hat := (PacketSystem.depth_reclock S) he hd.ne' (D.a + S.t)
  simp only [Compat, Aperture.reclock, box_reclock S he hd.ne',
    refPos_reclock S he hd.ne']
  dsimp only [reclock] at hb ha hbt hat ⊢
  rw [← add_div, ← add_div, hb, ha, hbt, hat]

theorem endpointLaw_reclock_iff (S : PacketSystem) {d : ℝ}
    (he : 0 < S.ε) (hd : 0 < d) {k : ℕ}
    (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) :
    ((PacketSystem.reclock S) d).EndpointLaw π (fun j => (Aperture.reclock (D j)) d) ↔ S.EndpointLaw π D := by
  simp only [EndpointLaw, admissible_reclock_iff S he hd,
    compat_reclock_iff S he hd, mass_reclock S he hd.ne']

theorem scoreNat_reclock (S : PacketSystem) {d : ℝ}
    (he : 0 < S.ε) (hd : 0 < d) (γ : ℝ) {k : ℕ}
    (π : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) :
    ((PacketSystem.reclock S) d).scoreNat γ π (fun j => (Aperture.reclock (D j)) d) = S.scoreNat γ π D := by
  unfold scoreNat
  simp only [mass_reclock S he hd.ne', ℓ_reclock S he, apWeight, Aperture.reclock]
  have hw (j : Fin k) :
      (1 + γ) * ((D j).b / d) + (1 - γ) * ((D j).a / d) =
        ((1 + γ) * (D j).b + (1 - γ) * (D j).a) / d := by ring
  simp_rw [hw, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  field_simp

/-- A coefficient root upper bound changes by the inverse depth factor.
Every stochastic root test in the new units is included. -/
theorem rootBoundedS_reclock (S : PacketSystem) {d γ K : ℝ}
    (he : 0 < S.ε) (hd : 0 < d) (hK : S.RootBoundedS γ K) :
    ((PacketSystem.reclock S) d).RootBoundedS γ (K / d) := by
  have hcancel : (K / d) * ((PacketSystem.reclock S) d).ℓ = K * S.ℓ := by
    rw [ℓ_reclock S he]
    field_simp
  constructor
  · intro k q U z w b a hq hsum hba hsupp
    let b₀ : Fin k → ℝ := fun j => d * b j
    let a₀ : Fin k → ℝ := fun j => d * a j
    have hpower (x : ℝ) : S.ε ^ (d * x) = ((PacketSystem.reclock S) d).ε ^ x := by
      simpa only [reclock] using Real.rpow_mul he.le d x
    have hba₀ (j : Fin k) : 0 ≤ b₀ j ∧ b₀ j ≤ a₀ j ∧ a₀ j ≤ S.HP / 2 := by
      obtain ⟨hb, hba, ha⟩ := hba j
      rw [HP_reclock S he] at ha
      dsimp only [b₀, a₀]
      refine ⟨mul_nonneg hd.le hb, mul_le_mul_of_nonneg_left hba hd.le, ?_⟩
      have h := (le_div_iff₀ hd).mp
        (show a j ≤ (S.HP / 2) / d by convert ha using 1 <;> ring)
      nlinarith
    have hsupp₀ (i : Fin S.n) (j : Fin k) (hij : 0 < q i j) :
        S.co i ≠ 0 ∧ InRect (U j) (z j) (S.ε ^ b₀ j) (S.ε ^ a₀ j) (S.V i) ∧
          InRect (U j) (w j) (S.ε ^ b₀ j) (S.ε ^ a₀ j) (S.X i) := by
      simpa only [b₀, a₀, hpower] using hsupp i j hij
    have hbound := hK.1 k q U z w b₀ a₀ hq hsum hba₀ hsupp₀
    have hscore : rootScoreNat q S.co γ S.ℓ b₀ a₀ =
        rootScoreNat q ((PacketSystem.reclock S) d).co γ ((PacketSystem.reclock S) d).ℓ b a := by
      rw [ℓ_reclock S he]
      change rootScoreNat q S.co γ S.ℓ b₀ a₀ = rootScoreNat q S.co γ (d * S.ℓ) b a
      simp only [rootScoreNat, apWeight]
      have hw (j : Fin k) : (1 + γ) * b₀ j + (1 - γ) * a₀ j =
          d * ((1 + γ) * b j + (1 - γ) * a j) := by
        dsimp only [b₀, a₀]
        ring
      simp_rw [hw]
      have hsumweight : (∑ i, ∑ j, q i j *
          (d * ((1 + γ) * b j + (1 - γ) * a j))) =
          d * (∑ i, ∑ j, q i j * ((1 + γ) * b j + (1 - γ) * a j)) := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hsumweight]
      ring
    rw [hscore] at hbound
    rwa [hcancel]
  · rw [hcancel]
    exact hK.2

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
