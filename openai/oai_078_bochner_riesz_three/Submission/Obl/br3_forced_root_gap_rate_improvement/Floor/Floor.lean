/-
Adapted from this LOT tree, obligation o060, session x0568, branch x0568 at
c3daf35, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Direct/Floor.lean.
Only the namespace and the module paths were changed.
-/
import Submission.Obl.br3_packet_preliminary_rate.Main
import Submission.Lib.BR3Transport

/-!
Physical output-floor restriction for the accepted packet model. The
preliminary estimate already supplies the site count and the low-mass
score bound. A stronger floor gives a fixed strict gap, so a nearly
saturating law keeps at least half its probability above the floor.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Floor

open scoped BigOperators Classical
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Lib.BR3PacketScore

/-- The physical coefficient-energy floor has a strict score gap. The
aperture alphabet and all observation populations are arbitrary. -/
theorem low_mass_score_gap {S : PacketSystem} {B : ClassBounds}
    (hB : B.Valid) (hS : S.InClass B) {γ K A₀ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hK : S.RootBoundedS γ K)
    (hA₀ : 4 * B.Hhi + 4 ≤ A₀)
    (hℓ : (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) ≤ S.ℓ)
    {k : ℕ} (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
    (hp : S.EndpointLaw p D)
    (hlow : ∀ O j, 0 < p O j →
      S.mass O ≤ S.ε ^ A₀ * (∑ i, ‖S.co i‖ ^ 2)) :
    S.scoreNat γ p D ≤ K * S.ℓ - 3 * S.ℓ := by
  obtain ⟨O, _, hO⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun O _ => Finset.sum_nonneg fun j _ => hp.1 O j)).mp
      (show 0 < ∑ O, ∑ j, p O j by rw [hp.2.1]; norm_num)
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hp.1 O j)).mp hO
  have hE : 0 < ∑ i, ‖S.co i‖ ^ 2 :=
    PacketSystem.energy_pos_of_mass_pos (hp.2.2 O j hj).2.2
  have hm : 0 < S.m := lt_of_le_of_lt (Nat.zero_le O.val) O.isLt
  have hell := PacketSystem.ell_pos hS
  have hweight : ∀ O j, 0 < p O j → apWeight γ (D j).b (D j).a ≤ S.HP - S.t := by
    intro O j hOj
    have hshape := (hp.2.2 O j hOj).1
    exact (PacketSystem.apWeight_le hγ0 hγ1 hshape.1 hshape.2.1).trans
      (by linarith [hshape.2.2])
  have hcrude := frozenScore_le_of_mass_bound p hp.1 hp.2.1 S.mass
    (fun j => apWeight γ (D j).b (D j).a) S.ℓ hell.le
    (mul_pos (Real.rpow_pos_of_pos hS.1 _) hE)
    (fun O j hOj => ⟨(hp.2.2 O j hOj).2.2, hlow O j hOj⟩) hweight
  rw [← S.scoreNat_eq_frozenScore γ p D] at hcrude
  simp only [Fintype.card_fin] at hcrude
  have hold := PacketSystem.low_condition hB hS hm hE hK.2 hℓ
  have hlog (u : ℝ) : Real.log (S.ε ^ u * (∑ i, ‖S.co i‖ ^ 2)) =
      -(u * S.ℓ) + Real.log (∑ i, ‖S.co i‖ ^ 2) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hS.1 _).ne' hE.ne',
      Real.log_rpow hS.1, PacketSystem.log_eps_eq hS]
    ring
  rw [hlog A₀] at hcrude
  rw [hlog (4 * B.Hhi + 2)] at hold
  have hdiff := mul_nonneg (sub_nonneg.mpr hA₀) hell.le
  nlinarith

/-- Restrict a nearly saturating physical law to its above-floor event.
The conditional table retains the same sites, apertures and physical input.
The displayed error budget controls both its probability and its deficit. -/
theorem restrict_to_mass_floor {S : PacketSystem} {B : ClassBounds}
    (hB : B.Valid) (hS : S.InClass B) {γ β K A₀ Δ err : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 ≤ β)
    (hK : S.RootBoundedS γ K) (hA₀ : 4 * B.Hhi + 4 ≤ A₀)
    (hℓ : (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) ≤ S.ℓ)
    (hΔ : 0 ≤ Δ) (herr : 0 ≤ err)
    (hbudget : Δ + err + (3 / 2 : ℝ) * Real.log 2 ≤
      ((β * S.t + 3) / 2) * S.ℓ)
    {k : ℕ} (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture)
    (hp : S.EndpointLaw p D)
    (hsaturated : (K + β * S.t) * S.ℓ - Δ ≤ S.scoreNat γ p D)
    (hupper : ∀ q : Fin S.m → Fin k → ℝ, S.EndpointLaw q D →
      S.scoreNat γ q D ≤ (K + β * S.t) * S.ℓ + err) :
    let tag : Fin S.m → Fin k → Bool := fun O _ =>
      decide (S.ε ^ A₀ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O)
    let P := tagMass p tag true
    let q := tagTable p tag true
    1 / 2 ≤ P ∧ S.EndpointLaw q D ∧
      (∀ O j, 0 < q O j → S.ε ^ A₀ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) ∧
      (K + β * S.t) * S.ℓ - 2 * (Δ + err + (3 / 2 : ℝ) * Real.log 2) ≤
        S.scoreNat γ q D := by
  dsimp only
  let tag : Fin S.m → Fin k → Bool := fun O _ =>
    decide (S.ε ^ A₀ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O)
  let P₀ := tagMass p tag false
  let P₁ := tagMass p tag true
  let q₀ := tagTable p tag false
  let q₁ := tagTable p tag true
  let L := (K + β * S.t) * S.ℓ
  let cost := (3 / 2 : ℝ) * Real.log 2
  let budget := Δ + err + cost
  have hP₀ : 0 ≤ P₀ := tagMass_nonneg hp.1 false
  have hP₁ : 0 ≤ P₁ := tagMass_nonneg hp.1 true
  have hsum : P₁ + P₀ = 1 := by
    simpa only [Fintype.sum_bool] using
      (sum_tagMass (p := p) (B := tag)).trans hp.2.1
  have hell := PacketSystem.ell_pos hS
  have ht := PacketSystem.t_nonneg hB hS
  have htime : 0 ≤ β * S.t * S.ℓ := mul_nonneg (mul_nonneg hβ ht) hell.le
  have hlow : P₀ * S.scoreNat γ q₀ D ≤ P₀ * (L - (β * S.t + 3) * S.ℓ) := by
    rcases hP₀.eq_or_lt with hz | hpos
    · rw [← hz]; simp
    have hq₀ := PacketSystem.endpointLaw_tagTable hp tag hpos
    have hfloor : ∀ O j, 0 < q₀ O j →
        S.mass O ≤ S.ε ^ A₀ * (∑ i, ‖S.co i‖ ^ 2) := by
      intro O j hOj
      have htag := (tagTable_pos' hp.1 hOj).1
      have hnot : ¬ S.ε ^ A₀ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O := by
        simpa only [tag, decide_eq_false_iff_not] using htag
      exact (lt_of_not_ge hnot).le
    have hlo := low_mass_score_gap hB hS hγ0 hγ1 hK hA₀ hℓ q₀ D hq₀ hfloor
    have hlo' : S.scoreNat γ q₀ D ≤ L - (β * S.t + 3) * S.ℓ := by
      dsimp [L]
      nlinarith only [hlo]
    exact mul_le_mul_of_nonneg_left hlo' hP₀
  have hhigh : P₁ * S.scoreNat γ q₁ D ≤ P₁ * (L + err) := by
    rcases hP₁.eq_or_lt with hz | hpos
    · rw [← hz]; simp
    exact mul_le_mul_of_nonneg_left
      (hupper q₁ (PacketSystem.endpointLaw_tagTable hp tag hpos)) hP₁
  have hbridge (q : Fin S.m → Fin k → ℝ) (hq : ∀ O j, 0 ≤ q O j) :
      packetScoreNat q S.mass (fun j => apWeight γ (D j).b (D j).a) S.ℓ =
        S.scoreNat γ q D := by
    rw [S.scoreNat_eq_frozenScore, frozenScore_eq_packetScoreNat q hq]
  have hsplit : S.scoreNat γ p D ≤ cost +
      P₁ * S.scoreNat γ q₁ D + P₀ * S.scoreNat γ q₀ D := by
    have h := packetScoreNat_le_tag_split (B := tag) hp.1 hp.2.1
      S.mass (fun j => apWeight γ (D j).b (D j).a) S.ℓ
    have htagcost := tagEntropy_le_log_card (B := tag) hp.1 hp.2.1
    norm_num only [Fintype.card_bool, Nat.cast_ofNat] at htagcost
    rw [hbridge p hp.1, Fintype.sum_bool,
      hbridge q₁ (tagTable_nonneg' hp.1 tag true),
      hbridge q₀ (tagTable_nonneg' hp.1 tag false)] at h
    change S.scoreNat γ p D ≤ (3 / 2 : ℝ) * tagEntropy p tag +
      (P₁ * S.scoreNat γ q₁ D + P₀ * S.scoreNat γ q₀ D) at h
    dsimp [cost]
    linarith only [h, htagcost]
  have hs : L - Δ ≤ S.scoreNat γ p D := hsaturated
  have hidentity : P₁ * L + P₀ * L = L := by rw [← add_mul, hsum, one_mul]
  have hlowprob : (β * S.t + 3) * S.ℓ * P₀ ≤ budget := by
    have hP₁err : P₁ * err ≤ err := by nlinarith
    dsimp only [budget]
    nlinarith only [hs, hsplit, hlow, hhigh, hidentity, hP₁err]
  have hhalf : 1 / 2 ≤ P₁ := by
    change budget ≤ ((β * S.t + 3) / 2) * S.ℓ at hbudget
    have hgap : 0 < (β * S.t + 3) * S.ℓ :=
      mul_pos (by nlinarith [mul_nonneg hβ ht]) hell
    nlinarith
  have hPpos : 0 < P₁ := by linarith
  have hq₁ := PacketSystem.endpointLaw_tagTable hp tag hPpos
  refine ⟨hhalf, hq₁, ?_, ?_⟩
  · intro O j hOj
    have htag := (tagTable_pos' hp.1 hOj).1
    simpa only [tag, decide_eq_true_eq] using htag
  · change L - 2 * budget ≤ S.scoreNat γ q₁ D
    have hbudget0 : 0 ≤ budget := by
      dsimp [budget, cost]
      positivity
    by_cases hlarge : L ≤ S.scoreNat γ q₁ D
    · linarith
    have hdef : 0 ≤ L - S.scoreNat γ q₁ D := by linarith
    have hdefhalf := mul_nonneg (sub_nonneg.mpr hhalf) hdef
    have hlow' : P₀ * S.scoreNat γ q₀ D ≤ P₀ * L := by
      have hnonneg := mul_nonneg
        (mul_nonneg (by nlinarith [mul_nonneg hβ ht] : 0 ≤ β * S.t + 3) hell.le) hP₀
      nlinarith
    dsimp only [budget]
    nlinarith only [hs, hsplit, hlow', hidentity, hdefhalf, herr]

/-- A valid growth rate supplies a uniform physical floor restriction at
every sufficiently fine precision. The new law loses at most six times
the normalized input deficit and keeps at least half the current mass. -/
theorem exists_mass_floor_restriction {γ β : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 ≤ β) (hG : PacketGrowth γ β)
    (B : ClassBounds) (hB : B.Valid) {A₀ δ : ℝ}
    (hA₀ : 4 * B.Hhi + 4 ≤ A₀) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < e₀ →
      ∀ K : ℝ, S.RootBoundedS γ K →
      ∀ (k : ℕ) (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture),
      S.EndpointLaw p D →
      (K + β * S.t) * S.ℓ - δ * S.ℓ ≤ S.scoreNat γ p D →
      let tag : Fin S.m → Fin k → Bool := fun O _ =>
        decide (S.ε ^ A₀ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O)
      let P := tagMass p tag true
      let q := tagTable p tag true
      1 / 2 ≤ P ∧ S.EndpointLaw q D ∧
        (∀ O j, 0 < q O j → S.ε ^ A₀ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) ∧
        (K + β * S.t) * S.ℓ - 6 * δ * S.ℓ ≤ S.scoreNat γ q D := by
  have hH : 0 < B.Hhi := hB.2.1.trans_le (hB.2.2.1.trans hB.2.2.2.1)
  let ν := δ / (B.Hhi + 1)
  have hν : 0 < ν := by dsimp [ν]; positivity
  obtain ⟨e₁, he₁, hupper⟩ := hG B hB ν hν
  obtain ⟨e₂, he₂, hcost⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := (3 / 2 : ℝ) * Real.log 2) hδ
  obtain ⟨e₃, he₃, hcount⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4))
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃), ?_⟩
  intro S hS he K hK k p D hp hsat
  have he₁' : S.ε < e₁ := he.trans_le (min_le_left _ _)
  have he₂' : S.ε < min e₂ 1 :=
    lt_min (he.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hS.2.1
  have he₃' : S.ε < min e₃ 1 :=
    lt_min (he.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hS.2.1
  have hell := PacketSystem.ell_pos hS
  have ht := PacketSystem.t_nonneg hB hS
  have hℓ : (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) ≤ S.ℓ := by
    exact ((div_lt_iff₀ hell).mp (hcount S.ε hS.1 he₃')).le.trans (by ring_nf; rfl)
  have hcost' : (3 / 2 : ℝ) * Real.log 2 ≤ δ * S.ℓ :=
    ((div_lt_iff₀ hell).mp (hcost S.ε hS.1 he₂')).le
  have hνt : ν * S.t ≤ δ := by
    calc
      _ ≤ ν * (B.Hhi + 1) := mul_le_mul_of_nonneg_left
        (hS.2.2.2.2.2.2.1.trans (hS.2.2.2.2.1.trans (by linarith))) hν.le
      _ = δ := div_mul_cancel₀ δ (by linarith : B.Hhi + 1 ≠ 0)
  have herr : 0 ≤ ν * S.t * S.ℓ := mul_nonneg (mul_nonneg hν.le ht) hell.le
  have herrle : ν * S.t * S.ℓ ≤ δ * S.ℓ := mul_le_mul_of_nonneg_right hνt hell.le
  have hbudget : δ * S.ℓ + ν * S.t * S.ℓ + (3 / 2 : ℝ) * Real.log 2 ≤
      ((β * S.t + 3) / 2) * S.ℓ := by
    have hδell : δ * S.ℓ ≤ (1 / 4 : ℝ) * S.ℓ :=
      mul_le_mul_of_nonneg_right hδsmall hell.le
    have htime := mul_nonneg (mul_nonneg hβ ht) hell.le
    nlinarith only [hδell, herrle, hcost', htime, hell]
  have hrestrict := restrict_to_mass_floor hB hS hγ0 hγ1 hβ hK hA₀ hℓ
    (mul_nonneg hδ.le hell.le) herr hbudget p D hp hsat (fun q hq => by
      have h := hupper S hS he₁' K hK k q D hq
      convert h using 1 <;> ring)
  dsimp only at hrestrict ⊢
  refine ⟨hrestrict.1, hrestrict.2.1, hrestrict.2.2.1, ?_⟩
  have hscore := hrestrict.2.2.2
  linarith

/-- The same restriction in duration-normalized score units. Its accuracy
is chosen before the class bounds, as required for saturation arrays whose
Planck-depth bounds may grow between rows. -/
theorem exists_duration_normalized_floor_restriction {γ β δ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hG : PacketGrowth γ β)
    (hδ : 0 < δ) (hδsmall : δ ≤ β / 6)
    (B : ClassBounds) (hB : B.Valid) {A₀ : ℝ} (hA₀ : 4 * B.Hhi + 4 ≤ A₀) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < e₀ →
      ∀ K : ℝ, S.RootBoundedS γ K →
      ∀ (k : ℕ) (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture),
      S.EndpointLaw p D →
      (K + β * S.t) * S.ℓ - δ * S.t * S.ℓ ≤ S.scoreNat γ p D →
      let tag : Fin S.m → Fin k → Bool := fun O _ =>
        decide (S.ε ^ A₀ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O)
      let P := tagMass p tag true
      let q := tagTable p tag true
      1 / 2 ≤ P ∧ S.EndpointLaw q D ∧
        (∀ O j, 0 < q O j → S.ε ^ A₀ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) ∧
        (K + β * S.t) * S.ℓ - 6 * δ * S.t * S.ℓ ≤ S.scoreNat γ q D := by
  have hβ : 0 ≤ β := by linarith
  obtain ⟨e₁, he₁, hupper⟩ := hG B hB δ hδ
  obtain ⟨e₂, he₂, hcost⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := (3 / 2 : ℝ) * Real.log 2) (mul_pos hδ hB.2.1)
  obtain ⟨e₃, he₃, hcount⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4))
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃), ?_⟩
  intro S hS he K hK k p D hp hsat
  have he₁' : S.ε < e₁ := he.trans_le (min_le_left _ _)
  have he₂' : S.ε < min e₂ 1 :=
    lt_min (he.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hS.2.1
  have he₃' : S.ε < min e₃ 1 :=
    lt_min (he.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hS.2.1
  have hell := PacketSystem.ell_pos hS
  have ht := PacketSystem.t_nonneg hB hS
  have hℓ : (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) ≤ S.ℓ := by
    simpa only [one_mul] using ((div_lt_iff₀ hell).mp (hcount S.ε hS.1 he₃')).le
  have hcost' : (3 / 2 : ℝ) * Real.log 2 ≤ δ * S.t * S.ℓ := by
    have h := (div_lt_iff₀ hell).mp (hcost S.ε hS.1 he₂')
    have hlo := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS.2.2.2.2.2.1 hδ.le) hell.le
    exact h.le.trans hlo
  have herror : 0 ≤ δ * S.t * S.ℓ := mul_nonneg (mul_nonneg hδ.le ht) hell.le
  have hbudget : δ * S.t * S.ℓ + δ * S.t * S.ℓ + (3 / 2 : ℝ) * Real.log 2 ≤
      ((β * S.t + 3) / 2) * S.ℓ := by
    have hrate : 3 * δ ≤ β / 2 := by linarith
    have h := mul_le_mul_of_nonneg_right hrate (mul_nonneg ht hell.le)
    nlinarith only [h, hcost', hell]
  have hrestrict := restrict_to_mass_floor hB hS hγ0 hγ1 hβ hK hA₀ hℓ
    herror herror hbudget p D hp hsat (fun q hq => by
      have h := hupper S hS he₁' K hK k q D hq
      convert h using 1 <;> ring)
  dsimp only at hrestrict ⊢
  refine ⟨hrestrict.1, hrestrict.2.1, hrestrict.2.2.1, ?_⟩
  have hscore := hrestrict.2.2.2
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.Floor
