import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedCount
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CurrentIsotropic

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

open scoped BigOperators

/-- The explicit scalar losses of the actual prepared composition. -/
def PreparedErrors (B' : ClassBounds) (C ξ err ell : ℝ) (q : ℕ) : Prop :=
  ξ + (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) / ell ≤ err ∧
  GeometricCutFamily.CurrentWinnerData.scoreCost q / ell ≤ err ∧
  (2 * ξ * ell + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
    (3 / 2 : ℝ) * Real.log q) / ell ≤ err ∧
  (1 / 2 : ℝ) * Real.log (18 ^ 4 * (B'.J : ℝ)) / ell ≤ err ∧
  ((3 / 2 : ℝ) * ξ * ell + 3 * Real.log C + (3 / 2 : ℝ) * Real.log q) / ell ≤ err ∧
  2 * ξ ≤ err

/-- A single precision threshold absorbs the actual (mass,cap,a,b)
menu, before all physical systems, localizers, shifted grids and laws. -/
theorem uniform_prepared_errors (B' : ClassBounds) (hB' : B'.Valid)
    (C Q : ℝ) (hC : 0 < C) (hQ : 0 ≤ Q) (nm ng : ℕ)
    (hnm : 0 < nm) (hng : 0 < ng) {ξ err : ℝ} (herr : 0 < err)
    (hξ : ξ ≤ err / 100) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ e : ℝ, 0 < e → e < min ε₀ 1 →
      PreparedErrors B' C ξ err (Real.log (1 / e))
        (Fintype.card (FiniteCut.PreparedTag nm ng ⌊max C 1 * e ^ (-(Q * B'.Hhi))⌋₊)) := by
  classical
  let loss : Fin 5 → ℝ := ![
    (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4),
    (3 / 2 : ℝ) * Real.log 16 + (1 / 2 : ℝ) * (Real.log 102487 + Real.log 16),
    3 * Real.log C + (1 / 2 : ℝ) * Real.log 4,
    (1 / 2 : ℝ) * Real.log (18 ^ 4 * (B'.J : ℝ)),
    3 * Real.log C]
  let L := (∑ i : Fin 5, |loss i|) + 1
  have hloss (i : Fin 5) : loss i ≤ L := by
    have hh := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => abs_nonneg (loss j)) (Finset.mem_univ i)
    dsimp only [L]
    linarith [le_abs_self (loss i)]
  obtain ⟨εC, hεC, hconst⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := L) (show 0 < err / 100 by positivity)
  obtain ⟨εQ, hεQ, htags⟩ := uniform_prepared_tag_precision B' hB' C Q hC hQ nm ng hnm hng
    (show 0 < err / 100 by positivity)
  refine ⟨min εC εQ, lt_min hεC hεQ, ?_⟩
  intro e he heps
  have heC : e < min εC 1 := lt_min
    ((heps.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
    (heps.trans_le (min_le_right _ _))
  have heQ : e < min εQ 1 := lt_min
    ((heps.trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
    (heps.trans_le (min_le_right _ _))
  let ell := Real.log (1 / e)
  let q := Fintype.card (FiniteCut.PreparedTag nm ng ⌊max C 1 * e ^ (-(Q * B'.Hhi))⌋₊)
  have hell : 0 < ell := Real.log_pos
    ((one_lt_div he).mpr (heps.trans_le (min_le_right _ _)))
  have hq : (0 : ℝ) < q := by
    dsimp only [q]
    simp only [FiniteCut.PreparedTag, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    positivity
  have hfixed (i : Fin 5) : loss i / ell ≤ err / 100 := by
    exact (div_le_div_of_nonneg_right (hloss i) hell.le).trans (hconst e he heC).le
  have hlogq : Real.log q / ell ≤ err / 100 :=
    (div_le_iff₀ hell).mpr (htags e he heQ)
  have hscoreEq : GeometricCutFamily.CurrentWinnerData.scoreCost q / ell =
      loss 1 / ell + (7 / 2 : ℝ) * (Real.log q / ell) := by
    unfold GeometricCutFamily.CurrentWinnerData.scoreCost
    rw [Real.log_mul (by norm_num) (pow_pos hq 2).ne', Real.log_pow]
    dsimp [loss]
    ring
  have hretEq : (2 * ξ * ell + 3 * Real.log C + (1 / 2 : ℝ) * Real.log 4 +
      (3 / 2 : ℝ) * Real.log q) / ell =
        2 * ξ + loss 2 / ell + (3 / 2 : ℝ) * (Real.log q / ell) := by
    dsimp [loss]
    field_simp [hell.ne']
    ring
  have hisoEq : ((3 / 2 : ℝ) * ξ * ell + 3 * Real.log C +
      (3 / 2 : ℝ) * Real.log q) / ell =
        (3 / 2 : ℝ) * ξ + loss 4 / ell + (3 / 2 : ℝ) * (Real.log q / ell) := by
    dsimp [loss]
    field_simp [hell.ne']
  change PreparedErrors B' C ξ err ell q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hh := hfixed 0
    change (1 / 2 : ℝ) * Real.log ((⌈B'.R⌉₊ : ℝ) ^ 4) / ell ≤ err / 100 at hh
    linarith only [hh, hξ, herr.le]
  · rw [hscoreEq]
    linarith only [hfixed 1, hlogq, herr.le]
  · rw [hretEq]
    linarith only [hfixed 2, hlogq, hξ, herr.le]
  · have hh := hfixed 3
    change (1 / 2 : ℝ) * Real.log (18 ^ 4 * (B'.J : ℝ)) / ell ≤ err / 100 at hh
    linarith only [hh, herr.le]
  · rw [hisoEq]
    linarith only [hfixed 4, hlogq, hξ, herr.le]
  · linarith only [hξ, herr.le]

namespace GeometricCutFamily.CurrentWinnerData

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r 0 floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r 0, Fin (F.localSystem j).n → Fin q}

/-- Apply the uniform scalar losses to an ACTUAL current prepared
winner package. Every composition field is derived from its physical
systems and original-input earlier tests. -/
theorem composition_prepared (W : F.CurrentWinnerData x R prep)
    {γ ξ err K : ℝ} {nm ng : ℕ}
    (M : ∀ j : GeometricIndex S r 0,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (tag : (GeometricIndex S r 0 × Fin q) → Fin nm × Fin ng)
    (hB' : B'.Valid) (hS : S.InClass B) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hξ : 0 < ξ) (hr : 0 ≤ r) (hrt : r ≤ S.t) (hC : 0 < C) (hq : 0 < q)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ) {Bₑ : ClassBounds}
    (hearlier : (F.earlierSystem color).InClass Bₑ) (hroot : S.RootBoundedS γ K)
    (hsub : ∀ j, W.retained j ⊆ (M j.1).whole (tag j))
    (herr : 0 ≤ err) (hloss : PreparedErrors B' C ξ err S.ℓ q) :
    (W.composition M tag K).IsRel γ B' Bₑ (S.t - r) 0 err ∧
      (W.composition M tag K).IsoData γ Bₑ (S.t - r) err ∧
      (W.composition M tag K).RootGeometry (S.t - r) 0 err ∧
      (∀ j, (W.composition M tag K).A j ≤ ((W.composition M tag K).loc j).rootBound) := by
  have hrHP : r ≤ S.HP := hrt.trans hS.2.2.2.2.2.2.1
  have hbase (ω : Ω) (hω : 0 < x.probability ω) : 0 ≤ (D (x.label ω)).b :=
    (x.support ω hω).1.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact W.composition_isRel M tag K hB' hS hγ hγ1 hξ hr (by norm_num) hrt hC hq
      (by linarith : 0 ≤ (S.HP - r - 2 * 0) / 2) color hearlier hroot hsub hbase
      hloss.1 hloss.2.1 hloss.2.2.1
  · exact W.composition_isoData M tag K hB' hS hγ hγ1 hξ hC hq rfl hrHP
      color hearlier hroot hsub hloss.2.2.2.2.2 hloss.2.2.2.1 hloss.2.2.2.2.1
  · exact W.composition_root_geometry M tag K hS hsub herr
  · exact W.composition_root_lower M tag K hS hξ.le hB'.2.2.2.2.1

end GeometricCutFamily.CurrentWinnerData

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
