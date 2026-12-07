/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicRootObservation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 4a383b99e1e74ce3684d77a3eb25d0f4e324031b.
Source: Submission/Obl/br3_transport_of_cap_bounds/AnisotropicRootObservation.lean. Written in this workspace by x0145.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicRootGeometry
import Submission.Lib.BR3RootSupremum.RootScoreJoin
import Submission.Lib.BR3RootSupremum.Supremum

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum

/-- The exact four-cover center used by the accepted rectangle cover. -/
noncomputable def rectangleCoverCenter (z R : ℂ) (B A : ℝ) (s : Bool × Bool) : ℂ :=
  z + Complex.mk (if s.1 then B else -B) (if s.2 then A else -A) / R

/-- Every finite stochastic root observation in anisotropic local coordinates
pulls back to one on the original law. Both exact depths and the original
particle marginal are retained; the only score loss is `log 16 / ell`. -/
theorem exists_anisotropic_root_observation_with_depths {n : ℕ} {ρ γ b d L : ℝ}
    {μ : Fin n → ℝ} {V A : Fin n → ℂ} {Q : ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hQ : ‖Q‖ = 1) (v₀ a₀ : ℂ) (hμsum : ∑ i, μ i = 1)
    (O : RootObservation ρ γ (L - b - d) μ
      (fun i => anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q v₀ (V i))
      (fun i => anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q a₀ (A i))) :
    ∃ O' : RootObservation ρ γ L μ V A,
      (∀ j, b ≤ O'.b j) ∧ apertureWeight γ b (b + d) + O.score ≤
        O'.score + Real.log 16 / Real.log (1 / ρ) := by
  classical
  choose B' A' R' hB' hBA' hA' hsum' hR' hweight hrect using
    fun j => anisotropic_root_geometry (b := b) (r := 0)
      hρ hρ1 hγ hd (O.shape j).2.1 hQ (O.shape j).2.2.2
  let Z (j : Fin O.k) := anisotropicCenter (ρ ^ b) (ρ ^ d) Q v₀ (O.z j)
  let W (j : Fin O.k) := anisotropicCenter (ρ ^ b) (ρ ^ d) Q a₀ (O.w j)
  let Zc (j : Fin O.k) (s : Bool × Bool) :=
    rectangleCoverCenter (Z j) (R' j) (ρ ^ B' j) (ρ ^ A' j) s
  let Wc (j : Fin O.k) (s : Bool × Bool) :=
    rectangleCoverCenter (W j) (R' j) (ρ ^ B' j) (ρ ^ A' j) s
  let K := (Bool × Bool) × (Bool × Bool)
  have hcover (i : Fin n) (j : Fin O.k) (hij : 0 < O.q i j) :
      ∃ s : K, InRectangle (V i) (Zc j s.1) (R' j) (ρ ^ B' j) (ρ ^ A' j) ∧
        InRectangle (A i) (Wc j s.2) (R' j) (ρ ^ B' j) (ρ ^ A' j) := by
    have hR0 : R' j ≠ 0 := by
      intro hh
      have hn := hR' j
      simp [hh] at hn
    have hh := hrect j (V i) (A i) v₀ a₀ (O.z j) (O.w j)
      (O.compat i j hij).1 (by simpa only [add_zero] using (O.compat i j hij).2)
    obtain ⟨s, hs⟩ := rectangle_four_cover hR0 hh.1
    obtain ⟨t, ht⟩ := rectangle_four_cover hR0
      (by simpa only [add_zero] using hh.2)
    exact ⟨(s, t), hs, ht⟩
  let tag (i : Fin n) (j : Fin O.k) : K :=
    if hij : 0 < O.q i j then Classical.choose (hcover i j hij) else default
  have htag (i : Fin n) (j : Fin O.k) (hij : 0 < O.q i j) :
      InRectangle (V i) (Zc j (tag i j).1) (R' j) (ρ ^ B' j) (ρ ^ A' j) ∧
        InRectangle (A i) (Wc j (tag i j).2) (R' j) (ρ ^ B' j) (ρ ^ A' j) := by
    dsimp only [tag]
    rw [dite_eq_left hij]
    exact Classical.choose_spec (hcover i j hij)
  let E := (Fintype.equivFin (Fin O.k × K)).symm
  let O' : RootObservation ρ γ L μ V A := {
    k := Fintype.card (Fin O.k × K)
    q := fun i j => refineTable O.q tag i (E j)
    b := fun j => B' (E j).1
    a := fun j => A' (E j).1
    r := fun j => R' (E j).1
    z := fun j => Zc (E j).1 (E j).2.1
    w := fun j => Wc (E j).1 (E j).2.2
    nonneg := fun i j => refineTable_nonneg O.q tag O.nonneg i (E j)
    row := fun i => by
      rw [E.sum_comp (refineTable O.q tag i), sum_refineTable_row, O.row]
    shape := fun j => ⟨by linarith [(hB' (E j).1), (O.shape (E j).1).1],
      hBA' (E j).1, by linarith [(hA' (E j).1), (O.shape (E j).1).2.2.1], hR' (E j).1⟩
    compat := by
      intro i j hij
      have heq : tag i (E j).1 = (E j).2 := by
        by_contra hh
        simp [refineTable, hh] at hij
      have hpos : 0 < O.q i (E j).1 := by simpa only [refineTable, ite_eq_left heq] using hij
      simpa only [heq] using htag i (E j).1 hpos
  }
  have hprob : (∑ i, ∑ j, O.q i j) = 1 := by simp_rw [O.row]; exact hμsum
  have hinfo : tableInformation O'.q ≤ tableInformation O.q + Real.log 16 := by
    change tableInformation (fun i j => refineTable O.q tag i (E j)) ≤ _
    rw [tableInformation_comp_equiv E]
    have hcard : Fintype.card K = 16 := by norm_num [K]
    simpa only [hprob, one_mul, hcard, Nat.cast_ofNat] using
      tableInformation_refineTable_le O.q tag O.nonneg
  have hweights : apertureWeight γ b (b + d) +
      (∑ i, ∑ j, O.q i j * apertureWeight γ (O.b j) (O.a j)) ≤
      ∑ i, ∑ j, O'.q i j * apertureWeight γ (O'.b j) (O'.a j) := by
    have heq : (∑ i, ∑ j, O'.q i j * apertureWeight γ (O'.b j) (O'.a j)) =
        ∑ i, ∑ j, O.q i j * apertureWeight γ (B' j) (A' j) := by
      apply sum_congr rfl
      intro i _
      change (∑ j, (fun jk => refineTable O.q tag i jk *
        apertureWeight γ (B' jk.1) (A' jk.1)) (E j)) = _
      rw [E.sum_comp (fun jk : Fin O.k × K => refineTable O.q tag i jk *
        apertureWeight γ (B' jk.1) (A' jk.1))]
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro j _
      simp only [refineTable, ite_mul, zero_mul]
      exact Fintype.sum_ite_eq (tag i j)
        (fun _ : K => O.q i j * apertureWeight γ (B' j) (A' j))
    rw [heq]
    calc
      _ = ∑ i, ∑ j, O.q i j *
          (apertureWeight γ b (b + d) + apertureWeight γ (O.b j) (O.a j)) := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul]
        rw [hprob]
        ring
      _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hweight j) (O.nonneg i j)
  refine ⟨O', ?_, ?_⟩
  · intro j
    exact (le_add_of_nonneg_right (O.shape (E j).1).1).trans (hB' (E j).1)
  rw [RootObservation.score_eq O, RootObservation.score_eq O']
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hh := div_le_div_of_nonneg_right hinfo hℓ.le
  rw [add_div] at hh
  linarith

/-- The score-only interface to the exact anisotropic stochastic pullback. -/
theorem exists_anisotropic_root_observation {n : ℕ} {ρ γ b d L : ℝ}
    {μ : Fin n → ℝ} {V A : Fin n → ℂ} {Q : ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hQ : ‖Q‖ = 1) (v₀ a₀ : ℂ) (hμsum : ∑ i, μ i = 1)
    (O : RootObservation ρ γ (L - b - d) μ
      (fun i => anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q v₀ (V i))
      (fun i => anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q a₀ (A i))) :
    ∃ O' : RootObservation ρ γ L μ V A,
      apertureWeight γ b (b + d) + O.score ≤
        O'.score + Real.log 16 / Real.log (1 / ρ) := by
  obtain ⟨O', _, hscore⟩ := exists_anisotropic_root_observation_with_depths
    hρ hρ1 hγ hb hd hQ v₀ a₀ hμsum O
  exact ⟨O', hscore⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
