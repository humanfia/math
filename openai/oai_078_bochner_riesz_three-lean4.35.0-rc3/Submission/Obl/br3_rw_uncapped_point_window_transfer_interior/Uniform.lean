/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/Uniform.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.Stability

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

open Submission.Lib.BR3Incidence (Plane)

/-- Decreasing the allowance, tolerance, exponent, cutoff or coefficient only
weakens the requested estimate. -/
theorem BAt.mono {s d b ψ η b' ψ' η' D c D' c' : ℝ} {N : ℕ}
    (h : BAt s d b ψ η N D c) (hψ : ψ' ≤ ψ) (hη : η' ≤ η)
    (hb : b' ≤ b) (hD : D' ≤ D) (hc : c' ≤ c) (hc0 : 0 ≤ c) :
    BAt s d b' ψ' η' N D' c' := by
  classical
  intro ρ hρ hρD hρ1 n hfine hprev q hq P m T hi
  have hi' : ProfileInput ρ ψ η s d N n q P m T := by
    refine ⟨hi.1.shift_dimensions hρ hη (by linarith) (by linarith),
      hi.2.1.trans ?_, hi.2.2.1.trans ?_, hi.2.2.2.1, hi.2.2.2.2.1, ?_⟩
    · exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
    · exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
    · intro k hk
      exact (hi.2.2.2.2.2 k hk).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)) (by positivity))
  have hpow : ρ ^ (-b') ≤ ρ ^ (-b) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hc hpow (by positivity) hc0) (Nat.cast_nonneg m)).trans
      (h ρ hρ (hρD.trans_le hD) hρ1 n hfine hprev q hq P m T hi')

/-- A B gain has one neighborhood and one prefix allowance and tolerance
independent of the block size. Only its cutoff and coefficient depend on N. -/
theorem B.locally_uniform {s d γ e : ℝ} (he : 0 < e)
    (h : B s d ((d + s) / 2 - γ + e)) :
    ∃ ν ψ η : ℝ, 0 < ν ∧ 0 < ψ ∧ 0 < η ∧
      ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
        ∀ s' d' : ℝ, |s' - s| < ν → |d' - d| < ν →
          BAt s' d' ((d' + s') / 2 - γ + e / 2) ψ η N D c := by
  classical
  obtain ⟨ψ, η, hψ, hη, hest⟩ := h
  let ν := min (min (η / 4) (ψ / 8)) (e / 4)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hνη : ν ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hνψ : ν ≤ ψ / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hνe : ν ≤ e / 4 := min_le_right _ _
  refine ⟨ν, ψ / 2, η / 2, hν, by positivity, by positivity, ?_⟩
  intro N hN
  obtain ⟨D, c, hD, hc, hbound⟩ := hest N hN
  refine ⟨min D (1 / (4 * (2 : ℝ) ^ N)), c,
    lt_min hD (by positivity), hc, ?_⟩
  intro s' d' hs' hd' ρ hρ hρD hρ1 n hfine hprev q hq P m T hi
  have hslo := (abs_lt.mp hs').1
  have hshi := (abs_lt.mp hs').2
  have hdlo := (abs_lt.mp hd').1
  have hdhi := (abs_lt.mp hd').2
  have hi' : ProfileInput ρ ψ η s d N n q P m T :=
    hi.shift_dimensions hρ hρ1 hfine hprev
      (hρD.trans_le (min_le_right _ _))
      (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hν.le (by linarith) (by linarith)
  have hpow : ρ ^ (-((d' + s') / 2 - γ + e / 2)) ≤
      ρ ^ (-((d + s) / 2 - γ + e)) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc.le)
    (Nat.cast_nonneg m)).trans
      (hbound ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1
        n hfine hprev q hq P m T hi')

/-- Positive B gains on a compact set of strict-core pairs have common gain,
prefix allowance and tolerance, all chosen before N. -/
theorem uniform_B_on_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKne : K.Nonempty) (γ : ℝ)
    (hgain : ∀ z ∈ K, ∃ e : ℝ, 0 < e ∧ B z.1 z.2 ((z.2 + z.1) / 2 - γ + e)) :
    ∃ e ψ η : ℝ, 0 < e ∧ 0 < ψ ∧ 0 < η ∧
      ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
        ∀ z ∈ K, BAt z.1 z.2 ((z.2 + z.1) / 2 - γ + e) ψ η N D c := by
  classical
  have hlocal (z : K) : ∃ e ν ψ η : ℝ,
      0 < e ∧ 0 < ν ∧ 0 < ψ ∧ 0 < η ∧
      ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
        ∀ s' d' : ℝ, |s' - z.val.1| < ν → |d' - z.val.2| < ν →
          BAt s' d' ((d' + s') / 2 - γ + e) ψ η N D c := by
    obtain ⟨e, he, hb⟩ := hgain z z.property
    obtain ⟨ν, ψ, η, hν, hψ, hη, hl⟩ := hb.locally_uniform he
    exact ⟨e / 2, ν, ψ, η, by positivity, hν, hψ, hη, hl⟩
  choose e ν ψ η he hν hψ hη hlocal using hlocal
  obtain ⟨F, hcover⟩ := hK.elim_finite_subcover
    (fun z : K => Metric.ball z.val (ν z)) (fun _ => Metric.isOpen_ball) (by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, by simpa using hν ⟨z, hz⟩⟩)
  have hF : F.Nonempty := by
    obtain ⟨z, hz⟩ := hKne
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hcover hz)
    obtain ⟨hwF, _⟩ := Set.mem_iUnion.mp hw
    exact ⟨w, hwF⟩
  let e₀ := F.inf' hF e
  let ψ₀ := F.inf' hF ψ
  let η₀ := F.inf' hF η
  refine ⟨e₀, ψ₀, η₀,
    (Finset.lt_inf'_iff _).mpr (fun z _ => he z),
    (Finset.lt_inf'_iff _).mpr (fun z _ => hψ z),
    (Finset.lt_inf'_iff _).mpr (fun z _ => hη z), ?_⟩
  intro N hN
  choose D c hD hc hbound using fun z : K => hlocal z N hN
  let D₀ := F.inf' hF D
  let c₀ := F.inf' hF c
  refine ⟨D₀, c₀,
    (Finset.lt_inf'_iff _).mpr (fun z _ => hD z),
    (Finset.lt_inf'_iff _).mpr (fun z _ => hc z), ?_⟩
  intro z hz
  obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hcover hz)
  obtain ⟨hwF, hnear⟩ := Set.mem_iUnion.mp hw
  have hcoords : |z.1 - w.val.1| < ν w ∧ |z.2 - w.val.2| < ν w := by
    simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using hnear
  exact (hbound w z.1 z.2 hcoords.1 hcoords.2).mono
    (Finset.inf'_le _ hwF) (Finset.inf'_le _ hwF)
    (by have hh : e₀ ≤ e w := Finset.inf'_le _ hwF; linarith)
    (Finset.inf'_le _ hwF) (Finset.inf'_le _ hwF) (hc w).le

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
