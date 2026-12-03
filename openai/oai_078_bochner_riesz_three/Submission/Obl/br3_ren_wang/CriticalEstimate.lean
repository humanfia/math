import Submission.Lib.BR3Incidence
import Submission.Obl.br3_rw_critical_endpoint
import Submission.Obl.br3_weighted_graph_separation.Scales

namespace Submission.Obl.br3_ren_wang

open Submission.Lib.BR3Incidence

/-- The accepted critical endpoint extends to every larger point dimension and
arbitrary comparable real fiber populations. A ceiling gives a common positive
integer fiber size, and one small power absorbs the nonconcentration factor two. -/
theorem estimate_above_critical {s d α : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hd : 2 - s ≤ d) (hα : 0 < α) : Estimate s d α := by
  classical
  obtain ⟨κ, D, c, hκ, hD, hc, hbound⟩ :=
    Submission.br3_rw_critical_endpoint s α hs hs1 hα
  obtain ⟨D₂, hD₂, hreserve⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (t := κ / 2) (C := 2) (by positivity) (by norm_num)
  refine ⟨κ / 2, min 1 (min D D₂), c, by positivity,
    lt_min zero_lt_one (lt_min hD hD₂), hc, ?_⟩
  intro ρ hρ hρsmall P M T hcfg
  by_cases hM : M ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hM).trans (by positivity)
  have hMpos : 0 < M := lt_of_not_ge hM
  have hρD : ρ < D := hρsmall.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρD₂ : ρ < D₂ := hρsmall.trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hcoef : 2 * ρ ^ (-(κ / 2)) ≤ ρ ^ (-κ) := by
    calc
      2 * ρ ^ (-(κ / 2)) = (2 * ρ ^ (κ / 2)) * ρ ^ (-κ) := by
        rw [mul_assoc, ← Real.rpow_add hρ, show κ / 2 + -κ = -(κ / 2) by ring]
      _ ≤ 1 * ρ ^ (-κ) :=
        mul_le_mul_of_nonneg_right (hreserve ρ hρ hρD₂) (Real.rpow_nonneg hρ.le _)
      _ = _ := one_mul _
  have hcoefficient : ρ ^ (-(κ / 2)) ≤ ρ ^ (-κ) := by
    have hp : 0 ≤ ρ ^ (-(κ / 2)) := Real.rpow_nonneg hρ.le _
    linarith
  have hpoint : Nonconcentrated ρ (2 - s) (ρ ^ (-κ)) P :=
    (hcfg.point_nc.mono_exponent hρ (Real.rpow_nonneg hρ.le _) hd).mono_constant
      hρ hcoefficient
  let m : ℕ := ⌈M⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr hMpos
  have hMm : M ≤ (m : ℝ) := Nat.le_ceil M
  have hselect (x : Plane) :
      ∃ U : Finset Plane, x ∈ P → U ⊆ T x ∧ U.card = m := by
    by_cases hx : x ∈ P
    · have hmcard : m ≤ (T x).card := Nat.ceil_le.mpr (hcfg.card_lower x hx)
      obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hmcard
      exact ⟨U, fun _ => ⟨hUT, hUcard⟩⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose U hU using hselect
  have hUf : ∀ x ∈ P, (U x).card = m ∧
      (∀ l ∈ U x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ U x, ∀ l' ∈ U x, l ≠ l' → ρ ≤ dist l l') ∧
      Nonconcentrated ρ s (ρ ^ (-κ)) (U x) ∧
      (∀ l ∈ U x, |x 1 - l 0 * x 0 - l 1| ≤ ρ) := by
    intro x hx
    have hsub := (hU x hx).1
    refine ⟨(hU x hx).2, ?_, ?_, ?_, ?_⟩
    · exact fun l hl => hcfg.line_bound x hx l (hsub hl)
    · exact fun l hl l' hl' hne => hcfg.line_sep x hx l (hsub hl) l' (hsub hl') hne
    · intro z r hr hr1
      have hrpos : 0 < r := hρ.trans_le hr
      rw [(hU x hx).2]
      have htrace : (((U x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
          ((T x).filter (fun l => dist l z ≤ r)).card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      have hsize : ((T x).card : ℝ) ≤ 2 * (m : ℝ) := by
        linarith [hcfg.card_upper x hx]
      calc
        _ ≤ (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) := htrace
        _ ≤ ρ ^ (-(κ / 2)) * r ^ s * (T x).card := hcfg.line_nc x hx z r hr hr1
        _ ≤ ρ ^ (-(κ / 2)) * r ^ s * (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hsize (by positivity)
        _ = (2 * ρ ^ (-(κ / 2))) * r ^ s * (m : ℝ) := by ring
        _ ≤ ρ ^ (-κ) * r ^ s * (m : ℝ) := by gcongr
    · exact fun l hl => hcfg.incident x hx l (hsub hl)
  have hfinal := hbound ρ hρ hρD P hcfg.nonempty hcfg.point_bound hcfg.point_sep
    hpoint m U hm hUf
  have hUnion : P.biUnion U ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x, hx, (hU x hx).1 hl⟩
  have hχ : sharpExponent s d = 1 := by
    exact min_eq_left (le_min (by linarith) (by linarith))
  rw [hχ]
  exact (mul_le_mul_of_nonneg_left hMm (by positivity)).trans
    (hfinal.trans (by exact_mod_cast Finset.card_le_card hUnion))

/-- The entire critical and larger-dimension range of the frozen estimate. -/
theorem estimate_at_or_above_critical {s d α : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hd : 2 - s ≤ d) (hα : 0 < α) : Estimate s d α := by
  by_cases h : s = 1
  · subst s
    exact estimate_of_s_eq_one hα
  · exact estimate_above_critical hs (lt_of_le_of_ne hs1 h) hd hα

end Submission.Obl.br3_ren_wang
