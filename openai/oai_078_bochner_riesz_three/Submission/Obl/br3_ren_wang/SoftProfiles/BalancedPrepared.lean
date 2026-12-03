import Submission.Obl.br3_ren_wang.SoftProfiles.Predicates
import Submission.Lib.BR3PreparedDualGain
import Submission.Obl.br3_rw_epsilon_gain.MiddleUniformGain

namespace Submission.Obl.br3_ren_wang.SoftProfiles

open Finset
open scoped BigOperators
open Submission.Lib.BR3AffineGain.Affine.NormalChart (DimensionGain)
open Submission.Lib.BR3PreparedDualGain (reverseFibre prepared_gain_of_dual_dimension_gain)

/-- The accepted real-mass epsilon gain at every strict middle pair. -/
theorem actual_dimension_gain {σ Δ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (hσΔ : σ < Δ) (hΔ : Δ ≤ 2 - σ) :
    ∃ g : ℝ, 0 < g ∧ DimensionGain σ Δ g := by
  let κ := min (σ / 2) (min ((1 - σ) / 2) ((Δ - σ) / 2))
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hκσ : κ ≤ σ / 2 := min_le_left _ _
  have hκ1 : κ ≤ (1 - σ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκΔ : κ ≤ (Δ - σ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨g, η, D, c, hg, hη, hD, hc, h⟩ :=
    Submission.Obl.br3_rw_epsilon_gain.GeneralAffine.uniform_dimension_gain hκ
  exact ⟨g, hg, η, D, c, hη, hD, hc, h σ Δ (by linarith) (by linarith) (by linarith) hΔ⟩

/-- A terminal-cell reverse support bound controls every individual actual
reverse fibre. The assigned line parameter is retained. -/
theorem Prepared.reverse_fibre_bound {ρ ε s d t : ℝ} {N n m : ℕ}
    {q : ℕ → Plane → Fin 2 → ℤ} {P : Finset Plane} {T G : Plane → Finset Plane}
    (h : Prepared ρ ε s d t N n q P m T G) :
    ∀ l ∈ P.biUnion G, ∀ z r, ρ ≤ r → r ≤ 1 →
      (((reverseFibre P G l).filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        ρ ^ (-ε) * r ^ (d - t) * ρ ^ t * P.card := by
  classical
  intro l _hl z r hρr hr1
  refine le_trans ?_ (h.2.2.2.2 (q n l) z r hρr hr1)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx', hdist⟩ := mem_filter.mp hx
  obtain ⟨hxP, hlG⟩ := mem_filter.mp hx'
  exact mem_filter.mpr ⟨hxP, ⟨l, hlG, rfl⟩, hdist⟩

/-- At the equality gamma=s/2 the accepted dual epsilon theorem gives a
prepared-graph gain, independent of any fibre-excess witness. -/
theorem prepared_gain_at_half {s d θ : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hd : d < 2 - s) (hgap : s / 2 < (d - s) / 2) :
    PreparedPower s d ((d + s) / 2 - s / 2) θ := by
  let t := (d + s) / 2 - s / 2
  have ht : t = d / 2 := by dsimp [t]; ring
  have hσ : 0 < d - t := by rw [ht]; linarith
  have hσ1 : d - t < 1 := by rw [ht]; linarith
  have hσΔ : d - t < s + t := by rw [ht]; linarith
  have hΔ : s + t ≤ 2 - (d - t) := by linarith
  obtain ⟨g, hg, hgain⟩ := actual_dimension_gain hσ hσ1 hσΔ hΔ
  obtain ⟨ε, e, η, D, c, hε, he, hη, hD, hc, hbound⟩ :=
    prepared_gain_of_dual_dimension_gain (by linarith : s ≤ 2)
      (by linarith : d ≤ 2) (by linarith : 0 ≤ s + t)
      (by linarith : s + t ≤ 2) hgain (by rw [ht]; linarith)
  refine ⟨ε, e, η, hε, he, hη, ?_⟩
  intro N _hN
  refine ⟨D, c, hD, hc, ?_⟩
  intro ρ hρ hρD hρ1 n _hscale _hprev q _hq P m T hcfg hPcap hmcap
    _hregP _hregT _hprefix _hwitness G hprepared
  exact hbound ρ hρ hρD hρ1 P m T G hcfg hPcap hmcap
    hprepared.1 hprepared.2.1 hprepared.2.2.1 hprepared.reverse_fibre_bound

end Submission.Obl.br3_ren_wang.SoftProfiles
