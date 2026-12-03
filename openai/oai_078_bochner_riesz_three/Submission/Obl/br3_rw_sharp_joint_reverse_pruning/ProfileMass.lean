/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/ProfileMass.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.RichPruning

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators

namespace Pruning

/-- Keep the actual source population in the dual point-cell mass. This
retains every excess in the occupied-pencil profile. -/
theorem good_profile_cell_mass_le {ρ h eps t : ℝ}
    (hρ : 0 < ρ) (hh : 0 < h)
    {P : Finset Plane} {T G : Plane → Finset Plane} {M : ℕ}
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hgood : ∀ l ∈ P.biUnion G, grid h l ∉ richCoarseCells P T ρ h eps t)
    (hpop : ∀ x ∈ P, ∀ l ∈ T x,
      ((T x).filter (fun v => grid h v = grid h l)).card = M)
    (b : ℤ × ℤ) :
    (∑ x ∈ P, (((G x).filter (fun l => grid h l = b)).card : ℝ)) ≤
      ρ ^ (-eps) * h ^ t * P.card * M := by
  classical
  by_cases hb : b ∈ (P.biUnion G).image (grid h)
  · obtain ⟨l₀, hl₀, hlb⟩ := mem_image.mp hb
    have hl₀T : l₀ ∈ P.biUnion T := by
      obtain ⟨x, hx, hlx⟩ := mem_biUnion.mp hl₀
      exact mem_biUnion.mpr ⟨x, hx, hGT x hx hlx⟩
    have hsupport : ((tubeSupport P T (grid h) b).card : ℝ) ≤
        ρ ^ (-eps) * h ^ t * P.card := by
      by_contra hnot
      apply hgood l₀ hl₀
      apply mem_filter.mpr
      refine ⟨mem_image_of_mem (grid h) hl₀T, ?_⟩
      rw [hlb]
      exact lt_of_not_ge hnot
    have hcap x (hx : x ∈ tubeSupport P T (grid h) b) :
        (((T x).filter (fun l => grid h l = b)).card : ℝ) ≤ M := by
      obtain ⟨hxP, l, hl, hlb'⟩ := mem_tubeSupport.mp hx
      have := hpop x hxP l hl
      rw [hlb'] at this
      exact_mod_cast this.le
    exact (retained_cell_mass_le (grid h) b hGT hcap).trans
      (mul_le_mul_of_nonneg_right hsupport (Nat.cast_nonneg _))
  · have hzero x (hx : x ∈ P) : (G x).filter (fun l => grid h l = b) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro l hl hlb
      exact hb (mem_image.mpr ⟨l, mem_biUnion.mpr ⟨x, hx, hl⟩, hlb⟩)
    calc
      (∑ x ∈ P, (((G x).filter (fun l => grid h l = b)).card : ℝ)) = 0 := by
        apply sum_eq_zero
        intro x hx
        rw [hzero x hx, card_empty, Nat.cast_zero]
      _ ≤ _ := by positivity

/-- One pruning preserves an incidence-weighted version of the complete
actual pencil profile on the prescribed family of meshes. -/
theorem exists_profile_pruning {s d t eps ζ : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (heps : 0 < eps) (hζ : 0 < ζ) (hR : RWBound s d t) :
    ∃ τ η D : ℝ, 0 < τ ∧ 0 < η ∧ 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (K : Finset ℕ) (mesh : ℕ → ℝ),
        (∀ k ∈ K, ρ ≤ mesh k ∧ mesh k ≤ ρ ^ ζ) →
        (K.card : ℝ) * ρ ^ τ ≤ 1 / 2 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T →
        (∀ k ∈ K, ∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => grid (mesh k) z = grid (mesh k) x)).card =
            (P.filter (fun z => grid (mesh k) z = grid (mesh k) y)).card) →
        ∀ M : ℕ → ℕ,
          (∀ k ∈ K, ∀ x ∈ P, ∀ l ∈ T x,
            ((T x).filter (fun v => grid (mesh k) v = grid (mesh k) l)).card = M k) →
      ∃ G : Plane → Finset Plane,
        (∀ x, G x ⊆ T x) ∧
        (P.card : ℝ) * m / 2 ≤ (∑ x ∈ P, ((G x).card : ℝ)) ∧
        ∀ k ∈ K, ∀ b : ℤ × ℤ,
          (∑ x ∈ P, (((G x).filter (fun l => grid (mesh k) l = b)).card : ℝ)) ≤
            ρ ^ (-eps) * (mesh k) ^ t * P.card * M k := by
  obtain ⟨τ, η, D, hτ, hη, hD, hprune⟩ := exists_rich_pruning hs hs2 hd hd2 heps hζ hR
  refine ⟨τ, η, D, hτ, hη, hD, ?_⟩
  intro ρ hρ hρD hρ1 K mesh hmesh hbudget P m T hcfg hregP M hpop
  obtain ⟨G, hGT, hmass, hgood⟩ := hprune ρ hρ hρD hρ1 K mesh hmesh hbudget P m T hcfg hregP
    (by
      intro k hk x hx y hy l hl v hv
      exact (hpop k hk x hx l hl).trans (hpop k hk y hy v hv).symm)
  exact ⟨G, hGT, hmass, fun k hk b => good_profile_cell_mass_le hρ
    (hρ.trans_le (hmesh k hk).1) (fun x _ => hGT x) (hgood k hk) (hpop k hk) b⟩

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
