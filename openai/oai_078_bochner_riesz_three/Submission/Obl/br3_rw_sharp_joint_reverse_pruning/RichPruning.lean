/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/RichPruning.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Simultaneous
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.RichSupport

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators

namespace Pruning

theorem cfg_mono_tolerance {ρ η η' s d : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : η ≤ η') {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hcfg : Cfg ρ η s d P m T) : Cfg ρ η' s d P m T := by
  have hpower : ρ ^ (-η) ≤ ρ ^ (-η') :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_le_neg hη)
  refine ⟨hcfg.1, hcfg.2.1, hcfg.2.2.1, ?_, hcfg.2.2.2.2.1, ?_⟩
  · exact Submission.Lib.BR3Incidence.Nonconcentrated.mono_constant
      hcfg.2.2.2.1 hρ hpower
  · intro x hx
    have hxT := hcfg.2.2.2.2.2 x hx
    exact ⟨hxT.1, hxT.2.1, hxT.2.2.1,
      Submission.Lib.BR3Incidence.Nonconcentrated.mono_constant hxT.2.2.2.1 hρ hpower,
      hxT.2.2.2.2⟩

/-- The retained dual point-cell mass is bounded using the original
support population and the original per-pencil Frostman bound. -/
theorem good_cell_mass_le {ρ η s d eps t h : ℝ}
    (hρ : 0 < ρ) (hρh : ρ ≤ h) (hh1 : 2 * h ≤ 1) (hs2 : s ≤ 2)
    {P : Finset Plane} {m : ℕ} {T G : Plane → Finset Plane}
    (hcfg : Cfg ρ η s d P m T)
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hgood : ∀ l ∈ P.biUnion G, grid h l ∉ richCoarseCells P T ρ h eps t)
    (b : ℤ × ℤ) :
    (∑ x ∈ P, (((G x).filter (fun l => grid h l = b)).card : ℝ)) ≤
      4 * ρ ^ (-eps - η) * h ^ (s + t) * P.card * m := by
  classical
  have hh : 0 < h := hρ.trans_le hρh
  by_cases hb : b ∈ (P.biUnion G).image (grid h)
  · obtain ⟨l₀, hl₀, hlb⟩ := mem_image.mp hb
    have hl₀T : l₀ ∈ P.biUnion T := by
      obtain ⟨x, hx, hlx⟩ := mem_biUnion.mp hl₀
      exact mem_biUnion.mpr ⟨x, hx, hGT x hx hlx⟩
    have hsupport : ((tubeSupport P T (grid h) b).card : ℝ) ≤
        ρ ^ (-eps) * h ^ t * P.card := by
      by_contra hnot
      have hbad : grid h l₀ ∈ richCoarseCells P T ρ h eps t := by
        apply mem_filter.mpr
        refine ⟨mem_image_of_mem (grid h) hl₀T, ?_⟩
        rw [hlb]
        exact lt_of_not_ge hnot
      exact hgood l₀ hl₀ hbad
    have hcap x (hx : x ∈ tubeSupport P T (grid h) b) :
        (((T x).filter (fun l => grid h l = b)).card : ℝ) ≤
          ρ ^ (-η) * (2 * h) ^ s * m := by
      obtain ⟨hxP, l, hlT, hlb⟩ := mem_tubeSupport.mp hx
      have hsub : (T x).filter (fun v => grid h v = b) ⊆
          (T x).filter (fun v => dist v l ≤ 2 * h) := by
        intro v hv
        obtain ⟨hvT, hvb⟩ := mem_filter.mp hv
        refine mem_filter.mpr ⟨hvT, ?_⟩
        exact (Submission.Obl.br3_rw_critical_endpoint.Boot.dist_lt_of_cell_eq hh
          (hvb.trans hlb.symm)).le
      have hF := (hcfg.2.2.2.2.2 x hxP).2.2.2.1 l (2 * h) (by linarith) hh1
      rw [(hcfg.2.2.2.2.2 x hxP).1] at hF
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans hF
    calc
      _ ≤ ((tubeSupport P T (grid h) b).card : ℝ) *
          (ρ ^ (-η) * (2 * h) ^ s * m) := retained_cell_mass_le (grid h) b hGT hcap
      _ ≤ (ρ ^ (-eps) * h ^ t * P.card) *
          (ρ ^ (-η) * (2 * h) ^ s * m) :=
        mul_le_mul_of_nonneg_right hsupport (by positivity)
      _ = (2 : ℝ) ^ s * ρ ^ (-eps - η) * h ^ (s + t) * P.card * m := by
        rw [Real.mul_rpow (by norm_num) hh.le,
          show -eps - η = -eps + -η by ring, Real.rpow_add hρ, Real.rpow_add hh]
        ring
      _ ≤ _ := by
        gcongr
        exact Submission.Obl.br3_rw_critical_endpoint.Boot.two_rpow_le hs2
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

/-- Remove the super-rich coarse cells at every specified mesh. The
retained object is a genuine subgraph of the original assigned incidences.
The common tolerance and loss exponent precede the number of meshes. -/
theorem exists_rich_pruning {s d t eps ζ : ℝ}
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
        (∀ k ∈ K, ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => grid (mesh k) z = grid (mesh k) l)).card =
            ((T y).filter (fun z => grid (mesh k) z = grid (mesh k) l')).card) →
      ∃ G : Plane → Finset Plane,
        (∀ x, G x ⊆ T x) ∧
        (P.card : ℝ) * m / 2 ≤ (∑ x ∈ P, ((G x).card : ℝ)) ∧
        (∀ k ∈ K, ∀ l ∈ P.biUnion G,
          grid (mesh k) l ∉ richCoarseCells P T ρ (mesh k) eps t) := by
  classical
  obtain ⟨τ, η, D, hτ, hη, hD, hrich⟩ :=
    rich_coarse_support_mass hs hs2 hd hd2 heps hζ hR
  refine ⟨τ, η, D, hτ, hη, hD, ?_⟩
  intro ρ hρ hρD hρ1 K mesh hmeshes hbudget P m T hcfg hregP hregT
  obtain ⟨x₀, hx₀⟩ := hcfg.1
  let bad := fun k => richCoarseCells P T ρ (mesh k) eps t
  let label := fun k => grid (mesh k)
  let G := avoidCells K T label bad
  have hmass k (hk : k ∈ K) :
      (∑ x ∈ P, (((T x).filter (fun l => label k l ∈ bad k)).card : ℝ)) ≤
        ρ ^ τ * (P.card : ℝ) * m := by
    apply fine_mass_of_coarse_mass hcfg.1 hcfg.2.2.2.2.1
      (fun x hx => (hcfg.2.2.2.2.2 x hx).1) (hregT k hk) hx₀
    exact (hrich ρ (mesh k) hρ hρD hρ1 (hmeshes k hk).1 (hmeshes k hk).2
      P m T hcfg (hregP k hk) (hregT k hk) x₀ hx₀).le
  have hret := avoidCells_mass K T label bad (fun _ => ρ ^ τ)
    (fun x hx => (hcfg.2.2.2.2.2 x hx).1) hmass
  have hsum : (∑ _k ∈ K, ρ ^ τ) = (K.card : ℝ) * ρ ^ τ := by simp
  rw [hsum] at hret
  refine ⟨G, fun x => avoidCells_subset K T label bad x, ?_, ?_⟩
  · calc
      _ ≤ (1 - (K.card : ℝ) * ρ ^ τ) * (P.card : ℝ) * m := by
        have hPm : 0 ≤ (P.card : ℝ) * m := by positivity
        nlinarith
      _ ≤ _ := hret
  · intro k hk l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp hl).2 k hk

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
