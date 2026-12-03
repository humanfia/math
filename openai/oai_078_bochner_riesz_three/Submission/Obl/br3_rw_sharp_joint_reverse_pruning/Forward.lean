import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.PointGood
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.WeightedCells

set_option maxHeartbeats 2000000

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono mesh_succ)

namespace Pruning

/-- One forward pruning controls both line balls and the original
pencil-weighted prefixes, retaining three quarters of the original edges. -/
theorem forward_pruning {s d t eps : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (ht : 0 ≤ t) (heps : 0 < eps) (hR : RWBound s d t) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T → (m : ℝ) ≤ ρ ^ (-s - η) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) x)).card =
            (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) y)).card) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => grid (mesh N k) z = grid (mesh N k) l)).card =
            ((T y).filter (fun z => grid (mesh N k) z = grid (mesh N k) l')).card) →
      ∃ G : Plane → Finset Plane, (∀ x, G x ⊆ T x) ∧
        3 * (P.card : ℝ) * m / 4 ≤ (∑ x ∈ P, ((G x).card : ℝ)) ∧
        (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          (∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
            ρ ^ (-eps) * r ^ (s + t) * P.card * m) ∧
        (∀ k : ℕ, k ≤ n → ∀ x₀ ∈ P, ∀ b : ℤ × ℤ,
          (((T x₀).image (grid (mesh N k))).card : ℝ) *
              (∑ x ∈ P, (((G x).filter (fun l => grid (mesh N k) l = b)).card : ℝ)) ≤
            ρ ^ (-eps) * (mesh N k) ^ t * P.card * m) := by
  classical
  let e := eps / 4
  have he : 0 < e := by dsimp [e]; positivity
  have hst : 0 ≤ s + t := add_nonneg hs ht
  obtain ⟨ζ, η₀, hζ, hη₀, hη₀e, hζdim, hprune⟩ :=
    point_population_with_good_cells hs hs2 hd hd2 hst he hR
  let η := min η₀ 1
  have hη : 0 < η := lt_min hη₀ zero_lt_one
  have hη₀' : η ≤ η₀ := min_le_left _ _
  have hηeps : η ≤ eps / 16 := by dsimp [e] at hη₀e; linarith
  have hζt : ζ * t ≤ eps := by
    dsimp [e] at hζdim
    nlinarith [mul_nonneg hζ.le hs]
  refine ⟨η, hη, min_le_right _ _, ?_⟩
  intro N hN
  obtain ⟨D₀, hD₀, hDprop⟩ := hprune N hN
  let C := (2 : ℝ) ^ (s + t) * (4 * (2 : ℝ) ^ N) ^ t
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨D₁, hD₁, hsmall⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < eps / 2 by positivity) hC
  refine ⟨min D₀ (min D₁ (1 / 2)), by positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T hcfg hmcap hregP hregT
  obtain ⟨hρD₀, hρrest⟩ := lt_min_iff.mp hρD
  obtain ⟨hρD₁, hρhalf⟩ := lt_min_iff.mp hρrest
  have hcfge := cfg_mono_tolerance hρ hρ1.le hη₀' hcfg
  obtain ⟨G, hGT, hmass, hball, hgood⟩ :=
    hDprop ρ hρ hρD₀ hρ1 n hscale hprev P m T hcfge hregP hregT
  have hpoweps : ρ ^ (-e) ≤ ρ ^ (-eps) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp [e]; linarith)
  refine ⟨G, hGT, hmass, ?_, ?_⟩
  · intro z r hr hr1
    have hr0 : 0 ≤ r := hρ.le.trans hr
    exact (hball z r hr hr1).trans (by gcongr)
  · intro k hkn x₀ hx₀ b
    have hh := mesh_pos N k
    have hraw := weighted_cell_mass_le_support (grid (mesh N k)) hcfg.1
      hcfg.2.2.2.2.1 (fun x hx => (hcfg.2.2.2.2.2 x hx).1)
      (hregT k hkn) (fun x _ => hGT x) hx₀ b
    by_cases hlarge : ρ ^ ζ ≤ mesh N k
    · have hone : 1 ≤ ρ ^ (-eps) * (mesh N k) ^ t := by
        calc
          1 ≤ ρ ^ (-eps + ζ * t) :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
          _ = ρ ^ (-eps) * (ρ ^ ζ) ^ t := by
            rw [← Real.rpow_mul hρ.le, ← Real.rpow_add hρ]
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hlarge ht) (by positivity)
      calc
        _ ≤ ((tubeSupport P T (grid (mesh N k)) b).card : ℝ) * m := hraw
        _ ≤ (P.card : ℝ) * m :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
            (Nat.cast_nonneg m)
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_right hone
            (show 0 ≤ (P.card : ℝ) * m by positivity)
          nlinarith only [hh]
    · by_cases hb : b ∈ (P.biUnion G).image (grid (mesh N k))
      · obtain ⟨l₀, hl₀, hlb⟩ := mem_image.mp hb
        by_cases hfine : mesh N k < ρ
        · have hn : 0 < n := by
            by_contra hn
            have hn0 : n = 0 := by omega
            simp only [hn0, mesh, Nat.mul_zero, pow_zero, div_one] at hscale
            linarith
          have hpred : mesh N (n - 1) = (2 : ℝ) ^ N * mesh N n := by
            simpa only [Nat.sub_add_cancel hn] using mesh_succ N (n - 1)
          have hρmesh : ρ ≤ (4 * (2 : ℝ) ^ N) * mesh N k := by
            rw [hpred] at hprev
            have hmul := mul_le_mul_of_nonneg_left (mesh_mono N hkn)
              (show 0 ≤ 4 * (2 : ℝ) ^ N by positivity)
            nlinarith only [hprev, hmul]
          have hmeshpow : ρ ^ t ≤ (4 * (2 : ℝ) ^ N) ^ t * (mesh N k) ^ t := by
            calc
              _ ≤ ((4 * (2 : ℝ) ^ N) * mesh N k) ^ t :=
                Real.rpow_le_rpow hρ.le hρmesh ht
              _ = _ := Real.mul_rpow (by positivity) hh.le
          have hcellball :
              (∑ x ∈ P, (((G x).filter (fun l => grid (mesh N k) l = b)).card : ℝ)) ≤
                ρ ^ (-e) * (2 * ρ) ^ (s + t) * P.card * m := by
            calc
              _ ≤ ∑ x ∈ P, (((G x).filter (fun l => dist l l₀ ≤ 2 * ρ)).card : ℝ) := by
                apply sum_le_sum
                intro x hx
                apply Nat.cast_le.mpr
                apply card_le_card
                intro l hl
                obtain ⟨hlG, hlgrid⟩ := mem_filter.mp hl
                exact mem_filter.mpr ⟨hlG,
                  (Submission.Obl.br3_rw_critical_endpoint.Boot.dist_lt_of_cell_eq hh
                    (hlgrid.trans hlb.symm)).le.trans (by linarith)⟩
              _ ≤ _ := hball l₀ (2 * ρ) (by linarith) (by linarith)
          have hF : (((T x₀).image (grid (mesh N k))).card : ℝ) ≤ ρ ^ (-s - η) :=
            (Nat.cast_le.mpr (card_image_le.trans_eq (hcfg.2.2.2.2.2 x₀ hx₀).1)).trans hmcap
          have hscalar : ρ ^ (-s - η) * (ρ ^ (-e) * (2 * ρ) ^ (s + t)) ≤
              ρ ^ (-eps) * (mesh N k) ^ t := by
            have hscalarcoef : C * ρ ^ (-(η + e)) ≤ ρ ^ (-eps) := by
              have hpow : ρ ^ (-(η + e)) ≤ ρ ^ (-(eps / 2)) :=
                Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp [e]; linarith)
              calc
                _ ≤ C * ρ ^ (-(eps / 2)) := mul_le_mul_of_nonneg_left hpow hC.le
                _ = (C * ρ ^ (eps / 2)) * ρ ^ (-eps) := by
                  have hp : ρ ^ (-(eps / 2)) = ρ ^ (eps / 2) * ρ ^ (-eps) := by
                    rw [← Real.rpow_add hρ]
                    congr 1
                    ring
                  rw [hp]
                  ring
                _ ≤ 1 * ρ ^ (-eps) :=
                  mul_le_mul_of_nonneg_right (hsmall ρ hρ hρD₁) (by positivity)
                _ = _ := one_mul _
            calc
              _ = (2 : ℝ) ^ (s + t) * ρ ^ (-(η + e)) * ρ ^ t := by
                have hp : ρ ^ (-s - η) * (ρ ^ (-e) * ρ ^ (s + t)) =
                    ρ ^ (-(η + e)) * ρ ^ t := by
                  rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
                  congr 1
                  ring
                rw [Real.mul_rpow (by norm_num) hρ.le]
                calc
                  _ = (2 : ℝ) ^ (s + t) * (ρ ^ (-s - η) * (ρ ^ (-e) * ρ ^ (s + t))) := by ring
                  _ = _ := by rw [hp]; ring
              _ ≤ (2 : ℝ) ^ (s + t) * ρ ^ (-(η + e)) *
                  ((4 * (2 : ℝ) ^ N) ^ t * (mesh N k) ^ t) := by gcongr
              _ = (C * ρ ^ (-(η + e))) * (mesh N k) ^ t := by dsimp [C]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hscalarcoef (by positivity)
          calc
            _ ≤ ρ ^ (-s - η) *
                (ρ ^ (-e) * (2 * ρ) ^ (s + t) * P.card * m) :=
              mul_le_mul hF hcellball (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
                (Real.rpow_nonneg hρ.le _)
            _ = (ρ ^ (-s - η) * (ρ ^ (-e) * (2 * ρ) ^ (s + t))) * P.card * m := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hscalar (Nat.cast_nonneg P.card)) (Nat.cast_nonneg m)
        · have hgood' := hgood k hkn (le_of_not_gt hfine) (le_of_not_ge hlarge) l₀ hl₀
          have hsupport : ((tubeSupport P T (grid (mesh N k)) b).card : ℝ) ≤
              ρ ^ (-(e / 4)) * (mesh N k) ^ t * P.card := by
            by_contra hnot
            apply hgood'
            apply mem_filter.mpr
            refine ⟨?_, ?_⟩
            · exact mem_image_of_mem _ (by
                obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl₀
                exact mem_biUnion.mpr ⟨x, hx, hGT x hl⟩)
            · rw [hlb]
              exact lt_of_not_ge hnot
          have hpow : ρ ^ (-(e / 4)) ≤ ρ ^ (-eps) :=
            Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp [e]; linarith)
          exact hraw.trans ((mul_le_mul_of_nonneg_right hsupport (Nat.cast_nonneg _)).trans
            (by gcongr))
      · have hzero : ∀ x ∈ P, (G x).filter (fun l => grid (mesh N k) l = b) = ∅ := by
          intro x hx
          apply filter_eq_empty_iff.mpr
          intro l hl hlgrid
          exact hb (mem_image.mpr ⟨l, mem_biUnion.mpr ⟨x, hx, hl⟩, hlgrid⟩)
        have hsumzero : (∑ x ∈ P,
            (((G x).filter (fun l => grid (mesh N k) l = b)).card : ℝ)) = 0 := by
          apply sum_eq_zero
          intro x hx
          rw [hzero x hx, card_empty, Nat.cast_zero]
        rw [hsumzero, mul_zero]
        positivity

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
