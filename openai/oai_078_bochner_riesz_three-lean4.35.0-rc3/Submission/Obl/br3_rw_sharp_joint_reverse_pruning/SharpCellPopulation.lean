import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.ScaleBudget
/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/SharpCellPopulation.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.SharpBudgets
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.SharpBlockPruning

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)

namespace Pruning

/-- A small point-prefix allowance gives the sharp reverse population on
every macroscopic original point cell. Both allowances precede the block
length and every fixed population-cutoff coefficient. No separation of the
full line union, or of the retained pencils, is assumed. -/
theorem sharp_cell_population {s d t eps ζ : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (heps : 0 < eps) (hζ : 0 < ζ) (_hζ8 : ζ ≤ 1 / 8) (hR : RWBound s d t) :
    ∃ θ η : ℝ, 0 < θ ∧ 0 < η ∧ η ≤ eps / 16 ∧
      ∀ C : ℝ, 0 < C → ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 8 < mesh N (n - 1) →
      ∀ J : ℕ, 1 ≤ J → (J : ℝ) ^ 2 ≤ C * ρ ^ (-η) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        P.Nonempty → 0 < m →
        (∀ x ∈ P, |x 0| ≤ 1) → P.card < 2 ^ J →
        (∀ (c : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          ((P.filter (fun x => dist x c ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card) →
        (∀ x ∈ P, (T x).card = m ∧ m < 2 ^ J ∧ (∀ l ∈ T x, |l 0| ≤ 1) ∧
          (∀ (c : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
            (((T x).filter (fun l => dist l c ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * m) ∧
          (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) x)).card =
            (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) y)).card) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => grid (mesh N k) z = grid (mesh N k) l)).card =
            ((T y).filter (fun z => grid (mesh N k) z = grid (mesh N k) l')).card) →
        (∀ k : ℕ, k ≤ n → ((P.image (grid (mesh N k))).card : ℝ) ≤
          ρ ^ (-θ) * (mesh N k) ^ (-d)) →
      ∃ G : Plane → Finset Plane,
        (∀ x ∈ P, G x ⊆ T x) ∧
        3 * (P.card : ℝ) * m / 4 ≤ (∑ x ∈ P, ((G x).card : ℝ)) ∧
        ∀ x ∈ P, ∀ l ∈ G x, ∀ k : ℕ, k ≤ n →
          ρ ^ (1 - ζ) ≤ mesh N k → mesh N k ≤ 1 / 4 →
          (((P.filter (fun y => grid (mesh N k) y = grid (mesh N k) x)).filter
            (fun y => l ∈ T y)).card : ℝ) <
              ρ ^ (-eps) * (mesh N k) ^ (d - t) * P.card * ρ ^ t := by
  classical
  let α := eps / 8
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨ηa, ρa, ca, hηa, hρa, hca, hbound⟩ := hR α hα
  have hB : ∀ r : ℝ, 0 < r → r < ρa →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Localized.LCfg r ηa s d P m T →
          ca * r ^ (-t + α) * m ≤ ((P.biUnion T).card : ℝ) := by
    intro r hr hrD P m T hcfg
    exact hbound r hr hrD P m T
      ⟨hcfg.nonempty, hcfg.box, hcfg.sep, hcfg.frost, hcfg.mpos, hcfg.fiber⟩
  let θ := ζ * ηa / 8
  let a := min (ζ * ηa / 32) (eps / 16)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haR : a ≤ ζ * ηa / 32 := min_le_left _ _
  have haeps : a ≤ eps / 16 := min_le_right _ _
  have hζhalf : 0 < ζ / 2 := by positivity
  have hreserve : a + a + θ + a < (ζ / 2) * ηa := by
    dsimp [θ]
    nlinarith [mul_pos hζ hηa]
  have hthreshold : α + a + a + a < eps := by dsimp [α]; linarith
  obtain ⟨Dp, hDp, hprefixBudget⟩ := exists_prefix_loss_budget_gen 8 (by norm_num) (show 0 < a / 2 by positivity)
  obtain ⟨Dsmall, hDsmall, hsmall⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power hζhalf
      (show 0 < (8 : ℝ) by norm_num)
  obtain ⟨Dloss, hDloss, hlossSmall⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < a / 2 by positivity) (show 0 < (8 : ℝ) by norm_num)
  refine ⟨θ, a, hθ, ha, haeps, ?_⟩
  intro C hC N hN
  let Q : ℝ := (208 * (2 : ℝ) ^ N + 2) ^ 2
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨Dc, hDc, hchartBudget⟩ := exists_chart_budget_of_reserve hζhalf hηa hreserve
    288 C ρa (by norm_num) hC hρa
  obtain ⟨Dt, hDt, hthresholdBudget⟩ := exists_sharp_threshold_budget hthreshold C Q ca hC hQ hca
  refine ⟨min Dc (min Dt (min Dp (min Dsmall Dloss))), by positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev J hJ hJcost P m T hP hm hPbox hPcard hPfrost hT hregP hregT hprefix
  obtain ⟨hρDc, hρDrest⟩ := lt_min_iff.mp hρD
  obtain ⟨hρDt, hρDrest⟩ := lt_min_iff.mp hρDrest
  obtain ⟨hρDp, hρDrest⟩ := lt_min_iff.mp hρDrest
  obtain ⟨hρDsmall, hρDloss⟩ := lt_min_iff.mp hρDrest
  have hsmall1 := hsmall ρ hρ hρDsmall
  have hsmall2 := hlossSmall ρ hρ hρDloss
  have hρhalf : ρ ^ (ζ / 2) ≤ 1 / 8 := by linarith
  let K := (range (n + 1)).filter (fun k =>
    ρ ^ (1 - ζ) ≤ mesh N k ∧ mesh N k ≤ 1 / 4)
  let A : ℕ → ℝ := fun _ => 288 * ρ ^ (-(a + a + θ))
  let L : ℕ → ℝ := fun k => ρ ^ (-eps) * (mesh N k) ^ (d - t) * P.card * ρ ^ t
  have hKcard : (K.card : ℝ) ≤ (n : ℝ) + 1 := by
    have := card_le_card (filter_subset (fun k =>
      ρ ^ (1 - ζ) ≤ mesh N k ∧ mesh N k ≤ 1 / 4) (range (n + 1)))
    exact_mod_cast (by simpa only [card_range] using this : K.card ≤ n + 1)
  have hprefixCost := hprefixBudget ρ hρ hρDp hρ1 N n hN hprev
  have hKcost : 4 * (K.card : ℝ) * ρ ^ a ≤ 1 / 4 := by
    have heq : ρ ^ a = ρ ^ (a / 2) * ρ ^ (a / 2) := by
      rw [← Real.rpow_add hρ]
      congr 1
      ring
    calc
      _ = 4 * ((K.card : ℝ) * ρ ^ (a / 2)) * ρ ^ (a / 2) := by rw [heq]; ring
      _ ≤ 4 * (((n : ℝ) + 1) * ρ ^ (a / 2)) * ρ ^ (a / 2) := by gcongr
      _ ≤ 4 * (1 / 2) * ρ ^ (a / 2) := by gcongr
      _ ≤ 1 / 4 := by linarith
  obtain ⟨G, hGT, hmass, hgood⟩ := sharp_block_pruning hs hs1 hd hd2 hB hca.le hρ hρ1.le
    ha.le (Real.rpow_pos_of_pos hρ a) hm hJ N n hscale P hP hPbox hPfrost hPcard T hT
    hregP hregT hprefix K A L (by
      intro k hk
      obtain ⟨hkrange, hlo, hhi⟩ := mem_filter.mp hk
      have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hkrange)
      have hw := mesh_pos N k
      have hratio : ρ / mesh N k ≤ ρ ^ ζ := by
        apply (div_le_iff₀ hw).mpr
        calc
          ρ = ρ ^ ζ * ρ ^ (1 - ζ) := by rw [← Real.rpow_add hρ]; simp
          _ ≤ ρ ^ ζ * mesh N k := mul_le_mul_of_nonneg_left hlo (by positivity)
      have hH : 8 * ρ / mesh N k ≤ ρ ^ (ζ / 2) := by
        have heq : ρ ^ ζ = ρ ^ (ζ / 2) * ρ ^ (ζ / 2) := by
          rw [← Real.rpow_add hρ]
          congr 1
          ring
        calc
          _ = 8 * (ρ / mesh N k) := by ring
          _ ≤ 8 * ρ ^ ζ := mul_le_mul_of_nonneg_left hratio (by norm_num)
          _ = (8 * ρ ^ (ζ / 2)) * ρ ^ (ζ / 2) := by rw [heq]; ring
          _ ≤ 1 * ρ ^ (ζ / 2) := mul_le_mul_of_nonneg_right hsmall1 (by positivity)
          _ = _ := one_mul _
      have hw4 : mesh N k ≤ 1 / 4 := hhi
      have hH2 : 8 * ρ / mesh N k ≤ 1 / 2 := (hH.trans hρhalf).trans (by norm_num)
      have hρw : ρ ≤ mesh N k / 2 := by
        have := (div_le_iff₀ hw).mp hH2
        linarith
      obtain ⟨hchart, h3⟩ := hchartBudget ρ (8 * ρ / mesh N k) hρ hρDc
        (by positivity) hH J hJcost
      obtain ⟨hAP, hAL, hA9⟩ := sharp_chart_coefficient hρ hρ1.le ha.le ha.le hθ.le
      refine ⟨hkn, hρw, hw4, h3, hH2, hchart, hAP, hAL, hA9, ?_⟩
      intro x hx
      apply sharp_threshold_of_power hρ hw (by linarith) hα.le hca
        (by positivity) (Nat.cast_pos.mpr hP.card_pos)
        (point_cell_upper (by linarith) hw (by linarith) P hPfrost x)
      exact hthresholdBudget ρ hρ hρDt J hJ hJcost)
  refine ⟨G, hGT, ?_, ?_⟩
  · have hPm : 0 ≤ (P.card : ℝ) * m := by positivity
    have hdisc := mul_le_mul_of_nonneg_right hKcost hPm
    nlinarith
  · intro x hx l hl k hkn hlo hhi
    exact hgood x hx l hl k (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hkn), hlo, hhi⟩)

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
