/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/DualPointPopulation.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.EdgeBalls
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.ScaleBudget

set_option maxHeartbeats 800000

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)

namespace Pruning

/-- A single retained graph has the dual point-population exponent `s+t`
at every radius. Its lower edge mass and ball bounds are both measured in
the original fine incidence population. The tolerance precedes `N`.
-/
theorem point_population_with_good_cells {s d t eps : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hst : 0 ≤ s + t) (heps : 0 < eps) (hR : RWBound s d t) :
    ∃ ζ η : ℝ, 0 < ζ ∧ 0 < η ∧ η ≤ eps / 4 ∧
      2 * ζ * (s + t) ≤ eps ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) x)).card =
            (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) y)).card) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => grid (mesh N k) z = grid (mesh N k) l)).card =
            ((T y).filter (fun z => grid (mesh N k) z = grid (mesh N k) l')).card) →
      ∃ G : Plane → Finset Plane,
        (∀ x, G x ⊆ T x) ∧
        3 * (P.card : ℝ) * m / 4 ≤ (∑ x ∈ P, ((G x).card : ℝ)) ∧
        (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          (∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
            ρ ^ (-eps) * r ^ (s + t) * P.card * m) ∧
        (∀ k : ℕ, k ≤ n → ρ ≤ mesh N k → mesh N k ≤ ρ ^ ζ →
          ∀ l ∈ P.biUnion G, grid (mesh N k) l ∉
            richCoarseCells P T ρ (mesh N k) (eps / 4) t) := by
  classical
  let ζ := eps / (8 * (s + t + 1))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζeq : 8 * (s + t + 1) * ζ = eps := by
    dsimp [ζ]
    field_simp
  have hζdim : 2 * ζ * (s + t) ≤ eps := by nlinarith
  obtain ⟨τ, ηc, Dc, hτ, hηc, hDc, hrich⟩ :=
    rich_coarse_support_mass hs hs2 hd hd2 (show 0 < eps / 4 by positivity) hζ hR
  let η := min ηc (eps / 4)
  have hη : 0 < η := lt_min hηc (by positivity)
  have hηc' : η ≤ ηc := min_le_left _ _
  have hηeps : η ≤ eps / 4 := min_le_right _ _
  obtain ⟨Dp, hDp, hprefix⟩ := exists_prefix_loss_budget (show 0 < τ / 2 by positivity)
  obtain ⟨Dl, hDl, hloss⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < τ / 2 by positivity) (show 0 < (2 : ℝ) by norm_num)
  refine ⟨ζ, η, hζ, hη, hηeps, hζdim, ?_⟩
  intro N hN
  let B := (2 : ℝ) ^ N
  have hB : 0 < B := by dsimp [B]; positivity
  have hB2 : 2 ≤ B := by
    dsimp [B]
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN
  obtain ⟨D₁, hD₁, hsmall₁⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power hζ hB
  obtain ⟨D₂, hD₂, hsmall₂⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < eps / 2 by positivity) (show 0 < 36 * B ^ (s + t) by positivity)
  refine ⟨min Dl (min Dc (min Dp (min D₁ D₂))), by positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T hcfg hregP hregT
  obtain ⟨hρDl, hρD⟩ := lt_min_iff.mp hρD
  have hρDc := hρD.trans_le (min_le_left _ _)
  have hρDp := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρD₁ := hρD.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hρD₂ := hρD.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall1 := hsmall₁ ρ hρ hρD₁
  have hsmall2 := hsmall₂ ρ hρ hρD₂
  have hhalf : 2 * ρ ^ ζ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hB2 (Real.rpow_nonneg hρ.le _)).trans hsmall1
  let K := (range (n + 1)).filter (fun k => ρ ≤ mesh N k ∧ mesh N k ≤ ρ ^ ζ)
  have hKmesh k (hk : k ∈ K) : ρ ≤ mesh N k ∧ mesh N k ≤ ρ ^ ζ := (mem_filter.mp hk).2
  have hKn k (hk : k ∈ K) : k ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)
  have hKcard : (K.card : ℝ) ≤ (n : ℝ) + 1 := by
    have hh := card_le_card (filter_subset (fun k => ρ ≤ mesh N k ∧ mesh N k ≤ ρ ^ ζ)
      (range (n + 1)))
    simpa only [card_range, Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hh
  have hbudget : (K.card : ℝ) * ρ ^ τ ≤ 1 / 4 := by
    calc
      _ = ((K.card : ℝ) * ρ ^ (τ / 2)) * ρ ^ (τ / 2) := by
        rw [mul_assoc, ← Real.rpow_add hρ]
        congr 2
        ring
      _ ≤ (((n : ℝ) + 1) * ρ ^ (τ / 2)) * ρ ^ (τ / 2) := by gcongr
      _ ≤ (1 / 2) * ρ ^ (τ / 2) :=
        mul_le_mul_of_nonneg_right (hprefix ρ hρ hρDp hρ1 N n hN hprev) (by positivity)
      _ ≤ 1 / 4 := by linarith [hloss ρ hρ hρDl]
  let bad := fun k => richCoarseCells P T ρ (mesh N k) (eps / 4) t
  let G := avoidCells K T (fun k => grid (mesh N k)) bad
  have hGT : ∀ x, G x ⊆ T x := fun x => avoidCells_subset K T _ bad x
  have hcfgc := cfg_mono_tolerance hρ hρ1.le hηc' hcfg
  obtain ⟨x₀, hx₀⟩ := hcfg.1
  have hmass_bad k (hk : k ∈ K) :
      (∑ x ∈ P, (((T x).filter (fun l => grid (mesh N k) l ∈ bad k)).card : ℝ)) ≤
        ρ ^ τ * (P.card : ℝ) * m := by
    apply fine_mass_of_coarse_mass hcfg.1 hcfg.2.2.2.2.1
      (fun x hx => (hcfg.2.2.2.2.2 x hx).1) (hregT k (hKn k hk)) hx₀
    exact (hrich ρ (mesh N k) hρ hρDc hρ1 (hKmesh k hk).1 (hKmesh k hk).2
      P m T hcfgc (hregP k (hKn k hk)) (hregT k (hKn k hk)) x₀ hx₀).le
  have hret := avoidCells_mass K T (fun k => grid (mesh N k)) bad (fun _ => ρ ^ τ)
    (fun x hx => (hcfg.2.2.2.2.2 x hx).1) hmass_bad
  simp only [sum_const, nsmul_eq_mul] at hret
  have hmass : 3 * (P.card : ℝ) * m / 4 ≤ ∑ x ∈ P, ((G x).card : ℝ) := by
    have hdisc := mul_le_mul_of_nonneg_right hbudget
      (show 0 ≤ (P.card : ℝ) * m by positivity)
    change (1 - (K.card : ℝ) * ρ ^ τ) * (P.card : ℝ) * m ≤ _ at hret
    nlinarith
  have hgood : ∀ k ∈ K, ∀ l ∈ P.biUnion G,
      grid (mesh N k) l ∉ richCoarseCells P T ρ (mesh N k) (eps / 4) t := by
    intro k hk l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp hl).2 k hk
  refine ⟨G, hGT, hmass, ?_, ?_⟩
  swap
  · intro k hkn hlo hhi
    exact hgood k (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hkn), hlo, hhi⟩)
  intro z r hρr hr1
  have hr : 0 < r := hρ.trans_le hρr
  by_cases hlarge : ρ ^ (2 * ζ) ≤ r
  · have hone : 1 ≤ ρ ^ (-eps) * r ^ (s + t) := by
      calc
        1 ≤ ρ ^ (-eps + 2 * ζ * (s + t)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
        _ = ρ ^ (-eps) * (ρ ^ (2 * ζ)) ^ (s + t) := by
          rw [← Real.rpow_mul hρ.le, ← Real.rpow_add hρ]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Real.rpow_nonneg hρ.le _) hlarge hst)
          (Real.rpow_nonneg hρ.le _)
    calc
      _ ≤ ∑ _x ∈ P, (m : ℝ) := by
        apply sum_le_sum
        intro x hx
        rw [← (hcfg.2.2.2.2.2 x hx).1]
        exact Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (hGT x)))
      _ = (P.card : ℝ) * m := by simp
      _ ≤ _ := by
        have hnon : 0 ≤ (P.card : ℝ) * m := by positivity
        nlinarith
  · obtain ⟨k, _, hkn, hrk, hkr⟩ :=
      Submission.Obl.br3_rw_multiscale_of_expansion.exists_mesh_near N 0 n
        (Nat.zero_le _) r (hscale.trans (by linarith)) (by simpa [mesh] using hr1)
    have hkζ : mesh N k ≤ ρ ^ ζ := by
      calc
        _ ≤ B * r := hkr
        _ ≤ B * ρ ^ (2 * ζ) := mul_le_mul_of_nonneg_left (le_of_not_ge hlarge) hB.le
        _ = (B * ρ ^ ζ) * ρ ^ ζ := by
          rw [mul_assoc, ← Real.rpow_add hρ]
          congr 2
          ring
        _ ≤ 1 * ρ ^ ζ := mul_le_mul_of_nonneg_right hsmall1 (Real.rpow_nonneg hρ.le _)
        _ = _ := one_mul _
    have hk : k ∈ K := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hkn), hρr.trans hrk, hkζ⟩
    have hcell := good_cell_mass_le hρ (hρr.trans hrk) (by linarith) hs2 hcfg
      (fun x _ => hGT x) (hgood k hk)
    have hhk : 0 < mesh N k := mesh_pos N k
    have hball := edge_ball_mass_le
      (M := 4 * ρ ^ (-(eps / 4) - η) * (mesh N k) ^ (s + t) * P.card * m)
      (mesh_pos N k) hrk (by positivity) P G hcell z
    have hpower : (mesh N k) ^ (s + t) ≤ B ^ (s + t) * r ^ (s + t) := by
      calc
        _ ≤ (B * r) ^ (s + t) := Real.rpow_le_rpow (mesh_pos N k).le hkr hst
        _ = _ := Real.mul_rpow hB.le hr.le
    have hcoef : 36 * B ^ (s + t) * ρ ^ (-eps / 4 - η) ≤ ρ ^ (-eps) := by
      calc
        _ ≤ 36 * B ^ (s + t) * ρ ^ (-(eps / 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)) (by positivity)
        _ = (36 * B ^ (s + t) * ρ ^ (eps / 2)) * ρ ^ (-eps) := by
          have hp : ρ ^ (-(eps / 2)) = ρ ^ (eps / 2) * ρ ^ (-eps) := by
            rw [← Real.rpow_add hρ]
            congr 1
            ring
          rw [hp]
          ring
        _ ≤ 1 * ρ ^ (-eps) :=
          mul_le_mul_of_nonneg_right hsmall2 (Real.rpow_nonneg hρ.le _)
        _ = _ := one_mul _
    calc
      _ ≤ 9 * (4 * ρ ^ (-(eps / 4) - η) * (mesh N k) ^ (s + t) * P.card * m) := hball
      _ ≤ 9 * (4 * ρ ^ (-(eps / 4) - η) * (B ^ (s + t) * r ^ (s + t)) * P.card * m) := by
        gcongr
      _ = (36 * B ^ (s + t) * ρ ^ (-eps / 4 - η)) * r ^ (s + t) * P.card * m := by ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr.le _))
          (Nat.cast_nonneg P.card)) (Nat.cast_nonneg m)

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
