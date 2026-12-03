-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/MesoscopicReverse.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.Config
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.ReversePrefixes
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.LikelihoodBudget
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.ScaleBudget
import Submission.Obl.br3_rw_multiscale_of_expansion.Windows

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.MesoscopicReverse

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Nonconcentrated)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (roundGrid levels)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)

/-- One original-pair incidence rate gives reverse occupied-cell control at
all mesoscopic original grid scales on one retained graph. All tolerances and
the scale threshold precede the block length. No dual incidence rate or
dual-core condition is used. -/
theorem prune {B : Type*} [DecidableEq B] {s d t ε ζ : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (ht2 : t ≤ 2)
    (hε : 0 < ε) (hζ : 0 < ζ) (hR : Inc s d t) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ (N n : ℕ), 0 < N →
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ρ / 4 < mesh N (n - 1) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane), Cfg ρ η s d P m T →
      (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
        (P.filter (fun z => roundGrid (mesh N k) z = roundGrid (mesh N k) x)).card =
          (P.filter (fun z => roundGrid (mesh N k) z = roundGrid (mesh N k) y)).card) →
      (∀ k : ℕ, k ≤ n → ((P.image (roundGrid (mesh N k))).card : ℝ) ≤
        ρ ^ (-(ε / 4)) * (mesh N k) ^ (-d)) →
      ∀ g : Plane → B,
      (∀ k : ℕ, k ≤ n → ∀ l v : Plane, g l = g v →
        roundGrid (mesh N k) l = roundGrid (mesh N k) v) →
      ∃ G : Plane → Finset Plane, (∀ x, G x ⊆ T x) ∧
        3 * (P.card : ℝ) * m / 4 ≤ ∑ x ∈ P, ((G x).card : ℝ) ∧
        ∀ k : ℕ, k ≤ n → ρ ≤ mesh N k → mesh N k ≤ ρ ^ ζ → ∀ b : B,
          (((P.filter (fun x => ∃ l ∈ G x, g l = b)).image
            (roundGrid (mesh N k))).card : ℝ) ≤
            ρ ^ (-ε) * (mesh N k) ^ (-(d - t)) := by
  classical
  let α := ε / 16
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨ηR, DR, c, hηR, hDR, hc, hrate⟩ := hR α hα
  let μ := min (ε / 64) (min (ηR / 16) (1 / 4))
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hμε : μ ≤ ε / 64 := min_le_left _ _
  have hμη : μ ≤ ηR / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hμ1 : μ ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)
  let ν := ηR / 8
  let η := ζ * ν
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hη : 0 < η := mul_pos hζ hν
  let α' := α + 2 * μ
  obtain ⟨H, hH, hHhalf, hconditions⟩ := LikelihoodBudget.scale_conditions hDR hc hηR hμ hμ1
    (show μ + ν < ηR / 2 by dsimp [ν]; linarith) ht2 hα.le (le_refl α')
  obtain ⟨D₀, hD₀, hsmallH⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power hζ
      (show 0 < 1 / H by positivity)
  obtain ⟨D₁, hD₁, hprefix⟩ :=
    Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning.exists_prefix_loss_budget
      (show 0 < ζ * μ / 4 by positivity)
  obtain ⟨D₂, hD₂, hsmallmass⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < ζ * μ / 4 by positivity) (show (0 : ℝ) < 2 by norm_num)
  refine ⟨η, min D₀ (min D₁ D₂), hη, by positivity, ?_⟩
  intro N n hN ρ hρ hρD hρ1 hprev P m T hcfg hreg hcap g hrefine
  have hρD₀ := hρD.trans_le (min_le_left _ _)
  have hρD₁ := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρD₂ := hρD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hρH : ρ ^ ζ ≤ H := by
    have hh := hsmallH ρ hρ hρD₀
    have hdiv : ρ ^ ζ / H ≤ 1 := by simpa only [one_div_mul_eq_div] using hh
    exact (div_le_one hH).mp hdiv
  let S := (range (n + 1)).filter (fun k => ρ ≤ mesh N k ∧ mesh N k ≤ ρ ^ ζ)
  have hSn (k : ℕ) (hk : k ∈ S) : k ≤ n := by
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)
  have hSlo (k : ℕ) (hk : k ∈ S) : ρ ≤ mesh N k := (mem_filter.mp hk).2.1
  have hShi (k : ℕ) (hk : k ∈ S) : mesh N k ≤ ρ ^ ζ := (mem_filter.mp hk).2.2
  have hSh (k : ℕ) (hk : k ∈ S) : mesh N k ≤ H := (hShi k hk).trans hρH
  let M := fun k => (2 : ℕ) ^ (N * k)
  have hM (k : ℕ) : 0 < M k := by dsimp [M]; positivity
  have hmesh (k : ℕ) : 1 / (M k : ℝ) = mesh N k := by
    simp only [M, Nat.cast_pow, Nat.cast_ofNat, mesh]
  obtain ⟨x₀, hx₀⟩ := hcfg.1
  let π := fun k => (P.filter (fun z =>
    roundGrid (mesh N k) z = roundGrid (mesh N k) x₀)).card
  have hπ (k : ℕ) : 0 < π k := by
    exact card_pos.mpr ⟨x₀, mem_filter.mpr ⟨hx₀, rfl⟩⟩
  have hpop (k : ℕ) (hk : k ∈ S) (y : Plane)
      (hy : y ∈ P.image (roundGrid (1 / (M k : ℝ)))) :
      (CoarseMixture.fibre P (roundGrid (1 / (M k : ℝ))) y).card = π k := by
    rw [hmesh] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hreg k (hSn k hk) x hx x₀ hx₀
  have hC : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
  have hcost (k : ℕ) (hk : k ∈ S) : ρ ^ (-η) ≤ (mesh N k) ^ (-ν) :=
    LikelihoodBudget.point_cost hρ hρ1.le (mesh_pos N k) (hShi k hk) hν.le (le_refl η)
  have hcnd (k : ℕ) (hk : k ∈ S) := hconditions (mesh N k) (mesh_pos N k) (hSh k hk)
  let F := fun k b => roundGrid (mesh N k) (Function.invFun g b)
  have hfg (k : ℕ) (hk : k ∈ S) (l : Plane) :
      roundGrid (1 / (M k : ℝ)) l = F k (g l) := by
    rw [hmesh]
    exact hrefine k (hSn k hk) l _ (Function.invFun_eq ⟨l, rfl⟩).symm
  obtain ⟨G, hGT, hret, hcells⟩ := ReversePrefixes.prune S M
    (fun k => (mesh N k) ^ (t - α')) (fun k => (mesh N k) ^ μ)
    (fun k => (mesh N k) ^ μ) (fun k => levels (mesh N k))
    (fun k _ => hM k) hρ (fun k hk => by rw [hmesh]; exact hSlo k hk) hC
    hs hs2 hd hd2 hc.le
    (fun k _ => Real.rpow_pos_of_pos (mesh_pos N k) _)
    (fun k _ => Real.rpow_pos_of_pos (mesh_pos N k) _)
    (fun k _ => Real.rpow_pos_of_pos (mesh_pos N k) _)
    hrate (fun k hk => by rw [hmesh]; exact (hcnd k hk).1)
    (fun k hk => by rw [hmesh]; exact (hcnd k hk).2.1)
    (fun k hk => by
      rw [hmesh]
      have hhh := mesh_pos N k
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcost k hk) (by norm_num))
        (by positivity)).trans (hcnd k hk).2.2.1)
    (fun k hk => by rw [hmesh]; exact (hcnd k hk).2.2.2.1)
    g F hfg
    P T m π hcfg.1 hcfg.2.2.2.2.1 (fun k _ => hπ k) hpop
    (fun x hx => (hcfg.2.2.2.2.2 x hx).1) hcfg.2.1
    (fun x hx => (hcfg.2.2.2.2.2 x hx).2.1) hcfg.2.2.2.1
    (fun x hx => (hcfg.2.2.2.2.2 x hx).2.2.2.1)
    (fun x hx => (hcfg.2.2.2.2.2 x hx).2.2.2.2)
  have hSnum : (S.card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_range (n + 1))
  have hloss : (∑ k ∈ S, ((levels (mesh N k) : ℝ) * (mesh N k) ^ μ +
      36 / (1 / (M k : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ levels (mesh N k) +
        (mesh N k) ^ μ)) ≤ 1 / 4 := by
    calc
      _ ≤ ∑ k ∈ S, (mesh N k) ^ (μ / 2) := by
        apply sum_le_sum
        intro k hk
        rw [hmesh]
        exact (hcnd k hk).2.2.2.2
      _ ≤ ∑ _k ∈ S, ρ ^ (ζ * μ / 2) := by
        apply sum_le_sum
        intro k hk
        rw [show ζ * μ / 2 = ζ * (μ / 2) by ring, Real.rpow_mul hρ.le]
        exact Real.rpow_le_rpow (mesh_pos N k).le (hShi k hk) (by positivity)
      _ = (S.card : ℝ) * ρ ^ (ζ * μ / 2) := by simp
      _ ≤ ((n : ℝ) + 1) * ρ ^ (ζ * μ / 2) := by gcongr
      _ = (((n : ℝ) + 1) * ρ ^ (ζ * μ / 4)) * ρ ^ (ζ * μ / 4) := by
        rw [mul_assoc, ← Real.rpow_add hρ]
        congr 2
        ring
      _ ≤ (1 / 2) * ρ ^ (ζ * μ / 4) :=
        mul_le_mul_of_nonneg_right (hprefix ρ hρ hρD₁ hρ1 N n hN hprev) (by positivity)
      _ ≤ 1 / 4 := by linarith [hsmallmass ρ hρ hρD₂]
  refine ⟨G, hGT, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_right hloss
      (show 0 ≤ (P.card : ℝ) * m by positivity)
    nlinarith
  · intro k hkn hlo hhi b
    have hk : k ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hkn), hlo, hhi⟩
    have hraw := hcells k hk b
    rw [hmesh] at hraw
    have hh := mesh_pos N k
    have hbase :
        (((P.filter (fun x => ∃ l ∈ G x, g l = b)).image
          (roundGrid (mesh N k))).card : ℝ) ≤
          (mesh N k) ^ (t - α' - μ) * (P.image (roundGrid (mesh N k))).card := by
      apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hh μ)).mp
      calc
        _ ≤ _ := hraw
        _ = _ := by
          rw [show (mesh N k) ^ (t - α') =
            (mesh N k) ^ μ * (mesh N k) ^ (t - α' - μ) by
              rw [← Real.rpow_add hh]; congr 1; ring]
          ring
    have hpositive : 0 ≤ α' + μ := by dsimp [α']; positivity
    have hscalar : ρ ^ (-(ε / 4)) * (mesh N k) ^ (-(α' + μ)) ≤ ρ ^ (-ε) := by
      calc
        _ ≤ ρ ^ (-(ε / 4)) * ρ ^ (-(α' + μ)) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hρ hlo (by linarith)) (by positivity)
        _ = ρ ^ (-(ε / 4) + -(α' + μ)) := (Real.rpow_add hρ _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by
          dsimp [α', α]
          linarith)
    calc
      _ ≤ (mesh N k) ^ (t - α' - μ) *
          (ρ ^ (-(ε / 4)) * (mesh N k) ^ (-d)) :=
        hbase.trans (mul_le_mul_of_nonneg_left (hcap k hkn) (by positivity))
      _ = (ρ ^ (-(ε / 4)) * (mesh N k) ^ (-(α' + μ))) *
          (mesh N k) ^ (-(d - t)) := by
        have heq : (mesh N k) ^ (t - α' - μ) * (mesh N k) ^ (-d) =
            (mesh N k) ^ (-(α' + μ)) * (mesh N k) ^ (-(d - t)) := by
          rw [← Real.rpow_add hh, ← Real.rpow_add hh]
          congr 1
          ring
        calc _ = ρ ^ (-(ε / 4)) *
            ((mesh N k) ^ (t - α' - μ) * (mesh N k) ^ (-d)) := by ring
             _ = _ := by rw [heq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscalar (by positivity)

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.MesoscopicReverse
