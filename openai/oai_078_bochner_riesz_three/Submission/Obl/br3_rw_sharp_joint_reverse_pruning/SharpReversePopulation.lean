/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/SharpReversePopulation.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.SharpCellPopulation
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.ReversePopulation

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)

namespace Pruning

/-- Sharp reverse-fibre populations at every radius, for a small point-prefix
allowance chosen before the block length. All estimates retain the original
point normalization, including after the incidence pruning. -/
theorem sharp_reverse_population {s d t eps : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (ht : 0 ≤ t) (hσ : 0 ≤ d - t) (heps : 0 < eps) (hR : RWBound s d t) :
    ∃ θ η : ℝ, 0 < θ ∧ 0 < η ∧ η ≤ eps / 64 ∧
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
        ∀ (l z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          (((P.filter (fun x => l ∈ G x)).filter (fun x => dist x z ≤ r)).card : ℝ) ≤
            ρ ^ (-eps) * r ^ (d - t) * P.card * ρ ^ t := by
  let ζ := min (1 / 8) (eps / (16 * (t + 1)))
  have hζ : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hζ8 : ζ ≤ 1 / 8 := min_le_left _ _
  have hζeps : ζ ≤ eps / (16 * (t + 1)) := min_le_right _ _
  have hζt : ζ * t ≤ eps / 16 := by
    have h := (le_div_iff₀ (by positivity : 0 < 16 * (t + 1))).mp hζeps
    nlinarith
  have hζ1 : 0 < 1 - ζ := by linarith
  obtain ⟨θ, η, hθ, hη, hηeps, hcells⟩ := sharp_cell_population hs hs1 hd hd2
    (show 0 < eps / 4 by positivity) hζ hζ8 hR
  have hηeps' : η ≤ eps / 64 := by linarith
  have hfine : η + ζ * t ≤ eps := by linarith
  refine ⟨θ, η, hθ, hη, hηeps', ?_⟩
  intro C hC N hN
  obtain ⟨Dc, hDc, hcell⟩ := hcells C hC N hN
  obtain ⟨D₁, hD₁, hsmall₁⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power hζ1
      (show 0 < 4 * (2 : ℝ) ^ N by positivity)
  obtain ⟨D₂, hD₂, hsmall₂⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < eps - eps / 4 by linarith)
      (show 0 < (8 * (2 : ℝ) ^ N + 2) ^ 2 + 9 * ((2 : ℝ) ^ N) ^ (d - t) by positivity)
  refine ⟨min Dc (min D₁ D₂), by positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev J hJ hJcost P m T hP hm hPbox hPcard hPfrost hT hregP hregT hprefix
  obtain ⟨hρDc, hρDrest⟩ := lt_min_iff.mp hρD
  obtain ⟨hρD₁, hρD₂⟩ := lt_min_iff.mp hρDrest
  obtain ⟨G, hGT, hmass, hgood⟩ := hcell ρ hρ hρDc hρ1 n hscale hprev J hJ hJcost
    P m T hP hm hPbox hPcard hPfrost hT hregP hregT hprefix
  exact ⟨G, hGT, hmass, reverse_population_of_cells hρ hρ1 ht hσ hfine N n hscale
    (hsmall₁ ρ hρ hρD₁) (hsmall₂ ρ hρ hρD₂) P T G hGT hPfrost hgood⟩

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
