-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/UniformProfileIntegerTubeCount.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.UniformIntegerTubeCount
import Submission.Obl.br3_ren_wang.WeightedChart.OriginalPencilCertificates

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_mono)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open ProfileSelection (gridLogProfile)
open scoped Classical

/-- Finite pencil-profile certificates with additive slack give the
actual ALL-NATURAL-cut tube count. The head certificate follows from the original
Frostman law; the coarse and fine certificates come from one original
pencil, whose occupied counts are common to all source points. The same
positive allowance controls the source and both finite profile errors. -/
theorem uniform_profile_integer_tube_count {γ s α β ε ℓ : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (hε : 0 < ε) (hℓ : 0 < ℓ) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      d ≤ 2 → Supercritical.Source ρ η s d N n P m T →
      ∀ a k qL : ℕ, qL ≤ n → ρ ≤ mesh N qL → a + k ≤ qL →
      ℓ * Real.log (1 / ρ) ≤ ((qL : ℝ) - a - k) * ((N : ℝ) * Real.log 2) →
      ∀ x₀ ∈ P,
      (∀ j ≤ k, α * j ≤ gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0 + η * qL) →
      (∀ u : ℕ, k ≤ u → a + u ≤ qL →
        β * (u - k : ℕ) ≤ gridLogProfile N (T x₀) u - gridLogProfile N (T x₀) k + η * qL) →
      ∀ (h : ℕ → ℝ) (C G : ℝ),
      (∀ j ≤ qL, ((N : ℝ) * Real.log 2) * h j =
        Real.log (((P.image (blockGrid N j)).card : ℝ)) - C) →
      (∀ oP oQ u v p q r z : ℕ,
        oP ≤ oQ → oQ ≤ a → u ≤ v → a + v + k ≤ qL →
        a + u ≤ p → p ≤ q → q ≤ a + u + k →
        a + v ≤ r → r ≤ z → z ≤ a + v + k →
        G ≤ fullIntegerBallCost h s α γ (β / 2 - γ) qL a k oP oQ u v p q r z) →
      Real.log (m : ℝ) + ((N : ℝ) * Real.log 2) * G - ε * Real.log (1 / ρ) ≤
        Real.log ((P.biUnion T).card : ℝ) := by
  obtain ⟨ηB, hηB, hfamily⟩ := uniform_integer_tube_count
    hγ hs hs1 hα hα1 hβ hβ1 hbase hend hε hℓ
  let η := ηB / 2
  have hη : 0 < η := half_pos hηB
  have hηB' : η ≤ ηB := by dsimp only [η]; linarith only [hηB]
  obtain ⟨Dprefix, hDprefix, hprefixBudget⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := ηB / 2) (B := 1 / 18) (half_pos hηB) (by norm_num)
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨Dcount, hDcount, hcount⟩ := hfamily N hN
  refine ⟨min Dcount Dprefix, lt_min hDcount hDprefix, ?_⟩
  intro ρ hρ hρD hρ1 n hscale d P m T hd src a k qL hqn hρq hfit hdepth x₀ hx₀
    hcoarse htail h C G hmatch hgain
  have hρCount : ρ < Dcount := hρD.trans_le (min_le_left _ _)
  have hρPrefix : ρ ≤ Dprefix := hρD.le.trans (min_le_right _ _)
  have hbudget : 18 * ρ ^ (ηB / 2) ≤ 1 := by
    have hh := hprefixBudget ρ hρ hρPrefix
    linarith only [hh]
  have hhead : ∀ x ∈ P, ∀ j ≤ a,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-ηB) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card := by
    intro x hx j hj
    exact src.regular.original_pencil_prefix_allowance hρ hρ1 hη.le hs.le hs1
      le_rfl hbudget x hx j (hρq.trans (mesh_mono N (by omega)))
  have hcoarseB : ∀ x ∈ P, ∀ j ≤ k,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-ηB) * (mesh N j) ^ α * ((T x).image (blockGrid N j)).card := by
    intro x hx j hj
    have hh := original_pencil_certificate_of_profile_slack src.regular hN hρ hρq hqn
      (Nat.zero_le qL) (by omega : j ≤ qL) hηB.le hηB' hx₀
      (by simpa only [Nat.sub_zero] using hcoarse j hj) x hx
    simpa only [Nat.sub_zero] using hh
  have htailB : ∀ x ∈ P, ∀ u : ℕ, k ≤ u → a + u ≤ qL →
      (((T x).image (blockGrid N k)).card : ℝ) ≤
        ρ ^ (-ηB) * (mesh N (u - k)) ^ β * ((T x).image (blockGrid N u)).card := by
    intro x hx u hku huq
    exact original_pencil_certificate_of_profile_slack src.regular hN hρ hρq hqn
      (by omega : k ≤ qL) (by omega : u ≤ qL) hηB.le hηB' hx₀
      (htail u hku huq) x hx
  exact hcount ρ hρ hρCount hρ1 n hscale s d P m T hs.le hs1 hd
    (src.mono_eta hρ hρ1.le hηB') a k qL hqn hρq hfit hdepth
    hhead hcoarseB htailB h C G hmatch hgain

end Submission.Obl.br3_ren_wang.WeightedChart
