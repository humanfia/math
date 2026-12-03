-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralTwoEndsReduction.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.BourgainBoundedExclusion
import Submission.Obl.br3_rw_epsilon_gain.SlopeSelection

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

universe u

open Submission.Lib.BR3Incidence
open Submission.Obl.br3_rw_epsilon_gain.TorusGrid
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open scoped Classical

/-- Quantitative exclusion of fine raw columns with per-line spread. -/
def FineTwoEndsExclusion (d β γ ζ r₀ δ₀ a : ℝ) : Prop := by
  classical
  exact ∀ r δ : ℝ, 0 < r → r ≤ r₀ → 0 < δ → δ < δ₀ → δ ≤ 2 * r ^ a →
      ∀ {ι : Type u} (J : Finset ι) (p : ι → Plane), J.Nonempty →
      (∀ j ∈ J, |p j 0| ≤ 1 ∧ |p j 1 - 4 * p j 0| ≤ 8) →
      (∀ j ∈ J, ∀ k ∈ J, j ≠ k → δ / 1160 ≤ dist (p j) (p k)) →
      (∀ x y R : ℝ, δ ≤ R →
        ((J.filter (fun j => |p j 0 - x| ≤ R ∧ |p j 1 - y| ≤ R)).card : ℝ) ≤
          δ ^ (-ζ) * R ^ d * J.card) →
      ∀ I : Finset ℝ, I.Nonempty → (I.card : ℝ) ≤ r ^ (-7 : ℝ) →
      (∀ y ∈ I, |y| ≤ 4) → ∀ Rel : ℝ → ι → Prop,
      δ ^ ζ * (I.card : ℝ) * J.card ≤
        ((((I ×ˢ J).filter (fun q : ℝ × ι => Rel q.1 q.2))).card : ℝ) →
      (∀ j ∈ J, ∀ x R : ℝ, δ ≤ R →
        ((I.filter (fun y => Rel y j ∧ |y - x| ≤ R)).card : ℝ) ≤
          δ ^ (-ζ) * R ^ β * (I.filter (fun y => Rel y j)).card) →
      ∀ code : ℝ → ι → ℝ,
      (∀ y ∈ I, ∀ j ∈ J, Rel y j → |p j 0 * y + p j 1 - code y j| ≤ δ) →
      (∀ y ∈ I, (((J.filter (Rel y)).image (fun j => ⌊code y j / δ⌋)).card : ℝ) ≤
        δ ^ (-(1 - γ))) →
      (∀ y ∈ I, (((J.filter (Rel y)).image (fun j => ⌊code y j / δ⌋)).card : ℝ) ^ 2 ≤
        δ ^ (-ζ) * J.card) → False

/-- Fine raw columns with per-line spread yield actual coarse separated
Frostman directions, preserving heavy degree and both code budgets. -/
theorem fine_two_ends_reduction {d β γ η D a : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hη : 0 < η) (hD : 0 < D) (ha : 0 < a)
    (hexcl : BoundedLineGraphExclusion.{u} d β γ η D) :
    ∃ ζ r₀ δ₀ : ℝ, 0 < ζ ∧ 0 < r₀ ∧ 0 < δ₀ ∧
      FineTwoEndsExclusion.{u} d β γ ζ r₀ δ₀ a := by
  classical
  let ζ := η / 10
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  let ε := a * η / 100
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨rS, hrS, _, hselect⟩ := SlopeSelection.coarse_frostman_subset hε
  obtain ⟨rT, hrT, _, htransfer⟩ := small_loss_transfer ha hζ
    (by norm_num : (0 : ℝ) ≤ 16) (D := 2) (by norm_num)
  obtain ⟨δS, hδS, hdensity⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := η - ζ) (B := 1 / 2) (by dsimp [ζ]; linarith) (by norm_num)
  refine ⟨ζ, min rS rT, min D (min δS 1), hζ, lt_min hrS hrT,
    lt_min hD (lt_min hδS zero_lt_one), ?_⟩
  intro r δ hr hsmall hδ hδsmall hδr ι J p hJ hbox hsep hline I hI hIcard hIbox Rel hdens hclass
    code hcode hcodecap hcodesq
  have hδD : δ < D := hδsmall.trans_le (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδsmall.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδη : δ ^ (-ζ) ≤ δ ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp [ζ]; linarith)
  let H := heavyCols I J Rel (δ ^ ζ)
  have hHI : H ⊆ I := Finset.filter_subset _ _
  have hHlower := card_heavy_ge I J Rel hJ hdens
  have hIpos : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI.card_pos
  have hHpos : (0 : ℝ) < H.card := by
    have hp : 0 < δ ^ ζ / 2 * (I.card : ℝ) := by positivity
    exact hp.trans_le hHlower
  have hH : H.Nonempty := Finset.card_pos.mp (by exact_mod_cast hHpos)
  let C := 4 / (δ ^ ζ) ^ (2 : ℕ) * δ ^ (-ζ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hHcount : ∀ z R : ℝ, δ ≤ R →
      ((H.filter (fun y => dist y z ≤ R)).card : ℝ) ≤ C * R ^ β * H.card := by
    intro z R hR
    have hRpos : 0 < R := hδ.trans_le hR
    have hh := heavy_frostman (β := β) (ρ₀ := δ) (κ := (I.card : ℝ)) I J Rel
      (Real.rpow_pos_of_pos hδ ζ) hJ (Real.rpow_nonneg hδ.le (-ζ)) (Nat.cast_nonneg _)
      le_rfl hdens (by
        intro j hj z R hR
        have hRp : 0 < R := hδ.trans_le hR
        exact (hclass j hj z R hR).trans (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity))) z R hR (hδ.le.trans hR)
    simpa only [Real.dist_eq] using hh
  have hHcard : (H.card : ℝ) ≤ r ^ (-7 : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hHI)).trans hIcard
  obtain ⟨Q, hQH, hQ, hQsep, hQcount⟩ := hselect r hr (hsmall.trans (min_le_left _ _))
    δ β C hδ hβ hβ1 hC H hH hHcard hHcount
  have hQI : Q ⊆ I := hQH.trans hHI
  have htransfer' : 16 * r ^ (-(2 * ε)) ≤ δ ^ (-ζ) :=
    htransfer r δ (2 * ε) hr (hsmall.trans (min_le_right _ _)) hδ hδr
      (by dsimp [ε, ζ]; nlinarith only [ha, hη])
  have hCeq : 4 * C * r ^ (-(2 * ε)) =
      (16 * r ^ (-(2 * ε))) * δ ^ (-(3 * ζ)) := by
    have he : δ ^ (-ζ) / (δ ^ ζ) ^ (2 : ℕ) = δ ^ (-(3 * ζ)) := by
      rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_sub hδ]
      congr 1
      push_cast
      ring
    dsimp only [C]
    rw [div_mul_eq_mul_div]
    calc
      _ = (16 * r ^ (-(2 * ε))) * (δ ^ (-ζ) / (δ ^ ζ) ^ (2 : ℕ)) := by ring
      _ = _ := by rw [he]
  have hCsmall : 4 * C * r ^ (-(2 * ε)) ≤ δ ^ (-η) := by
    rw [hCeq]
    calc
      _ ≤ δ ^ (-ζ) * δ ^ (-(3 * ζ)) :=
        mul_le_mul_of_nonneg_right htransfer' (Real.rpow_nonneg hδ.le _)
      _ = δ ^ (-(4 * ζ)) := by rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by dsimp [ζ]; linarith)
  have hdensity' : δ ^ η ≤ δ ^ ζ / 2 := by
    have hh := hdensity δ hδ (hδsmall.le.trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have he : δ ^ ζ * δ ^ (η - ζ) = δ ^ η := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    rw [← he]
    exact (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hδ.le _)).trans_eq (by ring)
  refine hexcl δ hδ hδD J p hJ hbox hsep ?_ Q ?_ ?_ ?_ ?_ Rel ?_ code ?_ ?_ ?_
  · intro x y R hR
    have hRpos : 0 < R := hδ.trans_le hR
    exact (hline x y R hR).trans (by
      gcongr)
  · exact hQ
  · exact fun y hy => hIbox y (hQI hy)
  · intro y hy y' hy' hne
    simpa only [Real.dist_eq] using hQsep y hy y' hy' hne
  · intro x R hR
    have hRpos : 0 < R := hδ.trans_le hR
    have hh := hQcount x R hR
    simpa only [Real.dist_eq] using hh.trans (by
      gcongr)
  · rw [card_filter_product_eq_sum]
    calc
      _ = ∑ _y ∈ Q, δ ^ η * (J.card : ℝ) := by simp; ring
      _ ≤ ∑ y ∈ Q, ((J.filter (fun j => Rel y j)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro y hy
        exact (mul_le_mul_of_nonneg_right hdensity' (Nat.cast_nonneg _)).trans
          (Finset.mem_filter.mp (hQH hy)).2
  · exact fun y hy j hj hrel => hcode y (hQI hy) j hj hrel
  · exact fun y hy => hcodecap y (hQI hy)
  · intro y hy
    exact (hcodesq y (hQI hy)).trans (mul_le_mul_of_nonneg_right hδη (Nat.cast_nonneg _))

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
