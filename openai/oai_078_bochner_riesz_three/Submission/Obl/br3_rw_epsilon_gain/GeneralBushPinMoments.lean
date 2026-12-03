-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushPinMoments.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushMoments

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open scoped Classical

/-- The actual distinct pin populations of the coarse tubes have a uniform
second moment, using fine-line spread instead of point-dimension-one spread. -/
theorem single_tube_pin_moment {s θ ν : ℝ} (hs : 0 ≤ s) (hsθ : s < θ)
    (hθ : θ ≤ 1) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      ∀ (r ε₀ ε κ : ℝ) (n : ℕ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
        (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2))
        (tb : ℕ → E2 × E2 → E2 × E2),
      r ≤ r₀ → ε ≤ 1 → ε + κ ≤ ν * (θ - s) / 64 → 0 < n →
      Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb →
      ∀ j : ℕ, j ≤ n → 2 * r ≤ palScale r n j → 26 * palScale r n j ≤ 1 / 2 →
      (∑ t ∈ S.image (fun q => tb j (cls q)),
        (((S.filter (fun q => tb j (cls q) = t)).image Prod.fst).card : ℝ) ^ 2) ≤
        r ^ (-ν) * ((S.image Prod.fst).card : ℝ) ^ 2 := by
  have hβ : 0 < θ - s := sub_pos.mpr hsθ
  have hβ1 : θ - s ≤ 1 := by linarith
  obtain ⟨rM, hrM, _, hmoment⟩ :=
    Submission.Obl.br3_rw_epsilon_gain.GeneralPointMoments.coarsened_cell_moment_uniform
      (by norm_num : (1 : ℝ) ≤ 64) (by norm_num : (0 : ℝ) < 7) hν hν1 hβ hβ1
  obtain ⟨rC, hrC, _, hconstant⟩ :=
    Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound
      2 (show 0 < ν * (θ - s) / 64 by positivity)
  refine ⟨min rM (min rC (1 / 4)), by positivity,
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro r ε₀ ε κ n P D S J₀ cls J₁ tb hsmall hε hbudget hn H j hj hrw hw2
  have hr := H.fail.r_pos
  have hrM' : r ≤ rM := hsmall.trans (min_le_left _ _)
  have hrC' : r ≤ rC := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : r ≤ 1 / 4 := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr1 : r < 1 := by linarith
  let Δ := palScale r n j
  have hΔ : 0 < Δ := palScale_pos hr j
  have hKC : r ^ (-ε) * (2 * r ^ (-κ)) ≤ r ^ (-(ν * (θ - s) / 32)) := by
    calc
      _ = 2 * r ^ (-(ε + κ)) := by
        rw [← mul_assoc, mul_comm (r ^ (-ε)) 2, mul_assoc, ← Real.rpow_add hr]
        congr 2
        ring
      _ ≤ r ^ (-(ν * (θ - s) / 64)) * r ^ (-(ν * (θ - s) / 64)) :=
        mul_le_mul (hconstant r hr hrC')
          (Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)) (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring
  have hm := hmoment r Δ (26 * Δ) (2 * r ^ (-κ)) (r ^ (-ε)) 0
    hr hrM' hΔ (by linarith) (by linarith) hw2 (by nlinarith only [hΔ])
    (by positivity) (by positivity) le_rfl (by positivity) hKC
    S cls (tb j) Prod.fst Prod.fst id
    (H.failS.card_le_seven (hsθ.trans_le hθ).le hθ hε (by linarith))
    (fun q hq ρ hρ => H.closed_line_frostman hβ1 hq hρ)
    (H.bal_pin_tube j hj)
    (fun q _ => by simp)
    (fun _ _ _ _ h => h)
    H.failS.P_norm
    (fun t ht => H.coarse_classes_norm hj ht)
    (fun t ht u hu hne => H.coarse_classes_sep hj ht hu hne)
    (fun q hq => by simpa only [sub_zero] using H.coarse_class_incidence hr1 hn hj hq)
  exact hm


/-- A second moment of the populations assigned to labels bounds the square
of the minimum number of labels seen by a point. -/
theorem bipartite_moment_count {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (P : Finset X) (J : Finset Y) (Q : Y → Finset X) {m C : ℝ}
    (hP : P.Nonempty) (hm : 0 ≤ m) (hQ : ∀ j ∈ J, Q j ⊆ P)
    (hdeg : ∀ p ∈ P, m ≤ ((J.filter (fun j => p ∈ Q j)).card : ℝ))
    (hsecond : (∑ j ∈ J, ((Q j).card : ℝ) ^ 2) ≤ C * (P.card : ℝ) ^ 2) :
    m ^ 2 ≤ C * J.card := by
  have hdouble : (∑ p ∈ P, ((J.filter (fun j => p ∈ Q j)).card : ℝ)) =
      ∑ j ∈ J, ((Q j).card : ℝ) := by
    calc
      _ = ∑ p ∈ P, ∑ j ∈ J, if p ∈ Q j then (1 : ℝ) else 0 := by simp only [sum_boole]
      _ = ∑ j ∈ J, ∑ p ∈ P, if p ∈ Q j then (1 : ℝ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        have heq : P.filter (fun p => p ∈ Q j) = Q j := by
          ext p
          constructor
          · exact fun hp => (mem_filter.mp hp).2
          · exact fun hp => mem_filter.mpr ⟨hQ j hj hp, hp⟩
        simp only [sum_boole, heq]
  have hlow : m * (P.card : ℝ) ≤ ∑ j ∈ J, ((Q j).card : ℝ) := by
    calc
      _ = ∑ _p ∈ P, m := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ P, ((J.filter (fun j => p ∈ Q j)).card : ℝ) := sum_le_sum hdeg
      _ = _ := hdouble
  have hcs : (∑ j ∈ J, ((Q j).card : ℝ)) ^ 2 ≤
      (J.card : ℝ) * ∑ j ∈ J, ((Q j).card : ℝ) ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
      sum_mul_sq_le_sq_mul_sq (R := ℝ) J (fun _ => 1) (fun j => ((Q j).card : ℝ))
  have hbound : (m * (P.card : ℝ)) ^ 2 ≤ (J.card : ℝ) * (C * (P.card : ℝ) ^ 2) :=
    (pow_le_pow_left₀ (mul_nonneg hm (Nat.cast_nonneg _)) hlow 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg _)))
  have hbound' : m ^ 2 * (P.card : ℝ) ^ 2 ≤ (C * J.card) * (P.card : ℝ) ^ 2 := by
    nlinarith only [hbound]
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  exact le_of_mul_le_mul_right hbound' (sq_pos_of_pos hPpos)

/-- Reversing the incidence relation preserves the actual occupied tubes. -/
theorem pinTubes_eq_degree (S : Finset (E2 × E2)) (f g : E2 × E2 → E2 × E2) (p : E2) :
    pinTubes S f g p = (S.image (fun q => g (f q))).filter
      (fun t => p ∈ (S.filter (fun q => g (f q) = t)).image Prod.fst) := by
  ext t
  simp only [pinTubes, mem_image, mem_filter]
  constructor
  · rintro ⟨q, ⟨hq, hqp⟩, hqt⟩
    exact ⟨⟨q, hq, hqt⟩, q, ⟨hq, hqt⟩, hqp⟩
  · rintro ⟨_, q, ⟨hq, hqt⟩, hqp⟩
    exact ⟨q, ⟨hq, hqp⟩, hqt⟩

/-- A dimension-free replacement for the occupied-tube lower bound. -/
theorem coarse_occupied_tubes {s θ ν : ℝ} (hs : 0 ≤ s) (hsθ : s < θ)
    (hθ : θ ≤ 1) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      ∀ (r ε₀ ε κ : ℝ) (n : ℕ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
        (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2))
        (tb : ℕ → E2 × E2 → E2 × E2),
      r ≤ r₀ → ε ≤ 1 → ε + κ ≤ ν * (θ - s) / 64 → 0 < n →
      Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb →
      ∀ j : ℕ, j ≤ n → 2 * r ≤ palScale r n j → 26 * palScale r n j ≤ 1 / 2 →
      ∀ m : ℝ, 0 ≤ m → (∀ p ∈ S.image Prod.fst, m ≤ ((pinTubes S cls (tb j) p).card : ℝ)) →
        m ^ 2 ≤ r ^ (-ν) * (S.image (fun q => tb j (cls q))).card := by
  obtain ⟨r₀, hr₀, hr₀4, hm⟩ := single_tube_pin_moment hs hsθ hθ hν hν1
  refine ⟨r₀, hr₀, hr₀4, ?_⟩
  intro r ε₀ ε κ n P D S J₀ cls J₁ tb hsmall hε hbudget hn H j hj hrw hw2 m hm0 hlow
  have hmoment := hm r ε₀ ε κ n P D S J₀ cls J₁ tb hsmall hε hbudget hn H j hj hrw hw2
  apply bipartite_moment_count (S.image Prod.fst) (S.image (fun q => tb j (cls q)))
    (fun t => (S.filter (fun q => tb j (cls q) = t)).image Prod.fst)
    H.failS.P_ne hm0 (fun _ _ => image_subset_image (filter_subset _ _))
    (fun p hp => ?_) hmoment
  simpa only [pinTubes_eq_degree] using hlow p hp

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
