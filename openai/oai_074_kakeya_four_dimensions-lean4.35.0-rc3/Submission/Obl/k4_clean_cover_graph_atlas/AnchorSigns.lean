import Submission.Obl.k4_clean_cover_graph_atlas.RootTests
import Submission.Obl.k4_clean_cover_graph_atlas.Assembly

namespace Submission.Obl.k4_clean_cover_graph_atlas

open MvPolynomial Submission.Lib.K4XInterface

/-- A regular anchor fixes the derivative sign on a short interval. Only the
whole old-block endpoint bound is used; discriminant control is unnecessary here. -/
theorem affine_anchor_sign {c v a b t₀ t K lower η : ℝ}
    (hab : a < b) (hη : 0 ≤ η) (hlower : 0 < lower)
    (ha : |c + v * a| ≤ K) (hb : |c + v * b| ≤ K)
    (hanchor : lower ≤ |c + v * t₀|)
    (hsmall : 4 * K * η ≤ lower) (hnear : |t - t₀| ≤ η * (b - a)) :
    lower / 2 ≤ |c + v * t| ∧ 0 < (c + v * t) * (c + v * t₀) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans ha
  have hv : |v| * (b - a) ≤ 2 * K := by
    have he : v * (b - a) = (c + v * b) - (c + v * a) := by ring
    calc
      |v| * (b - a) = |v * (b - a)| := by rw [abs_mul, abs_of_pos (sub_pos.mpr hab)]
      _ = |(c + v * b) - (c + v * a)| := by rw [he]
      _ ≤ |c + v * b| + |c + v * a| := abs_sub _ _
      _ ≤ 2 * K := by linarith
  have hdiff : |(c + v * t) - (c + v * t₀)| ≤ lower / 2 := by
    have he : (c + v * t) - (c + v * t₀) = v * (t - t₀) := by ring
    rw [he, abs_mul]
    calc
      _ ≤ |v| * (η * (b - a)) := mul_le_mul_of_nonneg_left hnear (abs_nonneg _)
      _ = η * (|v| * (b - a)) := by ring
      _ ≤ η * (2 * K) := mul_le_mul_of_nonneg_left hv hη
      _ ≤ lower / 2 := by nlinarith
  have htriangle : |c + v * t₀| ≤ |c + v * t| + |(c + v * t) - (c + v * t₀)| := by
    have hh := abs_add_le (c + v * t) ((c + v * t₀) - (c + v * t))
    simpa only [add_sub_cancel, abs_sub_comm] using hh
  refine ⟨by linarith, ?_⟩
  have hnonzero : c + v * t₀ ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hanchor
    linarith
  rcases lt_or_gt_of_ne hnonzero with hneg | hpos
  · have htneg : c + v * t < 0 := by
      rw [abs_of_neg hneg] at hanchor
      have hh := (abs_le.mp hdiff).2
      linarith
    exact mul_pos_of_neg_of_neg htneg hneg
  · have htpos : 0 < c + v * t := by
      rw [abs_of_pos hpos] at hanchor
      have hh := (abs_le.mp hdiff).1
      linarith
    exact mul_pos htpos hpos

/-- Apply the anchor sign estimate to a quadratic hidden derivative along an
original trajectory. This recovers a whole-block branch from the incidence floor. -/
theorem quadratic_derivative_anchor_sign {P : MvPolynomial (Fin 4) ℝ}
    (hP : P.totalDegree ≤ 2) (l : ℕ × (Fin 6 → ℝ))
    {a b t₀ t K lower η : ℝ} (hab : a < b) (hη : 0 ≤ η) (hlower : 0 < lower)
    (ha : |eval (gx l a) (pderiv 3 P)| ≤ K)
    (hb : |eval (gx l b) (pderiv 3 P)| ≤ K)
    (hanchor : lower ≤ |eval (gx l t₀) (pderiv 3 P)|)
    (hsmall : 4 * K * η ≤ lower) (hnear : |t - t₀| ≤ η * (b - a)) :
    lower / 2 ≤ |eval (gx l t) (pderiv 3 P)| ∧
      0 < eval (gx l t) (pderiv 3 P) * eval (gx l t₀) (pderiv 3 P) := by
  obtain ⟨c, v, hv⟩ := eval_pderiv_gx_affine hP l
  simp only [hv] at ha hb hanchor ⊢
  exact affine_anchor_sign hab hη hlower ha hb hanchor hsmall hnear

/-- At candidate scales, `4 U² side ≤ 1` makes every regular incidence's
branch sign persist throughout its complete dyadic sub-block. -/
theorem quadratic_derivative_subBlock_sign {P : MvPolynomial (Fin 4) ℝ}
    (hP : P.totalDegree ≤ 2) (l : ℕ × (Fin 6 → ℝ)) {T s₀ j jj : ℕ} {U B t₀ : ℝ}
    (hU : 0 < U) (hB : 0 < B)
    (ha : |eval (gx l ((j : ℝ) / (2 : ℝ) ^ T)) (pderiv 3 P)| ≤ U * B)
    (hb : |eval (gx l (((j : ℝ) + 1) / (2 : ℝ) ^ T)) (pderiv 3 P)| ≤ U * B)
    (ht₀ : t₀ ∈ subBlock T s₀ j jj)
    (hanchor : B / U ≤ |eval (gx l t₀) (pderiv 3 P)|)
    (hsmall : 4 * U ^ 2 * side s₀ ≤ 1) :
    ∀ t ∈ subBlock T s₀ j jj,
      B / (2 * U) ≤ |eval (gx l t) (pderiv 3 P)| ∧
      0 < eval (gx l t) (pderiv 3 P) * eval (gx l t₀) (pderiv 3 P) := by
  intro t ht
  have hab : (j : ℝ) / (2 : ℝ) ^ T < ((j : ℝ) + 1) / (2 : ℝ) ^ T := by
    apply div_lt_div_of_pos_right (by linarith) (by positivity)
  have hsmall' : 4 * (U * B) * side s₀ ≤ B / U := by
    apply (le_div_iff₀ hU).mpr
    calc
      (4 * (U * B) * side s₀) * U = B * (4 * U ^ 2 * side s₀) := by ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hsmall hB.le
      _ = B := mul_one _
  have hnear : |t - t₀| ≤ side s₀ *
      (((j : ℝ) + 1) / (2 : ℝ) ^ T - (j : ℝ) / (2 : ℝ) ^ T) := by
    have he : side s₀ * (((j : ℝ) + 1) / (2 : ℝ) ^ T - (j : ℝ) / (2 : ℝ) ^ T) =
        (((subIdx s₀ j jj : ℝ) + 1) / (2 : ℝ) ^ (T + s₀)) -
          (subIdx s₀ j jj : ℝ) / (2 : ℝ) ^ (T + s₀) := by
      unfold side
      rw [pow_add]
      field_simp
      ring
    rw [he, abs_le]
    obtain ⟨hlo, hhi⟩ := ht
    obtain ⟨h₀lo, h₀hi⟩ := ht₀
    constructor <;> linarith
  have hh := quadratic_derivative_anchor_sign hP l hab (side_pos s₀).le (div_pos hB hU)
    ha hb hanchor hsmall' hnear
  refine ⟨?_, hh.2⟩
  convert hh.1 using 1 <;> ring

end Submission.Obl.k4_clean_cover_graph_atlas
