import Submission.Lib.BR3Incidence

/-!
# An elementary two-lines incidence bound

Adapted from: here:o035

Count far ordered line pairs in each point's attached family. The geometric
product bound controls the common points of such a pair. This proves the Wolff
exponent d/2, with an arbitrary positive loss, for the normalized configurations
used in the planar incidence problem. No expansion hypothesis is needed.
-/

namespace Submission.Lib.BR3Wolff

open scoped BigOperators
open Submission.Lib.BR3Incidence

/-- A ball containing at most half a fiber leaves at least half the fiber outside it. -/
theorem far_count_lower {E : Type*} [PseudoMetricSpace E]
    (F : Finset E) (R : ℝ) (z : E)
    (h : ((F.filter (fun y => dist y z ≤ R)).card : ℝ) ≤ (F.card : ℝ) / 2) :
    (F.card : ℝ) / 2 ≤ ((F.filter (fun y => R < dist y z)).card : ℝ) := by
  classical
  have hc := F.card_filter_add_card_filter_not (fun y => dist y z ≤ R)
  have hc' : ((F.filter (fun y => dist y z ≤ R)).card : ℝ) +
      ((F.filter (fun y => R < dist y z)).card : ℝ) = F.card := by
    exact_mod_cast (by simpa only [not_le] using hc)
  linarith

/-- The double count of incidences between points and far ordered pairs of lines. -/
theorem far_pair_double_count {X Y : Type*} [DecidableEq Y] [PseudoMetricSpace Y]
    (P : Finset X) (T : X → Finset Y) (R : ℝ) :
    (∑ x ∈ P, ((((T x).product (T x)).filter
      (fun q => R < dist q.1 q.2)).card : ℝ)) =
      ∑ q ∈ (P.biUnion T).product (P.biUnion T),
        ((P.filter (fun x => q.1 ∈ T x ∧ q.2 ∈ T x ∧ R < dist q.1 q.2)).card : ℝ) := by
  classical
  let U := (P.biUnion T).product (P.biUnion T)
  let F (x : X) := ((T x).product (T x)).filter (fun q => R < dist q.1 q.2)
  have hsub (x : X) (hx : x ∈ P) : F x ⊆ U := by
    intro q hq
    have hqprod := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    obtain ⟨hq₁, hq₂⟩ := hqprod
    exact Finset.mem_product.mpr
      ⟨Finset.mem_biUnion.mpr ⟨x, hx, hq₁⟩, Finset.mem_biUnion.mpr ⟨x, hx, hq₂⟩⟩
  calc
    _ = ∑ x ∈ P, ∑ q ∈ U, if q ∈ F x then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hf' : U.filter (fun q => q ∈ F x) = F x := by
        ext q
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hq => hsub x hx hq
      simp only [Finset.sum_boole, hf', F]
    _ = ∑ q ∈ U, ∑ x ∈ P, if q ∈ F x then (1 : ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      simp [F, and_assoc]

/-- Every fiber with small ball counts contributes many far ordered pairs. -/
theorem far_pair_card_lower {E : Type*} [PseudoMetricSpace E]
    (F : Finset E) (R : ℝ)
    (h : ∀ z ∈ F, ((F.filter (fun y => dist y z ≤ R)).card : ℝ) ≤ (F.card : ℝ) / 2) :
    (F.card : ℝ) ^ 2 / 2 ≤
      ((((F.product F).filter (fun q => R < dist q.1 q.2)).card : ℕ) : ℝ) := by
  classical
  have heq : ((((F.product F).filter (fun q => R < dist q.1 q.2)).card : ℕ) : ℝ) =
      ∑ z ∈ F, ((F.filter (fun y => R < dist y z)).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one, Finset.sum_filter]
    rw [Finset.product_eq_sprod, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro z hz
    simp only [Finset.sum_boole]
  rw [heq]
  calc
    (F.card : ℝ) ^ 2 / 2 = ∑ _z ∈ F, (F.card : ℝ) / 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum fun z hz => far_count_lower F R z (h z hz)

/-- Far line pairs have few common incident points, by the point ball bound. -/
theorem pair_pin_count_le {ρ η s d M R : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hR : 0 < R) (hR1 : R ≤ 1) (l l' : Plane) :
    ((P.filter (fun x => l ∈ T x ∧ l' ∈ T x ∧ R < dist l l')).card : ℝ) ≤
      ρ ^ (-η) * (32 * ρ / R) ^ d * P.card := by
  classical
  let F := P.filter (fun x => l ∈ T x ∧ l' ∈ T x ∧ R < dist l l')
  have hC : 1 ≤ ρ ^ (-η) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
  have hr : ρ ≤ 32 * ρ / R := by
    apply (le_div_iff₀ hR).mpr
    nlinarith
  by_cases hF : F.Nonempty
  · obtain ⟨z, hz⟩ := hF
    obtain ⟨hzP, hzl, hzl', hfar⟩ := Finset.mem_filter.mp hz
    have hsub : F ⊆ P.filter (fun x => dist x z ≤ 32 * ρ / R) := by
      intro x hx
      obtain ⟨hxP, hxl, hxl', _⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxP, ?_⟩
      apply (le_div_iff₀ hR).mpr
      calc
        dist x z * R ≤ dist l l' * dist x z := by
          nlinarith [dist_nonneg (x := x) (y := z)]
        _ ≤ 32 * ρ := common_lines_distance_product hρ.le
          (h.point_bound x hxP) (h.point_bound z hzP)
          (h.line_bound z hzP l hzl) (h.line_bound z hzP l' hzl')
          (h.incident x hxP l hxl) (h.incident z hzP l hzl)
          (h.incident x hxP l' hxl') (h.incident z hzP l' hzl')
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (h.point_nc.count_le hC hd z (32 * ρ / R) hr)
  · have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card : ℝ) ≤ _
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    positivity

/-- The elementary two-lines count, retaining the useful intermediate scale `R`. -/
theorem far_pair_energy {ρ η s d M R : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (hR : 0 < R) (hρR : ρ ≤ R) (hR1 : R ≤ 1)
    (hsmall : ρ ^ (-η) * R ^ s ≤ 1 / 2) :
    M ^ 2 / 2 ≤ ((P.biUnion T).card : ℝ) ^ 2 * ρ ^ (-η) * (32 * ρ / R) ^ d := by
  classical
  have hM := h.mass_nonneg
  have hn : 0 < (P.card : ℝ) := Nat.cast_pos.mpr h.nonempty.card_pos
  have hlower (x : Plane) (hx : x ∈ P) :
      M ^ 2 / 2 ≤ ((((T x).product (T x)).filter
        (fun q => R < dist q.1 q.2)).card : ℝ) := by
    have hhalf (z : Plane) (hz : z ∈ T x) :
        (((T x).filter (fun y => dist y z ≤ R)).card : ℝ) ≤ ((T x).card : ℝ) / 2 :=
      (h.line_nc x hx z R hρR hR1).trans (by
        nlinarith [mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (T x).card)])
    exact (div_le_div_of_nonneg_right
      ((sq_le_sq₀ hM (Nat.cast_nonneg _)).mpr (h.card_lower x hx)) (by norm_num)).trans
      (far_pair_card_lower (T x) R hhalf)
  have hsum : (P.card : ℝ) * (M ^ 2 / 2) ≤
      ((P.biUnion T).card : ℝ) ^ 2 * ρ ^ (-η) * (32 * ρ / R) ^ d * P.card := by
    calc
      _ = ∑ _x ∈ P, M ^ 2 / 2 := by simp
      _ ≤ ∑ x ∈ P, ((((T x).product (T x)).filter
          (fun q => R < dist q.1 q.2)).card : ℝ) :=
        Finset.sum_le_sum hlower
      _ = ∑ q ∈ (P.biUnion T).product (P.biUnion T),
          ((P.filter (fun x => q.1 ∈ T x ∧ q.2 ∈ T x ∧ R < dist q.1 q.2)).card : ℝ) :=
        far_pair_double_count P T R
      _ ≤ ∑ _q ∈ (P.biUnion T).product (P.biUnion T),
          ρ ^ (-η) * (32 * ρ / R) ^ d * P.card :=
        Finset.sum_le_sum fun q _ => pair_pin_count_le h hρ hρ1 hη hd hR hR1 q.1 q.2
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul]
        ring
  exact (mul_le_mul_iff_right₀ hn).mp (by nlinarith [hsum])



/-- The elementary two-lines bound, with any fixed small exponent loss. -/
theorem wolff_estimate (s d α : ℝ) (hs : 0 < s) (hd : 0 < d) (hα : 0 < α) :
    ∃ η ρ₀ c : ℝ, 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ (P : Finset Plane) (M : ℝ)
        (T : Plane → Finset Plane), Configuration ρ η s d M P T →
        c * ρ ^ (-d / 2 + α) * M ≤ ((P.biUnion T).card : ℝ) := by
  classical
  let τ : ℝ := min (1 / 2) (α / (2 * d))
  have hτ : 0 < τ := lt_min (by norm_num) (div_pos hα (by positivity))
  have hτ1 : τ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hτd : τ * d ≤ α / 2 := by
    have := (le_div_iff₀ (show 0 < 2 * d by positivity)).mp (min_le_right (1 / 2) (α / (2 * d)))
    dsimp [τ]
    nlinarith
  let η : ℝ := min (τ * s / 2) (α / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hβ : 0 < τ * s - η := by
    have := min_le_left (τ * s / 2) (α / 2)
    dsimp [η]
    nlinarith [mul_pos hτ hs]
  let D : ℝ := (1 / 2 : ℝ) ^ (τ * s - η)⁻¹
  have hD : 0 < D := Real.rpow_pos_of_pos (by norm_num) _
  have hsmall (ρ : ℝ) (hρ : 0 < ρ) (hρD : ρ < D) :
      2 * ρ ^ (τ * s - η) ≤ 1 := by
    have hp : ρ ^ (τ * s - η) ≤ (1 / 2 : ℝ) := by
      calc
        _ ≤ (D ^ (τ * s - η)) := Real.rpow_le_rpow hρ.le hρD.le hβ.le
        _ = (1 / 2 : ℝ) := Real.rpow_inv_rpow (by norm_num) hβ.ne'
    linarith
  let c : ℝ := 1 / (2 * (32 : ℝ) ^ d)
  have hC : 0 < (32 : ℝ) ^ d := Real.rpow_pos_of_pos (by norm_num) d
  have hC1 : 1 ≤ (32 : ℝ) ^ d := Real.one_le_rpow (by norm_num) hd.le
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith
  refine ⟨η, min D 1, c, hη, lt_min hD zero_lt_one, hc, ?_⟩
  intro ρ hρ hρsmall P M T hcfg
  have hρ1 : ρ ≤ 1 := (hρsmall.trans_le (min_le_right _ _)).le
  have hρD : ρ < D := hρsmall.trans_le (min_le_left _ _)
  have hR : 0 < ρ ^ τ := Real.rpow_pos_of_pos hρ τ
  have hρR : ρ ≤ ρ ^ τ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hτ1
  have hR1 : ρ ^ τ ≤ 1 := Real.rpow_le_one hρ.le hρ1 hτ.le
  have hRsmall : ρ ^ (-η) * (ρ ^ τ) ^ s ≤ 1 / 2 := by
    have heq : ρ ^ (-η) * (ρ ^ τ) ^ s = ρ ^ (τ * s - η) := by
      rw [← Real.rpow_mul hρ.le, ← Real.rpow_add hρ]
      congr 1
      ring
    rw [heq]
    linarith [hsmall ρ hρ hρD]
  have he := far_pair_energy hcfg hρ hρ1 hη.le hd.le hR hρR hR1 hRsmall
  have hratio : (32 * ρ / ρ ^ τ) ^ d = (32 : ℝ) ^ d * ρ ^ (d - τ * d) := by
    rw [Real.div_rpow (by positivity) hR.le, Real.mul_rpow (by norm_num) hρ.le,
      ← Real.rpow_mul hρ.le, Real.rpow_sub hρ]
    ring
  have hcoef : 2 * (c * ρ ^ (-d / 2 + α)) ^ 2 * ρ ^ (-η) *
      (32 * ρ / ρ ^ τ) ^ d = c * ρ ^ (2 * α - η - τ * d) := by
    rw [hratio, mul_pow, ← Real.rpow_mul_natCast hρ.le]
    have hpow : ρ ^ ((-d / 2 + α) * (2 : ℕ)) * ρ ^ (-η) * ρ ^ (d - τ * d) =
        ρ ^ (2 * α - η - τ * d) := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
      congr 1
      push_cast
      ring
    calc
      _ = (2 * c ^ 2 * (32 : ℝ) ^ d) *
          (ρ ^ ((-d / 2 + α) * (2 : ℕ)) * ρ ^ (-η) * ρ ^ (d - τ * d)) := by ring
      _ = c * ρ ^ (2 * α - η - τ * d) := by
        rw [hpow]
        congr 1
        dsimp [c]
        field_simp
  have hexp : 0 ≤ 2 * α - η - τ * d := by
    have := min_le_right (τ * s / 2) (α / 2)
    dsimp [η]
    linarith
  have hcoef_le : 2 * (c * ρ ^ (-d / 2 + α)) ^ 2 * ρ ^ (-η) *
      (32 * ρ / ρ ^ τ) ^ d ≤ 1 := by
    rw [hcoef]
    calc
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hρ.le hρ1 hexp) hc.le
      _ ≤ 1 := by simpa using hc1
  have hsq : (c * ρ ^ (-d / 2 + α) * M) ^ 2 ≤ ((P.biUnion T).card : ℝ) ^ 2 := by
    have he' := mul_le_mul_of_nonneg_left he
      (show 0 ≤ 2 * (c * ρ ^ (-d / 2 + α)) ^ 2 by positivity)
    have hc' := mul_le_mul_of_nonneg_right hcoef_le
      (sq_nonneg ((P.biUnion T).card : ℝ))
    nlinarith
  have hM := hcfg.mass_nonneg
  exact (sq_le_sq₀ (by positivity) (Nat.cast_nonneg _)).mp hsq


end Submission.Lib.BR3Wolff
