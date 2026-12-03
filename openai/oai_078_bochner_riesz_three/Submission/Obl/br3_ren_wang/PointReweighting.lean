import Submission.Lib.BR3PacketFinite.RelativeEntropy

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.PointReweighting

open Finset
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω X Y : Type*} [Fintype Ω]

/-- Change only the point marginal, keeping the original conditional
law on every selected point fiber. -/
noncomputable def lift (p : Ω → ℝ) (point : Ω → X) (Q : Finset X) (ω : Ω) : ℝ :=
  if point ω ∈ Q then p ω / ((Q.card : ℝ) * fiberMass p point (point ω)) else 0

theorem lift_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (point : Ω → X) (Q : Finset X) (ω : Ω) : 0 ≤ lift p point Q ω := by
  unfold lift
  split_ifs
  · exact div_nonneg (hp ω) (mul_nonneg (Nat.cast_nonneg _) (fiberMass_nonneg p hp _ _))
  · exact le_rfl

/-- The point marginal of the lifted law is exactly uniform. -/
theorem fiberMass_lift_point (p : Ω → ℝ) (point : Ω → X) (Q : Finset X)
    (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 0 < fiberMass p point x) (x : X) :
    fiberMass (lift p point Q) point x = if x ∈ Q then 1 / (Q.card : ℝ) else 0 := by
  have heq : fiberMass (lift p point Q) point x =
      if x ∈ Q then fiberMass p point x / ((Q.card : ℝ) * fiberMass p point x) else 0 := by
    unfold fiberMass lift
    split_ifs with hx
    · rw [sum_div]
      apply sum_congr rfl
      intro ω _
      by_cases hω : point ω = x
      · simp only [hω, hx, ite_true]
        rfl
      · simp only [hω, ite_false, zero_div]
    · apply sum_eq_zero
      intro ω _
      by_cases hω : point ω = x
      · simp only [hω, hx, ite_true, ite_false]
      · simp only [hω, ite_false]
  rw [heq]
  split_ifs with hx
  · field_simp [(Nat.cast_pos.mpr hQ.card_pos : (0 : ℝ) < Q.card).ne', (hpos x hx).ne']
  · rfl

/-- No pointwise lower bound on the old atoms is needed to normalize
the new law; positivity is needed only at selected point fibers. -/
theorem sum_lift (p : Ω → ℝ) (point : Ω → X) (Q : Finset X)
    (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 0 < fiberMass p point x)
    (himage : Q ⊆ univ.image point) : ∑ ω, lift p point Q ω = 1 := by
  let P := univ.image point
  have hfib : (∑ x ∈ P, fiberMass (lift p point Q) point x) = ∑ ω, lift p point Q ω := by
    simpa only [fiberMass, sum_filter] using
      sum_fiberwise_of_maps_to (s := (univ : Finset Ω)) (t := P) (g := point)
        (fun ω hω => mem_image_of_mem point hω) (lift p point Q)
  rw [← hfib]
  simp_rw [fiberMass_lift_point p point Q hQ hpos]
  rw [← sum_filter]
  have hfilter : P.filter (fun x => x ∈ Q) = Q := filter_mem_eq_inter.trans (inter_eq_right.mpr himage)
  rw [hfilter, sum_const, nsmul_eq_mul, mul_one_div, div_self]
  exact (Nat.cast_pos.mpr hQ.card_pos : (0 : ℝ) < Q.card).ne'

/-- The point-marginal domination gives domination of every original
atom, with the same constant. -/
theorem lift_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (point : Ω → X)
    (Q : Finset X) (hQ : Q.Nonempty) {K : ℝ} (hK : 0 < K)
    (hdom : ∀ x ∈ Q, 1 / (Q.card : ℝ) ≤ K * fiberMass p point x) (ω : Ω) :
    lift p point Q ω ≤ K * p ω := by
  unfold lift
  split_ifs with hω
  · have hcard : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQ.card_pos
    have hpY : 0 < fiberMass p point (point ω) := by
      have hh := hdom (point ω) hω
      have hleft : 0 < 1 / (Q.card : ℝ) := one_div_pos.mpr hcard
      nlinarith only [hh, hleft, hK]
    have hh := (div_le_iff₀ hpY).mpr (hdom (point ω) hω)
    have hh' : 1 / ((Q.card : ℝ) * fiberMass p point (point ω)) ≤ K := by
      rw [← div_div]
      exact hh
    simpa only [mul_one_div, mul_comm (p ω) K] using mul_le_mul_of_nonneg_left hh' (hp ω)
  · exact mul_nonneg hK.le (hp ω)

/-- Every conditional observation on a retained point fiber is
unchanged. In particular all original conditional pencil bounds survive. -/
theorem conditional_fiber_lift (p : Ω → ℝ) (point : Ω → X) (line : Ω → Y)
    (Q : Finset X) (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 0 < fiberMass p point x)
    (x : X) (hx : x ∈ Q) (y : Y) :
    fiberMass (lift p point Q) (fun ω => (point ω, line ω)) (x, y) /
        fiberMass (lift p point Q) point x =
      fiberMass p (fun ω => (point ω, line ω)) (x, y) / fiberMass p point x := by
  have heq : fiberMass (lift p point Q) (fun ω => (point ω, line ω)) (x, y) =
      fiberMass p (fun ω => (point ω, line ω)) (x, y) /
        ((Q.card : ℝ) * fiberMass p point x) := by
    unfold fiberMass lift
    rw [sum_div]
    apply sum_congr rfl
    intro ω _
    by_cases hω : (point ω, line ω) = (x, y)
    · obtain ⟨hp, hl⟩ := Prod.mk.inj hω
      simp only [hp, hl, hx, ite_true]
      rfl
    · simp only [hω, ite_false, zero_div]
  rw [heq, fiberMass_lift_point p point Q hQ hpos x, if_pos hx]
  field_simp [(Nat.cast_pos.mpr hQ.card_pos : (0 : ℝ) < Q.card).ne', (hpos x hx).ne']

end Submission.Obl.br3_ren_wang.PointReweighting
