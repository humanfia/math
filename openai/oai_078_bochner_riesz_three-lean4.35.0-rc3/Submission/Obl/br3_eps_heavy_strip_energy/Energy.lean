import Submission.Obl.br3_eps_heavy_strip_energy.Geometry

namespace Submission.Obl.br3_eps_heavy_strip_energy

open Submission.Lib.BR3Incidence
open scoped BigOperators

/-- Discarding the parameters almost parallel to a fixed strip loses at most half a bush. -/
theorem transverse_fiber_card {ρ η s d M a n₀ n₁ : ℝ} {P : Finset Plane}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s)
    (hn : n₀ ^ 2 + n₁ ^ 2 = 1) (ha : a ≤ 1 / 4) (hρa : ρ ≤ a)
    (hsmall : ρ ^ (-η) * (18 * a) ^ s ≤ 1 / 2)
    {x : Plane} (hx : x ∈ P) :
    M / 2 ≤ (((T x).filter (fun l => a < |n₀ + n₁ * l 0|)).card : ℝ) := by
  classical
  let B := (T x).filter (fun l => |n₀ + n₁ * l 0| ≤ a)
  have hbad : (B.card : ℝ) ≤ (T x).card / 2 := by
    by_cases hB : B.Nonempty
    · obtain ⟨l₀, hl₀⟩ := hB
      have hmem := (Finset.mem_filter.mp hl₀).1
      have hpar := (Finset.mem_filter.mp hl₀).2
      have hsub : B ⊆ (T x).filter (fun l => dist l l₀ ≤ 18 * a) := by
        intro l hl
        obtain ⟨hlmem, hlbad⟩ := Finset.mem_filter.mp hl
        exact Finset.mem_filter.mpr ⟨hlmem, parallel_parameters_close hn ha hρa
          (h.point_bound x hx).1 (h.line_bound x hx l hlmem).1 hlbad hpar
          (h.incident x hx l hlmem) (h.incident x hx l₀ hmem)⟩
      have hC : 1 ≤ ρ ^ (-η) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
      calc
        (B.card : ℝ) ≤ (((T x).filter (fun l => dist l l₀ ≤ 18 * a)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        _ ≤ ρ ^ (-η) * (18 * a) ^ s * (T x).card :=
          (h.line_nc x hx).count_le hC hs l₀ (18 * a) (by linarith)
        _ ≤ (1 / 2 : ℝ) * (T x).card :=
          mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)
        _ = _ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty, Nat.cast_zero]
      positivity
  have hpartition :
      ((T x).filter (fun l => a < |n₀ + n₁ * l 0|)).card + B.card = (T x).card := by
    simpa only [not_lt] using Finset.card_filter_add_card_filter_not
      (s := T x) (p := fun l => a < |n₀ + n₁ * l 0|)
  have hcast : (((T x).filter (fun l => a < |n₀ + n₁ * l 0|)).card : ℝ) +
      B.card = (T x).card := by exact_mod_cast hpartition
  linarith [h.card_lower x hx]

/-- Restricting collisions to distance `R` permits a larger energy exponent. -/
theorem localized_inter_card_le {ρ η s d M t R : ℝ} {P : Finset Plane}
    {T V : Plane → Finset Plane} (h : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η)
    (hs : 0 ≤ s) (hst : s ≤ t) (hs1 : s ≤ 1) (hρR : ρ ≤ R)
    {x y : Plane} (hx : x ∈ P) (hy : y ∈ P)
    (hVx : V x ⊆ T x) (hVy : V y ⊆ T y)
    (hclose : ((V x) ∩ (V y)).Nonempty → dist x y ≤ R) :
    (((V x) ∩ (V y)).card : ℝ) ≤
      (64 * ρ ^ (-η) * ρ ^ s * R ^ (t - s) * M) *
        (clippedDistance ρ x y) ^ (-t) := by
  classical
  by_cases hne : ((V x) ∩ (V y)).Nonempty
  · have hD : 0 < clippedDistance ρ x y :=
      hρ.trans_le (clippedDistance_bounds hρ1 x y).1
    have hDR : clippedDistance ρ x y ≤ R :=
      max_le hρR ((min_le_right 1 (dist x y)).trans (hclose hne))
    have hkernel : (clippedDistance ρ x y) ^ (-s) ≤
        R ^ (t - s) * (clippedDistance ρ x y) ^ (-t) := by
      calc
        _ = (clippedDistance ρ x y) ^ (t - s) * (clippedDistance ρ x y) ^ (-t) := by
          rw [← Real.rpow_add hD]
          congr 1
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hD.le hDR (sub_nonneg.mpr hst)) (by positivity)
    calc
      _ ≤ (((T x) ∩ (T y)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter hVx hVy)
      _ ≤ 64 * ρ ^ (-η) * ρ ^ s * (clippedDistance ρ x y) ^ (-s) * M :=
        h.inter_card_le hρ hρ1 hη hs le_rfl hs1 hx hy
      _ ≤ 64 * ρ ^ (-η) * ρ ^ s *
          (R ^ (t - s) * (clippedDistance ρ x y) ^ (-t)) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkernel (by positivity)) h.mass_nonneg
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have hR : 0 < R := hρ.trans_le hρR
    have hM := h.mass_nonneg
    have hD : 0 < clippedDistance ρ x y :=
      hρ.trans_le (clippedDistance_bounds hρ1 x y).1
    positivity

/-- A localized incidence family expands by the truncated Frostman energy bound. -/
theorem localized_union_bound {ρ η s d M t R A : ℝ} {P Q : Finset Plane}
    {T V : Plane → Finset Plane} (h : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η)
    (hs : 0 ≤ s) (hst : s ≤ t) (htd : t < d) (hs1 : s ≤ 1)
    (hρR : ρ ≤ R) (hM : 0 < M) (hA : 0 < A)
    (hQP : Q ⊆ P) (hmass : A * P.card ≤ (Q.card : ℝ))
    (hV : ∀ x ∈ Q, V x ⊆ T x ∧ M / 2 ≤ ((V x).card : ℝ))
    (hclose : ∀ x ∈ Q, ∀ y ∈ Q,
      ((V x) ∩ (V y)).Nonempty → dist x y ≤ R) :
    A * M ≤ (256 * energyConstant d t) * (ρ ^ (-η)) ^ 2 *
      ρ ^ s * R ^ (t - s) * ((P.biUnion T).card : ℝ) := by
  classical
  have hC : 1 ≤ ρ ^ (-η) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
  have hK := energyConstant_pos htd
  have hR := hρ.trans_le hρR
  have hP : 0 < (P.card : ℝ) := Nat.cast_pos.mpr h.nonempty.card_pos
  have hQ : 0 < (Q.card : ℝ) := (mul_pos hA hP).trans_le hmass
  let B : ℝ := 64 * ρ ^ (-η) * ρ ^ s * R ^ (t - s) * M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hrow (x : Plane) (hx : x ∈ Q) :
      ∑ y ∈ Q, (((V x) ∩ (V y)).card : ℝ) ≤
        B * (ρ ^ (-η) * P.card * energyConstant d t) := by
    have he : ∑ y ∈ P, (clippedDistance ρ x y) ^ (-t) ≤
        ρ ^ (-η) * P.card * energyConstant d t := by
      rw [← Finset.sum_coe_sort P (fun y : Plane => (clippedDistance ρ x y) ^ (-t))]
      exact h.point_nc.clipped_energy hρ hρ1 hC (hs.trans hst) htd x
    calc
      _ ≤ ∑ y ∈ Q, B * (clippedDistance ρ x y) ^ (-t) := by
        apply Finset.sum_le_sum
        intro y hy
        exact localized_inter_card_le h hρ hρ1 hη hs hst hs1 hρR
          (hQP hx) (hQP hy) (hV x hx).1 (hV y hy).1 (hclose x hx y hy)
      _ = B * ∑ y ∈ Q, (clippedDistance ρ x y) ^ (-t) := (Finset.mul_sum _ _ _).symm
      _ ≤ B * ∑ y ∈ P, (clippedDistance ρ x y) ^ (-t) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hQP
          (fun y _ _ => Real.rpow_nonneg
            (hρ.trans_le (clippedDistance_bounds hρ1 x y).1).le _)) hB
      _ ≤ _ := mul_le_mul_of_nonneg_left he hB
  have hcollision : ∑ x ∈ Q, ∑ y ∈ Q, (((V x) ∩ (V y)).card : ℝ) ≤
      (64 * energyConstant d t * (ρ ^ (-η)) ^ 2 * ρ ^ s * R ^ (t - s)) *
        M * Q.card * P.card := by
    calc
      _ ≤ ∑ _x ∈ Q, B * (ρ ^ (-η) * P.card * energyConstant d t) :=
        Finset.sum_le_sum hrow
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; dsimp [B]; ring
  have hsum : (Q.card : ℝ) * (M / 2) ≤ ∑ x ∈ Q, ((V x).card : ℝ) := by
    calc
      _ = ∑ _x ∈ Q, M / 2 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => (hV x hx).2)
  have hU : ((Q.biUnion V).card : ℝ) ≤ (P.biUnion T).card := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro l hl
    obtain ⟨x, hx, hlx⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x, hQP hx, (hV x hx).1 hlx⟩
  have hsum0 : 0 ≤ ∑ x ∈ Q, ((V x).card : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hmass0 : 0 ≤ (Q.card : ℝ) * (M / 2) := by positivity
  have hsquare : ((Q.card : ℝ) * (M / 2)) ^ 2 ≤
      (∑ x ∈ Q, ((V x).card : ℝ)) ^ 2 :=
    (sq_le_sq₀ hmass0 hsum0).mpr hsum
  have henergy0 : 0 ≤ ∑ x ∈ Q, ∑ y ∈ Q, (((V x) ∩ (V y)).card : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  have hcs_upper := mul_le_mul hU hcollision henergy0 (Nat.cast_nonneg (α := ℝ) _)
  have hcs : ((Q.card : ℝ) * (M / 2)) ^ 2 ≤
      ((P.biUnion T).card : ℝ) *
        ((64 * energyConstant d t * (ρ ^ (-η)) ^ 2 * ρ ^ s * R ^ (t - s)) *
          M * Q.card * P.card) :=
    hsquare.trans ((incidence_cauchy Q V).trans hcs_upper)
  let C : ℝ := 256 * energyConstant d t * (ρ ^ (-η)) ^ 2 * ρ ^ s * R ^ (t - s)
  have hcancel : (Q.card : ℝ) * M ≤ C * ((P.biUnion T).card : ℝ) * P.card := by
    apply le_of_mul_le_mul_left (a := (Q.card : ℝ) * M) _ (by positivity)
    dsimp [C]
    nlinarith only [hcs]
  apply le_of_mul_le_mul_left (a := (P.card : ℝ)) _ hP
  calc
    (P.card : ℝ) * (A * M) = (A * (P.card : ℝ)) * M := by ring
    _ ≤ (Q.card : ℝ) * M := mul_le_mul_of_nonneg_right hmass hM.le
    _ ≤ C * ((P.biUnion T).card : ℝ) * P.card := hcancel
    _ = _ := by dsimp [C]; ring

end Submission.Obl.br3_eps_heavy_strip_energy
