import Mathlib
import Submission.Obl.hs304_as_polyhedral_refinement.LocalCochains

/-!
# Controlled straight-line homotopies preserve local exactness

On a compact subset `S` of a real normed space, a locally closed cochain `c` has a tolerance
`ε > 0`: whenever a function `f : Y → S` of oscillation `< ε` near every point and a continuous
`g : Y → S` are joined by straight segments inside `S`, local exactness of `f^* c` gives local
exactness of `g^* c`. The segments are cut into a uniform time grid; consecutive grid maps are
contiguous for a Lebesgue radius of the cocycle cover of `S`.
-/

namespace Submission.Obl.hs304_as_polyhedral_refinement

open Set Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A Lebesgue radius for the local cocycle condition on a compact set. -/
theorem exists_cocycle_radius {S : Set E} (hS : IsCompact S) {n : ℕ} (c : Cochain S (n + 1))
    (hc : LocallyZero (cob c)) :
    ∃ δ > 0, ∀ z : S, ∀ v : Fin (n + 2) → S, (∀ i, dist (v i) z < δ) → cob c v = 0 := by
  choose U hUo hzU hU using hc
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set S)) isCompact_univ
    hUo (fun z _ => mem_iUnion.mpr ⟨z, hzU z⟩)
  refine ⟨δ, hδ, fun z v hv => ?_⟩
  obtain ⟨i, hi⟩ := hball z (mem_univ _)
  exact hU i v (fun j => hi (Metric.mem_ball.mpr (hv j)))

theorem controlled_homotopy {S : Set E} (hS : IsCompact S) {n : ℕ} (c : Cochain S (n + 1))
    (hc : LocallyZero (cob c)) :
    ∃ ε > 0, ∀ (Y : Type) [TopologicalSpace Y] (f : Y → S) (g : C(Y, S)),
      (∀ y (t : unitInterval), (1 - (t : ℝ)) • (f y : E) + (t : ℝ) • (g y : E) ∈ S) →
      (∀ y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, ∀ w ∈ U, dist (f z) (f w) < ε) →
      IsExact (fun v => c (f ∘ v)) → IsExact (fun v => c (g ∘ v)) := by
  obtain ⟨δ, hδ, hzero⟩ := exists_cocycle_radius hS c hc
  obtain ⟨B, hB⟩ : ∃ B, ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ B := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hS.isBounded
    exact ⟨C, fun p hp q hq => hC hp hq⟩
  refine ⟨δ / 4, by positivity, ?_⟩
  intro Y _ f g hseg hosc hex
  obtain ⟨k, hk⟩ : ∃ k : ℕ, max B 0 / (δ / 4) < k := exists_nat_gt _
  have hkpos : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have hBk : max B 0 / k < δ / 4 := by
    rw [div_lt_iff₀ hkpos]
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  let τ : ℕ → unitInterval := fun j =>
    ⟨min ((j : ℝ) / k) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  let H : ℕ → Y → S := fun j y =>
    ⟨(1 - (τ j : ℝ)) • (f y : E) + (τ j : ℝ) • (g y : E), hseg y (τ j)⟩
  have hτ0 : (τ 0 : ℝ) = 0 := by simp [τ]
  have hτk : (τ k : ℝ) = 1 := by simp [τ, div_self hkpos.ne']
  have hτj : ∀ j < k, (τ (j + 1) : ℝ) - τ j = 1 / k := by
    intro j hj
    have h1 : ((j : ℝ) + 1) / k ≤ 1 := by
      rw [div_le_one hkpos]
      exact_mod_cast hj
    have h2 : (j : ℝ) / k ≤ 1 :=
      le_trans (div_le_div_of_nonneg_right (by linarith) hkpos.le) h1
    simp only [τ, Nat.cast_add, Nat.cast_one, min_eq_left h1, min_eq_left h2]
    ring
  have H0 : H 0 = f := by
    funext y
    apply Subtype.ext
    simp [H, hτ0]
  have Hk : H k = g := by
    funext y
    apply Subtype.ext
    simp [H, hτk]
  have est1 : ∀ (j : ℕ) (y y' : Y), dist (H j y') (H j y) ≤
      (1 - (τ j : ℝ)) * dist (f y') (f y) + (τ j : ℝ) * dist (g y') (g y) := by
    intro j y y'
    have ht0 : 0 ≤ (τ j : ℝ) := (τ j).2.1
    have ht1 : (τ j : ℝ) ≤ 1 := (τ j).2.2
    rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      dist_eq_norm]
    have h : (H j y' : E) - (H j y : E) = (1 - (τ j : ℝ)) • ((f y' : E) - (f y : E)) +
        (τ j : ℝ) • ((g y' : E) - (g y : E)) := by
      simp only [H, smul_sub]
      abel
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
  have est2 : ∀ (j : ℕ) (y : Y), dist (H (j + 1) y) (H j y) ≤
      |(τ (j + 1) : ℝ) - τ j| * dist (g y) (f y) := by
    intro j y
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have h : (H (j + 1) y : E) - (H j y : E) =
        ((τ (j + 1) : ℝ) - τ j) • ((g y : E) - (f y : E)) := by
      simp only [H, sub_smul, smul_sub]
      abel
    rw [h, norm_smul, Real.norm_eq_abs]
  have hchain := exact_of_finite_chain c H k ?_ (by rw [H0]; exact hex)
  · rwa [Hk] at hchain
  intro j hj y
  obtain ⟨U, hUo, hyU, hU⟩ := hosc y
  have hnear : ∀ y' ∈ U ∩ g ⁻¹' Metric.ball (g y) (δ / 4), dist (H j y') (H j y) < δ / 4 := by
    rintro y' ⟨hy'U, hy'g⟩
    have h1 : dist (f y') (f y) < δ / 4 := hU y' hy'U y hyU
    have h2 : dist (g y') (g y) < δ / 4 := hy'g
    have ht0 : 0 ≤ (τ j : ℝ) := (τ j).2.1
    have ht1 : 0 ≤ 1 - (τ j : ℝ) := sub_nonneg.mpr (τ j).2.2
    calc dist (H j y') (H j y)
        ≤ (1 - (τ j : ℝ)) * dist (f y') (f y) + (τ j : ℝ) * dist (g y') (g y) := est1 j y y'
      _ ≤ (1 - (τ j : ℝ)) * max (dist (f y') (f y)) (dist (g y') (g y)) +
          (τ j : ℝ) * max (dist (f y') (f y)) (dist (g y') (g y)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      _ = max (dist (f y') (f y)) (dist (g y') (g y)) := by ring
      _ < δ / 4 := max_lt h1 h2
  refine ⟨U ∩ g ⁻¹' Metric.ball (g y) (δ / 4),
    Metric.ball (H j y) δ, hUo.inter (Metric.isOpen_ball.preimage g.continuous),
    ⟨hyU, Metric.mem_ball_self (by positivity)⟩, ?_, ?_, ?_⟩
  · intro y' hy'
    have := hnear y' hy'
    rw [Metric.mem_ball]
    linarith
  · intro y' hy'
    have h1 := hnear y' hy'
    have h2 := est2 j y'
    rw [hτj j hj, abs_of_pos (by positivity)] at h2
    have h3 : dist (g y') (f y') ≤ max B 0 :=
      le_trans (hB _ (g y').2 _ (f y').2) (le_max_left _ _)
    have h4 : 1 / (k : ℝ) * dist (g y') (f y') ≤ max B 0 / k := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right h3 hkpos.le
    rw [Metric.mem_ball]
    calc dist (H (j + 1) y') (H j y)
        ≤ dist (H (j + 1) y') (H j y') + dist (H j y') (H j y) := dist_triangle _ _ _
      _ < δ := by linarith
  · intro v hv
    exact hzero (H j y) v (fun i => hv i)

end Submission.Obl.hs304_as_polyhedral_refinement
