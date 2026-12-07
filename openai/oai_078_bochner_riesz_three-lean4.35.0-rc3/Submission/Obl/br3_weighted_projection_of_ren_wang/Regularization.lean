import Mathlib
import Submission.Obl.br3_weighted_projection_of_ren_wang.Graph
import Submission.Obl.br3_weighted_projection_of_ren_wang.Density

namespace Submission.Obl.br3_weighted_projection_of_ren_wang

open Finset

theorem atom_le_one {X : Type*} (P : Finset X) (w : X → ℝ)
    (hw : ∀ x ∈ P, 0 ≤ w x) (hw1 : ∑ x ∈ P, w x ≤ 1) {x : X} (hx : x ∈ P) :
    w x ≤ 1 := (single_le_sum hw hx).trans hw1

/-- After discarding tiny weights, a fixed number of multiplicative weight
levels and finite graph pruning give a common positive degree. -/
theorem regularize_graph {X Y : Type*} (P : Finset X) (B : Finset Y)
    (w : X → ℝ) (u : Y → ℝ) (R : X → Y → Prop)
    [∀ x y, Decidable (R x y)]
    {a β : ℝ} {N : ℕ} (ha : 0 < a) (ha1 : a < 1) (hβ : 0 < β) (hN : 0 < N)
    (hw : ∀ x ∈ P, 0 ≤ w x) (hu : ∀ y ∈ B, 0 ≤ u y)
    (hw1 : ∑ x ∈ P, w x ≤ 1) (hu1 : ∑ y ∈ B, u y ≤ 1)
    (hE : β * (N : ℝ) ^ 2 + a ^ N * ((P.card : ℝ) + B.card) ≤ edgeMass P B w u R) :
    ∃ (U Q : Finset X) (V : Finset Y) (m : ℕ) (E : X → Finset Y) (w₀ u₀ : ℝ),
      U ⊆ P ∧ Q ⊆ U ∧ V ⊆ B ∧ Q.Nonempty ∧ V.Nonempty ∧
      0 < w₀ ∧ 0 < u₀ ∧
      (∀ x ∈ U, a * w₀ ≤ w x ∧ w x ≤ w₀) ∧
      (∀ y ∈ V, a * u₀ ≤ u y ∧ u y ≤ u₀) ∧
      β ≤ edgeMass U V w u R ∧
      β ≤ w₀ * U.card ∧ β ≤ u₀ * V.card ∧
      β * a ^ 2 * U.card * V.card ≤ ∑ x ∈ U, ((V.filter (R x)).card : ℝ) ∧
      (β * a ^ 2 / 2) * U.card ≤ (Q.card : ℝ) ∧
      (β * a ^ 2 / 2) * V.card ≤ (m : ℝ) ∧
      (∀ x ∈ Q, E x ⊆ V.filter (R x) ∧ (E x).card = m) := by
  classical
  let P₁ := P.filter (fun x => a ^ N < w x)
  let B₁ := B.filter (fun y => a ^ N < u y)
  have hP₁ : P₁ ⊆ P := filter_subset _ _
  have hB₁ : B₁ ⊆ B := filter_subset _ _
  have hcut : β * (N : ℝ) ^ 2 ≤ edgeMass P₁ B₁ w u R := by
    have ht := trim_graph P B w u R (pow_nonneg ha.le N) hw hu hw1 hu1
    change edgeMass P B w u R ≤ edgeMass P₁ B₁ w u R + _ at ht
    linarith
  obtain ⟨i, j, U, V, hUP₁, hVB₁, hUw, hVu, hlevels⟩ :=
    select_bipartite_weight_levels P₁ B₁ w u
      (fun x y => if R x y then 1 else 0) ha ha1 hN
      (fun x hx => ⟨(mem_filter.mp hx).2, atom_le_one P w hw hw1 (hP₁ hx)⟩)
      (fun y hy => ⟨(mem_filter.mp hy).2, atom_le_one B u hu hu1 (hB₁ hy)⟩)
  have hUP : U ⊆ P := hUP₁.trans hP₁
  have hVB : V ⊆ B := hVB₁.trans hB₁
  have hlevels' : edgeMass P₁ B₁ w u R ≤ (N : ℝ) ^ 2 * edgeMass U V w u R := by
    simpa only [edgeMass_eq, mul_ite, mul_one, mul_zero] using hlevels
  have hmass : β ≤ edgeMass U V w u R := by
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    nlinarith [hcut.trans hlevels']
  have hUnon : U.Nonempty := by
    by_contra h
    have he : U = ∅ := not_nonempty_iff_eq_empty.mp h
    simp only [he, edgeMass, sum_empty] at hmass
    linarith
  have hVnon : V.Nonempty := by
    by_contra h
    have he : V = ∅ := not_nonempty_iff_eq_empty.mp h
    simp only [he, edgeMass, sum_empty, sum_const_zero] at hmass
    linarith
  let w₀ : ℝ := a ^ i.val
  let u₀ : ℝ := a ^ j.val
  have hw₀ : 0 < w₀ := pow_pos ha _
  have hu₀ : 0 < u₀ := pow_pos ha _
  have hUw' : ∀ x ∈ U, a * w₀ ≤ w x ∧ w x ≤ w₀ := by
    intro x hx
    have hh := hUw x hx
    exact ⟨by simpa only [pow_succ, mul_comm, w₀] using hh.1.le, hh.2⟩
  have hVu' : ∀ y ∈ V, a * u₀ ≤ u y ∧ u y ≤ u₀ := by
    intro y hy
    have hh := hVu y hy
    exact ⟨by simpa only [pow_succ, mul_comm, u₀] using hh.1.le, hh.2⟩
  have hU1 : ∑ x ∈ U, w x ≤ 1 := mass_subset_le_one hw hw1 hUP
  have hV1 : ∑ y ∈ V, u y ≤ 1 := mass_subset_le_one hu hu1 hVB
  have hβw : β ≤ w₀ * U.card := by
    calc
      β ≤ edgeMass U V w u R := hmass
      _ ≤ ∑ x ∈ U, w x := edgeMass_le_left U V w u R
        (fun x hx => hw x (hUP hx)) (fun y hy => hu y (hVB hy)) hV1
      _ ≤ ∑ _x ∈ U, w₀ := sum_le_sum fun x hx => (hUw' x hx).2
      _ = w₀ * U.card := by simp [mul_comm]
  have hβu : β ≤ u₀ * V.card := by
    calc
      β ≤ edgeMass U V w u R := hmass
      _ = edgeMass V U u w (fun y x => R x y) := edgeMass_swap _ _ _ _ _
      _ ≤ ∑ y ∈ V, u y := edgeMass_le_left V U u w _
        (fun y hy => hu y (hVB hy)) (fun x hx => hw x (hUP hx)) hU1
      _ ≤ ∑ _y ∈ V, u₀ := sum_le_sum fun y hy => (hVu' y hy).2
      _ = u₀ * V.card := by simp [mul_comm]
  have hcount : β * a ^ 2 * U.card * V.card ≤
      ∑ x ∈ U, ((V.filter (R x)).card : ℝ) := by
    have hh := edge_density_of_weight_ranges U V w u
      (fun x y => if R x y then 1 else 0) ha hw₀ hu₀ hUw' hVu' hU1 hV1
      (fun x hx y hy => by split_ifs <;> norm_num)
      (by simpa only [edgeMass_eq, mul_ite, mul_one, mul_zero] using hmass)
    simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] using hh
  obtain ⟨Q, m, E, hQU, hQnon, hQcard, hm, hE⟩ :=
    prune_to_common_degree U V R (by positivity : 0 < β * a ^ 2) hUnon hVnon hcount
  exact ⟨U, Q, V, m, E, w₀, u₀, hUP, hQU, hVB, hQnon, hVnon,
    hw₀, hu₀, hUw', hVu', hmass, hβw, hβu, hcount, hQcard, hm, hE⟩

end Submission.Obl.br3_weighted_projection_of_ren_wang
