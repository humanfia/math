import Mathlib
import Submission.Obl.br3_weighted_projection_of_ren_wang.Finite

namespace Submission.Obl.br3_weighted_projection_of_ren_wang

open Finset

noncomputable def edgeMass {X Y : Type*} (P : Finset X) (B : Finset Y)
    (w : X → ℝ) (u : Y → ℝ) (R : X → Y → Prop) : ℝ := by
  classical
  exact ∑ x ∈ P, ∑ y ∈ B, if R x y then w x * u y else 0

theorem edgeMass_eq {X Y : Type*} (P : Finset X) (B : Finset Y)
    (w : X → ℝ) (u : Y → ℝ) (R : X → Y → Prop) [∀ x y, Decidable (R x y)] :
    edgeMass P B w u R = ∑ x ∈ P, ∑ y ∈ B, if R x y then w x * u y else 0 := by
  classical
  unfold edgeMass
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  split_ifs <;> rfl

theorem edgeMass_of_graph {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (P : Finset X) (B : Finset Y) (w : X → ℝ) (u : Y → ℝ) (G : Finset (X × Y)) :
    edgeMass P B w u (fun x y => (x, y) ∈ G) =
      ∑ p ∈ G.filter (fun p => p.1 ∈ P ∧ p.2 ∈ B), w p.1 * u p.2 := by
  classical
  have hcond : edgeMass P B w u (fun x y => (x, y) ∈ G) =
      ∑ x ∈ P, ∑ y ∈ B, if (x, y) ∈ G then w x * u y else 0 := by
    unfold edgeMass
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    split_ifs <;> rfl
  rw [hcond, ← sum_product (f := fun p : X × Y => if p ∈ G then w p.1 * u p.2 else 0),
    ← sum_filter]
  congr 1
  ext p
  simp [and_comm, and_assoc]

theorem edgeMass_nonneg {X Y : Type*} (P : Finset X) (B : Finset Y)
    (w : X → ℝ) (u : Y → ℝ) (R : X → Y → Prop)
    (hw : ∀ x ∈ P, 0 ≤ w x) (hu : ∀ y ∈ B, 0 ≤ u y) :
    0 ≤ edgeMass P B w u R := by
  classical
  apply sum_nonneg
  intro x hx
  apply sum_nonneg
  intro y hy
  split_ifs
  · exact mul_nonneg (hw x hx) (hu y hy)
  · exact le_rfl

theorem edgeMass_swap {X Y : Type*} (P : Finset X) (B : Finset Y)
    (w : X → ℝ) (u : Y → ℝ) (R : X → Y → Prop) :
    edgeMass P B w u R = edgeMass B P u w (fun y x => R x y) := by
  classical
  unfold edgeMass
  rw [sum_comm]
  congr 1
  funext y
  congr 1
  funext x
  simp only [mul_comm]

theorem edgeMass_le_product {X Y : Type*} (P : Finset X) (B : Finset Y)
    (w : X → ℝ) (u : Y → ℝ) (R : X → Y → Prop)
    (hw : ∀ x ∈ P, 0 ≤ w x) (hu : ∀ y ∈ B, 0 ≤ u y) :
    edgeMass P B w u R ≤ (∑ x ∈ P, w x) * (∑ y ∈ B, u y) := by
  classical
  unfold edgeMass
  simp_rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro x hx
  apply sum_le_sum
  intro y hy
  split_ifs <;> first | rfl | exact mul_nonneg (hw x hx) (hu y hy)

theorem mass_subset_le_one {X : Type*} {S P : Finset X} {w : X → ℝ}
    (hw : ∀ x ∈ S, 0 ≤ w x) (hmass : ∑ x ∈ S, w x ≤ 1) (hPS : P ⊆ S) :
    ∑ x ∈ P, w x ≤ 1 := by
  exact (sum_le_sum_of_subset_of_nonneg hPS (fun x hx _ => hw x hx)).trans hmass

theorem edgeMass_le_left {X Y : Type*} (P : Finset X) (B : Finset Y)
    (w : X → ℝ) (u : Y → ℝ) (R : X → Y → Prop)
    (hw : ∀ x ∈ P, 0 ≤ w x) (hu : ∀ y ∈ B, 0 ≤ u y)
    (hu1 : ∑ y ∈ B, u y ≤ 1) : edgeMass P B w u R ≤ ∑ x ∈ P, w x := by
  calc
    _ ≤ (∑ x ∈ P, w x) * (∑ y ∈ B, u y) := edgeMass_le_product P B w u R hw hu
    _ ≤ (∑ x ∈ P, w x) * 1 := mul_le_mul_of_nonneg_left hu1 (sum_nonneg hw)
    _ = _ := mul_one _

theorem select_color {X C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (S : Finset X) (color : X → C) (score : X → ℝ) :
    ∃ c : C, ∑ x ∈ S, score x ≤
      (Fintype.card C : ℝ) * ∑ x ∈ S.filter (fun x => color x = c), score x := by
  classical
  have hC : (Fintype.card C : ℝ) > 0 := Nat.cast_pos.mpr Fintype.card_pos
  have havg : ∑ _c : C, (∑ x ∈ S, score x) / Fintype.card C = ∑ x ∈ S, score x := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hpart : ∑ c : C, ∑ x ∈ S.filter (fun x => color x = c), score x =
      ∑ x ∈ S, score x := sum_fiberwise _ _ _
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le (univ_nonempty (α := C))
    (le_of_eq (havg.trans hpart.symm))
  exact ⟨c, by simpa only [mul_comm] using (div_le_iff₀ hC).mp hc⟩

theorem select_graph_colors {X Y C D : Type*}
    [Fintype C] [Nonempty C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
    (P : Finset X) (B : Finset Y) (color : X → C) (tagColor : Y → D)
    (w : X → ℝ) (u : Y → ℝ) (R : X → Y → Prop) :
    ∃ (c : C) (d : D), edgeMass P B w u R ≤
      (Fintype.card C : ℝ) * Fintype.card D *
        edgeMass (P.filter (fun x => color x = c))
          (B.filter (fun y => tagColor y = d)) w u R := by
  classical
  obtain ⟨c, hc⟩ := select_color P color
    (fun x => ∑ y ∈ B, if R x y then w x * u y else 0)
  let P' := P.filter (fun x => color x = c)
  obtain ⟨d, hd⟩ := select_color B tagColor
    (fun y => ∑ x ∈ P', if R x y then u y * w x else 0)
  refine ⟨c, d, ?_⟩
  change edgeMass P B w u R ≤ (Fintype.card C : ℝ) * Fintype.card D *
    edgeMass P' (B.filter (fun y => tagColor y = d)) w u R
  have hd' : edgeMass P' B w u R ≤ (Fintype.card D : ℝ) *
      edgeMass P' (B.filter (fun y => tagColor y = d)) w u R := by
    rw [edgeMass_swap, edgeMass_swap P' (B.filter _)]
    exact hd
  calc
    _ ≤ (Fintype.card C : ℝ) * edgeMass P' B w u R := hc
    _ ≤ (Fintype.card C : ℝ) * ((Fintype.card D : ℝ) *
        edgeMass P' (B.filter (fun y => tagColor y = d)) w u R) :=
      mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg _)
    _ = _ := by ring

theorem trim_score {X : Type*} (S : Finset X) (w score : X → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hscore : ∀ x ∈ S, score x ≤ w x) :
    ∑ x ∈ S, score x ≤ ∑ x ∈ S.filter (fun x => t < w x), score x + t * S.card := by
  classical
  calc
    _ ≤ ∑ x ∈ S, ((if t < w x then score x else 0) + t) := by
      apply sum_le_sum
      intro x hx
      split_ifs with h
      · linarith
      · linarith [hscore x hx, le_of_not_gt h]
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [mul_comm]

theorem trim_graph {X Y : Type*} (P : Finset X) (B : Finset Y)
    (w : X → ℝ) (u : Y → ℝ) (R : X → Y → Prop) {t : ℝ}
    (ht : 0 ≤ t) (hw : ∀ x ∈ P, 0 ≤ w x) (hu : ∀ y ∈ B, 0 ≤ u y)
    (hw1 : ∑ x ∈ P, w x ≤ 1) (hu1 : ∑ y ∈ B, u y ≤ 1) :
    edgeMass P B w u R ≤
      edgeMass (P.filter (fun x => t < w x)) (B.filter (fun y => t < u y)) w u R +
        t * ((P.card : ℝ) + B.card) := by
  classical
  let P' := P.filter (fun x => t < w x)
  have hP' : P' ⊆ P := filter_subset _ _
  have hleft : edgeMass P B w u R ≤ edgeMass P' B w u R + t * P.card := by
    apply trim_score P w _ ht
    intro x hx
    calc
      _ ≤ ∑ y ∈ B, w x * u y := by
        apply sum_le_sum
        intro y hy
        split_ifs <;> first | rfl | exact mul_nonneg (hw x hx) (hu y hy)
      _ = w x * ∑ y ∈ B, u y := (mul_sum _ _ _).symm
      _ ≤ w x * 1 := mul_le_mul_of_nonneg_left hu1 (hw x hx)
      _ = w x := mul_one _
  have hright : edgeMass P' B w u R ≤
      edgeMass P' (B.filter (fun y => t < u y)) w u R + t * B.card := by
    rw [edgeMass_swap, edgeMass_swap P' (B.filter _)]
    apply trim_score B u _ ht
    intro y hy
    calc
      _ ≤ ∑ x ∈ P', u y * w x := by
        apply sum_le_sum
        intro x hx
        split_ifs <;> first | rfl | exact mul_nonneg (hu y hy) (hw x (hP' hx))
      _ = u y * ∑ x ∈ P', w x := (mul_sum _ _ _).symm
      _ ≤ u y * 1 := mul_le_mul_of_nonneg_left
        (mass_subset_le_one hw hw1 hP') (hu y hy)
      _ = u y := mul_one _
  change edgeMass P B w u R ≤ edgeMass P' (B.filter _) w u R + _
  linarith

end Submission.Obl.br3_weighted_projection_of_ren_wang
