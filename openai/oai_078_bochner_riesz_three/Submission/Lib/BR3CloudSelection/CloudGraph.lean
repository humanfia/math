-- Adapted from: here:o163
-- Own code of x0596, developed in Submission/Obl/br3_eps_regular_pin_chart/CloudGraph.lean.
import Submission.Lib.BR3CloudSelection.JointRefinement

/-!
# Biregular actual pin-cloud graphs

The graph is the original assigned incidence graph, so every retained line
cloud remains a subset of its original cloud. Simultaneous refinement keeps
one point support and one line support, and charges the retained fraction on
every surviving fine line.
-/

namespace Submission.Lib.BR3CloudSelection

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
  (Balanced leafFiber leafFiber_pos)

section FiniteGraph

variable {X L : Type*} [DecidableEq X] [DecidableEq L]

noncomputable def labelCloud (H : Finset (X × L)) (l : L) : Finset X :=
  (H.filter (fun p => p.2 = l)).image Prod.fst

theorem mem_labelCloud (H : Finset (X × L)) (x : X) (l : L) :
    x ∈ labelCloud H l ↔ (x, l) ∈ H := by
  constructor
  · intro hx
    obtain ⟨p, hp, hpx⟩ := mem_image.mp hx
    obtain ⟨hpH, hpl⟩ := mem_filter.mp hp
    have heq : p = (x, l) := Prod.ext hpx hpl
    simpa only [heq] using hpH
  · intro hx
    exact mem_image.mpr ⟨(x, l), mem_filter.mpr ⟨hx, rfl⟩, rfl⟩

theorem card_labelCloud (H : Finset (X × L)) (l : L) :
    (labelCloud H l).card = (H.filter (fun p => p.2 = l)).card := by
  apply card_image_of_injOn
  intro p hp q hq heq
  exact Prod.ext heq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

theorem sum_card_labelCloud (H : Finset (X × L)) :
    (∑ l ∈ H.image Prod.snd, ((labelCloud H l).card : ℝ)) = H.card := by
  simp_rw [card_labelCloud]
  exact_mod_cast (card_eq_sum_card_image Prod.snd H).symm

theorem labelCloud_nonempty (H : Finset (X × L)) {l : L}
    (hl : l ∈ H.image Prod.snd) : (labelCloud H l).Nonempty := by
  obtain ⟨p, hp, hpl⟩ := mem_image.mp hl
  refine ⟨p.1, (mem_labelCloud H p.1 l).mpr ?_⟩
  simpa only [← hpl] using hp

theorem labelCloud_subset_pointSupport (H : Finset (X × L)) (l : L) :
    labelCloud H l ⊆ H.image Prod.fst := by
  intro x hx
  exact mem_image_of_mem Prod.fst ((mem_labelCloud H x l).mp hx)

theorem card_point_degree (H : Finset (X × L)) (x : X) :
    ((H.image Prod.snd).filter (fun l => x ∈ labelCloud H l)).card =
      (H.filter (fun p => p.1 = x)).card := by
  have heq : (H.image Prod.snd).filter (fun l => x ∈ labelCloud H l) =
      (H.filter (fun p => p.1 = x)).image Prod.snd := by
    ext l
    simp only [mem_filter, mem_labelCloud]
    constructor
    · intro h
      exact mem_image.mpr ⟨(x, l), mem_filter.mpr ⟨h.2, rfl⟩, rfl⟩
    · intro h
      obtain ⟨p, hp, hpl⟩ := mem_image.mp h
      obtain ⟨hpH, hpx⟩ := mem_filter.mp hp
      refine ⟨mem_image.mpr ⟨p, hpH, hpl⟩, ?_⟩
      have heq : p = (x, l) := Prod.ext hpx hpl
      simpa only [heq] using hpH
  rw [heq]
  apply card_image_of_injOn
  intro p hp q hq heq
  exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) heq

theorem leafFiber_line_card (H : Finset (X × L)) (p : X × L) :
    (leafFiber H Prod.snd p).card = (labelCloud H p.2).card := by
  rw [card_labelCloud]
  congr 1
  ext q
  simp only [leafFiber, mem_filter]

theorem leafFiber_point_card (H : Finset (X × L)) (p : X × L) :
    (leafFiber H Prod.fst p).card =
      ((H.image Prod.snd).filter (fun l => p.1 ∈ labelCloud H l)).card := by
  rw [card_point_degree]
  congr 1
  ext q
  simp only [leafFiber, mem_filter]

end FiniteGraph

/-- One reference fiber and comparability give common positive degree bounds.
The condition `c*A^2<=1` pays for using the same upper population everywhere. -/
theorem balanced_common_bounds {X L : Type*} [DecidableEq X]
    {H : Finset X} {f : X → L} {A c : ℝ}
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hbudget : c * A ^ 2 ≤ 1)
    (hbal : Balanced H f A) {x₀ : X} (hx₀ : x₀ ∈ H) {x : X} (hx : x ∈ H) :
    c * (A * (leafFiber H f x₀).card) ≤ (leafFiber H f x).card ∧
      (leafFiber H f x).card ≤ A * (leafFiber H f x₀).card := by
  refine ⟨?_, hbal x hx x₀ hx₀⟩
  calc
    _ ≤ c * (A * (A * (leafFiber H f x).card)) := by
      gcongr
      exact hbal x₀ hx₀ x hx
    _ = (c * A ^ 2) * (leafFiber H f x).card := by ring
    _ ≤ 1 * (leafFiber H f x).card :=
      mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _)
    _ = _ := one_mul _

/-- Generic near-biregular selection on the original assigned clouds. -/
theorem cloud_graph_refinement :
    ∀ α : ℝ, 0 < α → ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (X L : Type) [DecidableEq X] [DecidableEq L]
        (P : Finset X) (W : Finset L) (Q : L → Finset X),
      (P.card : ℝ) ≤ ρ ^ (-4 : ℝ) → (W.card : ℝ) ≤ ρ ^ (-4 : ℝ) →
      W.Nonempty → (∀ l ∈ W, (Q l).Nonempty ∧ Q l ⊆ P) →
      ∃ (A : Finset X) (B : Finset L) (S : L → Finset X) (M K : ℝ),
        A ⊆ P ∧ B ⊆ W ∧ A.Nonempty ∧ B.Nonempty ∧ 0 < M ∧ 0 < K ∧
        ρ ^ α * (∑ l ∈ W, ((Q l).card : ℝ)) ≤ ∑ l ∈ B, ((S l).card : ℝ) ∧
        (∀ l ∈ B, (S l).Nonempty ∧ S l ⊆ Q l ∧ S l ⊆ A ∧
          ρ ^ α * ((Q l).card : ℝ) ≤ ((S l).card : ℝ) ∧
          ρ ^ α * K ≤ ((S l).card : ℝ) ∧ ((S l).card : ℝ) ≤ K) ∧
        (∀ x ∈ A, ρ ^ α * M ≤ ((B.filter (fun l => x ∈ S l)).card : ℝ) ∧
          ((B.filter (fun l => x ∈ S l)).card : ℝ) ≤ M) := by
  intro α hα
  let ε := α / 8
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨D, hD, hD1, hreg⟩ := exists_joint_refinement ε hε 1
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 X L _ _ P W Q hPcap hWcap hW hQ
  classical
  have hρsq : 0 < ρ ^ 2 := by positivity
  have hsq (t : ℝ) : (ρ ^ 2) ^ t = ρ ^ (2 * t) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]
    norm_num
  have hρsqD : ρ ^ 2 ≤ D := by
    have hself : ρ ^ 2 ≤ ρ := by nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le)]
    exact hself.trans hρD.le
  let H := (P ×ˢ W).filter (fun p => p.1 ∈ Q p.2)
  have hH : H.Nonempty := by
    obtain ⟨l, hl⟩ := hW
    obtain ⟨x, hx⟩ := (hQ l hl).1
    exact ⟨(x, l), mem_filter.mpr ⟨mem_product.mpr ⟨(hQ l hl).2 hx, hl⟩, hx⟩⟩
  have hHcard : (H.card : ℝ) ≤ (ρ ^ 2) ^ (-7 : ℝ) := by
    calc
      _ ≤ (P.card : ℝ) * W.card := by
        have hc := card_le_card (filter_subset (fun p => p.1 ∈ Q p.2) (P ×ˢ W))
        rw [card_product] at hc
        exact_mod_cast hc
      _ ≤ ρ ^ (-4 : ℝ) * ρ ^ (-4 : ℝ) := by gcongr
      _ = ρ ^ (-8 : ℝ) := by rw [← Real.rpow_add hρ]; norm_num
      _ ≤ ρ ^ (-14 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by norm_num)
      _ = _ := by rw [hsq]; norm_num
  have hsource (l : L) (hl : l ∈ W) : labelCloud H l = Q l := by
    ext x
    rw [mem_labelCloud]
    change ((x, l) ∈ (P ×ˢ W).filter (fun p => p.1 ∈ Q p.2)) ↔ x ∈ Q l
    simp only [mem_filter, mem_product]
    constructor
    · exact fun h => h.2
    · exact fun hx => ⟨⟨(hQ l hl).2 hx, hl⟩, hx⟩
  have hsupport : H.image Prod.snd = W := by
    ext l
    constructor
    · intro hl
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hl
      exact (mem_product.mp (mem_filter.mp hp).1).2
    · intro hl
      obtain ⟨x, hx⟩ := (hQ l hl).1
      exact mem_image.mpr ⟨(x, l), (mem_labelCloud H x l).mp (by rw [hsource l hl]; exact hx), rfl⟩
  have hmassH : (H.card : ℝ) = ∑ l ∈ W, ((Q l).card : ℝ) := by
    rw [← sum_card_labelCloud H, hsupport]
    exact sum_congr rfl (fun l hl => by rw [hsource l hl])
  obtain ⟨R, hRH, hR, hRret, hfine, hpoint, hlocal⟩ :=
    hreg (ρ ^ 2) hρsq hρsqD (Y := fun _ : Unit => X)
      (by simp : Fintype.card Unit ≤ 1) H Prod.snd (fun _ p => p.1) hH hHcard
  have hpoint' : Balanced R Prod.fst ((ρ ^ 2) ^ (-ε)) := hpoint ()
  obtain ⟨p₀, hp₀⟩ := hR
  let C := (ρ ^ 2) ^ (-ε)
  let M := C * (leafFiber R Prod.fst p₀).card
  let K := C * (leafFiber R Prod.snd p₀).card
  have hC : 0 < C := Real.rpow_pos_of_pos hρsq _
  have hM : 0 < M := mul_pos hC (Nat.cast_pos.mpr (leafFiber_pos Prod.fst hp₀))
  have hK : 0 < K := mul_pos hC (Nat.cast_pos.mpr (leafFiber_pos Prod.snd hp₀))
  have hbudget : ρ ^ α * C ^ 2 ≤ 1 := by
    have heq : ρ ^ α * C ^ 2 = ρ ^ (α - 4 * ε) := by
      dsimp [C]
      rw [← Real.rpow_natCast ((ρ ^ 2) ^ (-ε)) 2,
        ← Real.rpow_mul (sq_nonneg ρ), hsq, ← Real.rpow_add hρ]
      congr 1
      ring
    rw [heq]
    calc
      _ ≤ ρ ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp [ε]; linarith)
      _ = 1 := Real.rpow_zero _
  have hpow2 : ρ ^ α ≤ (ρ ^ 2) ^ (2 * ε) := by
    rw [hsq]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp [ε]; linarith)
  have hpow3 : ρ ^ α ≤ (ρ ^ 2) ^ (3 * ε) := by
    rw [hsq]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp [ε]; linarith)
  refine ⟨R.image Prod.fst, R.image Prod.snd, labelCloud R, M, K, ?_, ?_,
    ⟨p₀.1, mem_image_of_mem Prod.fst hp₀⟩,
    ⟨p₀.2, mem_image_of_mem Prod.snd hp₀⟩, hM, hK, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp (hRH hp)).1).1
  · intro l hl
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hl
    exact (mem_product.mp (mem_filter.mp (hRH hp)).1).2
  · rw [sum_card_labelCloud, ← hmassH]
    exact (mul_le_mul_of_nonneg_right hpow2 (Nat.cast_nonneg _)).trans hRret
  · intro l hl
    obtain ⟨p, hp, hpl⟩ := mem_image.mp hl
    have hlW : l ∈ W := by
      rw [← hpl]
      exact (mem_product.mp (mem_filter.mp (hRH hp)).1).2
    refine ⟨labelCloud_nonempty R (mem_image.mpr ⟨p, hp, hpl⟩), ?_,
      labelCloud_subset_pointSupport R l, ?_, ?_⟩
    · intro x hx
      have hxH := hRH ((mem_labelCloud R x l).mp hx)
      exact (mem_filter.mp hxH).2
    · have hc := hlocal p hp
      rw [leafFiber_line_card, leafFiber_line_card, hpl, hsource l hlW] at hc
      exact (mul_le_mul_of_nonneg_right hpow3 (Nat.cast_nonneg _)).trans hc
    · have hb := balanced_common_bounds hC.le (Real.rpow_nonneg hρ.le α) hbudget hfine hp₀ hp
      simpa only [leafFiber_line_card, hpl, K] using hb
  · intro x hx
    obtain ⟨p, hp, hpx⟩ := mem_image.mp hx
    have hb := balanced_common_bounds hC.le (Real.rpow_nonneg hρ.le α) hbudget hpoint' hp₀ hp
    simpa only [leafFiber_point_card, hpx, M] using hb

end Submission.Lib.BR3CloudSelection
