-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/FiniteGraph.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FiniteLayers

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
  (Balanced leafFiber)

section Graph
variable {Y L : Type*} [DecidableEq Y] [DecidableEq L]

/-- The actual line row of a finite point--line graph. -/
noncomputable def row (E : Finset (Y × L)) (y : Y) : Finset L :=
  (E.filter (fun e => e.1 = y)).image Prod.snd

theorem mem_row (E : Finset (Y × L)) (y : Y) (l : L) :
    l ∈ row E y ↔ (y, l) ∈ E := by
  classical
  constructor
  · intro hl
    obtain ⟨e, he, hel⟩ := mem_image.mp hl
    have heq : e = (y, l) := Prod.ext (mem_filter.mp he).2 hel
    simpa only [heq] using (mem_filter.mp he).1
  · intro he
    exact mem_image.mpr ⟨(y, l), mem_filter.mpr ⟨he, rfl⟩, rfl⟩

theorem card_row (E : Finset (Y × L)) (y : Y) :
    (row E y).card = (E.filter (fun e => e.1 = y)).card := by
  classical
  apply card_image_of_injOn
  intro e he e' he' hl
  exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) hl

theorem card_row_leaf (E : Finset (Y × L)) (e : Y × L) :
    (row E e.1).card = (leafFiber E Prod.fst e).card := by
  rw [card_row]
  congr 1
  ext z
  simp only [leafFiber, mem_filter]

theorem row_nonempty (E : Finset (Y × L)) {y : Y} (hy : y ∈ E.image Prod.fst) :
    (row E y).Nonempty := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hy
  exact ⟨e.2, (mem_row E e.1 e.2).mpr he⟩

theorem sum_card_row (E : Finset (Y × L)) :
    (∑ y ∈ E.image Prod.fst, ((row E y).card : ℝ)) = E.card := by
  simp_rw [card_row]
  exact_mod_cast (card_eq_sum_card_image Prod.fst E).symm

end Graph

/-- Three genuine degree layers flatten original point weights, pair
multiplicities, and geometric point degrees. The original point-fiber bound
is retained, which later protects every conditional pencil law. -/
theorem exists_balanced_chart_graph {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ D →
      ∀ {X Y L : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq L],
      ∀ (H : Finset X) (pt : X → Y) (ln : X → L),
        H.Nonempty → (H.card : ℝ) ≤ δ ^ (-C) →
      ∃ (E : Finset (Y × L)) (K m : ℕ),
        E.Nonempty ∧ E ⊆ H.image (fun x => (pt x, ln x)) ∧ 0 < K ∧ 0 < m ∧
        (∀ e ∈ E, K ≤ (H.filter (fun x => (pt x, ln x) = e)).card) ∧
        (∀ y ∈ E.image Prod.fst, m ≤ (row E y).card ∧
          ((row E y).card : ℝ) ≤ 2 * m) ∧
        (E.card : ℝ) ≤ 2 * m * (E.image Prod.fst).card ∧
        δ ^ (3 * ε) * H.card ≤ 2 * K * (E.card : ℝ) ∧
        (∀ y ∈ E.image Prod.fst,
          (E.image Prod.fst).card * ((H.filter (fun x => pt x = y)).card : ℝ) ≤
            (4 / 3 : ℝ) * H.card) := by
  obtain ⟨D, hD, hD1, hlayer⟩ := exists_whole_fiber_polynomial_layer hC hε
  refine ⟨D, hD, hD1, ?_⟩
  intro δ hδ hδD X Y L _ _ _ H pt ln hH hcap
  classical
  let pair := fun x => (pt x, ln x)
  obtain ⟨U₁, hU₁H, hU₁, hret₁, hbal₁, hwhole₁⟩ :=
    hlayer δ hδ hδD H pt hH hcap
  have hcap₁ : (U₁.card : ℝ) ≤ δ ^ (-C) :=
    (Nat.cast_le.mpr (card_le_card hU₁H)).trans hcap
  obtain ⟨U₂, hU₂₁, hU₂, hret₂, hbal₂, _⟩ :=
    hlayer δ hδ hδD U₁ pair hU₁ hcap₁
  let E₂ := U₂.image pair
  have hE₂ : E₂.Nonempty := hU₂.image pair
  have hcap₂ : (E₂.card : ℝ) ≤ δ ^ (-C) := by
    exact (Nat.cast_le.mpr (card_image_le)).trans
      ((Nat.cast_le.mpr (card_le_card hU₂₁)).trans hcap₁)
  obtain ⟨E, hEE₂, hE, hret₃, hbal₃, _⟩ :=
    hlayer δ hδ hδD E₂ Prod.fst hE₂ hcap₂
  obtain ⟨K, hK, hpair, htotal₂⟩ := balanced_fiber_minimum U₂ pair hU₂ hbal₂
  obtain ⟨m, hm, hdegree, htotal₃⟩ := balanced_fiber_minimum E Prod.fst hE hbal₃
  refine ⟨E, K, m, hE, hEE₂.trans (image_subset_image (hU₂₁.trans hU₁H)),
    hK, hm, ?_, ?_, htotal₃, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx, hxe⟩ := mem_image.mp (hEE₂ he)
    have hsub : leafFiber U₂ pair x ⊆ H.filter (fun z => pair z = e) := by
      intro z hz
      simp only [leafFiber, mem_filter] at hz
      obtain ⟨hzU, hzx⟩ := hz
      exact mem_filter.mpr ⟨hU₁H (hU₂₁ hzU), hzx.trans hxe⟩
    exact (hpair x hx).1.trans (card_le_card hsub)
  · intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    simpa only [card_row_leaf] using hdegree e he
  · have hp : δ ^ (3 * ε) = δ ^ ε * (δ ^ ε * δ ^ ε) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
      congr 1
      ring
    calc
      _ = δ ^ ε * (δ ^ ε * (δ ^ ε * (H.card : ℝ))) := by rw [hp]; ring
      _ ≤ δ ^ ε * (δ ^ ε * (U₁.card : ℝ)) := by gcongr
      _ ≤ δ ^ ε * (U₂.card : ℝ) := by gcongr
      _ ≤ δ ^ ε * (2 * K * (E₂.card : ℝ)) := by gcongr
      _ = 2 * K * (δ ^ ε * (E₂.card : ℝ)) := by ring
      _ ≤ 2 * K * (E.card : ℝ) := by gcongr
  · intro y hy
    obtain ⟨e, he, hey⟩ := mem_image.mp hy
    obtain ⟨x, hx, hxe⟩ := mem_image.mp (hEE₂ he)
    have hxy : pt x = y := (congrArg Prod.fst hxe).trans hey
    have hpoints : E.image Prod.fst ⊆ U₁.image pt := by
      intro y' hy'
      obtain ⟨e', he', he'y'⟩ := mem_image.mp hy'
      obtain ⟨x', hx', hx'e'⟩ := mem_image.mp (hEE₂ he')
      exact mem_image.mpr ⟨x', hU₂₁ hx', (congrArg Prod.fst hx'e').trans he'y'⟩
    have hh := (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_normalized_projection_coarse_fine.balanced_fiber_card_bounds U₁ pt hbal₁ (hU₂₁ hx)).1
    rw [hwhole₁ x (hU₂₁ hx)] at hh
    have hf : leafFiber H pt x = H.filter (fun z => pt z = y) := by
      ext z
      simp only [leafFiber, mem_filter, hxy]
    rw [hf] at hh
    calc
      _ ≤ (U₁.image pt).card * ((H.filter (fun z => pt z = y)).card : ℝ) := by
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hpoints))
          (Nat.cast_nonneg _)
      _ ≤ (4 / 3 : ℝ) * U₁.card := hh
      _ ≤ (4 / 3 : ℝ) * H.card :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hU₁H)) (by norm_num)

end Submission.Obl.br3_ren_wang.WeightedChart
