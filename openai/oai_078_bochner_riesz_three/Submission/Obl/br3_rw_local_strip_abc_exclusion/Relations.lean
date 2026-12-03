import Submission.Obl.br3_rw_local_strip_abc_exclusion.LocalGeometry
import Submission.Lib.BR3PacketScore.ScoreLogSum

set_option autoImplicit false

namespace Submission.Obl.br3_rw_local_strip_abc_exclusion

open Finset

noncomputable def scaledPoint (r u : ℝ) (j : ℤ) (x : E2) : ℝ :=
  abcPoint r u j x / 10

noncomputable def scaledPair (r u : ℝ) (j : ℤ) (x : E2) : ℝ × ℕ :=
  (scaledPoint r u j x, Encodable.encode (cellOf r x))

noncomputable def modelA (r u : ℝ) (i : ℤ) (Y P : Finset E2) : Finset ℝ :=
  (nearCells r Y P).image (scaledPoint r u (i-2))

noncomputable def modelH (r u : ℝ) (i : ℤ) (Y P Q : Finset E2) : Finset (ℝ × ℕ) :=
  ((nearCells r Y P) ∩ Q).image (scaledPair r u (i-2))

theorem card_scaledPoint (S : Finset E2) (r u : ℝ) (j : ℤ) :
    (S.image (scaledPoint r u j)).card = (S.image (abcPoint r u j)).card := by
  classical
  have heq : S.image (scaledPoint r u j) = (S.image (abcPoint r u j)).image (fun a => a / 10) := by
    rw [image_image]
    rfl
  rw [heq, card_image_of_injective]
  intro a b h
  linarith

theorem modelA_card {r u : ℝ} {i : ℤ} (hr : 0 < r)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (Y P : Finset E2) (T : ℝ) (hT : 0 ≤ T)
    (hY : ∀ y ∈ Y, ⌊(y 1-u*y 0)/r⌋ = i)
    (hP : ∀ j : ℤ, (((P.filter (fun x => ⌊(x 1-u*x 0)/r⌋ = j)).image
      (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ) ≤ T) :
    ((modelA r u i Y P).card : ℝ) ≤ 15*T := by
  rw [modelA, card_scaledPoint]
  exact nearCells_abc_card hr hu Y P T hT hY hP

theorem modelA_mem {r u : ℝ} {i : ℤ} (hr : 0 < r)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (Y P : Finset E2)
    (hY : ∀ y ∈ Y, ⌊(y 1-u*y 0)/r⌋ = i) :
    ∀ a ∈ modelA r u i Y P, a ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rintro a ha
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  exact nearCells_abc_mem hr hu Y P hY hx

theorem modelA_sep {r u : ℝ} {i : ℤ} (hr : 0 < r) (Y P : Finset E2) :
    ∀ a ∈ modelA r u i Y P, ∀ b ∈ modelA r u i Y P, a ≠ b → r/10 ≤ |a-b| := by
  classical
  rintro a ha b hb hne
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  have hne' : abcPoint r u (i-2) x ≠ abcPoint r u (i-2) y := by
    intro h
    exact hne (by simp only [scaledPoint, h])
  have hs := abcPoint_sep hr hne'
  unfold scaledPoint
  rw [← sub_div, abs_div, abs_of_pos (show (0:ℝ)<10 by norm_num)]
  exact div_le_div_of_nonneg_right hs (by norm_num)

theorem modelH_subset (r u : ℝ) (i : ℤ) (Y P Q : Finset E2) :
    modelH r u i Y P Q ⊆ (modelA r u i Y P).product (cellTags r Y) := by
  classical
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
  obtain ⟨hxN, hxQ⟩ := mem_inter.mp hx
  apply Finset.mem_product.mpr
  refine ⟨mem_image_of_mem _ hxN, ?_⟩
  exact mem_image_of_mem _ (mem_filter.mp hxN).2

/-- Scaling the first factor does not change relation mass. -/
theorem sum_scaledPair (r u : ℝ) (j : ℤ) (μ : E2 → ℝ) (Y S : Finset E2) :
    (∑ p ∈ S.image (scaledPair r u j), tagMass r μ Y p.2) =
      ∑ p ∈ S.image (abcPair r u j), tagMass r μ Y p.2 := by
  classical
  have heq : S.image (scaledPair r u j) =
      (S.image (abcPair r u j)).image (fun p => (p.1/10,p.2)) := by
    rw [image_image]
    rfl
  rw [heq, sum_image]
  · intro p hp q hq he
    apply Prod.ext
    · have he := congrArg Prod.fst he
      dsimp at he
      linarith
    · simpa only using congrArg (fun z : ℝ × ℕ => z.2) he

/-- Relation mass is the average fiber cardinality with respect to the anchor law. -/
theorem sum_scaledPair_fibers (r u : ℝ) (j : ℤ) (μ : E2 → ℝ) (Y S : Finset E2)
    (hprob : (∑ y ∈ Y, μ y) = 1)
    (hcells : S.image (cellOf r) ⊆ Y.image (cellOf r)) :
    (∑ p ∈ S.image (scaledPair r u j), tagMass r μ Y p.2) =
      ∑ y ∈ Y, μ y * (((S.filter (fun x => cellOf r x = cellOf r y)).image
        (abcPoint r u j)).card : ℝ) := by
  classical
  rw [sum_scaledPair, sum_abcPair_tagMass]
  have hext : (∑ c ∈ S.image (cellOf r), tagMass r μ Y (Encodable.encode c) *
      (((S.filter (fun x => cellOf r x = c)).image (abcPoint r u j)).card : ℝ)) =
      ∑ c ∈ Y.image (cellOf r), tagMass r μ Y (Encodable.encode c) *
      (((S.filter (fun x => cellOf r x = c)).image (abcPoint r u j)).card : ℝ) := by
    apply sum_subset hcells
    intro c hc hcS
    have hempty : S.filter (fun x => cellOf r x = c) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x hx hxc
      exact hcS (hxc ▸ mem_image_of_mem (cellOf r) hx)
    simp [hempty]
  rw [hext]
  simp only [tagMass_encode, hprob, div_one]
  exact (Submission.Lib.BR3PacketScore.sum_mul_fiber_eq Y (cellOf r) μ
    (fun c => (((S.filter (fun x => cellOf r x = c)).image
      (abcPoint r u j)).card : ℝ))).symm

/-- Restriction to anchor cells preserves each occupied cell's overlap fiber. -/
theorem nearCells_fiber (r : ℝ) (Y P Q : Finset E2) {y : E2} (hy : y ∈ Y) :
    (((nearCells r Y P) ∩ Q).filter (fun x => cellOf r x = cellOf r y)) =
      (P ∩ Q).filter (fun x => cellOf r x = cellOf r y) := by
  classical
  ext x
  simp only [mem_filter, mem_inter, nearCells]
  constructor
  · rintro ⟨⟨⟨hxP, -⟩, hxQ⟩, hcell⟩
    exact ⟨⟨hxP, hxQ⟩, hcell⟩
  · rintro ⟨⟨hxP, hxQ⟩, hcell⟩
    exact ⟨⟨⟨hxP, hcell ▸ mem_image_of_mem (cellOf r) hy⟩, hxQ⟩, hcell⟩

/-- Rich overlap cells force a dense tagged relation. -/
theorem modelH_mass {r u L θ : ℝ} {i : ℤ} (hr : 0 < r) (hL : 0 ≤ L)
    (Y P Q : Finset E2) (μ : E2 → ℝ) (hμ : ∀ y ∈ Y, 0 ≤ μ y)
    (hprob : (∑ y ∈ Y, μ y) = 1)
    (hgood : θ ≤ ∑ y ∈ Y.filter (fun y => L ≤
      ((((P ∩ Q).filter (fun x => cellOf r x = cellOf r y)).image
        (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)), μ y) :
    L/3*θ ≤ ∑ p ∈ modelH r u i Y P Q, tagMass r μ Y p.2 := by
  classical
  rw [modelH, sum_scaledPair_fibers r u (i-2) μ Y _ hprob (by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp (mem_inter.mp hx).1).2)]
  calc
    L/3*θ ≤ L/3*(∑ y ∈ Y.filter (fun y => L ≤
        ((((P ∩ Q).filter (fun x => cellOf r x = cellOf r y)).image
          (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)), μ y) :=
      mul_le_mul_of_nonneg_left hgood (by positivity)
    _ = ∑ y ∈ Y.filter (fun y => L ≤
        ((((P ∩ Q).filter (fun x => cellOf r x = cellOf r y)).image
          (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)), μ y * (L/3) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => mul_comm _ _)
    _ ≤ ∑ y ∈ Y.filter (fun y => L ≤
        ((((P ∩ Q).filter (fun x => cellOf r x = cellOf r y)).image
          (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ)), μ y *
        (((((nearCells r Y P) ∩ Q).filter (fun x => cellOf r x = cellOf r y)).image
          (abcPoint r u (i-2))).card : ℝ) := by
      apply sum_le_sum
      intro y hy
      obtain ⟨hyY, hyL⟩ := mem_filter.mp hy
      apply mul_le_mul_of_nonneg_left _ (hμ y hyY)
      rw [nearCells_fiber r Y P Q hyY, card_abcPoint_eq hr]
      have h := card_fine_le_pidx (w := u) (j := i-2) hr
        ((P ∩ Q).filter (fun x => cellOf r x = cellOf r y))
      linarith
    _ ≤ ∑ y ∈ Y, μ y *
        (((((nearCells r Y P) ∩ Q).filter (fun x => cellOf r x = cellOf r y)).image
          (abcPoint r u (i-2))).card : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro y hy hnot
      exact mul_nonneg (hμ y hy) (Nat.cast_nonneg _)

end Submission.Obl.br3_rw_local_strip_abc_exclusion
