/- Adapted from session x0430, o119 branch x0430 (b52190a),
Submission/Obl/br3_abc_regular_multiscale/Collision.lean, within this LOT tree. -/
import Mathlib

namespace Submission.Obl.br3_regular_common_graph_convolution

open Finset

/-- Cauchy-Schwarz counts image bins against equal-image ordered pairs. -/
theorem card_sq_le_image_mul_equal_pairs {X Y : Type*} [DecidableEq Y]
    (H : Finset X) (f : X → Y) :
    (H.card : ℝ)^2 ≤ ((H.image f).card : ℝ) *
      (((H.product H).filter (fun p => f p.1 = f p.2)).card : ℝ) := by
  classical
  let D := H.image f
  let R := (H.product H).filter (fun p => f p.1 = f p.2)
  have hsum : (∑ j ∈ D, ((H.filter (fun x => f x = j)).card : ℝ)) = H.card := by
    exact_mod_cast (card_eq_sum_card_image f H).symm
  have hpairs : R.card = ∑ j ∈ D, (H.filter (fun x => f x = j)).card^2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : X × X => f p.1) (t := D) (by
      intro p hp
      exact mem_image.mpr ⟨p.1,(mem_product.mp (mem_filter.mp hp).1).1,rfl⟩)]
    apply sum_congr rfl
    intro j hj
    have heq : R.filter (fun p : X × X => f p.1 = j) =
        (H.filter (fun x => f x = j)).product (H.filter (fun x => f x = j)) := by
      ext p
      simp only [R, mem_filter, product_eq_sprod, mem_product]
      constructor
      · rintro ⟨⟨⟨hp,hq⟩,hf⟩,hpj⟩
        exact ⟨⟨hp,hpj⟩,⟨hq,hf.symm.trans hpj⟩⟩
      · rintro ⟨⟨hp,hpj⟩,⟨hq,hqj⟩⟩
        exact ⟨⟨⟨hp,hq⟩,hpj.trans hqj.symm⟩,hpj⟩
    rw [heq, product_eq_sprod, card_product, pow_two]
  have hpairsR : (R.card : ℝ) = ∑ j ∈ D, ((H.filter (fun x => f x = j)).card : ℝ)^2 := by
    exact_mod_cast hpairs
  have hCS := sq_sum_le_card_mul_sum_sq (s := D)
    (f := fun j => ((H.filter (fun x => f x = j)).card : ℝ))
  rw [hsum, ← hpairsR] at hCS
  exact hCS


end Submission.Obl.br3_regular_common_graph_convolution
