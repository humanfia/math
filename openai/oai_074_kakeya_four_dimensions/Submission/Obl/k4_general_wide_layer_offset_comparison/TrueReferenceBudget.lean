import Submission.Obl.k4_general_wide_layer_offset_comparison.ReferenceMultiplicity

namespace Submission.Obl.k4_general_wide_layer_offset_comparison

open scoped ENNReal

noncomputable section

/-- The three finite menus charge the table to its original true-parent
reference weights, with no factor for the total number of entries. -/
theorem compared_entry_true_reference_budget {E P I J D Tag : Type*}
    [Fintype E] [Fintype P]
    [DecidableEq E] [DecidableEq P] [DecidableEq I] [DecidableEq J]
    [DecidableEq D] [DecidableEq Tag]
    (parent : E → P) (coarse : E → I) (fine : E → J) (domain : E → D)
    (tag : E → Tag)
    (hinj : Function.Injective (fun e => (parent e, coarse e, fine e, domain e)))
    (tags : P → Finset Tag) (cs : P → Tag → Finset I)
    (fs : P → I → Finset J) (domains : P → Tag → Finset D)
    (htag : ∀ e, tag e ∈ tags (parent e))
    (hco : ∀ e, coarse e ∈ cs (parent e) (tag e))
    (hfi : ∀ e, fine e ∈ fs (parent e) (coarse e))
    (hdom : ∀ e, domain e ∈ domains (parent e) (tag e))
    {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (_hZ : 0 ≤ Z)
    (hcs : ∀ Q t, ((cs Q t).card : ℝ) ≤ X)
    (hfs : ∀ Q i, ((fs Q i).card : ℝ) ≤ Y)
    (hdomains : ∀ Q t, ((domains Q t).card : ℝ) ≤ Z)
    (w : P → Tag → ℝ≥0∞) :
    (∑ e, w (parent e) (tag e)) ≤
      ENNReal.ofReal (X * Y * Z) * ∑ Q, ∑ t ∈ tags Q, w Q t := by
  classical
  let keys : Finset (Σ _ : P, Tag) := Finset.univ.sigma tags
  let key : E → (Σ _ : P, Tag) := fun e => ⟨parent e, tag e⟩
  have hkey : ∀ e ∈ (Finset.univ : Finset E), key e ∈ keys := by
    intro e _
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, htag e⟩
  have hcard : ∀ q ∈ keys,
      ((Finset.univ.filter (fun e => key e = q)).card : ℝ) ≤ X * Y * Z := by
    intro q _
    let S := Finset.univ.filter (fun e => key e = q)
    have hread {e : E} (he : e ∈ S) : parent e = q.1 ∧ tag e = q.2 := by
      have hh := (Finset.mem_filter.mp he).2
      exact ⟨congrArg Sigma.fst hh, congrArg (fun x : (Σ _ : P, Tag) => x.2) hh⟩
    have hco' {e : E} (he : e ∈ S) : coarse e ∈ cs q.1 q.2 := by
      simpa only [(hread he).1, (hread he).2] using hco e
    have hdom' {e : E} (he : e ∈ S) : domain e ∈ domains q.1 q.2 := by
      simpa only [(hread he).1, (hread he).2] using hdom e
    have hb : (((cs q.1 q.2) ×ˢ (domains q.1 q.2)).card : ℝ) ≤ X * Z := by
      rw [Finset.card_product, Nat.cast_mul]
      exact mul_le_mul (hcs _ _) (hdomains _ _) (Nat.cast_nonneg _) hX
    have hc := card_le_two_coordinate_menus S (fun e => (coarse e, domain e)) fine
      (by
        intro e he f hf hef
        apply hinj
        have hcoeq : coarse e = coarse f := congrArg (fun x : (I × D) × J => x.1.1) hef
        have hdomeq : domain e = domain f := congrArg (fun x : (I × D) × J => x.1.2) hef
        have hfieq : fine e = fine f := congrArg (fun x : (I × D) × J => x.2) hef
        simp only [(hread he).1, (hread hf).1, hcoeq, hdomeq, hfieq])
      ((cs q.1 q.2) ×ˢ (domains q.1 q.2)) (fun x => fs q.1 x.1)
      (fun e he => Finset.mem_product.mpr ⟨hco' he, hdom' he⟩)
      (fun e he => by simpa only [(hread he).1] using hfi e)
      hY (fun x _ => hfs _ _) hb
    calc
      (S.card : ℝ) ≤ Y * (X * Z) := hc
      _ = X * Y * Z := by ring
  have hb := sum_reference_le_of_fiber_card Finset.univ keys key hkey
    (fun q => w q.1 q.2) hcard
  simpa only [keys, key, Finset.sum_sigma'] using hb

end
end Submission.Obl.k4_general_wide_layer_offset_comparison
