import Submission.Lib.HS304RegularLocalWitt

/-! Explicit finite biproduct decompositions by complementary index sets. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasBinaryBiproducts C]
  {ι : Type} [Fintype ι] (f : ι → C)

/-- Disjoint sets of coordinates have zero cross projection. -/
theorem biproduct_cross_subtypes (p q : ι → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ i, p i → q i → False) :
    biproduct.fromSubtype f p ≫ biproduct.toSubtype f q = 0 := by
  apply biproduct.hom_ext'
  intro i
  apply biproduct.hom_ext
  intro k
  simp only [Category.assoc, biproduct.ι_fromSubtype_assoc, biproduct.toSubtype_π,
    comp_zero, zero_comp]
  apply biproduct.ι_π_ne
  intro he
  exact hpq i i.property (he ▸ k.property)

/-- The actual finite biproduct splits into complementary subsets of coordinates. -/
def biproductPartitionIso (p : ι → Prop) [DecidablePred p] :
    (⨁ Subtype.restrict p f) ⊞ (⨁ Subtype.restrict (fun i => ¬p i) f) ≅ ⨁ f where
  hom := biprod.desc (biproduct.fromSubtype f p)
    (biproduct.fromSubtype f (fun i => ¬p i))
  inv := biprod.lift (biproduct.toSubtype f p)
    (biproduct.toSubtype f (fun i => ¬p i))
  hom_inv_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp
      · simpa using biproduct_cross_subtypes f p (fun i => ¬p i) (fun _ h hn => hn h)
    · apply biprod.hom_ext
      · simpa using biproduct_cross_subtypes f (fun i => ¬p i) p (fun _ hn h => hn h)
      · simp
  inv_hom_id := by
    classical
    rw [biprod.lift_desc]
    apply biproduct.hom_ext'
    intro i
    simp only [Preadditive.comp_add]
    by_cases hi : p i
    · simp [Category.assoc, biproduct.ι_toSubtype, hi]
    · simp [Category.assoc, biproduct.ι_toSubtype, hi]

/-- Three disjoint exhaustive sets of coordinates give the actual three-part
splitting used by hyperbolic normalization. -/
def biproductThreePartitionIso (p q r : ι → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hpq : ∀ i, p i → q i → False) (hpr : ∀ i, p i → r i → False)
    (hqr : ∀ i, q i → r i → False) (hcover : ∀ i, p i ∨ q i ∨ r i) :
    ((⨁ Subtype.restrict p f) ⊞ (⨁ Subtype.restrict q f)) ⊞
      (⨁ Subtype.restrict r f) ≅ ⨁ f where
  hom := biprod.desc (biprod.desc (biproduct.fromSubtype f p)
    (biproduct.fromSubtype f q)) (biproduct.fromSubtype f r)
  inv := biprod.lift (biprod.lift (biproduct.toSubtype f p)
    (biproduct.toSubtype f q)) (biproduct.toSubtype f r)
  hom_inv_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · apply biprod.hom_ext'
        · apply biprod.hom_ext
          · simp
          · simpa using biproduct_cross_subtypes f p q hpq
        · apply biprod.hom_ext
          · simpa using biproduct_cross_subtypes f q p (fun i hq hp => hpq i hp hq)
          · simp
      · apply biprod.hom_ext'
        · simpa using biproduct_cross_subtypes f p r hpr
        · simpa using biproduct_cross_subtypes f q r hqr
    · apply biprod.hom_ext
      · apply biprod.hom_ext
        · simpa using biproduct_cross_subtypes f r p (fun i hr hp => hpr i hp hr)
        · simpa using biproduct_cross_subtypes f r q (fun i hr hq => hqr i hq hr)
      · simp
  inv_hom_id := by
    classical
    rw [biprod.lift_desc, biprod.lift_desc]
    apply biproduct.hom_ext'
    intro i
    by_cases hi : p i
    · have hqi : ¬q i := hpq i hi
      have hri : ¬r i := hpr i hi
      simp [hi, hqi, hri]
    · by_cases hqi : q i
      · have hri : ¬r i := hqr i hqi
        simp [hi, hqi, hri]
      · have hri : r i := (hcover i).resolve_left hi |>.resolve_left hqi
        simp [hi, hqi, hri]

/-- Pairing blocks between grouped coordinates vanish whenever all individual
coordinate blocks vanish. -/
theorem pairing_block_subtypes_zero [HasShift C ℤ] (D : Submission.Lib.HS304SheafWitt.Duality C)
    (a : (⨁ f) ⟶ D.obj (⨁ f)) (p q : ι → Prop)
    [DecidablePred p] [DecidablePred q]
    (h : ∀ (i : Subtype p) (k : Subtype q),
      biproduct.ι f i ≫ a ≫ D.map (biproduct.ι f k) = 0) :
    biproduct.fromSubtype f p ≫ a ≫ D.map (biproduct.fromSubtype f q) = 0 := by
  apply biproduct.hom_ext'
  intro i
  letI := D.additive
  have hD : ∑ k, D.map (biproduct.ι (Subtype.restrict q f) k) ≫
      D.map (biproduct.π (Subtype.restrict q f) k) = 𝟙 _ := by
    calc
      _ = D.functor.map ((∑ k, biproduct.π (Subtype.restrict q f) k ≫
          biproduct.ι (Subtype.restrict q f) k).op) := by
        rw [op_sum, Functor.map_sum]
        apply Finset.sum_congr rfl
        intro k _
        exact (D.map_comp _ _).symm
      _ = 𝟙 _ := by rw [biproduct.total]; exact D.map_id _
  rw [← Category.comp_id (biproduct.ι (Subtype.restrict p f) i ≫
    (biproduct.fromSubtype f p ≫ a ≫ D.map (biproduct.fromSubtype f q))), ← hD]
  simp only [Preadditive.comp_sum, ← Category.assoc, comp_zero]
  apply Finset.sum_eq_zero
  intro k _
  have hk : biproduct.ι (Subtype.restrict p f) i ≫
      (biproduct.fromSubtype f p ≫ a ≫ D.map (biproduct.fromSubtype f q)) ≫
      D.map (biproduct.ι (Subtype.restrict q f) k) = 0 := by
    simp only [Category.assoc, biproduct.ι_fromSubtype_assoc]
    rw [← D.map_comp, biproduct.ι_fromSubtype]
    exact h i k
  simpa only [Category.assoc, zero_comp] using
    congrArg (fun g => g ≫ D.map (biproduct.π (Subtype.restrict q f) k)) hk

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
