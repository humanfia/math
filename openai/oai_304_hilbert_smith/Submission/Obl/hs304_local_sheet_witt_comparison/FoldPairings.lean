-- Shared by session x0886 on this obligation, commit ef699a1, FoldPairings.lean.
import Submission.Obl.hs304_local_sheet_witt_comparison.FoldOpposite
import Submission.Lib.HS304CategoricalForms.ScalarForms

set_option autoImplicit false

namespace Submission.Obl.hs304_local_sheet_witt_comparison

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u v

/-- If an isotropic diagonal projects isomorphically to both orthogonal
summands, the two summands have opposite pairings. No signature is chosen. -/
theorem opposite_of_isotropic_diagonal_iso
    {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [HasBinaryBiproducts C] (D : Duality C) (A B E : D.Form)
    (e : E.obj ≅ A.obj ⊞ B.obj)
    (he : e.hom ≫ ((biprod.fst ≫ A.pairing.hom ≫ D.map biprod.fst) +
      (biprod.snd ≫ B.pairing.hom ≫ D.map biprod.snd)) ≫ D.map e.hom = E.pairing.hom)
    (L : C) (i : L ⟶ E.obj) (p : L ≅ A.obj) (q : L ≅ B.obj)
    (hp : i ≫ e.hom ≫ biprod.fst = p.hom)
    (hq : i ≫ e.hom ≫ biprod.snd = q.hom)
    (hi : i ≫ E.pairing.hom ≫ D.map i = 0) : A.IsOpposite B := by
  have hsum : p.hom ≫ A.pairing.hom ≫ D.map p.hom +
      q.hom ≫ B.pairing.hom ≫ D.map q.hom = 0 := by
    rw [← hp, ← hq]
    calc
      _ = i ≫ (e.hom ≫ ((biprod.fst ≫ A.pairing.hom ≫ D.map biprod.fst) +
          (biprod.snd ≫ B.pairing.hom ≫ D.map biprod.snd)) ≫ D.map e.hom) ≫
          D.map i := by
        simp only [D.map_comp, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = 0 := by rw [he, hi]
  refine ⟨p.symm ≪≫ q, ?_⟩
  have h := congrArg (fun z => p.inv ≫ z ≫ D.map p.inv) hsum
  have hpp : D.map p.hom ≫ D.map p.inv = 𝟙 _ := by
    rw [← D.map_comp, p.inv_hom_id, D.map_id]
  have h' : A.pairing.hom +
      (p.symm ≪≫ q).hom ≫ B.pairing.hom ≫ D.map (p.symm ≪≫ q).hom = 0 := by
    simpa only [Preadditive.comp_add, Preadditive.add_comp, comp_zero, zero_comp,
      Iso.trans_hom, Iso.symm_hom, D.map_comp, Category.assoc,
      Iso.inv_hom_id_assoc, hpp,
      Category.comp_id] using h
  exact eq_neg_of_add_eq_zero_right h'

/-- Maps between two copies of a categorical real line are zero or invertible. -/
theorem line_morphism_zero_or_isIso
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℝ C]
    {L A : C} (e : L ≅ A)
    (hL : ∀ f : L ⟶ L, ∃ r : ℝ, f = r • 𝟙 L) (f : L ⟶ A) :
    f = 0 ∨ IsIso f := by
  obtain ⟨r, hr⟩ := hL (f ≫ e.inv)
  by_cases hzero : r = 0
  · left
    apply (cancel_mono e.inv).mp
    rw [hr, hzero, zero_smul, zero_comp]
  · right
    let k := Submission.Lib.HS304CategoricalForms.Duality.scalarIso r hzero L ≪≫ e
    have hf : f = k.hom := by
      apply (cancel_mono e.inv).mp
      simpa only [k, Iso.trans_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Submission.Lib.HS304CategoricalForms.Duality.scalarIso] using hr
    rw [hf]
    infer_instance

/-- A nonzero isotropic vector in an orthogonal sum of two nonsingular lines
has nonzero components in both lines, so it identifies their pairings as opposites. -/
theorem opposite_of_nonzero_isotropic_diagonal
    {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [HasBinaryBiproducts C] (D : Duality C) (A B E : D.Form)
    (e : E.obj ≅ A.obj ⊞ B.obj)
    (he : e.hom ≫ ((biprod.fst ≫ A.pairing.hom ≫ D.map biprod.fst) +
      (biprod.snd ≫ B.pairing.hom ≫ D.map biprod.snd)) ≫ D.map e.hom = E.pairing.hom)
    (L : C) (hn : 𝟙 L ≠ 0) (i : L ⟶ E.obj) (hi : i ≠ 0)
    (hA : ∀ f : L ⟶ A.obj, f = 0 ∨ IsIso f)
    (hB : ∀ f : L ⟶ B.obj, f = 0 ∨ IsIso f)
    (his : i ≫ E.pairing.hom ≫ D.map i = 0) : A.IsOpposite B := by
  let p := i ≫ e.hom ≫ biprod.fst
  let q := i ≫ e.hom ≫ biprod.snd
  have hsum : p ≫ A.pairing.hom ≫ D.map p + q ≫ B.pairing.hom ≫ D.map q = 0 := by
    rw [← he] at his
    simpa only [p, q, D.map_comp, Category.assoc,
      Preadditive.comp_add, Preadditive.add_comp] using his
  have hboth (hp : p = 0) (hq : q = 0) : False := by
    apply hi
    apply (cancel_mono e.hom).mp
    rw [zero_comp]
    apply biprod.hom_ext
    · simpa only [Category.assoc, zero_comp] using hp
    · simpa only [Category.assoc, zero_comp] using hq
  have hpair (F : D.Form) (a : L ⟶ F.obj) [IsIso a] :
      a ≫ F.pairing.hom ≫ D.map a ≠ 0 := by
    let k := asIso (a ≫ F.pairing.hom ≫ D.map a)
    intro hz
    apply hn
    rw [← k.hom_inv_id]
    change (a ≫ F.pairing.hom ≫ D.map a) ≫ k.inv = 0
    rw [hz, zero_comp]
  have hp : IsIso p := by
    rcases hA p with hp | hp
    · rcases hB q with hq | hq
      · exact (hboth hp hq).elim
      · let := hq
        exact (hpair B q (by simpa only [hp, zero_comp, zero_add] using hsum)).elim
    · exact hp
  have hq : IsIso q := by
    rcases hB q with hq | hq
    · exact (hpair A p (by simpa only [hq, zero_comp, add_zero] using hsum)).elim
    · exact hq
  exact opposite_of_isotropic_diagonal_iso D A B E e he L i
    (asIso p) (asIso q) rfl rfl his

end

end Submission.Obl.hs304_local_sheet_witt_comparison
