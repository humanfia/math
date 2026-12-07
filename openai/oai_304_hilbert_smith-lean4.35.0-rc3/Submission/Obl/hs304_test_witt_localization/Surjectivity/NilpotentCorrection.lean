-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/NilpotentCorrection.lean.
-- Original same-tree source credits below are retained unchanged.
import Mathlib
import Submission.Lib.HS304CategoricalForms.SymmetricTriangle

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304CategoricalForms

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  (D : Duality C) [D.functor.Additive]

omit [D.functor.Additive] in
/-- Averaging a nonsingular pairing remains nonsingular when its normalized
transpose error is nilpotent. -/
theorem isIso_symmetrize_of_nilpotent {X : C} (b : X ≅ D.obj X)
    (hn : IsNilpotent (End.of ((D.transpose b.hom - b.hom) ≫ b.inv))) :
    IsIso (D.symmetrize b.hom) := by
  let n : End X := (D.transpose b.hom - b.hom) ≫ b.inv
  have hhalf : IsNilpotent ((1 / 2 : ℚ) • n) := hn.smul (1 / 2 : ℚ)
  haveI : IsIso (End.asHom (1 + (1 / 2 : ℚ) • n)) :=
    (isUnit_iff_isIso _).mp hhalf.isUnit_one_add
  have heq : D.symmetrize b.hom = (End.asHom (1 + (1 / 2 : ℚ) • n)) ≫ b.hom := by
    change (1 / 2 : ℚ) • (b.hom + D.transpose b.hom) =
      (𝟙 X + (1 / 2 : ℚ) • ((D.transpose b.hom - b.hom) ≫ b.inv)) ≫ b.hom
    simp only [Preadditive.add_comp, Category.id_comp, Linear.smul_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    module
  rw [heq]
  infer_instance

omit [Linear ℚ C] in
/-- Two successive exact triangles make a transpose error nilpotent.
The endpoint assumptions record the two self-dual squares supplied by surgery. -/
theorem transpose_error_nilpotent
    [HasShift C ℤ] [HasZeroObject C]
    [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    {N A B : C} (u : A ⟶ B) (e : B ⟶ N⟦(1 : ℤ)⟧)
    (n : N ⟶ A) (a : N ⟶ B)
    (b : B ≅ D.obj B) (γ : N⟦(1 : ℤ)⟧ ≅ D.obj N)
    (δ : D.obj A ⟶ N⟦(1 : ℤ)⟧)
    (hT : Triangle.mk n u e ∈ distTriang C)
    (hS : Triangle.mk a (b.hom ≫ D.map u) δ ∈ distTriang C)
    (hp : u ≫ b.hom ≫ D.map u =
      (D.eta A).hom ≫ D.map (u ≫ b.hom ≫ D.map u))
    (ha : a ≫ (D.transpose b.hom - b.hom) = 0)
    (he : b.hom ≫ D.map a = e ≫ γ.hom) :
    IsNilpotent (End.of ((D.transpose b.hom - b.hom) ≫ b.inv)) := by
  let ε := D.transpose b.hom - b.hom
  let x : B ⟶ B := ε ≫ b.inv
  have hε : D.transpose ε = -ε := by
    simp only [ε, Duality.transpose, Duality.Form.map_sub, Preadditive.comp_sub]
    change D.transpose (D.transpose b.hom) - D.transpose b.hom = _
    rw [D.transpose_transpose]
    abel
  have hεa : ε ≫ D.map a = 0 := by
    have ht := congrArg (fun z => (D.eta B).hom ≫ D.map z) ha
    have ht' : D.transpose ε ≫ D.map a = 0 := by
      simpa only [ε, Duality.transpose, D.map_comp, Duality.Form.map_zero,
        comp_zero, Category.assoc] using ht
    rw [hε, Preadditive.neg_comp, neg_eq_zero] at ht'
    exact ht' 
  have hxe : x ≫ e = 0 := by
    apply (cancel_mono γ.hom).1
    calc
      _ = ε ≫ b.inv ≫ (b.hom ≫ D.map a) := by
        simp only [x, Category.assoc, he]
      _ = ε ≫ D.map a := by simp only [Iso.inv_hom_id_assoc]
      _ = 0 := hεa
      _ = _ := by simp
  obtain ⟨r, hr⟩ := (Triangle.mk n u e).coyoneda_exact₃ hT x hxe
  change x = r ≫ u at hr
  have hup : (u ≫ x) ≫ (b.hom ≫ D.map u) = 0 := by
    have hsym : u ≫ D.transpose b.hom ≫ D.map u =
        (D.eta A).hom ≫ D.map (u ≫ b.hom ≫ D.map u) := by
      simpa only [Duality.transpose, D.map_comp, Category.assoc] using
        congrArg (fun z => z ≫ D.map b.hom ≫ D.map u) (D.bidual_naturality u)
    simp only [x, ε, Category.assoc, Iso.inv_hom_id_assoc, Preadditive.comp_sub,
      Preadditive.sub_comp]
    exact sub_eq_zero.mpr (hsym.trans hp.symm)
  obtain ⟨s, hs⟩ := (Triangle.mk a (b.hom ≫ D.map u) δ).coyoneda_exact₂ hS
    (u ≫ x) hup
  change u ≫ x = s ≫ a at hs
  have hax : a ≫ x = 0 := by
    simp only [x, ε, ← Category.assoc, ha, zero_comp]
  have hcube : (x ≫ x) ≫ x = 0 := by
    calc
      _ = ((r ≫ u) ≫ x) ≫ x := congrArg (fun z => (z ≫ x) ≫ x) hr
      _ = (r ≫ (s ≫ a)) ≫ x := by
        simpa only [Category.assoc] using congrArg (fun z => (r ≫ z) ≫ x) hs
      _ = 0 := by simp only [Category.assoc, hax, comp_zero]
  refine ⟨3, ?_⟩
  simpa only [pow_succ, pow_zero, End.mul_def, End.one_def, End.of,
    Category.comp_id, Category.id_comp, Category.assoc, x, ε] using hcube


omit [D.functor.Additive] in
/-- Symmetrization retains any symmetric pullback of the pairing. -/
theorem symmetrize_preserves_symmetric_pullback {A B : C}
    (b : B ⟶ D.obj B) (u : A ⟶ B)
    (hp : u ≫ b ≫ D.map u = (D.eta A).hom ≫ D.map (u ≫ b ≫ D.map u)) :
    u ≫ D.symmetrize b ≫ D.map u = u ≫ b ≫ D.map u := by
  have htrans : u ≫ D.transpose b ≫ D.map u =
      (D.eta A).hom ≫ D.map (u ≫ b ≫ D.map u) := by
    simpa only [Duality.transpose, D.map_comp, Category.assoc] using
      congrArg (fun z => z ≫ D.map b ≫ D.map u) (D.bidual_naturality u)
  calc
    _ = (1 / 2 : ℚ) • ((u ≫ b ≫ D.map u) + (u ≫ D.transpose b ≫ D.map u)) := by
      simp only [Duality.symmetrize, Linear.comp_smul, Linear.smul_comp,
        Preadditive.comp_add, Preadditive.add_comp]
    _ = (1 / 2 : ℚ) • ((u ≫ b ≫ D.map u) + (u ≫ b ≫ D.map u)) := by
      rw [htrans, ← hp]
    _ = _ := by rw [← two_smul ℚ, smul_smul]; norm_num

/-- The two endpoint squares of a surgery diagram suffice to symmetrize its
nonsingular middle completion. The two distinguished triangles control the
error, which has cube zero after normalizing by the original pairing. -/
theorem exists_symmetric_surgery_completion
    [HasShift C ℤ] [HasZeroObject C]
    [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    {N A B : C} (u : A ⟶ B) (e : B ⟶ N⟦(1 : ℤ)⟧)
    (n : N ⟶ A) (a : N ⟶ B)
    (b : B ≅ D.obj B) (γ : N⟦(1 : ℤ)⟧ ≅ D.obj N)
    (δ : D.obj A ⟶ N⟦(1 : ℤ)⟧)
    (hT : Triangle.mk n u e ∈ distTriang C)
    (hS : Triangle.mk a (b.hom ≫ D.map u) δ ∈ distTriang C)
    (hp : u ≫ b.hom ≫ D.map u =
      (D.eta A).hom ≫ D.map (u ≫ b.hom ≫ D.map u))
    (ha : a ≫ b.hom = (D.eta N).hom ≫ D.map (e ≫ γ.hom))
    (he : b.hom ≫ D.map a = e ≫ γ.hom) :
    ∃ b' : B ≅ D.obj B, b'.hom = D.transpose b'.hom ∧
      u ≫ b'.hom ≫ D.map u = u ≫ b.hom ≫ D.map u := by
  have herror : a ≫ (D.transpose b.hom - b.hom) = 0 := by
    rw [Preadditive.comp_sub, D.transpose_left_square a (e ≫ γ.hom) b.hom he,
      ha, sub_self]
  haveI := isIso_symmetrize_of_nilpotent D b
    (transpose_error_nilpotent D u e n a b γ δ hT hS hp herror he)
  exact ⟨asIso (D.symmetrize b.hom), D.symmetrize_symmetric b.hom,
    symmetrize_preserves_symmetric_pullback D b.hom u hp⟩

end Submission.Obl.hs304_test_witt_localization.Surjectivity
