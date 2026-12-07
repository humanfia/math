-- Adapted from: here:o004
import Submission.Lib.HS304CategoricalForms.Duality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Real-orthogonality algebra for categorical pairings.
An annihilator on one summand and an invertible adjoint on another force
the cross pairing to vanish. No duality on an orbit space is assumed here. -/

namespace Submission.Lib.HS304CategoricalForms

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Duality C} [D.functor.Additive]

namespace Duality.Form

variable (A : D.Form)

theorem adjoint_sub (f g : A.obj ⟶ A.obj) : A.adjoint (f - g) = A.adjoint f - A.adjoint g := by
  simp only [adjoint, map_sub, Preadditive.comp_sub, Preadditive.sub_comp]

omit [Preadditive C] [D.functor.Additive] in
/-- A genuine isometry has its inverse as adjoint. -/
theorem adjoint_isometry (T : A.Isometry A) : A.adjoint T.iso.hom = T.iso.inv := by
  apply (cancel_epi T.iso.hom).mp
  change T.iso.hom ≫ (A.pairing.hom ≫ D.map T.iso.hom ≫ A.pairing.inv) =
    T.iso.hom ≫ T.iso.inv
  calc
    _ = (T.iso.hom ≫ A.pairing.hom ≫ D.map T.iso.hom) ≫ A.pairing.inv := by
      simp only [Category.assoc]
    _ = _ := by rw [T.preserves, A.pairing.hom_inv_id, T.iso.hom_inv_id]

omit [Preadditive C] [D.functor.Additive] in
/-- Transposing a cross pairing using symmetry and natural biduality. -/
theorem cross_transpose {X Y : C} (i : X ⟶ A.obj) (j : Y ⟶ A.obj) :
    j ≫ A.pairing.hom ≫ D.map i = (D.eta Y).hom ≫ D.map (i ≫ A.pairing.hom ≫ D.map j) := by
  calc
    _ = j ≫ (D.eta A.obj).hom ≫ D.map A.pairing.hom ≫ D.map i := by
      simpa only [Category.assoc] using
        congrArg (fun z => j ≫ z ≫ D.map i) A.symmetric
    _ = (D.eta Y).hom ≫ D.map (D.map j) ≫ D.map A.pairing.hom ≫ D.map i := by
      simpa only [Category.assoc] using
        congrArg (fun z => z ≫ D.map A.pairing.hom ≫ D.map i) (D.bidual_naturality j)
    _ = _ := by simp only [D.map_comp, Category.assoc]

theorem cross_zero_symm {X Y : C} (i : X ⟶ A.obj) (j : Y ⟶ A.obj)
    (h : i ≫ A.pairing.hom ≫ D.map j = 0) :
    j ≫ A.pairing.hom ≫ D.map i = 0 := by
  rw [A.cross_transpose i j, h, map_zero, comp_zero]

omit [D.functor.Additive] in
/-- A vanishing operator on one component is orthogonal to a component on
which the adjoint operator is invertible. This is the categorical resolvent argument. -/
theorem cross_zero_of_invertible_adjoint {X Y : C}
    (i : X ⟶ A.obj) (j : Y ⟶ A.obj) (u v : A.obj ⟶ A.obj)
    (hadj : u ≫ A.pairing.hom = A.pairing.hom ≫ D.map v)
    (hi : i ≫ u = 0) (R : Y ≅ Y) (hj : j ≫ v = R.hom ≫ j) :
    i ≫ A.pairing.hom ≫ D.map j = 0 := by
  apply (cancel_mono (D.map R.hom)).mp
  rw [zero_comp]
  calc
    _ = i ≫ A.pairing.hom ≫ D.map (R.hom ≫ j) := by
      simp only [D.map_comp, Category.assoc]
    _ = i ≫ A.pairing.hom ≫ D.map (j ≫ v) := by rw [hj]
    _ = i ≫ u ≫ A.pairing.hom ≫ D.map j := by
      simp only [D.map_comp]
      simpa only [Category.assoc] using
        congrArg (fun z => i ≫ z ≫ D.map j) hadj.symm
    _ = 0 := by rw [← Category.assoc, hi, zero_comp]

/-- Two unitary operators give the annihilator/adjoint pair used to
separate real character summands, including conjugate complex characters. -/
theorem cross_zero_of_unitary_resolvent {X Y : C}
    (i : X ⟶ A.obj) (j : Y ⟶ A.obj) (T M : A.Isometry A)
    (hi : i ≫ (T.iso.hom - M.iso.hom) = 0) (R : Y ≅ Y)
    (hj : j ≫ (T.iso.inv - M.iso.inv) = R.hom ≫ j) :
    i ≫ A.pairing.hom ≫ D.map j = 0 := by
  have h : A.adjoint (T.iso.inv - M.iso.inv) = T.iso.hom - M.iso.hom := by
    rw [A.adjoint_sub]
    exact congrArg₂ (fun a b => a - b) (A.adjoint_isometry T.symm) (A.adjoint_isometry M.symm)
  exact A.cross_zero_of_invertible_adjoint i j _ _
    (by simpa only [h] using A.pairing_adjoint (T.iso.inv - M.iso.inv)) hi R hj

/-- The two off-diagonal pairings characterize self-adjointness of the
projector. The calculation does not require an image object for it. -/
theorem selfAdjoint_of_cross_vanishes (e : A.obj ⟶ A.obj)
    (h₀ : e ≫ A.pairing.hom ≫ D.map (𝟙 _ - e) = 0)
    (h₁ : (𝟙 _ - e) ≫ A.pairing.hom ≫ D.map e = 0) : A.SelfAdjoint e := by
  have h₀' : e ≫ A.pairing.hom - e ≫ A.pairing.hom ≫ D.map e = 0 := by
    simpa only [map_sub, D.map_id, Preadditive.comp_sub, Category.comp_id,
      Category.assoc] using h₀
  have h₁' : A.pairing.hom ≫ D.map e - e ≫ A.pairing.hom ≫ D.map e = 0 := by
    simpa only [Preadditive.sub_comp, Category.id_comp, Category.assoc] using h₁
  exact (sub_eq_zero.mp h₀').trans (sub_eq_zero.mp h₁').symm

/-- Symmetry supplies the other off-diagonal vanishing. -/
theorem selfAdjoint_of_cross_zero (e : A.obj ⟶ A.obj)
    (h : e ≫ A.pairing.hom ≫ D.map (𝟙 _ - e) = 0) : A.SelfAdjoint e :=
  A.selfAdjoint_of_cross_vanishes e h (A.cross_zero_symm e (𝟙 _ - e) h)

end Duality.Form
end Submission.Lib.HS304CategoricalForms
