import Submission.Lib.HS304WittBridge

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_shift_dense_double_form_lift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304CategoricalForms

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasBinaryBiproducts C] (D : Duality C) [D.functor.Additive]

/-- The off-diagonal pairing of the split hyperbolic form. -/
def hyperbolicPairing (X : C) : X ⊞ D.obj X ⟶ D.obj (X ⊞ D.obj X) :=
  biprod.fst ≫ (D.eta X).hom ≫ D.map biprod.snd + biprod.snd ≫ D.map biprod.fst

def hyperbolicInverse (X : C) : D.obj (X ⊞ D.obj X) ⟶ X ⊞ D.obj X :=
  D.map (biprod.inl : X ⟶ X ⊞ D.obj X) ≫ biprod.inr +
  D.map (biprod.inr : D.obj X ⟶ X ⊞ D.obj X) ≫ (D.eta X).inv ≫ biprod.inl

theorem hyperbolic_hom_inv (X : C) :
    hyperbolicPairing D X ≫ hyperbolicInverse D X = 𝟙 _ := by
  simp only [hyperbolicPairing, hyperbolicInverse, Preadditive.add_comp,
    Preadditive.comp_add, Category.assoc, ← D.map_comp_assoc,
    biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
    D.map_id, Duality.Form.map_zero, comp_zero, zero_comp, Category.id_comp,
    Iso.hom_inv_id_assoc, add_zero, zero_add]
  simpa only [add_comm] using (biprod.total (X := X) (Y := D.obj X))

theorem hyperbolic_inv_hom (X : C) :
    hyperbolicInverse D X ≫ hyperbolicPairing D X = 𝟙 _ := by
  simp only [hyperbolicPairing, hyperbolicInverse, Preadditive.add_comp,
    Preadditive.comp_add, Category.assoc, biprod.inl_fst_assoc,
    biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
    comp_zero, zero_comp, Iso.inv_hom_id_assoc, add_zero, zero_add]
  rw [← D.map_comp, ← D.map_comp, ← Duality.Form.map_add, add_comm, biprod.total, D.map_id]

theorem hyperbolic_symmetric (X : C) :
    hyperbolicPairing D X = (D.eta (X ⊞ D.obj X)).hom ≫
      D.map (hyperbolicPairing D X) := by
  simp only [hyperbolicPairing, Duality.Form.map_add, D.map_comp,
    Preadditive.comp_add]
  have h₁ := D.bidual_naturality (biprod.fst : X ⊞ D.obj X ⟶ X)
  have h₂ := D.bidual_naturality (biprod.snd : X ⊞ D.obj X ⟶ D.obj X)
  simp only [← Category.assoc]
  rw [← h₁, ← h₂]
  simp only [Category.assoc, reassoc_of% (D.coherence X)]
  exact add_comm _ _

/-- A split hyperbolic form exists without exactness of the duality. -/
def hyperbolic (X : C) : D.Form where
  obj := X ⊞ D.obj X
  pairing :=
    { hom := hyperbolicPairing D X
      inv := hyperbolicInverse D X
      hom_inv_id := hyperbolic_hom_inv D X
      inv_hom_id := hyperbolic_inv_hom D X }
  symmetric := hyperbolic_symmetric D X

theorem hyperbolic_pairing_inl (X : C) :
    (hyperbolic D X).pairing.hom ≫ D.map (biprod.inl : X ⟶ X ⊞ D.obj X) =
      biprod.snd := by
  simp [hyperbolic, hyperbolicPairing, Preadditive.add_comp, Category.assoc,
    ← D.map_comp]

variable [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [D.functor.CommShift ℤ]

/-- The split summand is a lagrangian for the hyperbolic form. -/
def hyperbolicLagrangian (X : C) : (hyperbolic D X).Lagrangian where
  obj := X
  inclusion := biprod.inl
  connecting := 0
  distinguished := by
    change Triangle.mk _ _ _ ∈ distTriang C
    rw [hyperbolic_pairing_inl]
    exact binaryBiproductTriangle_distinguished X (D.obj X)
  selfdual := by
    exact (zero_comp).trans
      (D.dualTriangle_mor₃_zero
        ((hyperbolic D X).lagrangianTriangle X biprod.inl 0) rfl).symm

end
end Submission.Obl.hs304_shift_dense_double_form_lift
