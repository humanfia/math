/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Limits.Types.Products

/-! # Tensor contractions for simplex chains -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped Simplicial

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.TensorModels

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : Type} [CommRing R]

/-- Tensor products preserve chain homotopy equivalences. -/
def tensorEquiv {K K' L L' : ChainComplex (ModuleCat R) ℕ}
    (e : HomotopyEquiv K K') (f : HomotopyEquiv L L') :
    HomotopyEquiv (K ⊗ L) (K' ⊗ L') where
  hom := e.hom ⊗ₘ f.hom
  inv := e.inv ⊗ₘ f.inv
  homotopyHomInvId := by
    have h : Homotopy ((e.hom ≫ e.inv) ⊗ₘ (f.hom ≫ f.inv)) (𝟙 K ⊗ₘ 𝟙 L) :=
      (HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyHomInvId (f.hom ≫ f.inv)
        (curriedTensor (ModuleCat R)) (ComplexShape.down ℕ)).trans
        (HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K) f.homotopyHomInvId
          (curriedTensor (ModuleCat R)) (ComplexShape.down ℕ))
    simpa only [tensorHom_comp_tensorHom, id_tensorHom_id] using h
  homotopyInvHomId := by
    have h : Homotopy ((e.inv ≫ e.hom) ⊗ₘ (f.inv ≫ f.hom)) (𝟙 K' ⊗ₘ 𝟙 L') :=
      (HomologicalComplex.mapBifunctorMapHomotopy₁ e.homotopyInvHomId (f.inv ≫ f.hom)
        (curriedTensor (ModuleCat R)) (ComplexShape.down ℕ)).trans
        (HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K') f.homotopyInvHomId
          (curriedTensor (ModuleCat R)) (ComplexShape.down ℕ))
    simpa only [tensorHom_comp_tensorHom, id_tensorHom_id] using h

/-- The standard simplicial chain complex of a simplex contracts onto the
coefficient module in degree zero. -/
def simplexContraction (R : Type) [CommRing R] (n : ℕ) :
    HomotopyEquiv (Δ[n].chainComplex (ModuleCat.of R R))
      (HomologicalComplex.tensorUnit (ModuleCat R) (ComplexShape.down ℕ)) :=
  ((SSet.Augmented.StandardSimplex.extraDegeneracy ⦋n⦌).map
    (sigmaConst.obj (ModuleCat.of R R))).homotopyEquiv |>.trans
      (HomotopyEquiv.ofIso ((ChainComplex.single₀ (ModuleCat R)).mapIso
        (coproductUniqueIso (fun _ : terminal (Type) => ModuleCat.of R R))))

/-- Tensor products of two standard-simplex chain complexes contract onto
the coefficient module in degree zero. -/
def simplexTensorContraction (R : Type) [CommRing R] (p q : ℕ) :
    HomotopyEquiv
      (Δ[p].chainComplex (ModuleCat.of R R) ⊗ Δ[q].chainComplex (ModuleCat.of R R))
      (HomologicalComplex.tensorUnit (ModuleCat R) (ComplexShape.down ℕ)) :=
  (tensorEquiv (simplexContraction R p) (simplexContraction R q)).trans
    (HomotopyEquiv.ofIso (HomologicalComplex.leftUnitor _))

/-- A contraction onto degree zero is exact at the augmentation, including for
chain complexes whose boundary map is not injective. -/
theorem exact_zero {K : ChainComplex (ModuleCat R) ℕ} {M : ModuleCat R}
    (e : HomotopyEquiv K ((ChainComplex.single₀ (ModuleCat R)).obj M)) :
    (ShortComplex.mk (K.d 1 0) (e.hom.f 0) (by
      rw [← e.hom.comm, HomologicalComplex.single_obj_d, comp_zero])).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro z hz
  let h := e.homotopyHomInvId
  have hc : e.hom.f 0 ≫ e.inv.f 0 = h.hom 0 1 ≫ K.d 1 0 + 𝟙 (K.X 0) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] using h.comm 0
  have hx := ConcreteCategory.congr_hom hc z
  change e.inv.f 0 (e.hom.f 0 z) = K.d 1 0 (h.hom 0 1 z) + z at hx
  change e.hom.f 0 z = 0 at hz
  rw [hz, map_zero] at hx
  refine ⟨-h.hom 0 1 z, ?_⟩
  change K.d 1 0 (-h.hom 0 1 z) = z
  rw [map_neg]
  exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hx.symm)

/-- A complex contracted onto degree zero is exact in every positive degree. -/
theorem exact_positive {K : ChainComplex (ModuleCat R) ℕ} {M : ModuleCat R}
    (e : HomotopyEquiv K ((ChainComplex.single₀ (ModuleCat R)).obj M)) (n : ℕ) :
    (ShortComplex.mk (K.d (n + 2) (n + 1)) (K.d (n + 1) n) (K.d_comp_d _ _ _)).Exact := by
  have hK : K.ExactAt (n + 1) :=
    (quasiIsoAt_iff_exactAt' e.hom (n + 1)
      (ChainComplex.exactAt_succ_single_obj _ _)).mp inferInstance
  exact ((HomologicalComplex.exactAt_iff' K (n + 2) (n + 1) n)
    (by simp [ChainComplex.prev]) (by simp)).mp hK

end

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.TensorModels
