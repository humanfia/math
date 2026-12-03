import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Rat.Defs

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Simplicial MonoidalCategory

namespace Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso

attribute [local instance] Module.Free.of_divisionRing

noncomputable abbrev rationalAF : SimplicialObject (ModuleCat.{0} ℚ) ⥤
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ)

noncomputable def tensorPower (V : SimplicialObject (ModuleCat.{0} ℚ)) :
    ℕ → SimplicialObject (ModuleCat.{0} ℚ)
  | 0 => 𝟙_ (SimplicialObject (ModuleCat.{0} ℚ))
  | r + 1 => tensorPower V r ⊗ V

noncomputable def tensorKernelSequence (U : SimplicialObject (ModuleCat.{0} ℚ))
    {D V : SimplicialObject (ModuleCat.{0} ℚ)} (p : D ⟶ V) :
    ShortComplex (SimplicialObject (ModuleCat.{0} ℚ)) :=
  ShortComplex.mk ((𝟙 U) ⊗ₘ kernel.ι p) ((𝟙 U) ⊗ₘ p) (by
    ext s : 1
    change (𝟙 (U.obj s) ⊗ₘ (kernel.ι p).app s) ≫
      (𝟙 (U.obj s) ⊗ₘ p.app s) = 0
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    have hk : (kernel.ι p).app s ≫ p.app s = 0 := by
      exact congrArg (fun f => f.app s) (kernel.condition p)
    simp [hk])

lemma tensorKernelSequence_chains_shortExact
    (U : SimplicialObject (ModuleCat.{0} ℚ))
    {D V : SimplicialObject (ModuleCat.{0} ℚ)} (p : D ⟶ V) [Epi p] :
    ((tensorKernelSequence U p).map rationalAF).ShortExact := by
  let S : ShortComplex (SimplicialObject (ModuleCat.{0} ℚ)) :=
    ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel p }
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let E := (evaluation SimplexCategoryᵒᵖ (ModuleCat.{0} ℚ)).obj (Opposite.op ⦋n⦌)
  have h := (hS.map_of_exact E).map_of_exact (tensorLeft (U.obj (Opposite.op ⦋n⦌)))
  exact h

lemma rationalAF_homology_zero_of_obj_zero
    (V : SimplicialObject (ModuleCat.{0} ℚ))
    (hV : IsZero (V.obj (Opposite.op ⦋0⦌))) :
    IsZero ((rationalAF.obj V).homology 0) := by
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ hV

/-- A contractible cover reduces tensor connectivity to the homology sequence.
Only the acyclicity of the cover after tensoring is needed. -/
theorem tensorPower_homology_isZero_of_acyclic_cover
    (V D : SimplicialObject (ModuleCat.{0} ℚ)) (p : D ⟶ V) [Epi p]
    (hV : IsZero (V.obj (Opposite.op ⦋0⦌)))
    (hD : ∀ (U : SimplicialObject (ModuleCat.{0} ℚ)) (q : ℕ),
      IsZero ((rationalAF.obj (U ⊗ D)).homology q)) :
    ∀ (r : ℕ) (W : SimplicialObject (ModuleCat.{0} ℚ)) (q : ℕ), q < r →
      IsZero ((rationalAF.obj (W ⊗ tensorPower V r)).homology q) := by
  intro r
  induction r with
  | zero =>
    intro W q hq
    exact (Nat.not_lt_zero q hq).elim
  | succ r ih =>
    intro W q hq
    cases q with
    | zero =>
      apply rationalAF_homology_zero_of_obj_zero
      change IsZero (W.obj (Opposite.op ⦋0⦌) ⊗
        ((tensorPower V r).obj (Opposite.op ⦋0⦌) ⊗ V.obj (Opposite.op ⦋0⦌)))
      exact (tensorLeft _).map_isZero ((tensorLeft _).map_isZero hV)
    | succ q =>
      have hqr : q < r := Nat.lt_of_succ_lt_succ hq
      let U := W ⊗ tensorPower V r
      let S := (tensorKernelSequence U p).map rationalAF
      have hS : S.ShortExact := tensorKernelSequence_chains_shortExact U p
      have hmid : IsZero (S.X₂.homology (q + 1)) := hD U (q + 1)
      let e : U ⊗ kernel p ≅ (W ⊗ kernel p) ⊗ tensorPower V r :=
        (α_ W (tensorPower V r) (kernel p)) ≪≫
          (MonoidalCategory.tensorIso (Iso.refl W) (β_ (tensorPower V r) (kernel p))) ≪≫
          (α_ W (kernel p) (tensorPower V r)).symm
      have hleft : IsZero (S.X₁.homology q) := by
        exact IsZero.of_iso (ih (W ⊗ kernel p) q hqr)
          ((HomologicalComplex.homologyFunctor _ _ q).mapIso (rationalAF.mapIso e))
      have hrel : (ComplexShape.down ℕ).Rel (q + 1) q := by simp
      have hmono : Mono (hS.δ (q + 1) q hrel) := hS.mono_δ _ _ _ hmid
      have hlast : IsZero (S.X₃.homology (q + 1)) :=
        IsZero.of_mono (hS.δ (q + 1) q hrel) hleft
      exact IsZero.of_iso hlast
        ((HomologicalComplex.homologyFunctor _ _ (q + 1)).mapIso
          (rationalAF.mapIso (α_ W (tensorPower V r) V))).symm

end Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
