-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/ConstantAcyclic/ConvexAcyclic.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/ConstantAcyclic/ConvexAcyclic.lean.
-- Adapted from this LOT tree, o201/session x0734, commit 2ffd69c,
-- Submission/Lib/HS304ConstantSheafAcyclic/ConvexAcyclic.lean.
-- Accepted o167 helpers are imported rather than copied.
-- Adapted from: here:o201, session x0734, commit f099211;
-- Submission/Obl/hs304_local_point_normalization/ConvexAcyclic.lean.
import Submission.Obl.hs304_compact_source_bounded.SectionDimension
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic

open Submission.Obl.hs304_compact_source_bounded

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

section ConstantKernel

variable {K : TopCat.{0}}
  {I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ}
  (ε : locallyConstantModuleSheaf ℝ K ⟶ I.X 0)

/-- A scalar gives a compatible degree-zero section of an augmented resolution. -/
def constantSection (W : Opens K) (c : ℝ) : (I.X 0).obj.obj (op W) :=
  ε.hom.app (op W) (LocallyConstant.const W c)

theorem constantSection_res {W V : Opens K} (h : V ≤ W) (c : ℝ) :
    (I.X 0).obj.map (homOfLE h).op (constantSection ε W c) =
      constantSection ε V c := by
  exact (congrArg (fun f => f (LocallyConstant.const W c))
    (ε.hom.naturality (homOfLE h).op)).symm

theorem constantSection_cocycle (hε : ε ≫ I.d 0 1 = 0)
    (W : Opens K) (c : ℝ) : IsCocycle I (constantSection ε W c) := by
  intro q
  by_cases hq : (0 : ℤ) + 1 = q
  · subst hq
    have h := congrArg (fun f : locallyConstantModuleSheaf ℝ K ⟶ I.X 1 =>
      f.hom.app (op W) (LocallyConstant.const W c)) hε
    exact h
  · exact d_shape hq _

/-- A zero-cocycle is a constant section near any preconnected subset
when the kernel in degree zero is the constant sheaf. -/
theorem zeroCocycle_constant_near_preconnected
    (hzero : ∀ (W : Opens K) (s : (I.X 0).obj.obj (op W)),
      IsCocycle I s → ∃ f : LocallyConstant W ℝ, ε.hom.app (op W) f = s)
    (Z : Set K) (hZ : IsPreconnected Z) (W : Opens K) (hZW : Z ⊆ W)
    (s : (I.X 0).obj.obj (op W)) (hs : IsCocycle I s) :
    ∃ (c : ℝ) (V : Opens K) (hVW : V ≤ W), Z ⊆ V ∧
      (I.X 0).obj.map (homOfLE hVW).op s = constantSection ε V c := by
  classical
  obtain ⟨f, hf⟩ := hzero W s hs
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · refine ⟨0, ⊥, bot_le, Set.empty_subset _, ?_⟩
    have := bot_subsingleton (I.X 0)
    exact Subsingleton.elim _ _
  · let c : ℝ := f ⟨z₀, hZW hz₀⟩
    let V : Opens K := ⟨Subtype.val '' {z : W | f z = c},
      W.isOpen.isOpenMap_subtype_val _ (f.isLocallyConstant.isOpen_fiber c)⟩
    have hVW : V ≤ W := by rintro _ ⟨z, _, rfl⟩; exact z.property
    have hZV : Z ⊆ V := by
      intro z hz
      refine ⟨⟨z, hZW hz⟩, ?_, rfl⟩
      have : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.mp hZ
      let g : LocallyConstant Z ℝ := f.comap
        ⟨fun z => ⟨z.val, hZW z.property⟩, continuous_subtype_val.subtype_mk _⟩
      exact g.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨z₀, hz₀⟩
    refine ⟨c, V, hVW, hZV, ?_⟩
    rw [← hf]
    rw [← ConcreteCategory.comp_apply, ← ε.hom.naturality,
      ConcreteCategory.comp_apply]
    congr 1
    apply LocallyConstant.ext
    intro z
    obtain ⟨w, hw, he⟩ := z.property
    have he' : w = (⟨z.val, hVW z.property⟩ : W) := Subtype.ext he
    change f ⟨z.val, hVW z.property⟩ = c
    rw [← he']
    exact hw

end ConstantKernel

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic
