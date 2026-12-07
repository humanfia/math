import Submission.Obl.hs304_ball_basis_compact_cohomology.Basic
import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.ResolutionZeros
import Submission.Obl.hs304_compact_source_bounded.DerivedSingleCohomology
import Submission.Obl.hs304_compact_source_bounded.LocalExactness

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_closed_ball_constant_positive_acyclic
open Submission.Obl.hs304_compact_source_bounded
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

local instance convexCohomologyDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance convexCohomologyPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intros; rfl

/-- The accepted compact-convex slicing theorem supplies global primitives
on any compact space with a convex Euclidean coordinate image. -/
theorem compactConvex_globalPrimitives {X : TopCat.{0}} {N : ℕ}
    (φ : X → (Fin N → ℝ)) (hφ : Topology.IsEmbedding φ)
    (hX : IsCompact (Set.univ : Set X)) (hconv : Convex ℝ (φ '' Set.univ))
    (R : InjectiveResolution (realConstant X)) (q : ℤ) (hq : 0 < q)
    (s : (R.cochainComplex.X q).obj.obj (op ⊤))
    (hs : (R.cochainComplex.d q (q + 1)).hom.app (op ⊤) s = 0) :
    ∃ t : (R.cochainComplex.X (q - 1)).obj.obj (op ⊤),
      (R.cochainComplex.d (q - 1) q).hom.app (op ⊤) t = s := by
  have hs' : IsCocycle R.cochainComplex s := by
    intro q'
    by_cases hq' : q + 1 = q'
    · subst q'; exact hs
    · exact d_shape hq' s
  obtain ⟨W, hW, hcover, t, ht⟩ := coboundary_near_compact_convex φ hφ
    (fun r => injective_moduleSheaf_isFlasque (R.cochainComplex.X r))
    (fun p r hpr hr U v hv z hz => cochain_local_lifting_of_exactAt R.cochainComplex
      p r hpr (CochainComplex.exactAt_of_isLE R.cochainComplex 0 r (by omega))
      U v (hv (r + 1)) z hz)
    (resolution_zeroCocyclesNearConnected X R) Set.univ hX hconv
    (q - 1) q (by omega) (by omega) ⊤ (Set.subset_univ _) s hs'
  have hWtop : W = ⊤ := top_unique (fun x _ => hcover (Set.mem_univ x))
  subst W
  exact ⟨t, by simpa using ht⟩

/-- Global primitives imply exactness after actual direct image to a singleton. -/
theorem pointComplex_exactAt_of_globalPrimitives {X P : TopCat.{0}} [Subsingleton P]
    (p : X ⟶ P) (I : CochainComplex (RealSheaf X) ℤ) (q : ℤ)
    (hI : ∀ s : (I.X q).obj.obj (op ⊤),
      (I.d q (q + 1)).hom.app (op ⊤) s = 0 →
        ∃ t : (I.X (q - 1)).obj.obj (op ⊤),
          (I.d (q - 1) q).hom.app (op ⊤) t = s) :
    (((TopCat.Sheaf.pushforward (ModuleCat ℝ) p).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).ExactAt q := by
  let F := TopCat.Sheaf.pushforward (ModuleCat ℝ) p
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  apply (HomologicalComplex.exactAt_iff' L (q - 1) q (q + 1) (by simp) (by simp)).mpr
  apply (moduleSheaf_exact_iff_local_lifting _).mpr
  intro U s hs y hy
  let W : Opens X := (Opens.map p).obj U
  change (I.d q (q + 1)).hom.app (op W) s = 0 at hs
  have hW : W = ⊤ := by
    apply top_unique
    intro x hx
    change p x ∈ U
    rw [Subsingleton.elim (p x) y]
    exact hy
  let i : (⊤ : Opens X) ⟶ W := eqToHom hW.symm
  let j : W ⟶ (⊤ : Opens X) := homOfLE le_top
  let s' : (I.X q).obj.obj (op ⊤) := (I.X q).obj.map i.op s
  have hs' : (I.d q (q + 1)).hom.app (op ⊤) s' = 0 := by
    have hn := congrArg (fun a => a s) ((I.d q (q + 1)).hom.naturality i.op)
    change (I.d q (q + 1)).hom.app (op ⊤) s' =
      (I.X (q + 1)).obj.map i.op ((I.d q (q + 1)).hom.app (op W) s) at hn
    rw [hn, hs, map_zero]
  obtain ⟨t, ht⟩ := hI s' hs'
  refine ⟨U, le_refl _, hy, (I.X (q - 1)).obj.map j.op t, ?_⟩
  change (I.d (q - 1) q).hom.app (op W) ((I.X (q - 1)).obj.map j.op t) =
    (I.X q).obj.map (𝟙 (op W)) s
  have hn := congrArg (fun a => a t) ((I.d (q - 1) q).hom.naturality j.op)
  change (I.d (q - 1) q).hom.app (op W) ((I.X (q - 1)).obj.map j.op t) =
    (I.X q).obj.map j.op ((I.d (q - 1) q).hom.app (op ⊤) t) at hn
  rw [hn, ht]
  change (I.X q).obj.map j.op ((I.X q).obj.map i.op s) =
    (I.X q).obj.map (𝟙 (op W)) s
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  congr 2

/-- Actual positive cohomology of constant real sheaves on compact convex models vanishes. -/
theorem compactConvex_positiveCohomology_isZero {X P : TopCat.{0}} [Subsingleton P]
    (p : X ⟶ P) {N : ℕ} (φ : X → (Fin N → ℝ)) (hφ : Topology.IsEmbedding φ)
    (hX : IsCompact (Set.univ : Set X)) (hconv : Convex ℝ (φ '' Set.univ))
    (q : ℤ) (hq : 0 < q) :
    IsZero (cohomologySheaf P ((derivedPush p).obj (realConstantComplex X)) q) := by
  let R := injectiveResolution (realConstant X)
  have hL := pointComplex_exactAt_of_globalPrimitives p R.cochainComplex q
    (compactConvex_globalPrimitives φ hφ hX hconv R q hq)
  exact hL.isZero_homology.of_iso
    (derivedSingleHomologyIso (TopCat.Sheaf.pushforward (ModuleCat ℝ) p)
      (realConstant X) R q)

/-- Actual direct image of a sheaf in degree zero has no negative cohomology. -/
theorem constant_negativeCohomology_isZero {X P : TopCat.{0}} (p : X ⟶ P)
    (q : ℤ) (hq : q < 0) :
    IsZero (cohomologySheaf P ((derivedPush p).obj (realConstantComplex X)) q) := by
  let R := injectiveResolution (realConstant X)
  let F := TopCat.Sheaf.pushforward (ModuleCat ℝ) p
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.cochainComplex
  have hX : IsZero (L.X q) := CochainComplex.isZero_of_isStrictlyGE L 0 q hq
  have hL : IsZero (L.homology q) :=
    ShortComplex.isZero_homology_of_isZero_X₂ (L.sc q) hX
  exact hL.of_iso (derivedSingleHomologyIso F (realConstant X) R q)

/-- The actual derived constant image of a compact convex model is concentrated in degree zero. -/
theorem compactConvex_cohomology_isZero {X P : TopCat.{0}} [Subsingleton P]
    (p : X ⟶ P) {N : ℕ} (φ : X → (Fin N → ℝ)) (hφ : Topology.IsEmbedding φ)
    (hX : IsCompact (Set.univ : Set X)) (hconv : Convex ℝ (φ '' Set.univ))
    (q : ℤ) (hq : q ≠ 0) :
    IsZero (cohomologySheaf P ((derivedPush p).obj (realConstantComplex X)) q) := by
  rcases lt_or_gt_of_ne hq with h | h
  · exact constant_negativeCohomology_isZero p q h
  · exact compactConvex_positiveCohomology_isZero p φ hφ hX hconv q h

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder
