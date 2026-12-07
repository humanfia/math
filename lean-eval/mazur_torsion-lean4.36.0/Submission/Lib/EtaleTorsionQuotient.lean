import Mathlib
import Submission.Lib.AbelianTorsionPoints
/-! Étale multiplication and torsion in a proper, geometrically connected quotient.
Adapted from: here:o036
-/
namespace Submission.Lib.EtaleTorsionQuotient
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.AbelianSchemeTorsion Submission.Lib.AbelianTorsionPoints
open Submission.Lib.PointedAlbanese
universe u
/-- A map to the fiber product in a commuting square of proper schemes is
surjective if it is étale over a nonempty connected fiber product. -/
private theorem surjective_division_square {X Y P : Scheme.{u}} (f : X ⟶ Y)
    (q : Y ⟶ Y) (r : P ⟶ X) (s : P ⟶ Y) (H : IsPullback r s f q) (d : X ⟶ P)
    [ConnectedSpace Y] [GeometricallyConnected f] [IsProper f]
    [Etale (d ≫ r)] [Etale q] [IsProper (d ≫ r)] [IsSeparated q] : Surjective d := by
  have : GeometricallyConnected s := MorphismProperty.of_isPullback H ‹GeometricallyConnected f›
  have : IsProper s := MorphismProperty.of_isPullback H ‹IsProper f›
  have : ConnectedSpace P := by
    rw [connectedSpace_iff_univ]
    simpa using Topology.IsCoinducing.isConnected_preimage_of_isClosed
      s.isConnected_preimage_singleton (s.isClosedMap.isQuotientMap s.continuous s.surjective).isCoinducing
      isClosed_univ isConnected_univ
  have : Etale r := MorphismProperty.of_isPullback H.flip ‹Etale q›
  have : IsSeparated r := MorphismProperty.of_isPullback H.flip ‹IsSeparated q›
  have := IsProper.of_comp d r
  have := Etale.of_comp d r
  obtain ⟨x, _⟩ := f.surjective (Classical.arbitrary Y)
  exact ⟨Set.range_eq_univ.mp (IsClopen.eq_univ
    ⟨d.isClosedMap.isClosed_range, d.isOpenMap.isOpen_range⟩ ⟨d x, x, rfl⟩)⟩
/-- Over a field where multiplication by n is étale on both groups, a proper
homomorphism with geometrically connected fibers surjects on n-torsion. -/
theorem surjective_torsion_of_etale_multiplication {S S' : Scheme.{u}} (u : S' ⟶ S)
    [Subsingleton S'] [Nonempty S'] {J A : AbelianScheme S}
    (f : J.group.X ⟶ A.group.X) (hf : IsMonHom f) (n : ℕ)
    [GeometricallyConnected ((Over.pullback u).map f).left]
    (hJ : Etale ((Over.pullback u).map ((𝟙 J.group.X : J.group.X ⟶ J.group.X) ^ n)).left)
    (hA : Etale ((Over.pullback u).map ((𝟙 A.group.X : A.group.X ⟶ A.group.X) ^ n)).left) :
    Surjective ((Over.pullback u).map (Submission.Lib.AbelianSchemeTorsion.map n f hf).hom.hom).left := by
  let F := Over.pullback u ⋙ Over.forget S'
  let p := (𝟙 J.group.X : J.group.X ⟶ J.group.X) ^ n
  let q := (𝟙 A.group.X : A.group.X ⟶ A.group.X) ^ n
  have w : p ≫ f = f ≫ q := by simp [p, q, pow_comp, comp_pow]
  let d := pullback.lift p f w
  let a := torsionInclusion J n
  let b := torsionInclusion A n
  let t := (Submission.Lib.AbelianSchemeTorsion.map n f hf).hom.hom
  have hJ0 := isPullback_torsionInclusion J n
  have hA0 := isPullback_torsionInclusion A n
  have hta : t ≫ b = a ≫ f := torsionMap_comp_inclusion n f hf
  have w' : (toUnit (subgroup n A).X ≫ η[J.group.X]) ≫ f = b ≫ q := by
    rw [Category.assoc, IsMonHom.one_hom]
    exact hA0.w.symm
  let j := pullback.lift (toUnit (subgroup n A).X ≫ η[J.group.X]) b w'
  have K : IsPullback a t d j := by
    apply IsPullback.mk'
    · apply pullback.hom_ext
      · simp only [d, j, Category.assoc, pullback.lift_fst]
        rw [← Category.assoc, comp_toUnit]
        exact hJ0.w
      · simp only [d, j, Category.assoc, pullback.lift_snd, hta]
    · intro T a' b' h _
      have := mono_torsionInclusion J n
      exact (cancel_mono (torsionInclusion J n)).mp h
    · intro T x y h
      have hx : x ≫ p = toUnit T ≫ η[J.group.X] := by
        simpa only [d, j, Category.assoc, pullback.lift_fst, comp_toUnit_assoc] using
          congrArg (fun g ↦ g ≫ pullback.fst f q) h
      have hy : x ≫ f = y ≫ b := by
        simpa only [d, j, Category.assoc, pullback.lift_snd] using
          congrArg (fun g ↦ g ≫ pullback.snd f q) h
      refine ⟨hJ0.lift x (toUnit T) hx, hJ0.lift_fst _ _ _, ?_⟩
      have := mono_torsionInclusion A n
      apply (cancel_mono (torsionInclusion A n)).mp
      rw [Category.assoc, show t ≫ torsionInclusion A n = _ from hta,
        ← Category.assoc, show hJ0.lift x (toUnit T) hx ≫ a = x from hJ0.lift_fst _ _ _]
      exact hy
  let X := (Over.pullback u).obj J.group.X
  let Y := (Over.pullback u).obj A.group.X
  have Xprop : IsProper X.hom := by have := J.proper; exact inferInstanceAs (IsProper (pullback.snd _ _))
  have Yprop : IsProper Y.hom := by have := A.proper; exact inferInstanceAs (IsProper (pullback.snd _ _))
  have : GeometricallyConnected Y.hom := by have := A.connected; exact inferInstanceAs (GeometricallyConnected (pullback.snd _ _))
  have : ConnectedSpace (F.obj A.group.X) := GeometricallyConnected.connectedSpace_of_subsingleton Y.hom
  have hproper {V : Over S'} (a : X ⟶ V) [IsSeparated V.hom] : IsProper a.left := by
    have : IsProper (a.left ≫ V.hom) := a.w.symm ▸ Xprop
    exact IsProper.of_comp _ V.hom
  have : IsProper (F.map f) := hproper ((Over.pullback u).map f)
  have : IsProper (F.map p) := hproper ((Over.pullback u).map p)
  have : IsProper (F.map q) := by
    let b := (Over.pullback u).map q
    have : IsProper (b.left ≫ Y.hom) := b.w.symm ▸ Yprop
    exact IsProper.of_comp b.left Y.hom
  have hpr : F.map d ≫ F.map (pullback.fst f q) = F.map p := by rw [← F.map_comp]; simp [d]
  have : IsProper (F.map d ≫ F.map (pullback.fst f q)) := hpr ▸ ‹IsProper (F.map p)›
  have : Etale (F.map d ≫ F.map (pullback.fst f q)) := hpr ▸ hJ
  have : GeometricallyConnected (F.map f) := ‹GeometricallyConnected ((Over.pullback u).map f).left›
  have : Etale (F.map q) := hA
  have Hd := surjective_division_square (F.map f) (F.map q) _ _ ((IsPullback.of_hasPullback f q).map F) (F.map d)
  exact MorphismProperty.of_isPullback (P := @Surjective) (K.map F) Hd
end Submission.Lib.EtaleTorsionQuotient
