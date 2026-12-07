import Submission.Lib.AbelianHomExtension
import Submission.Obl.Mazur__abelian_five_torsion_finite_flat.GenericFiber
import Submission.Obl.Mazur__abelian_five_torsion_finite_flat.Translation
import Submission.Obl.Mazur__abelian_five_torsion_finite_flat.Valuation
namespace Submission.Obl.Mazur__abelian_five_torsion_finite_flat
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.AbelianSchemeTorsion
open Submission.Lib.AbelianHomExtension
universe u
private theorem pullback_comp_mem (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] [P.IsStableUnderBaseChange] {X Y Z T : Scheme.{u}}
    (f : X ⟶ Y) (j : Z ⟶ Y) (a : T ⟶ Z) (h : P (pullback.snd f j)) :
    P (pullback.snd f (a ≫ j)) := by
  rw [← pullbackLeftPullbackSndIso_inv_snd_snd,
    P.cancel_left_of_respectsIso]
  exact P.pullback_snd _ _ h
set_option backward.isDefEq.respectTransparency false in
/-- Over a DVR, surjectivity of multiplication suffices. After localization at
a valuative point in the finite locus, pull back once more to a source stalk
over it, giving a section of the translated fiber. -/
theorem finite_flat_torsion_of_surjective (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (A : AbelianScheme (Spec (.of R))) (n : ℕ)
    [Surjective (multiplication A n).left] :
    IsFinite (subgroup n A).X.hom ∧ Flat (subgroup n A).X.hom := by
  let G := A.group.X
  let f := multiplication A n
  have hs : Smooth G.hom := A.smooth
  have hp : IsProper G.hom := A.proper
  have hc : GeometricallyConnected G.hom := A.connected
  have hpf : IsProper (f.left ≫ G.hom) := by rw [f.w]; exact hp
  have := IsProper.of_comp f.left G.hom
  have := integral_smooth_connected_group R G
  let s := closedPoint R
  let k := (Spec (.of R)).residueField s
  let Gs := (Over.pullback ((Spec (.of R)).fromSpecResidueField s)).obj G
  have : Smooth Gs.hom := inferInstanceAs (Smooth (pullback.snd G.hom _))
  have : IsProper Gs.hom := inferInstanceAs (IsProper (pullback.snd G.hom _))
  have : GeometricallyConnected Gs.hom := inferInstanceAs (GeometricallyConnected (pullback.snd G.hom _))
  let : GrpObj Gs := (Over.pullback ((Spec (.of R)).fromSpecResidueField s)).grpObjObj (G := G)
  have : IsIntegral (G.hom.fiber s) := integral_smooth_connected_group k Gs
  have : IsLocallyNoetherian (G.hom.fiber s) := LocallyOfFiniteType.isLocallyNoetherian Gs.hom
  have : CompactSpace (G.hom.fiber s) := QuasiCompact.compactSpace_of_compactSpace Gs.hom
  have : IsNoetherian (G.hom.fiber s) := ⟨⟩
  obtain ⟨U, hU, hfinite⟩ := exists_finite_near_fiber_generic (X := G) f s
  have hd := dense_valuation_stalks_in_closed_fiber R G.hom
  obtain ⟨v, hv, hvU⟩ := hd.exists_mem_open (U.isOpen.preimage (G.hom.fiberι s).continuous)
    ⟨_, hU⟩
  obtain ⟨x, hx⟩ := f.left.surjective (G.hom.fiberι s v)
  have : ValuationRing (G.left.presheaf.stalk (f.left x)) := hx ▸ hv
  obtain ⟨h₁, h₂⟩ := finite_flat_over_stalk f.left (f.left x) U (hx ▸ hvU)
  let a := G.left.fromSpecStalk x
  let T := Over.mk (a ≫ G.hom)
  let b : T ⟶ G := Over.homMk a
  have : Flat a := flat_fromSpecStalk x
  have hT : Flat T.hom := Flat.comp a G.hom
  have hxS : G.hom x = s := by
    have hm := Set.mem_range_self (f := G.hom.fiberι s) v
    rw [G.hom.range_fiberι] at hm
    change G.hom (G.hom.fiberι s v) = s at hm
    rw [← hx] at hm
    exact (congrArg (fun g : G.left ⟶ Spec (.of R) => g x) f.w.symm).trans hm
  have hcl : T.hom (closedPoint (G.left.presheaf.stalk x)) = closedPoint R := by
    change G.hom (G.left.fromSpecStalk x _) = _
    rw [Scheme.fromSpecStalk_closedPoint]; exact hxS
  have : Surjective T.hom := by
    constructor
    intro z
    obtain ⟨w, -, hw⟩ := Flat.generalizingMap T.hom (hcl ▸ specializes_closedPoint z)
    exact ⟨w, hw⟩
  have : QuasiCompact T.hom := inferInstanceAs (QuasiCompact (_ : Spec _ ⟶ Spec _))
  apply finite_flat_torsion_of_test_point A n b
  · change IsFinite (pullback.snd f.left (G.left.fromSpecStalk x ≫ f.left))
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact pullback_comp_mem @IsFinite _ _ _ h₁
  · change Flat (pullback.snd f.left (G.left.fromSpecStalk x ≫ f.left))
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact pullback_comp_mem @Flat _ _ _ h₂
end Submission.Obl.Mazur__abelian_five_torsion_finite_flat
