import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.PrimaryChain
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.HeckeTorus
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.TorusDimension
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SmoothLevel
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing MonObj
open Mazur__abelian_hom_connected_finite_factor
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PrimaryHeckeDescent
open Kummer
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] AbelianScheme.commutative
variable {p ℓ : ℕ} [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime] {M : Model p}
  (D : FieldFactor M) (P : PrimaryIsogeny D ℓ) (H : PrimeLayerChain P.h ℓ)
  {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
/-- Smooth relative dimension is constant on the marked model. Its open special torus
therefore determines the dimension of the rational abelian variety. -/
theorem dimension_of_toric_model {A : AbelianScheme baseQ} {R F : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F] (N : MarkedModel R F A)
    (T : TorusComponent ((Over.pullback (toResidue R)).mapGrp.obj N.group) L) :
    SmoothOfRelativeDimension (Module.finrank ℤ L) A.group.X.hom := by
  have := N.smooth
  have := N.connectedSpace
  obtain ⟨e,he⟩ := exists_smooth_relative_dimension N.group.X.hom
  have := A.smooth
  have := A.connected
  have := GeometricallyConnected.connectedSpace A.group.X.hom A.group.X.hom.isOpenMap
  obtain ⟨d,hd⟩ := exists_smooth_relative_dimension A.group.X.hom
  let G := (generic F).obj N.group.X
  let B := (generic F).obj A.group.X
  have hg : SmoothOfRelativeDimension e G.hom := inferInstanceAs (SmoothOfRelativeDimension e (pullback.snd _ _))
  have hb : SmoothOfRelativeDimension d B.hom := inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd _ _))
  let j := (Grp.forget _ ⋙ Over.forget _).mapIso N.mark
  have eq : j.hom ≫ B.hom = G.hom := N.mark.hom.hom.hom.w
  have : Nonempty G.left := ⟨(η[G]).left (closedPoint F)⟩
  have hgd : SmoothOfRelativeDimension d G.hom := by
    rw [← eq]
    simpa only [Nat.zero_add] using smoothOfRelativeDimension_comp 0 d j.hom B.hom
  obtain rfl : e = d := smooth_dimension_unique G.hom hg hgd
  let k := ResidueField R
  let S := ((Over.pullback (toResidue R)).mapGrp.obj N.group).X
  have hs : SmoothOfRelativeDimension e S.hom := inferInstanceAs (SmoothOfRelativeDimension e (pullback.snd _ _))
  let i := T.inclusion.hom.hom
  have : IsOpenImmersion i.left := T.immersion
  have ht : SmoothOfRelativeDimension e (SplitTorus.scheme k L).X.hom := by
    rw [← i.w]
    simpa only [Nat.zero_add] using smoothOfRelativeDimension_comp 0 e i.left S.hom
  have : Nonempty (SplitTorus.scheme k L).X.left := ⟨(η[(SplitTorus.scheme k L).X]).left (closedPoint k)⟩
  exact (smooth_dimension_unique _ (SplitTorus.smooth_dimension k L) ht).symm ▸ hd
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
