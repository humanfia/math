import Submission.Obl.Mazur__hecke_translate_unramified_stalk.CoverSum
import Submission.Lib.AbelianSchemeTorsion
import Submission.Lib.EtaleGroupPower
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
namespace CoverSheets
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory Limits
open Submission.Lib.PointedAlbanese Submission.Lib.AbelSum Submission.Lib.GeometricDivisors
open Submission.Lib.AbelDegreeSpecialization Submission.Lib.GroupHomExtension
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {k : Type} [Field k] {C : Over (S (k := k))} [GeometricallyConnected C.hom]
variable {A B : AbelianScheme (S (k := k))}
variable (a : C ⟶ A.group.X) (m : B.group.X ⟶ A.group.X) [IsMonHom m]
variable [Etale m.left] [IsFinite m.left] (c : Pt C) (ha : c ≫ a = 1) (n : ℕ)
variable [IsProper (sumMap A a n).left] (hs : IsoOnSections (sumMap A a n).left)
include ha hs in
private theorem connected_closed_base {K : Type} [Field K] [IsAlgClosed K]
    (i : Spec (.of K) ⟶ S (k := k)) : ConnectedSpace ((Over.pullback i).obj (T a m)).left := by
  let F := Over.pullback i
  let : GrpObj (F.obj A.group.X) := (baseChange i A).group.grp
  let : GrpObj (F.obj B.group.X) := (baseChange i B).group.grp
  have : IsCommMonObj (F.obj A.group.X) := (baseChange i A).commutative
  let e := asIso (piComparison F (fun _ : Fin n ↦ C))
  let q := sumMap A a n
  let q' := sumMap (baseChange i A) (F.map a) n
  have he : q' = e.inv ≫ F.map q := by
    rw [show F.map q = e.hom ≫ q' from sum_baseChange i a n, e.inv_hom_id_assoc]
  have : Flat (pullback.fst A.group.X.hom i) := inferInstanceAs (Flat (pullback.fst _ i))
  have hq := hs.of_isPullback (base_change_square i q).flip
  have : IsProper (F.map q).left := MorphismProperty.of_isPullback (P := @IsProper)
    (base_change_square i q).flip inferInstance
  have : IsProper q'.left := by rw [he, Over.comp_left]; infer_instance
  have hq' : IsoOnSections q'.left := by
    rw [he, Over.comp_left]
    exact IsoOnSections.comp (f := e.inv.left) (fun U ↦ inferInstance) hq
  let m' := F.map m
  have : Etale m'.left := MorphismProperty.of_isPullback (P := @Etale)
    (base_change_square i m).flip inferInstance
  have : IsFinite m'.left := MorphismProperty.of_isPullback (P := @IsFinite)
    (base_change_square i m).flip inferInstance
  have : ConnectedSpace (F.obj C).left := GeometricallyConnected.geometrically_connectedSpace _ _ _
    (IsPullback.of_hasPullback C.hom i)
  have hpt : pullSection i c ≫ F.map a = (1 : Pt (baseChange i A).group.X) := by
    change (Functor.LaxMonoidal.ε F ≫ F.map c) ≫ F.map a = _
    rw [Category.assoc, ← F.map_comp, ha, F.map_one, comp_one]
  have := connected_of_stein_sum (A := baseChange i A) (B := baseChange i B)
    (F.map a) m' (pullSection i c) hpt n hq'
  let v := ((IsPullback.of_hasPullback a m).map F).isoPullback
  have : IsIso v.inv.left := (Over.forget _).map_isIso v.inv
  exact v.inv.left.surjective.connectedSpace v.inv.left.continuous
include ha hs in
/-- A single rational Stein sum proves geometric connectedness of the whole
curve cover, including after arbitrary field extensions. -/
theorem geometricallyConnected_of_stein_sum : GeometricallyConnected (T a m).hom := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ i ↦ ?_⟩
  let j := geometricPoint K
  let X := T a m
  let f := (Over.pullback i).obj X
  let L := (Over.pullback j).obj f
  let p := pullback.fst f.hom j
  have sq := (IsPullback.of_hasPullback f.hom j).paste_horiz (IsPullback.of_hasPullback X.hom i)
  have : ConnectedSpace ((Over.pullback (j ≫ i)).obj X).left := connected_closed_base a m c ha n hs (j ≫ i)
  let e : L.left ≅ ((Over.pullback (j ≫ i)).obj X).left := sq.isoPullback
  have : ConnectedSpace (pullback f.hom j : Scheme) := e.inv.surjective.connectedSpace e.inv.continuous
  exact p.surjective.connectedSpace p.continuous
end
end CoverSheets
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
