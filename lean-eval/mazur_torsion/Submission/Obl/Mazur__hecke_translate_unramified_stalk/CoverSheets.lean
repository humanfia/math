import Submission.Lib.AbelianTorsionPoints
import Submission.Lib.AbelDegreeSpecialization.TupleGeometry
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open Submission.Lib.PointedAlbanese
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CoverSheets
variable {k : Type} [Field k]
abbrev S := Spec (.of k)
abbrev Pt (X : Over (S (k := k))) := Over.mk (𝟙 S) ⟶ X
abbrev point {X : Over (S (k := k))} (u : Pt X) : X.left := u.left (closedPoint k)
variable {C : Over (S (k := k))} {A B : AbelianScheme (S (k := k))}
variable (a : C ⟶ A.group.X) (m : B.group.X ⟶ A.group.X) [IsMonHom m]
variable (c : Pt C) (ha : c ≫ a = 1)
abbrev T := pullback a m
abbrev pr : T a m ⟶ C := pullback.fst a m
abbrev val : T a m ⟶ B.group.X := pullback.snd a m
/-- The point of the isogeny cover over the base point having prescribed value in its kernel. -/
def sheet (u : Pt B.group.X) (hu : u ≫ m = 1) : Pt (T a m) :=
  pullback.lift c u (ha.trans hu.symm)
abbrev origin := sheet a m c ha 1 (one_comp _)
private def translate (u : Pt B.group.X) (hu : u ≫ m = 1) : T a m ⟶ T a m := by
  refine pullback.lift (pr a m) (val a m * (toUnit _ ≫ u)) ?_
  rw [mul_comp, Category.assoc, hu, comp_one, _root_.mul_one, pullback.condition]
private theorem sheet_translate (v u : Pt B.group.X) (hv : v ≫ m = 1) (hu : u ≫ m = 1) :
    sheet a m c ha v hv ≫ translate a m u hu =
      sheet a m c ha (v*u) (by rw [mul_comp, hv, hu, _root_.mul_one]) := by
  apply pullback.hom_ext
  · simp [sheet, translate]
  · simp only [sheet, translate, Category.assoc, pullback.lift_snd, comp_mul, comp_toUnit_assoc,
      show toUnit (Over.mk (𝟙 (S (k := k)))) = 𝟙 _ from toUnit_unique _ _, Category.id_comp]
/-- Kernel points joined to the marked lift form a submonoid. Translation
takes its component onto the component through the translating point. -/
def markedSheets : Submonoid (Pt B.group.X) where
  carrier := {u | ∃ hu : u ≫ m = 1, point (sheet a m c ha u hu) ∈ connectedComponent (point (origin a m c ha))}
  one_mem' := ⟨one_comp _, mem_connectedComponent⟩
  mul_mem' := by
    rintro v u ⟨hv, hv'⟩ ⟨hu, hu'⟩
    refine ⟨by rw [mul_comp, hv, hu, _root_.mul_one], ?_⟩
    have home : origin a m c ha ≫ translate a m u hu = sheet a m c ha u hu := by
      simpa only [_root_.one_mul] using sheet_translate a m c ha 1 u (one_comp _) hu
    have h := (translate a m u hu).left.continuous.mapsTo_connectedComponent (point (origin a m c ha)) hv'
    change point (sheet a m c ha v hv ≫ translate a m u hu) ∈
      connectedComponent (point (origin a m c ha ≫ translate a m u hu)) at h
    rwa [home, sheet_translate a m c ha v u hv hu, ← connectedComponent_eq hu'] at h
/-- An open and closed finite map to a connected scheme has finitely many
components, each open and closed. -/
theorem component_clopen {X Y : Scheme} [ConnectedSpace Y]
    (f : X ⟶ Y) [Etale f] [IsFinite f] (x : X) : IsClopen (connectedComponent x) := by
  have : Finite (_root_.ConnectedComponents X) :=
    f.isOpenMap.finite_connectedComponents_of_finite_preimage_singleton_of_connectedSpace f.isClosedMap
      (f.finite_preimage_singleton (f x))
  simpa only [connectedComponents_preimage_singleton] using
    (isClopen_discrete ({ConnectedComponents.mk x} : Set (_root_.ConnectedComponents X))).preimage
      ConnectedComponents.continuous_coe
/-- If the connected component contains every marked geometric sheet, then
the cover is connected: its clopen complement cannot meet the fiber. -/
theorem connected_of_all_sheets [IsAlgClosed k] [ConnectedSpace C.left]
    [Etale (pr a m).left] [IsFinite (pr a m).left]
    (h : ∀ u : Pt B.group.X, u ≫ m = 1 → u ∈ markedSheets a m c ha) :
    ConnectedSpace (T a m).left := by
  let f := (pr a m).left
  let x := point (origin a m c ha)
  have hcl := component_clopen f x
  have full : connectedComponent x = Set.univ := by
    by_contra hn
    let V : (T a m).left.Opens := ⟨(connectedComponent x)ᶜ, hcl.1.isOpen_compl⟩
    have hV : IsClosed (V : Set (T a m).left) := hcl.2.isClosed_compl
    let D : Over (S (k := k)) := Over.mk (V.ι ≫ (T a m).hom)
    let j : D ⟶ T a m := Over.homMk V.ι
    have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion V.ι)
    have : IsClosedImmersion j.left := IsClosedImmersion.of_isPreimmersion _ (by
      change IsClosed (Set.range V.ι)
      simpa using hV)
    have : IsFinite (j ≫ pr a m).left := inferInstanceAs (IsFinite (j.left ≫ f))
    have : Etale (j ≫ pr a m).left := inferInstanceAs (Etale (j.left ≫ f))
    have hvne : Nonempty D.left := Set.nonempty_coe_sort.mpr (Set.nonempty_compl.mpr hn)
    have : Surjective (j ≫ pr a m).left := ⟨Set.range_eq_univ.mp
      (IsClopen.eq_univ ⟨(j ≫ pr a m).left.isClosedMap.isClosed_range,
        (j ≫ pr a m).left.isOpenMap.isOpen_range⟩ (Set.range_nonempty _))⟩
    obtain ⟨v, hv⟩ := Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective
      (j ≫ pr a m) (𝟙 S) c
    change v ≫ j ≫ pr a m = c at hv
    let u := v ≫ j ≫ val a m
    have hu : u ≫ m = 1 := by
      change (v ≫ j ≫ pullback.snd a m) ≫ m = _
      rwa [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc j,
        ← Category.assoc v, show v ≫ j ≫ pullback.fst a m = c from hv]
    obtain ⟨_, hm⟩ := h u hu
    have he : v ≫ j = sheet a m c ha u hu := by
      apply pullback.hom_ext
      · simpa only [Category.assoc, sheet, pullback.lift_fst] using hv
      · simp [sheet, u]
    rw [← he] at hm
    exact (point v).property hm
  exact { toNonempty := ⟨x⟩, isPreconnected_univ := full ▸ isConnected_connectedComponent.isPreconnected }
end CoverSheets
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
