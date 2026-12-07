import Mathlib
import ChallengeDeps
import Submission.Lib.AbelianSchemeTorsion
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Lib.AbelianTorsionPoints
import Submission.Lib.GroupSchemePower
namespace Submission.Obl.Mazur__generic_five_torsion_surjective_of_connected
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Submission.Lib.PointedAlbanese Submission.Lib.AbelianTorsionPoints
open scoped CategoryTheory.Obj
universe u
/-- Form the kernel in group objects so that it retains its group law and
its underlying square is a pullback in schemes over the base. -/
private theorem exists_kernel {S : Scheme.{u}} {J A : Grp (Over S)} (f : J ⟶ A) :
    ∃ (H : Grp (Over S)) (j : H ⟶ J),
      IsPullback j.hom.hom (toUnit H.X) f.hom.hom η[A.X] := by
  let z : Grp.trivial (Over S) ⟶ A := default
  let H := pullback f z
  let j := pullback.fst f z
  let r := pullback.snd f z
  have h : IsPullback j.hom.hom r.hom.hom f.hom.hom z.hom.hom :=
    (IsPullback.of_hasPullback f z).map (Grp.forget _)
  refine ⟨H, j, ?_⟩
  rw [← toUnit_unique r.hom.hom (toUnit H.X)]
  exact h
/-- Surjectivity of the geometric power map gives roots of field-valued points. -/
private theorem power_surjective_on_points {S : Scheme.{u}} (H : Grp (Over S))
    [IsProper H.X.hom] {k : Type u} [Field k] [IsAlgClosed k]
    (b : Spec (.of k) ⟶ S) (n : ℕ)
    (hs : Surjective ((𝟙 ((Over.pullback b).obj H.X) : _ ⟶ _) ^ n).left) :
    Function.Surjective (fun z : Over.mk b ⟶ H.X ↦ z ^ n) := by
  let F := Over.pullback b
  let P := (𝟙 H.X : H.X ⟶ H.X) ^ n
  have hP : F.map P = (𝟙 (F.obj H.X) : _ ⟶ _) ^ n := by
    calc
      _ = (F.map (𝟙 H.X)) ^ n := map_pow F.homMonoidHom (𝟙 H.X) n
      _ = _ := congrArg (fun a : F.obj H.X ⟶ F.obj H.X ↦ a ^ n) (F.map_id H.X)
  have : Surjective (F.map P).left := hP ▸ hs
  have : LocallyOfFiniteType (F.obj H.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom b))
  have : LocallyOfFiniteType ((F.map P).left ≫ (F.obj H.X).hom) := by
    rw [Over.w]; infer_instance
  have := locallyOfFiniteType_of_comp (F.map P).left (F.obj H.X).hom
  have h := (surjective_pullback_points_iff b (Over.mk (𝟙 _)) P).mp
    (lift_geometric_points_of_surjective (F.map P) (𝟙 _))
  change Function.Surjective (fun z : Over.mk (𝟙 _ ≫ b) ⟶ H.X ↦ z ≫ P) at h
  rw [Category.id_comp] at h
  simpa only [P, comp_pow, Category.comp_id] using h
private theorem generic_torsion
    {S S' : Scheme.{u}} (q : S' ⟶ S) {J A : AbelianScheme S}
    (f : J.group.X ⟶ A.group.X) (hf : IsMonHom f) (n : ℕ)
    (hn : ∀ (k : Type u) [Field k] (_ : Spec (.of k) ⟶ S'), (n : k) ≠ 0)
    [GeometricallyConnected ((Over.pullback q).map f).left] :
    Surjective ((Over.pullback q).map (Submission.Lib.AbelianSchemeTorsion.map n f hf).hom.hom).left := by
  let F := Over.pullback q
  have := J.proper
  have := A.proper
  have : IsProper (f.left ≫ A.group.X.hom) := by rw [Over.w]; exact J.proper
  have hfprop := IsProper.of_comp f.left A.group.X.hom
  have : LocallyOfFiniteType (F.obj J.group.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd J.group.X.hom q))
  have : LocallyOfFiniteType ((F.map f).left ≫ (F.obj A.group.X).hom) := by rw [Over.w]; infer_instance
  have := locallyOfFiniteType_of_comp (F.map f).left (F.obj A.group.X).hom
  obtain ⟨H, j, h⟩ := exists_kernel (Grp.homMk (A := J.group) (B := A.group) f)
  change IsPullback j.hom.hom (toUnit H.X) f η[A.group.X] at h
  have : IsProper H.X.hom :=
    MorphismProperty.of_isPullback (P := @IsProper) (h.map (Over.forget S)) hfprop
  have hq : GeometricallyConnected (F.map (toUnit H.X)).left :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected)
      ((h.map F).map (Over.forget S')) (inferInstanceAs (GeometricallyConnected (F.map f).left))
  have : IsIso (F.obj (𝟙_ (Over S))).hom :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 S) q))
  have : MorphismProperty.RespectsIso (@GeometricallyConnected : MorphismProperty Scheme.{u}) := by
    rw [GeometricallyConnected.eq_geometrically]
    infer_instance
  have hH : GeometricallyConnected (F.obj H.X).hom := by
    rw [← (F.map (toUnit H.X)).w]
    exact (MorphismProperty.cancel_right_of_respectsIso (P := @GeometricallyConnected) _ _).mpr hq
  apply surjective_torsion_map_of_geometric_kernel q f hf n
  intro k _ _ t x hx
  let b := t ≫ q
  let G := (Over.pullback b).obj H.X
  have : IsProper G.hom := inferInstanceAs (IsProper (pullback.snd H.X.hom b))
  have : ConnectedSpace G.left := by
    let e := (Over.forget _).mapIso ((Over.pullbackComp t q).app H.X)
    apply e.hom.homeomorph.connectedSpace_iff.mpr
    exact pullback_of_geometrically hH.geometrically_connectedSpace k t
  let v := h.lift x (toUnit _) hx
  have hp := Submission.Lib.GroupSchemePower.surjective_power_of_connected G n (hn k t)
  obtain ⟨w, hw⟩ := power_surjective_on_points H b n hp v
  refine ⟨w ≫ j.hom.hom, ?_, ?_⟩
  · rw [Category.assoc, h.w, comp_toUnit_assoc]
    rfl
  · change w ^ n = v at hw
    rw [← pow_comp, hw]
    exact h.lift_fst _ _ _
end Submission.Obl.Mazur__generic_five_torsion_surjective_of_connected
open AlgebraicGeometry CategoryTheory Submission.Obl.Mazur__generic_five_torsion_surjective_of_connected in
theorem Submission.Mazur.generic_five_torsion_surjective_of_connected : ∀ (J A : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (π : Quiver.Hom J.group.X A.group.X) (hπ : CategoryTheory.IsMonHom π), AlgebraicGeometry.GeometricallyConnected ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).map π).left → AlgebraicGeometry.Surjective ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Submission.Lib.ModularCuspChart.BaseRing ℚ)))).map (Submission.Lib.AbelianSchemeTorsion.map 5 π hπ).hom.hom).left := by
  intro J A π hπ hc
  apply generic_torsion _ π hπ 5
  intro k _ t
  let φ := (Spec.preimage t).hom
  simpa only [Nat.cast_ofNat, map_ofNat] using ((map_ne_zero φ).mpr (by norm_num : (5 : ℚ) ≠ 0))
