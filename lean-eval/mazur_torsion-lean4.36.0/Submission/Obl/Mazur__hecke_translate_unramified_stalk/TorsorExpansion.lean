import Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.FiberStalk
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
open AlgebraicGeometry CategoryTheory Limits MonObj IsLocalRing
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.CuspTangent
open Submission.Lib.GeometricDivisors Submission.Lib.AbelSumDetection.SpecialChart
open Submission.Lib.CuspCotangentMap Submission.Lib.CuspVelocity
open Submission.Lib.SmoothCurveExtension Submission.Lib.AbelSumDetection
open Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
noncomputable section
set_option backward.isDefEq.respectTransparency false
private theorem effective_five_fiber (J : AbelianScheme base) {S : Scheme} (s : S ⟶ base) :
    EffectiveEpi (power (baseChange s J) 5).left := by
  let H := Over.pullback s
  let : GrpObj (H.obj J.group.X) := H.grpObjObj (G := J.group.X)
  have he : H.map (power J 5) = power (baseChange s J) 5 := by
    have e := map_pow H.homMonoidHom (𝟙 J.group.X : J.group.X ⟶ _) 5
    change H.map (power J 5) = (H.map (𝟙 J.group.X)) ^ 5 at e
    rw [H.map_id] at e
    exact e
  obtain ⟨hfin, hflat, hsurj⟩ := finite_flat_five J
  have hm : (mult J 5).hom.hom = power J 5 := by simp [power, mult]
  rw [hm] at hfin hflat hsurj
  have sq := (Submission.Lib.GroupHomExtension.base_change_square s (power J 5)).flip
  have : Flat (H.map (power J 5)).left := MorphismProperty.of_isPullback sq hflat
  have : Surjective (H.map (power J 5)).left := MorphismProperty.of_isPullback sq hsurj
  have : IsFinite (H.map (power J 5)).left := MorphismProperty.of_isPullback sq hfin
  rw [← he]
  infer_instance
/-- The obstruction criterion for the frozen Hecke-translate statement needs
only the specified proper curve and its integral Albanese map. -/
theorem unramified_of_no_witness {p : ℕ} [Fact p.Prime] (hp : 13 < p)
    {C : Over base} [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] [GeometricallyIntegral C.hom]
    (j : chart p ⟶ C) [IsOpenImmersion j.left] (J : AbelianScheme base) (a : chart p ⟶ J.group.X)
    (ha : IsAlbanese (infinity p) J a)
    (hsp : ∀ b : C ⟶ J.group.X, j ≫ b = a → IsAlbanese (infinity p ≫ j) J b →
      IsEmpty (Witness (baseChange i J) ((Over.pullback i).map b) 5))
    (A : AbelianScheme base) (π : J.group.X ⟶ A.group.X) (d : ℕ)
    [IsMonHom π] [SmoothOfRelativeDimension (d+1) A.group.X.hom] [Smooth π.left] :
    ∃ t : J.group.X ⟶ J.group.X, IsMonHom t ∧
      ((a ≫ t ≫ π).left.stalkMap (cuspPoint p)).hom.FormallyUnramified := by
  obtain ⟨b,hb,hal⟩ := extend_chart_albanese j J a ha
  let H := Over.pullback i
  let B := baseChange i A
  have := B.proper
  have hC : IsIntegral (H.obj C).left :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback C.hom i)
  have : IsOpenImmersion (H.map j).left :=
    MorphismProperty.overPullbackMap (P := @IsOpenImmersion) i j inferInstance
  have : Nonempty (U p).left := ⟨c p⟩
  have : IsIntegral (U p).left := isIntegral_of_isOpenImmersion (H.map j).left
  have : IsDominant (H.map j).left :=
    ⟨(H.map j).left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : SmoothOfRelativeDimension 1 (H.obj C).hom :=
    inferInstanceAs (SmoothOfRelativeDimension _ (pullback.snd C.hom i))
  have : SmoothOfRelativeDimension 1 (U p).hom := by
    rw [← (H.map j).w]
    exact smoothOfRelativeDimension_comp 0 1 (H.map j).left (H.obj C).hom
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have := cusp_residue_char
  have := Submission.Obl.Mazur__normalized_finite_j_open_smooth.perfect_base_residue
  have hk (t : k) : t^5 = t := by
    obtain ⟨z,rfl⟩ := residue_surjective t
    exact RingHom.congr_fun (baseHom_ext ((frobenius k 5).comp r) r) z
  have : Smooth (H.map π).left := MorphismProperty.overPullbackMap (P := @Smooth) i π inferInstance
  have : SmoothOfRelativeDimension (d+1) B.group.X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension _ (pullback.snd _ _))
  have := effective_five_fiber J i
  apply unramified_translate_of_quotient_expansion hp a ha π
  by_contra! hz
  obtain ⟨v,hv⟩ := factors_frobenius_of_powers 5 hk _ (powers_of_vanishing_expansions (a ≫ π) hz)
  obtain ⟨g,hg⟩ := (restrict_bijective_of_valuationRing (B := B.group.X) (H.map j)
    (fun x _ ↦ valuationRing_stalk_of_smooth_curve (H.obj C).hom x)).surjective v
  change H.map j ≫ g = v at hg
  have hv' : v ≫ frobeniusOver 5 hk B.group.X = H.map (a ≫ π) := hv
  have hf : g ≫ frobeniusOver 5 hk B.group.X = H.map b ≫ H.map π := by
    apply restrict_injective (H.map j)
    change H.map j ≫ g ≫ _ = H.map j ≫ H.map b ≫ H.map π
    rw [← Category.assoc (H.map j) g, hg, hv', ← Category.assoc, ← H.map_comp, hb, H.map_comp]
  obtain ⟨w⟩ := witness_of_frobenius_lift 5 hk (baseChange i J) B (H.map b) (H.map π) d g hf
  exact (hsp b hb hal).false w
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
