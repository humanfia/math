import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FieldConditions
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameChange
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory Limits FieldConditions
open Submission.Lib.CurvePicard
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (.of R)} {q : Y ⟶ Spec (.of S)} {f : Y ⟶ X}
    (H : IsPullback f q p (baseMap R S)) (C : PencilCover p)
theorem nonspecial_congr {e d : Frames X}
    (he : (QuotientGroup.mk e : Picard.Group X) = QuotientGroup.mk d) (m : ℕ) (x : PrimeSpectrum R) :
    NonspecialAt C e m x ↔ NonspecialAt C d m x := by
  let k := x.asIdeal.ResidueField
  let i := baseMap R k
  let h := IsPullback.of_hasPullback p i
  rw [← good_residue C e x h m, ← good_residue C d x h m]
  exact good_congr _ _ (congrArg (Picard.pull (pullback.fst p i)) he) m
theorem baseMap_comp (K : Type u) [CommRing K] [Algebra R K] [Algebra S K] [IsScalarTower R S K] :
    baseMap S K ≫ baseMap R S = baseMap R K := by
  rw [baseMap,baseMap,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R S K).symm
theorem nonspecial_baseChange (e : Frames X) (m : ℕ) (x : PrimeSpectrum S) :
    NonspecialAt (C.baseChange H) (pullFrames f e) m x ↔
      NonspecialAt C e m (PrimeSpectrum.comap (algebraMap R S) x) := by
  let k := x.asIdeal.ResidueField
  let i := baseMap S k
  let q' := pullback.snd q i
  let f' := pullback.fst q i
  let H' : IsPullback f' q' q i := .of_hasPullback _ _
  have htot : IsPullback (f' ≫ f) q' p (baseMap R k) := by
    rw [← baseMap_comp (R := R) (S := S) k]
    exact H'.paste_horiz H
  have he : (QuotientGroup.mk (pullFrames f' (pullFrames f e)) : Picard.Group _) =
      QuotientGroup.mk (pullFrames (f' ≫ f) e) :=
    (Picard.pull_comp_apply f' f (QuotientGroup.mk e)).symm
  have hx : kernelPoint R k = PrimeSpectrum.comap (algebraMap R S) x := by
    apply PrimeSpectrum.ext
    change RingHom.ker (algebraMap R k) = x.asIdeal.comap (algebraMap R S)
    rw [IsScalarTower.algebraMap_eq R S k, ← RingHom.comap_ker,Ideal.ker_algebraMap_residueField]
  rw [← good_residue (C.baseChange H) (pullFrames f e) x H' m, ← hx, ← good_at_point htot C e m]
  exact good_congr q' ((C.baseChange H).baseChange H') he m
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
