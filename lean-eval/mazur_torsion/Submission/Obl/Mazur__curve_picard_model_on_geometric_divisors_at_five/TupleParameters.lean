import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtaleChart
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TupleSpace
import Submission.Lib.AbelDegreeSpecialization.TupleGeometry
import Submission.Lib.ChartSmoothParameter.LocalParameter
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace TupleParameters
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TupleSpace EtaleChart IsLocalRing
universe u
noncomputable section
variable {S S' : Scheme.{u}} {X Y : Over S}
def map (f : X ⟶ Y) : (n : ℕ) → tuple X n ⟶ tuple Y n
  | 0 => 𝟙 _
  | n + 1 => f ⊗ₘ map f n
theorem map_property (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    (f : X ⟶ Y) (hf : P f.left) (n : ℕ) : P (map f n).left := by
  induction n with
  | zero => exact P.id_mem _
  | succ n ih => exact P.pullbackMap hf ih f.w.symm (map f n).w.symm
def piIso (X : Over S) (n : ℕ) : tuple X n ≅ Submission.Lib.AbelDegreeSpecialization.tuple X n where
  hom := Pi.lift (coord X n)
  inv := assemble (Submission.Lib.AbelDegreeSpecialization.coordinate X)
  hom_inv_id := by apply TupleSpace.ext; intro i; simp [Submission.Lib.AbelDegreeSpecialization.coordinate]
  inv_hom_id := by apply Pi.hom_ext; intro i; simp [Submission.Lib.AbelDegreeSpecialization.coordinate]
theorem integral_baseChange (t : S' ⟶ S) [IsIntegral S'] [IsLocallyNoetherian S']
    (X : Over S) [Smooth X.hom] [GeometricallyIntegral X.hom] (n : ℕ) :
    IsIntegral ((Over.pullback t).obj (tuple X n)).left := by
  let F := Over.pullback t
  have : Smooth (F.obj X).hom := inferInstanceAs (Smooth (pullback.snd X.hom t))
  have : GeometricallyIntegral (F.obj X).hom := inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom t))
  let e := F.mapIso (piIso X n) ≪≫ asIso (piComparison F fun _ : Fin n ↦ X)
  have := Submission.Lib.AbelDegreeSpecialization.tuple_integral (F.obj X) n
  exact IsIntegral.of_isIso e.inv.left
open Polynomial in
theorem line_surjective {R : Type u} [CommRing R] [IsLocalRing R] (h : R[X])
    (hh : h.map (residue R) ≠ 0) : Surjective (lineInclusion h ≫ EtalePencil.polyBase R) := by
  let w := lineInclusion h
  have : IsOpenImmersion w := IsOpenImmersion.of_isLocalization h
  let p : PrimeSpectrum R[X] := ⟨RingHom.ker (Polynomial.mapRingHom (residue R)),RingHom.ker_isPrime _⟩
  have hp : p ∈ Set.range w := by
    change _ ∈ Set.range (PrimeSpectrum.comap (algebraMap R[X] (Localization.Away h)))
    rw [PrimeSpectrum.localization_away_comap_range _ h]
    exact hh
  obtain ⟨x,hx⟩ := hp
  have hpR : EtalePencil.polyBase R p = closedPoint R := by
    apply PrimeSpectrum.ext
    ext r
    change Polynomial.map (residue R) (Polynomial.C r) = 0 ↔ r ∈ maximalIdeal R
    rw [map_C,C_eq_zero]
    exact Ideal.Quotient.eq_zero_iff_mem
  let f := w ≫ EtalePencil.polyBase R
  have : SmoothOfRelativeDimension 1 (EtalePencil.polyBase R) := Submission.Lib.ChartSmoothParameter.smooth_polynomial_line R
  have := SmoothOfRelativeDimension.smooth 1 (EtalePencil.polyBase R)
  let U : (Spec (.of R)).Opens := ⟨Set.range f,f.isOpenMap.isOpen_range⟩
  have htop : U = ⊤ := closed_point_mem_iff.mp ⟨x,(congrArg (EtalePencil.polyBase R) hx).trans hpR⟩
  exact ⟨Set.range_eq_univ.mp (congrArg TopologicalSpace.Opens.carrier htop)⟩
end
end TupleParameters
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
