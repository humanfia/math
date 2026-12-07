import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Obl.Mazur__smooth_of_generic_optimal_at_five
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.ModularDivision
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.DivisionCoordinates
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.WittDetection
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory Limits MonObj TensorProduct Bialgebra Coalgebra
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeChartCompactification.ChartModel Submission.Lib.AbelianSchemeTorsion
open Submission.Lib.AbelSumDetection.SpecialChart
open Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open FrobeniusTorsor MarkedRestriction OverlapPowers
attribute [local instance] FiniteOverring.ring FiniteOverring.alg FiniteOverring.finite FiniteOverring.free
set_option backward.isDefEq.respectTransparency false in
/-- A finite nontrivial equivariant quotient of the special division cover
would give Hopf coordinates that specialize to scalars in a finite overring. -/
theorem no_modular_witness (p : ℕ) [Fact p.Prime] (hp : 13 < p) (J : AbelianScheme base)
    (b : curve p ⟶ J.group.X) (hb : IsAlbanese (infinity p ≫ inclusion p) J b) :
    IsEmpty (Witness (baseChange i J) ((Over.pullback i).map b) 5) := by
  constructor
  intro w
  let G := subgroup 5 J
  have hcomm : IsCommMonObj G.X :=
    (Submission.Obl.Mazur__smooth_of_generic_optimal_at_five.torsion_properties J 5).1
  obtain ⟨hf, hflat⟩ := Submission.Mazur.abelian_five_torsion_finite_flat J
  obtain ⟨B, _, _, _, ⟨e⟩⟩ := exists_hopf_model (CommRingCat.of BaseRing) G
  have : Module.Finite BaseRing B := inferInstanceAs (Module.Finite (CommRingCat.of BaseRing) B)
  have : Module.Flat BaseRing B := inferInstanceAs (Module.Flat (CommRingCat.of BaseRing) B)
  have : Module.Free BaseRing B := Module.free_of_flat_of_isLocalRing
  let c := infinity p ≫ inclusion p
  let u := e.hom.hom.hom ≫ markFiber J b 5 c hb.1
  let v := specialMark BaseRing k u
  obtain ⟨H, _, _, φ, hext, hφ⟩ := division_coordinates J b 5 c hb.1 B e w
  let β := Module.Free.chooseBasis k H
  obtain ⟨D, hD⟩ := modular_division_overring p hp J b hb (counitAlgHom BaseRing B) u.left
    (mark_projects J b 5 c hb.1 B e) v.left (specialMark_square BaseRing k u)
    (fun n ↦ φ (β n)) (fun n ↦ counit (R := k) (β n))
    (fun n ↦ marked_counit φ (β n)) (fun n ↦ hext (β n))
  let f := (HopfScalars.extendMap k D.inclusion).comp φ.toAlgHom
  let g := (Algebra.ofId k (k ⊗[BaseRing] D.carrier)).comp (counitAlgHom k H)
  have heq : f.toLinearMap = g.toLinearMap := β.ext hD
  exact hφ (HopfScalars.scalar_of_finite_overring φ D.inclusion D.injective
    (fun x ↦ LinearMap.congr_fun heq x))
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
open Submission.Lib.PrimeChartCompactification.ChartModel
open Submission.Obl.Mazur__hecke_translate_unramified_stalk
theorem Submission.Mazur.hecke_translate_unramified_stalk : ∀ (p : ℕ), Nat.Prime p → 13 < p → ∀ (J : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (a : Quiver.Hom (Submission.Lib.ModularCuspChart.chart p) J.group.X), Submission.Lib.PointedAlbanese.IsAlbanese (Submission.Lib.ModularCuspChart.infinity p) J a → ∀ (A : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (π : Quiver.Hom J.group.X A.group.X) (d : ℕ), CategoryTheory.IsMonHom π → AlgebraicGeometry.SmoothOfRelativeDimension (d + 1) A.group.X.hom → AlgebraicGeometry.Smooth π.left → ∃ t : Quiver.Hom J.group.X J.group.X, CategoryTheory.IsMonHom t ∧ RingHom.FormallyUnramified ((CategoryTheory.CategoryStruct.comp a (CategoryTheory.CategoryStruct.comp t π)).left.stalkMap ((Submission.Lib.ModularCuspChart.infinity p).left (IsLocalRing.closedPoint Submission.Lib.ModularCuspChart.BaseRing))).hom := by
  intro p hp hlarge J a ha A π d hπ hdim hsmooth
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hcurve, hproper, hint⟩ := FrobeniusTorsor.modular_model_properties p hlarge
  have := openImmersion_inclusion p
  exact FrobeniusTorsor.unramified_of_no_witness hlarge (inclusion p) J a ha
    (fun b _ hb ↦ no_modular_witness p hlarge J b hb) A π d
