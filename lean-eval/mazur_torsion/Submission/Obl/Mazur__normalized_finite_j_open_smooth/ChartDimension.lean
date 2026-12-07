import Submission.Obl.Mazur__normalized_finite_j_open_smooth.IntegralAlgebra
import Submission.Obl.Mazur__prime_chart_smooth_at_cusps.CuspSmooth
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCompactification Submission.Lib.PrimeChartFiniteJ
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open Submission.Obl.Mazur__prime_chart_smooth_at_cusps
noncomputable section
/-- Smoothness of the integral closure algebra suffices. Relative dimension one
is forced by its intersection with the étale parameter neighborhood of infinity. -/
theorem finiteJ_dimension_of_smooth (p : ℕ) [Fact p.Prime]
    (hs : RingHom.Smooth (R := BaseRing) (S := jIntegralAlgebra p) (jStructure p)) :
    SmoothOfRelativeDimension 1 ((finiteJ p).ι ≫ (ChartModel.curve p).hom) := by
  let A := jIntegralAlgebra p
  let C := (ChartModel.curve p).left
  let g := (ChartModel.curve p).hom
  let u : Spec (.of A) ⟶ C := (finiteJIso p).inv ≫ (finiteJ p).ι
  have hu : u ≫ g = Spec.map (CommRingCat.ofHom (R := BaseRing) (S := A) (jStructure p)) := by
    rw [show u = _ from rfl, Category.assoc]
    exact finiteJIso_over_base p
  have : Smooth (u ≫ g) := hu ▸ (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr hs
  have : ConnectedSpace (Spec (.of A)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum A))
  obtain ⟨n, hn⟩ := exists_smooth_relative_dimension (u ≫ g)
  obtain ⟨V, j, hj, hpt, h₁⟩ := exists_curve_chart_at_infinity p
  have : Nonempty V := ⟨hpt.choose⟩
  have : IsOpenImmersion (ChartModel.inclusion p).left := ChartModel.openImmersion_inclusion p
  let v : V ⟶ C := j ≫ (ChartModel.inclusion p).left
  have hv : SmoothOfRelativeDimension 1 (v ≫ g) := by
    change SmoothOfRelativeDimension 1 ((j ≫ (ChartModel.inclusion p).left) ≫ (ChartModel.curve p).hom)
    rwa [Category.assoc, (ChartModel.inclusion p).w]
  have : IsIntegral C := ChartModel.integral_curve p
  obtain ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ := nonempty_preirreducible_inter
    u.isOpenEmbedding.isOpen_range v.isOpenEmbedding.isOpen_range (Set.range_nonempty u) (Set.range_nonempty v)
  have : Nonempty ↑(pullback u v) := ⟨(Scheme.Pullback.exists_preimage_pullback a b (ha.trans hb.symm)).choose⟩
  have hn' : SmoothOfRelativeDimension n (pullback.fst u v ≫ u ≫ g) :=
    Nat.zero_add n ▸ smoothOfRelativeDimension_comp 0 n (pullback.fst u v) (u ≫ g)
  have h₁' : SmoothOfRelativeDimension 1 (pullback.fst u v ≫ u ≫ g) := by
    rw [pullback.condition_assoc]
    exact smoothOfRelativeDimension_comp 0 1 (pullback.snd u v) (v ≫ g)
  apply (finiteJ_smooth_iff p).2
  rw [← hu, ← smooth_dimension_unique _ hn' h₁']
  exact hn
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
