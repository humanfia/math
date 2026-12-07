-- Adapted from this LOT tree, o098/x0233 at 5ba9177, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/LevelCrossings/CuspComponents.lean.
-- Adapted from this tree, o097/x0221, NodalCurve/CuspComponents.lean at 8059307.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.CuspDivisors
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ProjectiveComponents
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.LineValues
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.IntegralCusps
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.FiniteProjectiveLineFiber
open Submission.Lib.GeometricDivisors
open Submission.Lib.CuspDivisorFiber (pullSection_fst)
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__prime_level_chart_compactification
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open ArithmeticCurve MarkedProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable (k : Type) [Field k]
/-- The point at infinity of the projective completion of the chosen line. -/
def lineInfinity : Over.mk (𝟙 (Spec (.of k))) ⟶ projectiveLine k :=
  Over.homMk (LineValues.val₀ (RingHom.id k) 0) ((LineValues.val₀_base (RingHom.id k) 0).trans (Spec.map_id _))
private theorem finite_range : Set.range (finiteLineMap k) = (coordOpen k 0 : Set _) := by
  let e := coordSectionsEquiv k (finiteLineEquiv k)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := e.toCommRingCatIso.isIso_hom
  have he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (coordAffine k 0).fromSpec = finiteLineMap k :=
    coordSectionsEquiv_fromSpec k (finiteLineEquiv k)
  rw [← he,← (coordAffine k 0).range_fromSpec]
  change Set.range ((coordAffine k 0).fromSpec ∘ (Spec.map (CommRingCat.ofHom e.toRingHom))) = _
  exact Function.Surjective.range_comp (Spec.map (CommRingCat.ofHom e.toRingHom)).surjective _
/-- Every scheme point outside the given affine coordinate is this same
rational point, including over a field which is not algebraically closed. -/
theorem eq_lineInfinity {z : (projectiveLine k).left} (hz : z ∉ Set.range (lineInclusion k).left) :
    z = (lineInfinity k).left (IsLocalRing.closedPoint k) := by
  classical
  have hout : z ∉ coordOpen k 1 := fun h ↦ hz ((range_affineChart k).symm ▸ h)
  have hmem : z ∈ Set.range (finiteLineMap k) := by
    rw [finite_range]
    exact (mem_coordinate_open k z).resolve_right hout
  obtain ⟨w,rfl⟩ := hmem
  have hX : (X : k[X]) ∈ w.asIdeal := by
    by_contra h
    apply hout
    change w ∈ finiteLineMap k ⁻¹ᵁ PencilCoordinates.L₁ k
    rwa [LineValues.preimage₀]
  let I : Ideal k[X] := Ideal.span {X}
  have hI : I.IsMaximal := by
    have h := RingHom.ker_isMaximal_of_surjective (evalRingHom (0 : k)) (fun a ↦ ⟨C a, eval_C⟩)
    simpa only [ker_evalRingHom,C_0,sub_zero,I] using h
  have eq₁ : I = w.asIdeal := hI.eq_of_le w.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hX)
  let a := Spec.map (CommRingCat.ofHom (eval₂RingHom (RingHom.id k) (0:k))) (IsLocalRing.closedPoint k)
  have hX' : (X : k[X]) ∈ a.asIdeal := by
    change eval₂ (RingHom.id k) 0 X ∈ (IsLocalRing.closedPoint k).asIdeal
    rw [eval₂_X]
    exact Ideal.zero_mem _
  have eq₂ := hI.eq_of_le a.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hX')
  change finiteLineMap k w = finiteLineMap k a
  exact congrArg (finiteLineMap k) (PrimeSpectrum.ext (eq₁.symm.trans eq₂))
variable (p : ℕ) [Fact p.Prime]
private theorem section_outside (e : A p →+* ℤ) (he : e (t p) = 0) (y : Spec (.of k)) :
    (pullSection (scalarMap ℤ k) (sectionOf p e)).left y ∉ chartOpen p k 0 := by
  intro h
  have hi := (chart_membership p k _ _).mp h
  have hw := congrArg (fun f : Spec (.of k) ⟶ (model p).left ↦ f y)
    (pullSection_fst (scalarMap ℤ k) (sectionOf p e))
  change pullback.fst (model p).hom (scalarMap ℤ k) _ =
    (inclusion p 1).left (PrimeSpectrum.comap e (scalarMap ℤ k y)) at hw
  have ht := (congrArg (fun x : (model p).left ↦ x ∈ Set.range (inclusion p 0).left) hw).mp hi
  apply (integral_overlap p _).mp ht
  change e (t p) ∈ (scalarMap ℤ k y).asIdeal
  rw [he]
  exact Ideal.zero_mem _
theorem zero_outside (y : Spec (.of k)) : (zeroOver p k).left y ∉ chartOpen p k 0 :=
  section_outside k p _ (zeroChar_t p) y
theorem infinity_outside (y : Spec (.of k)) : (sectionOver p k).left y ∉ chartOpen p k 0 := by
  change (pullSection (scalarMap ℤ k) (cusp p)).left y ∉ _
  rw [← infinity_eq]
  exact section_outside k p _ (infinityChar_t p) y
/-- The cover condition and its affine marking determine which branch
contains each cusp. The two possible orientations differ by swapping Bool. -/
theorem opposite_branches [IsAlgClosed k] (b : Bool → (projectiveLine k ⟶ fiber p k))
    (hpre : ∀ s x, (b s).left x ∈ chartOpen p k 0 ↔ x ∈ Set.range (lineInclusion k).left)
    (hcover : ∀ x, ∃ s, x ∈ Set.range (b s).left) :
    ∃ s : Bool, lineInfinity k ≫ b s = sectionOver p k ∧ lineInfinity k ≫ b (!s) = zeroOver p k := by
  have : IsProper (fiber p k).hom := proper_fiber p k
  let y := IsLocalRing.closedPoint k
  have factor (a : Over.mk (𝟙 (Spec (.of k))) ⟶ fiber p k) (ha : a.left y ∉ chartOpen p k 0) :
      ∃ s, lineInfinity k ≫ b s = a := by
    obtain ⟨s,w,hw⟩ := hcover (a.left y)
    have hem := eq_lineInfinity k (fun h ↦ ha (hw ▸ (hpre s w).mpr h))
    refine ⟨s,Over.OverMorphism.ext (ext_of_apply_closedPoint_eq (fiber p k).hom
      (lineInfinity k ≫ b s).w a.w ?_)⟩
    exact (congrArg (b s).left hem).symm.trans hw
  obtain ⟨a,ha⟩ := factor (sectionOver p k) (infinity_outside k p y)
  obtain ⟨c,hc⟩ := factor (zeroOver p k) (zero_outside k p y)
  have hne : c ≠ a := by
    rintro rfl
    exact distinct_fiber p k (hc.symm.trans ha)
  exact ⟨a,ha,(show c = !a by cases a <;> cases c <;> simp_all) ▸ hc⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.IntegralCusps
