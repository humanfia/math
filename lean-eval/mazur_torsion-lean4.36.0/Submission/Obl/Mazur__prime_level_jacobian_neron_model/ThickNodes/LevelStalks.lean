-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/LevelStalks.lean.
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticFibers
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.GluedStalks
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.SpecialPicard
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
open AlgebraicGeometry CategoryTheory Polynomial IsLocalRing
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open LevelCrossings NodalPicard
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
private theorem evaluation_parameter {k ι : Type*} [Field k] [Finite ι] (a : ι → k) :
    ∃ l : k[X], l ≠ 0 ∧ ∀ z, nodeEvaluation a z = 0 ↔ l ∣ z := by
  classical
  let : IsPrincipalIdealRing k[X] := @EuclideanDomain.instIsPrincipalIdealRing _ Polynomial.instEuclideanDomain
  let := Fintype.ofFinite ι
  let F := nodeEvaluation a
  let h : k[X] := ∏ i, (X-C (a i))
  have hn : h ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ X_sub_C_ne_zero _)
  have hz : F h = 0 := by
    ext i
    change Polynomial.eval (a i) (∏ j : ι, (X - C (a j))) = 0
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  obtain ⟨l,hl⟩ := (IsPrincipalIdealRing.principal (RingHom.ker F)).principal
  change RingHom.ker F = Ideal.span {l} at hl
  have ker (z : k[X]) : F z = 0 ↔ l ∣ z := by rw [← RingHom.mem_ker,hl,Ideal.mem_span_singleton]
  exact ⟨l,fun eq ↦ hn (zero_dvd_iff.mp (eq ▸ (ker h).mp hz)),ker⟩
private theorem eval_gluing_structure {k ι : Type*} [Field k] [Finite ι] (a b : ι → k)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    let S := gluedPair (nodeEvaluation a) (nodeEvaluation b)
    (Set.Finite {z : PrimeSpectrum S | ¬ IsDomain ((Spec (.of S)).presheaf.stalk z)} ∧
      ∀ z : PrimeSpectrum S, ¬IsDomain ((Spec (.of S)).presheaf.stalk z) → IsClosed {z}) ∧
      ∀ z : PrimeSpectrum S, ValuativeOrNodal ((Spec (.of S)).presheaf.stalk z) := by
  classical
  let : IsPrincipalIdealRing k[X] := @EuclideanDomain.instIsPrincipalIdealRing _ Polynomial.instEuclideanDomain
  obtain ⟨l,hl,hf⟩ := evaluation_parameter a
  obtain ⟨r,hr,hg⟩ := evaluation_parameter b
  have efa : Function.Surjective (nodeEvaluation a) := by simpa using (nodeEvaluation_surjective (A := k) a ha)
  have efb : Function.Surjective (nodeEvaluation b) := by simpa using (nodeEvaluation_surjective (A := k) b hb)
  let S := gluedPair (nodeEvaluation a) (nodeEvaluation b)
  have sub : {z : PrimeSpectrum S | ¬IsDomain ((Spec (.of S)).presheaf.stalk z)} ⊆
      {z : PrimeSpectrum S | ¬IsDomain (Localization.AtPrime z.asIdeal)} := by
    intro z hz hd
    let e := (Spec.stalkIso (.of S) z).symm.commRingCatIsoToRingEquiv
    exact hz (e.toMulEquiv.isDomain_iff.mp hd)
  have H := glued_crossing_locus _ _ efa efb hl hr hf hg
  constructor
  · exact ⟨H.1.subset sub,fun z hz ↦ H.2 z (sub hz)⟩
  · intro z
    let e := (Spec.stalkIso (.of S) z).symm.commRingCatIsoToRingEquiv
    apply valuativeOrNodal_of_equiv e
    rcases glued_local_structure _ _ efa efb hl hr hf hg z.asIdeal with ⟨hd,hp⟩ | h
    · exact Or.inl ⟨hd,inferInstanceAs (PreValuationRing (Localization.AtPrime z.asIdeal))⟩
    · exact Or.inr h.2
/-- Every stalk of the complete geometric level-p fiber is either valuative or an
ordinary split crossing, including the points on the reciprocal-j chart. -/
theorem level_stalk_shape (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k]
    [CharP k p] [Algebra (ZMod p) k] (z : (fiber p k).left) :
    ValuativeOrNodal ((fiber p k).left.presheaf.stalk z) := by
  by_cases hz : z ∈ chartOpen p k 0
  · obtain ⟨Q,_,_,_,_,⟨E⟩⟩ := finite_chart_nodes p k
    let J := nodeSet (Q.map (algebraMap (ZMod p) k))
    let a (j : J) := j.val^p
    let b (j : J) := j.val
    let v : (chartOpen p k 0).toScheme := ⟨z,hz⟩
    have hb : Function.Injective b := Subtype.val_injective
    have ha : Function.Injective a := (frobenius_inj k p).comp hb
    let e := asIso (E.hom.stalkMap v) ≪≫ (asIso ((chartOpen p k 0).ι.stalkMap v)).symm
    exact valuativeOrNodal_of_equiv e.commRingCatIsoToRingEquiv ((eval_gluing_structure a b ha hb).2 (E.hom v))
  · obtain ⟨Y,j,q,hj,⟨v,rfl⟩,hi,_,hv,_⟩ := cusp_valuative_neighborhoods p k z hz
    exact valuativeOrNodal_of_equiv (asIso (j.stalkMap v)).symm.commRingCatIsoToRingEquiv
      (Or.inl ⟨inferInstance,hv v⟩)
/-- Only finitely many geometric special-fiber points have two branches. -/
theorem level_crossing_locus (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k]
    [CharP k p] [Algebra (ZMod p) k] :
    Set.Finite {z : (fiber p k).left | ¬ IsDomain ((fiber p k).left.presheaf.stalk z)} ∧
      ∀ z : (fiber p k).left, ¬ IsDomain ((fiber p k).left.presheaf.stalk z) → IsClosed {z} := by
  obtain ⟨Q,_,_,_,_,⟨E⟩⟩ := finite_chart_nodes p k
  let J := nodeSet (Q.map (algebraMap (ZMod p) k))
  let a (j : J) := j.val^p
  let b (j : J) := j.val
  have hb : Function.Injective b := Subtype.val_injective
  have ha : Function.Injective a := (frobenius_inj k p).comp hb
  let U := chartOpen p k 0
  have hf := (eval_gluing_structure a b ha hb).1
  let j := E.inv ≫ U.ι
  let T := {z : (fiber p k).left | ¬ IsDomain ((fiber p k).left.presheaf.stalk z)}
  have sub : T ⊆ j '' {w | ¬IsDomain ((Spec (.of (gluedPair (nodeEvaluation a) (nodeEvaluation b)))).presheaf.stalk w)} := by
    intro z hz
    by_cases hu : z ∈ U
    · let v : U.toScheme := ⟨z,hu⟩
      refine ⟨E.hom v,?_,?_⟩
      · intro hd
        let e := asIso (E.hom.stalkMap v) ≪≫ (asIso (U.ι.stalkMap v)).symm
        exact hz (e.commRingCatIsoToRingEquiv.toMulEquiv.isDomain_iff.mp hd)
      · change U.ι (E.inv (E.hom v)) = z
        rw [← Scheme.Hom.comp_apply E.hom E.inv,E.hom_inv_id]
        rfl
    · obtain ⟨Y,j,q,hj,⟨v,rfl⟩,hi,_,_,_⟩ := cusp_valuative_neighborhoods p k z hu
      let e := (asIso (j.stalkMap v)).symm.commRingCatIsoToRingEquiv
      exact (hz (e.toMulEquiv.isDomain_iff.mp inferInstance)).elim
  refine ⟨(hf.1.image j).subset sub,?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := sub hz
  have := proper_fiber p k
  have := LocallyOfFiniteType.jacobsonSpace (fiber p k).hom
  have he := j.isOpenEmbedding
  apply isClosed_singleton_of_isLocallyClosed_singleton
  simpa only [Set.image_singleton] using
    (hf.2 w hw).isLocallyClosed.image he.isInducing he.isOpen_range.isLocallyClosed
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
