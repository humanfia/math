-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, GeometricCrossings.lean at 1ce2afd.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.GluingRoots
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.GluingBaseChange
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.NodeFrames
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ResidueTensor
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
open Polynomial Submission.Lib.PrimeModularPolynomial TensorProduct
open scoped Polynomial PowerSeries TensorProduct
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]
theorem levelDeltaRatio_not_scalar (c : ZMod p) :
    levelDeltaRatio p ≠ algebraMap (ZMod p) (LevelSeriesField p) c := by
  intro h
  have hc : c ≠ 0 := by rintro rfl; exact levelDeltaRatio_ne p (h.trans (map_zero _))
  let S := (ZMod p)⟦X⟧
  let i := algebraMap S (LevelSeriesField p)
  let r := PowerSeries.map (Int.castRingHom (ZMod p))
  have e := congrArg Inv.inv h
  change (((residueSeries p deltaInt)^(p-1))⁻¹)⁻¹ = _ at e
  rw [inv_inv,← map_inv₀] at e
  have he : (r deltaInt)^(p-1) = PowerSeries.C c⁻¹ := IsFractionRing.injective S (LevelSeriesField p) (by
    rw [map_pow]; exact e)
  have h₀ : PowerSeries.constantCoeff (r deltaInt) = 0 := by
    rw [deltaInt_eq_X_mul_deltaTail,map_mul,map_mul,show r PowerSeries.X = _ from PowerSeries.map_X _,
      PowerSeries.constantCoeff_X,zero_mul]
  have hN : p-1 ≠ 0 := by have := hp.out.one_lt; omega
  have eq := congrArg PowerSeries.constantCoeff he
  rw [map_pow,h₀,zero_pow hN,PowerSeries.constantCoeff_C] at eq
  exact inv_ne_zero hc eq.symm
/-- A squarefree polynomial defines the full bad-prime gluing and has
positive degree. Its roots all lie in the fixed locus of Frobenius squared. -/
theorem reduced_crossing_polynomial :
    ∃ (Q : (ZMod p)[X]) (f : localizedFiniteChart p →+* polynomialGluing p Q),
      Q.Separable ∧ 0 < Q.natDegree ∧ Q ∣ X-X^(p*p) ∧ Function.Surjective f ∧
      RingHom.ker f = Ideal.span {(p:localizedFiniteChart p)} ∧ (f (localizedParameter p)).val = (X,X^p) := by
  obtain ⟨F,H,hker,hH,hi,hr,hparam⟩ := discriminant_gluing_locus p
  let I := (Ideal.span {H}).radical
  let Q := Submodule.IsPrincipal.generator I
  have hd : Q ∣ X-X^(p*p) := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hi
  have sep : (X-X^(p*p) : (ZMod p)[X]).Separable := by
    change IsCoprime _ (derivative _)
    rw [show derivative (X-X^(p*p):(ZMod p)[X]) = 1 from by simp [derivative_X_pow]]
    exact isCoprime_one_right
  have hq := sep.of_dvd hd
  have hHnu : ¬ IsUnit H := by
    rintro hu
    obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp hu
    rw [← hc,aeval_C] at hH
    exact levelDeltaRatio_not_scalar p c hH.symm
  have hqnu : ¬ IsUnit Q := by
    intro h
    have e : I = ⊤ := (Ideal.span_singleton_generator I).symm.trans (Ideal.span_singleton_eq_top.mpr h)
    exact hHnu (Ideal.span_singleton_eq_top.mp (Ideal.radical_eq_top.mp e))
  have hqpos : 0 < Q.natDegree := by
    by_contra! h
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    apply hqnu
    apply Polynomial.isUnit_iff.mpr
    refine ⟨_,(IsUnit.mk0 _ ?_),he.symm⟩
    intro h₀
    rw [h₀,map_zero] at he
    exact hq.ne_zero he
  have hR (z) : z ∈ F.range ↔ z ∈ polynomialGluing p Q := (hr z).trans <|
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).trans (mem_polynomialGluing p Q z).symm
  let f := F.codRestrict (polynomialGluing p Q).toSubring fun z => (hR _).mp ⟨z,rfl⟩
  refine ⟨Q,f,hq,hqpos,hd,?_,?_,hparam⟩
  · intro a
    obtain ⟨b,hb⟩ := (hR a.val).mpr a.2
    exact ⟨b,Subtype.ext hb⟩
  · rw [← hker]
    ext z
    exact ⟨fun h => congrArg Subtype.val (show f z = 0 from h),fun h => Subtype.ext h⟩
variable {l : Type*} [Field l] [IsAlgClosed l]
/-- The finite node set of a split polynomial, with the reduced structure. -/
abbrev nodeSet (P : l[X]) := letI := Classical.decEq l; ↥P.roots.toFinset
private theorem dvd_iff_nodes (P : l[X]) (hp' : P.Separable) (Q : l[X]) :
    P ∣ Q ↔ ∀ i : nodeSet P, Q.eval i.val = 0 := by
  classical
  by_cases hQ : Q=0
  · simp [hQ]
  rw [IsAlgClosed.dvd_iff_roots_le_roots hp'.ne_zero hQ,Multiset.le_iff_subset (nodup_roots hp')]
  exact ⟨fun h i => (mem_roots hQ).mp (h (Multiset.mem_toFinset.mp i.2)),
    fun h x hx => (mem_roots hQ).mpr (h ⟨x,Multiset.mem_toFinset.mpr hx⟩)⟩
omit hp in
theorem polynomialGluing_eq_nodes (P : l[X]) (hP : P.Separable) :
    (polynomialGluing p P).toSubring = gluedPair
      (nodeEvaluation (fun i : nodeSet P => i.val^p)) (nodeEvaluation Subtype.val) := by
  ext z
  change z ∈ polynomialGluing p P ↔ (fun i : nodeSet P => z.1.eval (i.val^p)) = fun i => z.2.eval i.val
  rw [mem_polynomialGluing,dvd_iff_nodes P hP,funext_iff]
  simp only [eval_sub,eval_comp,eval_pow,eval_X,sub_eq_zero]
  exact forall_congr' fun _ => eq_comm
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
/-- An explicit ring isomorphism of the base extension of the modular
special fiber with the two geometric lines glued at the marked nodes. -/
theorem geometric_finite_fiber (l : Type*) [Field l] [IsAlgClosed l] [CharP l p] [Algebra (ZMod p) l] :
    ∃ Q : (ZMod p)[X], Q.Separable ∧ 0 < Q.natDegree ∧ Q ∣ X-X^(p*p) ∧
      let J := nodeSet (Q.map (algebraMap (ZMod p) l))
      Nonempty J ∧ Nonempty ((l ⊗[ℤ] localizedFiniteChart p) ≃+* gluedPair
        (nodeEvaluation (fun i : J => i.val^p)) (nodeEvaluation Subtype.val)) := by
  classical
  obtain ⟨Q,f,hQ,hn,hd,hf,hk,_⟩ := reduced_crossing_polynomial p
  let P := Q.map (algebraMap (ZMod p) l)
  have hP : P.Separable := hQ.map
  have hn' : 0 < P.natDegree := by rwa [natDegree_map]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp hn').ne'
  refine ⟨Q,hQ,hn,hd,⟨⟨x,Multiset.mem_toFinset.mpr ((mem_roots hP.ne_zero).mpr hx)⟩⟩,?_⟩
  let e := (residueTensorEquiv p l f hf hk).trans (polynomialGluing_baseChange l p Q)
  exact ⟨e.toRingEquiv.trans (RingEquiv.subringCongr (polynomialGluing_eq_nodes p P hP))⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
