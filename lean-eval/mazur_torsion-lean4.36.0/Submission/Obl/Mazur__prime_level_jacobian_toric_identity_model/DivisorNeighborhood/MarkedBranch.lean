import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.EtaleLift
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.SmoothBranchPoint
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open Polynomial LevelCrossings
noncomputable section
universe u
variable {R A : Type*} {k B : Type u} [CommRing R] [IsNoetherianRing R] [Field k] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra k B] (c : R →+* k) (red : A →+* B) (p : ℕ) {Q : k[X]}
    (e : B ≃ₐ[k] polynomialGluing p Q) (a : A)
theorem etale_at_marked_branch (hc : Function.Surjective c) (hs : Function.Surjective red)
    (hsc : ∀ x, red (algebraMap R A x) = algebraMap k B (c x))
    (π : R) (hπ : c π = 0) (hker : ∀ z, red z = 0 → algebraMap R A π ∣ z)
    (ha : (e (red a)).val.1 = X)
    (hf : (aeval (R := R) a).toRingHom.Finite) (hflat : (aeval (R := R) a).toRingHom.Flat)
    (t : k) (r : B) (hr : branchValue p e t r = 1) (hr₂ : (e r).val.2 = 0) :
    letI := (aeval (R := R) a).toRingHom.toAlgebra
    ∃ z : A, branchValue p e t (red z) ≠ 0 ∧ Algebra.Etale R[X] (Localization.Away z) := by
  let l := ((componentMap p Q false).comp e.toAlgHom).toRingHom.comp red
  let m := ((componentMap p Q true).comp e.toAlgHom).toRingHom.comp red
  have lc (x : R) : l (algebraMap R A x) = C (c x) := by
    change ((componentMap p Q false).comp e.toAlgHom) (red _) = _
    rw [hsc,AlgHom.commutes]; rfl
  have hl : l.comp (aeval (R := R) a).toRingHom = mapRingHom c := by
    apply Polynomial.ringHom_ext
    · intro x
      exact (congrArg l (aeval_C a x)).trans ((lc x).trans (map_C c).symm)
    · exact (congrArg l (aeval_X a)).trans (ha.trans (map_X ..).symm)
  let := (aeval (R := R) a).toRingHom.toAlgebra
  have : Module.Finite R[X] A := RingHom.finite_algebraMap.mp hf
  have : Module.Flat R[X] A := RingHom.flat_algebraMap_iff.mp hflat
  have : Algebra.FinitePresentation R[X] A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let v := (branchValue p e t).comp red
  let P := PrimeSpectrum.comap v ⊥
  obtain ⟨u,hu⟩ := hs r
  have huP : u ∉ P.asIdeal := by
    change v u ≠ 0
    exact (show v u = 1 from (congrArg (branchValue p e t) hu).trans hr) ▸ one_ne_zero
  have hπP : algebraMap R[X] A (C π) ∈ P.asIdeal := by
    change eval t (l (aeval a (C π))) = 0
    rw [aeval_C,lc,eval_C,hπ]
  have congruence (z : A) : ∃ (f : R[X]) (b : A),
      u * (z - algebraMap R[X] A f) = algebraMap R[X] A (C π) * b := by
    obtain ⟨f,hf⟩ := Polynomial.map_surjective c hc (l z)
    have hlf : l (aeval a f) = l z := (DFunLike.congr_fun hl f).trans hf
    have hm : m u = 0 := (congrArg (fun y : B ↦ (e y).val.2) hu).trans hr₂
    have hz : red (u*(z-aeval a f)) = 0 := by
      apply e.injective
      rw [map_zero]
      apply Subtype.ext
      apply Prod.ext
      · change l (u*(z-aeval a f)) = 0
        rw [map_mul,map_sub,hlf,sub_self,mul_zero]
      · change m (u*(z-aeval a f)) = 0
        rw [map_mul,hm,zero_mul]
    obtain ⟨b,hb⟩ := hker _ hz
    exact ⟨f,b,hb.trans (congrArg (· * b) (aeval_C a π).symm)⟩
  obtain ⟨z,hz,he⟩ := etale_neighborhood P (C π) u hπP huP congruence
  exact ⟨z,hz,he⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
