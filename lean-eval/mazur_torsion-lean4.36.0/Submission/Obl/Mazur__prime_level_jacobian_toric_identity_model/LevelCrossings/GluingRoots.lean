-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, GluingRoots.lean at 1ce2afd.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.IntegralDiscriminant
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Polynomial Submission.Lib.ModularCuspChart
open scoped Polynomial Submission.Lib.PrimeLevelModularUnit
noncomputable section
/-- For complementary branches of a factorization of π^m, the m-th power
of every function supported on the second branch is divisible there by the
second factor. -/
theorem supported_power_divisible {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (F : R →+* S × S) (π : R) (hπ : π ≠ 0) (hk : RingHom.ker F = Ideal.span {π})
    (A B : R) (m : ℕ) (hAB : A*B=π^m) (hB : (F B).2 ≠ 0) (g : R) (hg : (F g).1 = 0) :
    (F B).2 ∣ (F g).2^m := by
  have hπ₀ : F π = 0 := by
    change π ∈ RingHom.ker F
    rw [hk]; exact Ideal.mem_span_singleton_self _
  have step (n k : ℕ) (hn : n+k=m) : ∃ a, B*a=π^k*g^n := by
    induction n generalizing k with
    | zero => simpa [show k=m by omega,mul_comm] using (show ∃ a, B*a=π^m from ⟨A,mul_comm B A ▸ hAB⟩)
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih (k+1) (by omega)
      have hzero := congrArg (fun x => (F x).2) ha
      change (F (B*a)).2 = (F (π^(k+1)*g^n)).2 at hzero
      rw [map_mul,map_mul,map_pow,hπ₀,zero_pow (Nat.succ_ne_zero _),zero_mul] at hzero
      have ha₂ : (F a).2 = 0 := (mul_eq_zero.mp hzero).resolve_left hB
      have hz : a*g ∈ RingHom.ker F := by
        change F (a*g) = 0
        rw [map_mul]
        exact Prod.ext (by change (F a).1*(F g).1=0; rw [hg,mul_zero])
          (by change (F a).2*(F g).2=0; rw [ha₂,zero_mul])
      rw [hk,Ideal.mem_span_singleton] at hz
      obtain ⟨b,hb⟩ := hz
      refine ⟨b,mul_left_cancel₀ hπ ?_⟩
      calc
        π*(B*b) = B*(a*g) := by rw [hb]; ring
        _ = (B*a)*g := (mul_assoc ..).symm
        _ = _ := by rw [ha,pow_succ,pow_succ]; ring
  obtain ⟨a,ha⟩ := step m 0 (Nat.add_zero _)
  rw [pow_zero,one_mul] at ha
  refine ⟨(F a).2,?_⟩
  let f := (RingHom.snd S S).comp F
  exact ((map_pow f g m).symm.trans ((congrArg f ha.symm).trans (map_mul f B a)))
variable (p : ℕ) [hp : Fact p.Prime]
private theorem radical_of_contains_crossings (I : Ideal (ZMod p)[X]) (hi : X-X^(p*p) ∈ I) :
    I.IsRadical := by
  let D : (ZMod p)[X] := X-X^(p*p)
  have hd : derivative D = 1 := by simp [D,derivative_X_pow]
  have hsep : D.Separable := by change IsCoprime D D.derivative; rw [hd]; exact isCoprime_one_right
  have hsq := hsep.squarefree.squarefree_of_dvd <| (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hi
  rintro a ⟨n,hn⟩
  apply (Submodule.IsPrincipal.mem_iff_generator_dvd I).mpr
  exact hsq.isRadical n a ((Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hn)
/-- Exact global gluing on the normalized chart. In particular every
geometric zero of the discriminant residue is an F_(p²)-rational crossing. -/
theorem discriminant_gluing_locus :
    ∃ (F : localizedFiniteChart p →+* (ZMod p)[X] × (ZMod p)[X])
      (H : (ZMod p)[X]),
      RingHom.ker F = Ideal.span {(p:localizedFiniteChart p)} ∧
      aeval (levelJ p) H = levelDeltaRatio p ∧
      X-X^(p*p) ∈ (Ideal.span {H}).radical ∧
      (∀ z, z ∈ F.range ↔ z.2-z.1.comp (X^p) ∈ (Ideal.span {H}).radical) ∧
      F (localizedParameter p) = (X,X^p) := by
  obtain ⟨j,F,I,A,B,H,hj,hk,hi,hr,_,_,hab,hA,hB,hE,hparam⟩ := integral_discriminant_factors p
  let := Function.Injective.isDomain j hj
  have hπ : (p:localizedFiniteChart p) ≠ 0 := by
    rintro hh
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:functionField p) ≠ 0)
      ((map_natCast j p).symm.trans ((congrArg j hh).trans j.map_zero))
  have hH : H ≠ 0 := by
    rintro rfl
    rw [map_zero] at hE
    exact levelDeltaRatio_ne p hE.symm
  have hmem : H ∈ I := by
    have h := (hr (0,H)).mp ⟨B,hB⟩
    simpa using h
  have hrad := radical_of_contains_crossings p I hi
  have eq : I = (Ideal.span {H}).radical := by
    refine le_antisymm ?_ ((Ideal.radical_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))).trans hrad)
    intro d hd
    obtain ⟨g,hg⟩ := (hr (0,d)).mpr (by simpa using hd)
    have dv := supported_power_divisible F (p:localizedFiniteChart p) hπ hk A B 12 hab
      (hB ▸ hH) g (congrArg Prod.fst hg)
    rw [hB,hg] at dv
    exact ⟨12,Ideal.mem_span_singleton.mpr dv⟩
  exact ⟨F,H,hk,hE,eq ▸ hi,eq ▸ hr,hparam⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
