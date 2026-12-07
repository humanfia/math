-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, LevelSaturation.lean at 1ce2afd.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.NormalizedExpansions
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.RationalLineIntegral
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Polynomial Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularCuspChart
open Submission.Lib.PrimeLevelModularUnit
open scoped Polynomial
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]
private theorem integral_level_scalar :
    ((p:CuspSeriesField),(0:LevelSeriesField p)) ∈ levelSeriesGraph p := by
  have h := natCast_mem (levelSeriesGraph p) p
  have hz : (p:LevelSeriesField p) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (LevelSeriesField p)) p,ZMod.natCast_self,map_zero]
  change ((p:CuspSeriesField),(p:LevelSeriesField p)) ∈ _ at h
  rwa [hz] at h
/-- Integer denominators on the normalized chart can be chosen prime to p
for any generically integral function with two p-integral expansions. -/
theorem remove_level_denominator {K N : Type*} [Field K] [CharZero K] [CommRing N]
    (ι : N →+* K) (F : N →+* (ZMod p)[X] × (ZMod p)[X]) (E E' : K →+* CuspSeriesField)
    (hk : RingHom.ker F = Ideal.span {(p:N)})
    (hF : ∀ a, (E (ι a),aeval (levelJ p) (F a).1) ∈ levelSeriesGraph p ∧
      (E' (ι a),aeval (levelJ p) (F a).2) ∈ levelSeriesGraph p)
    (x : K) (u v : LevelSeriesField p) (h₁ : (E x,u) ∈ levelSeriesGraph p)
    (h₂ : (E' x,v) ∈ levelSeriesGraph p)
    (hx : ∃ n : ℤ, n ≠ 0 ∧ (n:K)*x ∈ ι.range) :
    ∃ d : ℤ, ¬ (p:ℤ) ∣ d ∧ (d:K)*x ∈ ι.range := by
  let V := (levelSeriesGraph p).map (RingHom.fst _ _)
  let T := V.comap E ⊓ V.comap E'
  have hT : x ∈ T := ⟨⟨(E x,u),h₁,rfl⟩,⟨(E' x,v),h₂,rfl⟩⟩
  have kill (f : K →+* CuspSeriesField) {y : K} (hy : y ∈ V.comap f) :
      (f ((p:K)*y),(0:LevelSeriesField p)) ∈ levelSeriesGraph p := by
    obtain ⟨⟨z,t⟩,hz,he⟩ := hy
    change z = f y at he
    subst z
    have h := (levelSeriesGraph p).mul_mem (integral_level_scalar p) hz
    change ((p:CuspSeriesField)*f y,(0:LevelSeriesField p)*t) ∈ _ at h
    simpa only [map_mul,map_natCast,zero_mul] using h
  have peel (y : K) (hy : y ∈ T) (H : (p:K)*y ∈ ι.range) : y ∈ ι.range := by
    obtain ⟨a,ha⟩ := H
    obtain ⟨e₁,e₂⟩ := hF a
    rw [ha] at e₁ e₂
    have hz₁ := specialization_unique _ _ integerSeries_injective e₁ (kill E hy.1)
    have hz₂ := specialization_unique _ _ integerSeries_injective e₂ (kill E' hy.2)
    have hg := transcendental_iff_injective.mp (levelJ_transcendental p)
    have hz : a ∈ RingHom.ker F := Prod.ext
      (hg (hz₁.trans ((aeval (levelJ p)).map_zero).symm)) (hg (hz₂.trans ((aeval (levelJ p)).map_zero).symm))
    rw [hk,Ideal.mem_span_singleton] at hz
    obtain ⟨b,hb⟩ := hz
    rw [hb,map_mul,map_natCast] at ha
    exact ⟨b,mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) ha⟩
  obtain ⟨n,hn,hNx⟩ := hx
  have hprime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨k,d,hd,he⟩ := WfDvdMonoid.max_power_factor' hn hprime.not_isUnit
  let y := (d:K)*x
  have hy : y ∈ T := T.mul_mem (intCast_mem T d) hT
  have H : (p:K)^k*y ∈ ι.range := by
    rw [he,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hNx
    simpa only [y,mul_assoc,mul_comm,mul_left_comm] using hNx
  refine ⟨d,hd,?_⟩
  change y ∈ ι.range
  clear he
  induction k with
  | zero => simpa using H
  | succ k ih =>
    apply ih
    apply peel ((p:K)^k*y) (T.mul_mem (T.pow_mem (natCast_mem T p) _) hy)
    rwa [pow_succ',mul_assoc] at H
/-- Transport a generic integrality witness on Q[j] to the marked
normalization of the plane order after clearing a constant denominator. -/
theorem multiple_in_normalization (e : functionField p ≃+* finiteOrderField p)
    (he : e (jBase p) = algebraMap ℤ[X] _ X) {x : functionField p}
    (hx : IsIntegral (finiteJLine p) x) :
    ∃ n : ℤ, n ≠ 0 ∧ (n : functionField p)*x ∈ (normalInField p e).range := by
  obtain ⟨n,hn,P,hP,hz⟩ := integral_multiple_on_integer_line (jBase p) x hx
  let d := eval₂RingHom (Int.castRingHom (functionField p)) (jBase p)
  have hc : e.toRingHom.comp d = algebraMap ℤ[X] (finiteOrderField p) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change e (d X) = _
    rw [show d X = jBase p from eval₂_X ..,he]
  have hI : IsIntegral ℤ[X] (e ((n : functionField p)*x)) := by
    refine ⟨P,hP,?_⟩
    change P.eval₂ d ((n:functionField p)*x) = 0 at hz
    have H := congrArg e.toRingHom hz
    rw [hom_eval₂,hc,map_zero] at H
    exact H
  exact ⟨n,hn,⟨e _,hI⟩,e.symm_apply_apply _⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
