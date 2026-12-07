-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, ModularReduction.lean at 1ce2afd.
import Submission.Lib.PrimeChartCusps
import Submission.Lib.PrimeModularPolynomial
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open scoped PowerSeries Polynomial
open IsLocalization
noncomputable section
private theorem lift_inverse {A S M : Type*} [CommRing A] [CommRing S] [Field M]
    (s : A →+* S) (G : S →+* M) (k : A →+* M) (hs : ∀ z, G (s z) = k z)
    (u : Sˣ) (z : A) (hz : (u : S) = s z) : G (↑u⁻¹ : S) = (k z)⁻¹ := by
  change ((Units.map G.toMonoidHom u⁻¹ : Mˣ) : M) = _
  rw [map_inv, Units.val_inv_eq_inv_val, Units.coe_map]
  exact congrArg Inv.inv (hz ▸ hs z)
/-- A polynomial relation on the reciprocals of two integral elements can
be specialized wherever both denominators remain nonzero. -/
private theorem specialize_relation {A K L : Type*} [CommRing A] [Field K] [Field L]
    (j : A →+* K) (hj : Function.Injective j) (f : A →+* L) (a b : A)
    (ha : f a ≠ 0) (hb : f b ≠ 0) (P : ℤ[X][X]) (h : bivarEval P (j a)⁻¹ (j b)⁻¹ = 0) :
    bivarEval P (f a)⁻¹ (f b)⁻¹ = 0 := by
  let S := Localization.Away (a*b)
  let s := algebraMap A S
  let ua : (S)ˣ := (IsLocalization.Away.isUnit_of_dvd (a*b) (dvd_mul_right a b)).unit
  let ub : (S)ˣ := (IsLocalization.Away.isUnit_of_dvd (a*b) (dvd_mul_left b a)).unit
  have hja : j a ≠ 0 := (map_ne_zero_iff _ hj).mpr (fun h => ha (h ▸ map_zero f))
  have hjb : j b ≠ 0 := (map_ne_zero_iff _ hj).mpr (fun h => hb (h ▸ map_zero f))
  let J : S →+* K := IsLocalization.Away.lift (a*b) (g := j) (by rw [map_mul]; exact (mul_ne_zero hja hjb).isUnit)
  let F : S →+* L := IsLocalization.Away.lift (a*b) (g := f) (by rw [map_mul]; exact (mul_ne_zero ha hb).isUnit)
  have hJ (x : A) : J (s x) = j x := IsLocalization.Away.lift_eq ..
  have hF (x : A) : F (s x) = f x := IsLocalization.Away.lift_eq ..
  have ji : Function.Injective J := (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (a*b)) J).mpr (fun x y => by
      change s x = s y ↔ J (s x) = J (s y)
      rw [show J (s x) = j x from IsLocalization.Away.lift_eq ..,
        show J (s y) = j y from IsLocalization.Away.lift_eq ..]
      exact ⟨fun eq => (hJ x).symm.trans ((congrArg J eq).trans (hJ y)), fun eq => congrArg s (hj eq)⟩)
  have hua : (ua : S) = s a := IsUnit.unit_spec _
  have hub : (ub : S) = s b := IsUnit.unit_spec _
  have hh : bivarEval P (↑ua⁻¹ : S) (↑ub⁻¹ : S) = 0 := ji <| by
    rw [map_bivarEval, map_zero, lift_inverse s J j hJ ua a hua,
      lift_inverse s J j hJ ub b hub, h]
  simpa only [map_bivarEval, map_zero, lift_inverse s F f hF ua a hua,
    lift_inverse s F f hF ub b hub] using congrArg F hh
def reciprocalInt : ℤ⟦X⟧ := PowerSeries.X * jqInt.invOfUnit 1
theorem reciprocalInt_mul : reciprocalInt * jqInt = PowerSeries.X := by
  rw [reciprocalInt, mul_assoc, mul_comm _ jqInt,
    PowerSeries.mul_invOfUnit jqInt 1 constantCoeff_jqInt, mul_one]
theorem cast_reciprocalInt : PowerSeries.map (Int.castRingHom BaseRing) reciprocalInt = invJ := by
  let f := PowerSeries.map (Int.castRingHom BaseRing)
  have hu : f jqInt ≠ 0 := by
    intro h
    exact PowerSeries.X_ne_zero (R := BaseRing) (by simpa [h, f] using invJ_mul_jq.symm)
  apply mul_right_cancel₀ hu
  exact ((map_mul f _ _).symm.trans ((congrArg f reciprocalInt_mul).trans (PowerSeries.map_X _))).trans
    invJ_mul_jq.symm
private theorem reverse_relation (p : ℕ) [Fact p.Prime] :
    let s := algebraMap BaseRing⟦X⟧ (FractionRing BaseRing⟦X⟧)
    bivarEval (phi p) (s (PowerSeries.expand p (NeZero.ne p) invJ))⁻¹ (s invJ)⁻¹ = 0 := by
  let j := (functionField p).subtype
  have h : bivarEval (phi p) (sourceParameter p)⁻¹ (targetParameter p)⁻¹ = 0 := by
    apply j.injective
    rw [map_bivarEval, map_zero]
    exact chart_modular_equation p
  have H := congrArg j ((fricke_relation p (phi p)).mp h)
  rw [map_bivarEval, map_zero] at H
  rw [PowerSeries.expand_apply]
  exact H
/-- In characteristic p the q-expansion gives two roots of the integral
modular equation, one the Frobenius image of the other in either direction. -/
theorem modular_frobenius_pair (p : ℕ) [Fact p.Prime] :
    ∃ t : FractionRing (ZMod p)⟦X⟧, Transcendental (ZMod p) t ∧
      bivarEval (phi p) t (t^p) = 0 ∧ bivarEval (phi p) (t^p) t = 0 := by
  let K := FractionRing (ZMod p)⟦X⟧
  let i := algebraMap (ZMod p)⟦X⟧ K
  let r := PowerSeries.map (Int.castRingHom (ZMod p))
  let f := i.comp r
  let s := algebraMap BaseRing⟦X⟧ (FractionRing BaseRing⟦X⟧)
  let j := s.comp (PowerSeries.map (Int.castRingHom BaseRing))
  have hj : Function.Injective j := (IsFractionRing.injective BaseRing⟦X⟧ (FractionRing BaseRing⟦X⟧)).comp
    (PowerSeries.map_injective (Int.castRingHom BaseRing) (Int.cast_injective (α := BaseRing)))
  let a := reciprocalInt
  let b := PowerSeries.expand p (NeZero.ne p) a
  have hja : j a = s invJ := congrArg s cast_reciprocalInt
  have hjb : j b = s (PowerSeries.expand p (NeZero.ne p) invJ) := by
    change s (PowerSeries.map _ (PowerSeries.expand p _ _)) = s _
    rw [PowerSeries.map_expand, cast_reciprocalInt]
  have hr : r a ≠ 0 := by
    intro h
    have H := congrArg r reciprocalInt_mul
    rw [map_mul, show r reciprocalInt = 0 from h, zero_mul] at H
    exact PowerSeries.X_ne_zero (R := ZMod p) ((PowerSeries.map_X _).symm.trans H.symm)
  have ha : f a ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective _ _)).mpr hr
  have hb : f b = (f a)^p := by
    change i (PowerSeries.map _ (PowerSeries.expand p _ _)) = (i (r a))^p
    rw [PowerSeries.map_expand, ← map_pow]
    exact congrArg i (by simpa only [ZMod.card] using FiniteField.PowerSeries.expand_card (r a))
  have ht : Transcendental (ZMod p) (r a) := by
    intro h
    obtain ⟨c, hc, d, he⟩ := h.exists_ne_zero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr hr)
    apply hc
    have hc₀ : PowerSeries.constantCoeff (r a) = 0 := by simp [a, r, reciprocalInt]
    simpa [hc₀] using congrArg PowerSeries.constantCoeff he
  have ht' : Transcendental (ZMod p) (f a) :=
    (transcendental_algebraMap_iff (IsFractionRing.injective (ZMod p)⟦X⟧ K)).mpr ht
  have hb' : f b ≠ 0 := hb ▸ pow_ne_zero p ha
  refine ⟨(f a)⁻¹, fun h => ht' (IsAlgebraic.inv_iff.mp h), ?_, ?_⟩
  · rw [inv_pow, ← hb]
    exact specialize_relation j hj f a b ha hb' (phi p) (by
      rw [hja, hjb, PowerSeries.expand_apply]; exact chart_modular_equation p)
  · rw [inv_pow, ← hb]
    exact specialize_relation j hj f b a hb' ha (phi p) (by
      rw [hja, hjb]; exact reverse_relation p)
open Polynomial
private theorem reduce_bivar_eval {k L : Type*} [Field k] [Field L] [Algebra k L]
    (P : ℤ[X][X]) (u v : L) :
    aevalAeval u v (P.map (mapRingHom (Int.castRingHom k))) = bivarEval P u v := by
  have h : (aevalAeval (R := k) u v).toRingHom.comp (mapRingHom (mapRingHom (Int.castRingHom k))) =
      eval₂RingHom (eval₂RingHom (Int.castRingHom L) u) v := by
    ext <;> simp
  exact DFunLike.congr_fun h P
private theorem frobenius_graph_dvd {k L : Type*} [Field k] [Field L] [Algebra k L]
    (t : L) (ht : Transcendental k t) (p : ℕ) (P : k[X][X])
    (h : aevalAeval t (t^p) P = 0) : X - C (X^p) ∣ P := by
  apply dvd_iff_isRoot.mpr
  apply transcendental_iff_injective.mp ht
  have eq : (aeval t : k[X] →ₐ[k] L).toRingHom.comp (evalRingHom (X^p)) =
      (aevalAeval t (t^p)).toRingHom := by
    ext <;> simp
  exact (DFunLike.congr_fun eq P).trans (h.trans (map_zero _).symm)
/-- Kronecker's congruence: over the prime field the prime modular equation
is the union of the graph of Frobenius and its transpose. -/
theorem prime_modular_polynomial_mod_level (p : ℕ) [hp : Fact p.Prime] :
    (phi p).map (mapRingHom (Int.castRingHom (ZMod p))) =
      (X - C (X^p)) * (X^p - C X) := by
  let k := ZMod p
  let P : k[X][X] := (phi p).map (mapRingHom (Int.castRingHom k))
  let F : k[X][X] := X - C (X^p)
  let G : k[X][X] := X^p - C X
  obtain ⟨t, ht, hf, hr⟩ := modular_frobenius_pair p
  have hF : F.Monic := monic_X_sub_C _
  have hG : G.Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have hm := phi_monic_natDegree p
  have hP : P.Monic := hm.1.map _
  apply eq_of_monic_of_dvd_of_natDegree_le (hF.mul hG) hP
  · obtain ⟨D, hD⟩ := frobenius_graph_dvd t ht p P ((reduce_bivar_eval _ _ _).trans hf)
    have hrev : aevalAeval (t^p) t P = 0 := (reduce_bivar_eval _ _ _).trans hr
    rw [hD, map_mul] at hrev
    have hne : aevalAeval (t^p) t F ≠ 0 := by
      change aevalAeval (t^p) t (X - C (X^p) : k[X][X]) ≠ 0
      rw [map_sub, aevalAeval_Y, aevalAeval_C, map_pow, aeval_X, ← pow_mul]
      intro he
      have eq : (X : k[X]) = X^(p*p) := (transcendental_iff_injective.mp ht) <| by
        rw [aeval_X, map_pow, aeval_X]; exact sub_eq_zero.mp he
      have H := congrArg natDegree eq
      rw [natDegree_X, natDegree_X_pow] at H
      exact (one_lt_mul_of_lt_of_le hp.out.one_lt hp.out.one_lt.le).ne H
    have hsw : aevalAeval t (t^p) (Bivariate.swap D) = 0 := by
      rw [Bivariate.aevalAeval_swap]
      exact (mul_eq_zero.mp hrev).resolve_left hne
    obtain ⟨E, he⟩ := frobenius_graph_dvd t ht p (Bivariate.swap D) hsw
    have hfg : Bivariate.swap F = -G := by
      rw [show F = X - C X ^ p from by simp [F], map_sub, Bivariate.swap_Y, map_pow,
        Bivariate.swap_X]
      exact (neg_sub _ _).symm
    have hd : D = (-G) * Bivariate.swap E := by
      have h := congrArg Bivariate.swap he
      rwa [Bivariate.swap_swap_apply, map_mul, hfg] at h
    refine ⟨-Bivariate.swap E, ?_⟩
    rw [hD, hd]
    ring
  · rw [natDegree_mul hF.ne_zero hG.ne_zero, show F.natDegree = 1 from natDegree_X_sub_C _,
      show G.natDegree = p from natDegree_X_pow_sub_C _, Nat.add_comm]
    change ((phi p).map _).natDegree ≤ _
    rw [hm.1.natDegree_map, hm.2]
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
