-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/Factorial.lean.
import Mathlib
import Mathlib.RingTheory.Ideal.UFD
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open IsLocalRing
noncomputable section
variable {B : Type*} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
/-- If the maximal ideal is principal, each nonzero element is a power of its
generator times a unit. This holds even before reducedness is known. -/
theorem power_times_unit {t : B} (ht : maximalIdeal B = Ideal.span {t}) {b : B} (hb : b ≠ 0) :
    ∃ n : ℕ, ∃ u : Bˣ, b = t^n * u := by
  classical
  let m := maximalIdeal B
  have ex : ∃ n : ℕ, b ∉ m^n := by
    by_contra! h
    have mem : b ∈ ⨅ n : ℕ, m^n := Ideal.mem_iInf.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal B).ne_top] at mem
    exact hb mem
  have hzero : Nat.find ex ≠ 0 := by
    intro h
    have hbad := Nat.find_spec ex
    rw [h, pow_zero, Ideal.one_eq_top] at hbad
    exact hbad (Submodule.mem_top)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  have hm : b ∈ m^n := by
    by_contra h
    exact (Nat.find_min ex (by omega : n < Nat.find ex)) h
  have hnext : b ∉ m^(n+1) := by simpa only [hn] using Nat.find_spec ex
  rw [show m = Ideal.span {t} from ht,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm
  obtain ⟨a,ha⟩ := hm
  have hu : IsUnit a := by
    by_contra h
    have hm' : a ∈ m := h
    have ht' : t ∈ m := by change t ∈ maximalIdeal B; rw [ht]; exact Ideal.subset_span rfl
    apply hnext
    rw [ha,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ht' n) hm'
  exact ⟨n,hu.unit,by simpa using ha⟩
/-- Every prime other than the principal maximal ideal is zero. -/
theorem prime_eq_bot {t : B} (ht : maximalIdeal B = Ideal.span {t}) (P : Ideal B)
    [P.IsPrime] (h : t ∉ P) : P = ⊥ := by
  apply eq_bot_iff.mpr
  intro b hb
  by_contra hn
  obtain ⟨n,u,he⟩ := power_times_unit ht (show b ≠ 0 from hn)
  rw [he] at hb
  have hp := (P.mul_unit_mem_iff_mem u.isUnit).mp hb
  exact h (Ideal.IsPrime.mem_of_pow_mem inferInstance n hp)
/-- Noetherian local rings with principal maximal ideal are principal ideal rings. -/
theorem principal_ring {t : B} (ht : maximalIdeal B = Ideal.span {t}) : IsPrincipalIdealRing B := by
  apply IsPrincipalIdealRing.of_prime
  intro P hP
  by_cases h : t ∈ P
  · have e : P = maximalIdeal B :=
      (le_maximalIdeal hP.ne_top).antisymm (ht ▸ (Ideal.span_singleton_le_iff_mem P).mpr h)
    exact ⟨t,e.trans ht⟩
  · rw [prime_eq_bot ht P h]
    infer_instance
/-- Lift a generator of the image of a prime ideal modulo a transverse parameter. -/
theorem principal_of_parameter {x : B} (hx : x ∈ maximalIdeal B)
    (P : Ideal B) [P.IsPrime] (hP : x ∉ P)
    (h : (P.map (Ideal.Quotient.mk (Ideal.span {x}))).IsPrincipal) : P.IsPrincipal := by
  let I : Ideal B := Ideal.span {x}
  let f := Ideal.Quotient.mk I
  obtain ⟨c,hc⟩ := h.principal
  have hc' : c ∈ P.map f := hc.symm ▸ Ideal.subset_span (Set.mem_singleton c)
  obtain ⟨g,hg,rfl⟩ := (Ideal.mem_map_iff_of_surjective f Ideal.Quotient.mk_surjective).mp hc'
  refine ⟨g,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem P).mpr hg)⟩
  apply Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian P)
    (I := I) ((Ideal.span_singleton_le_iff_mem _).mpr (ringJacobson_eq_maximalIdeal B ▸ hx))
  intro b hb
  have hc := hc ▸ Ideal.mem_map_of_mem f hb
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hc
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a
  have hd : b-g*z ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub,map_mul]; exact sub_eq_zero.mpr ha)
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hd
  have hwP : w ∈ P := (Ideal.IsPrime.mem_or_mem (I := P) inferInstance (hw ▸ P.sub_mem hb (P.mul_mem_right z hg))).resolve_left hP
  exact Submodule.mem_sup.mpr ⟨g*z, (Ideal.span {g}).mul_mem_right z (Ideal.subset_span rfl),
    x*w, Ideal.mul_mem_mul (Ideal.subset_span rfl) hwP,by rw [← hw]; abel⟩
/-- The image of a parameter transverse to a prime branch gives a principal
local domain even when the original surface is not yet known to be reduced. -/
theorem parameter_quotient {x y : B} (hm : maximalIdeal B = Ideal.span {x,y})
    (Q : Ideal B) [Q.IsPrime] (hxQ : x ∈ Q) (hyQ : y ∉ Q) :
    (Ideal.span {x}).IsPrime ∧ IsPrincipalIdealRing (B ⧸ Ideal.span {x}) := by
  let I : Ideal B := Ideal.span {x}
  let f := Ideal.Quotient.mk I
  have hI : I ≤ Q := (Ideal.span_singleton_le_iff_mem _).mpr hxQ
  have hI' : I ≠ ⊤ := ne_top_of_le_ne_top (Ideal.IsPrime.ne_top inferInstance) hI
  let : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI'
  have : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
  have hm' : maximalIdeal (B ⧸ I) = Ideal.span {f y} := by
    rw [← map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective,hm,Ideal.map_span]
    simp only [Set.image_insert_eq,Set.image_singleton]
    rw [show f x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]
    simp
  have cm : (Q.map f).comap f = Q := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,← RingHom.ker_eq_comap_bot,
      show RingHom.ker f = I from Ideal.mk_ker,sup_of_le_left hI]
  have hq : (Q.map f).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (show RingHom.ker f ≤ Q from (show RingHom.ker f = I from Ideal.mk_ker).trans_le hI)
  have eq := prime_eq_bot hm' (Q.map f) (fun h ↦ hyQ (cm ▸ (h : y ∈ (Q.map f).comap f)))
  have pI : I.IsPrime := by
    have h : (Q.map f).comap f = I := by rw [eq,← RingHom.ker_eq_comap_bot]; exact Ideal.mk_ker
    exact h ▸ Ideal.comap_isPrime f _
  exact ⟨pI,principal_ring hm'⟩
/-- A prime regular parameter in a Noetherian local ring forces the ring to
be a domain, by separating powers of that parameter. -/
theorem domain_of_regular_parameter {x : B} (hx : IsLeftRegular x)
    (hP : (Ideal.span {x}).IsPrime) : IsDomain B := by
  classical
  let P := Ideal.span {x}
  have divide (a : B) (ha : a ≠ 0) : ∃ n : ℕ, ∃ u : B, u ∉ P ∧ a = x^n*u := by
    have ex : ∃ n : ℕ, a ∉ P^n := by
      by_contra! h
      have hh : a ∈ ⨅ n : ℕ, P^n := Ideal.mem_iInf.mpr h
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hP.ne_top] at hh
      exact ha hh
    have nz : Nat.find ex ≠ 0 := by
      intro e
      have h := Nat.find_spec ex
      rw [e,pow_zero,Ideal.one_eq_top] at h
      exact h Submodule.mem_top
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have haP : a ∈ P^n := by
      by_contra h
      exact Nat.find_min ex (by omega : n < Nat.find ex) h
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (Ideal.span_singleton_pow x n ▸ haP)
    refine ⟨n,u,fun h ↦ ?_,hu⟩
    apply Nat.find_spec ex
    rw [hn,hu,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) n) h
  have : NoZeroDivisors B := ⟨fun {a b} hab ↦ by
    by_contra! hn
    obtain ⟨i,u,hu,rfl⟩ := divide a hn.1
    obtain ⟨j,v,hv,rfl⟩ := divide b hn.2
    have e : x^(i+j)*(u*v) = x^(i+j)*0 := by
      rw [mul_zero,← hab,pow_add]; ring
    exact (hP.mem_or_mem ((hx.pow _ e : u*v = 0) ▸ P.zero_mem)).elim hu hv⟩
  exact NoZeroDivisors.to_isDomain _
/-- A pair of parameters generates the maximal ideal, and a prime on the first branch
misses the second parameter. The resulting local surface is factorial. -/
theorem factorial_of_parameters [IsDomain B] {x y : B} (hx : x ≠ 0)
    (hm : maximalIdeal B = Ideal.span {x,y}) (Q : Ideal B) [Q.IsPrime]
    (hxQ : x ∈ Q) (hyQ : y ∉ Q) : UniqueFactorizationMonoid B := by
  obtain ⟨pI,hR⟩ := parameter_quotient hm Q hxQ hyQ
  apply UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
  intro P hP h1
  by_cases h : x ∈ P
  · exact ⟨x,P.eq_span_singleton_of_height_eq_one h1 h ((Ideal.span_singleton_prime hx).mp pI)⟩
  · exact principal_of_parameter (hm.symm ▸ Ideal.subset_span (Set.mem_insert _ _)) P h inferInstance
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
