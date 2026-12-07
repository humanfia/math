import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimaryKernelFlag
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimaryTorsion
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimaryFrobenius
open CategoryTheory AlgebraicGeometry
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.PrimaryHeckeDescent Submission.Lib.GeometricDivisors
open scoped MonObj
variable {p ℓ : ℕ} {M : Model p} (D : FieldFactor M)
theorem action_eq_of_character_eq {s t : M.T} (h : D.character s = D.character t) :
    D.action s = D.action t := by
  have e := (D.exact_kernel (s-t)).mpr (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at e
theorem action_kills_of_dvd (a : PrimaryIsogeny D ℓ) {t : M.T}
    (h : D.character.rangeRestrict a.t ∣ D.character.rangeRestrict t)
    {x : geometricGroup D.A} (hx : x ∈ (onPoints a.h).ker) : D.action t x = 0 := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨s,rfl⟩ := D.character.rangeRestrict_surjective b
  have eq : D.character t = D.character (s * a.t) := by
    rw [mul_comm, map_mul]
    exact congrArg Subtype.val hb
  rw [action_eq_of_character_eq D eq, map_mul, a.realizes]
  change D.action s (onPoints a.h x) = 0
  rw [show onPoints a.h x = 0 from hx, map_zero]
theorem bounded_kernel (a : PrimaryIsogeny D ℓ) :
    ∃ n : ℕ, ∀ x ∈ (onPoints a.h).ker, ℓ^n • x = 0 := by
  obtain ⟨n, hn⟩ := a.divides_power
  refine ⟨n,fun x hx ↦ ?_⟩
  have he := action_kills_of_dvd D a (t := (ℓ^n : ℕ)) (by simpa only [map_natCast, Nat.cast_pow, map_pow] using hn) hx
  rw [map_natCast] at he
  exact he
theorem natural {A B : AbelianScheme baseQ} (h : A.group ⟶ B.group) (σ : Galois) (x : geometricGroup A) :
    galois B σ (onPoints h x) = onPoints h (galois A σ x) :=
  (Category.assoc _ (show Points A.group.X from x) h.hom.hom).symm
theorem kernel_stable (a : PrimaryIsogeny D ℓ) : PrimaryKernelFlag.Stable (onPoints a.h).ker := by
  intro σ x hx
  change onPoints a.h (galois D.A σ x) = 0
  rw [← natural, show onPoints a.h x = 0 from hx, map_zero]
theorem flag_of_elementary (a : PrimaryIsogeny D ℓ)
    (e : ∀ U ≤ (onPoints a.h).ker, PrimaryKernelFlag.Stable U →
      (∀ x ∈ U, ℓ • x = 0) → PrimaryKernelFlag.Chain ℓ ⊥ U) : HasKernelFlag a.h ℓ := by
  obtain ⟨n,hn⟩ := bounded_kernel D a
  exact (PrimaryKernelFlag.chain_iff _ _).mp
    (PrimaryKernelFlag.chain_of_elementary n _ (kernel_stable D a) hn e)
theorem quadratic_on_quotient (n r : ℕ) (hn : n ≠ 0) (σ : Galois)
    (eqn : ∀ x : geometricGroup M.J, n • x = 0 →
      galois M.J σ (galois M.J σ x) + r • x = M.action (M.op r) (galois M.J σ x)) :
    ∀ x : geometricGroup D.A, n • x = 0 →
      galois D.A σ (galois D.A σ x) + r • x = D.action (M.op r) (galois D.A σ x) := by
  have := D.connected
  intro x hx
  obtain ⟨z,hz,rfl⟩ := lift_torsion_of_connected D.q hn x hx
  rw [natural, natural, ← map_nsmul, ← map_add, eqn z hz, D.compatible]
noncomputable abbrev frobeniusEnd (A : AbelianScheme baseQ) (σ : Galois) : AddMonoid.End (geometricGroup A) := galois A σ
theorem commutes_galois (t : M.T) (σ : Galois) : Commute (frobeniusEnd D.A σ) (D.action t) := by
  obtain ⟨h,he⟩ := D.endomorphism t
  rw [he]
  exact AddMonoidHom.ext (natural h σ)
/-- The exponent here is uniform in good primes and Frobenius lifts. -/
theorem uniform_nilpotence (a : PrimaryIsogeny D ℓ) :
    ∃ k : ℕ, ∀ r : ℕ, D.character.rangeRestrict (M.op r) - (1+r : ℕ) ∈ a.prime →
      ∀ σ : Galois, (∀ x : geometricGroup D.A, ℓ • x = 0 →
        galois D.A σ (galois D.A σ x) + r • x = D.action (M.op r) (galois D.A σ x)) →
      ∀ x ∈ (onPoints a.h).ker, ℓ • x = 0 →
        (((frobeniusEnd D.A σ - 1) * (frobeniusEnd D.A σ - (r : AddMonoid.End (geometricGroup D.A))))^k) x = 0 := by
  obtain ⟨k,hk⟩ := a.contains_power
  refine ⟨k,?_⟩
  intro r hmem σ good x hx hxℓ
  let V := ↥(geometricGroup D.A)
  let F := frobeniusEnd D.A σ
  let z := M.op r - (1+r : ℕ)
  let C := D.action z
  let P := (F-1)*(F-(r : AddMonoid.End V))
  have nil : (C^k) x = 0 := by
    change (D.action z ^ k) x = 0
    rw [← map_pow]
    apply action_kills_of_dvd D a _ hx
    apply Ideal.mem_span_singleton.mp
    apply hk
    rw [map_pow]
    apply Ideal.pow_mem_pow
    simpa only [z,map_sub,map_natCast] using hmem
  have comm : Commute F C := commutes_galois D z σ
  have applyP (y : V) (hy : ℓ • y = 0) : P y = (F*C) y := by
    rw [comm.eq]
    change F (F y - r • y) - (F y - r • y) = (D.action (M.op r - (1+r : ℕ))) (F y)
    rw [map_sub, map_nsmul, map_sub, map_natCast]
    change F (F y) - r • F y - (F y - r • y) = D.action (M.op r) (F y) - (1+r) • F y
    have ey : F (F y) + r • y = D.action (M.op r) (F y) := good y hy
    rw [← ey, add_nsmul, one_nsmul]
    abel
  have powers (j : ℕ) (y : V) (hy : ℓ • y = 0) : (P^j) y = ((F*C)^j) y := by
    induction j with
    | zero => rw [pow_zero,pow_zero]
    | succ j ih =>
      rw [pow_succ',pow_succ']
      change P ((P^j) y) = (F*C) (((F*C)^j) y)
      rw [ih]
      apply applyP
      rw [← map_nsmul, hy, map_zero]
  change (P^k) x = 0
  rw [powers k x hxℓ, comm.mul_pow]
  change (F^k) ((C^k) x) = 0
  rw [nil,map_zero]
/-- Taking the Frobenius polynomial and its powers commutes with an
additive inclusion of an elementary representation into geometric points. -/
theorem polynomial_natural {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module (ZMod ℓ) W]
    (j : W →+ V) (T : Module.End (ZMod ℓ) W) (F : AddMonoid.End V)
    (h : ∀ w, j (T w) = F (j w)) (r k : ℕ) (w : W) :
    j ((((T-1)*(T-(r : ZMod ℓ) • 1))^k) w) =
      ((((F-1)*(F-(r : AddMonoid.End V)))^k) (j w)) := by
  let L := (T-1)*(T-(r : ZMod ℓ) • 1)
  let P := (F-1)*(F-(r : AddMonoid.End V))
  have step (v : W) : j (L v) = P (j v) := by
    change j (T (T v - (r : ZMod ℓ) • v) - (T v - (r : ZMod ℓ) • v)) =
      F (F (j v) - r • j v) - (F (j v) - r • j v)
    simp only [Nat.cast_smul_eq_nsmul, map_sub, h, map_nsmul]
  change j ((L^k) w) = (P^k) (j w)
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ']
    change j (L ((L^k) w)) = P ((P^k) (j w))
    rw [step,ih]
/-- On every elementary geometric subrepresentation the quadratic
polynomial required by the Galois flag theorem is nilpotent. -/
theorem nilpotent_on_elementary (a : PrimaryIsogeny D ℓ) (hℓ : ℓ ≠ 0) (r : ℕ)
    (hr : D.character.rangeRestrict (M.op r) - (1+r : ℕ) ∈ a.prime)
    (σ : Galois) (eqn : ∀ x : geometricGroup M.J, ℓ • x = 0 →
      galois M.J σ (galois M.J σ x) + r • x = M.action (M.op r) (galois M.J σ x))
    {W : Type*} [AddCommGroup W] [Module (ZMod ℓ) W] (j : W →+ geometricGroup D.A)
    (hj : Function.Injective j) (hker : ∀ w, j w ∈ (onPoints a.h).ker)
    (hkill : ∀ w, ℓ • j w = 0) (T : Module.End (ZMod ℓ) W)
    (hT : ∀ w, j (T w) = galois D.A σ (j w)) :
    IsNilpotent ((T-1)*(T-(r : ZMod ℓ) • 1)) := by
  obtain ⟨k,hn⟩ := uniform_nilpotence D a
  refine ⟨k,LinearMap.ext fun w ↦ hj ?_⟩
  rw [polynomial_natural j T (frobeniusEnd D.A σ) hT r k, LinearMap.zero_apply, map_zero]
  exact hn r hr σ (quadratic_on_quotient D ℓ r hℓ σ eqn) _ (hker w) (hkill w)
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimaryFrobenius
