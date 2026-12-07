import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.OddCongruence
import Mathlib.AlgebraicGeometry.Group.Affine
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian
open WithConv
/-- The convolution algebra of functionals on Hopf coordinates is separated
for the powers of a generator of the maximal ideal of the base. -/
theorem convolution_separated {R A : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] [Coalgebra R A] (p : ℕ)
    (hR : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    (f : WithConv (A →ₗ[R] R)) (hf : ∀ n : ℕ, ∃ w, f = p ^ n • w) : f = 0 := by
  have sepR (x : R) (hx : ∀ k : ℕ, ∃ w, x = p ^ k • w) : x = 0 := by
    let I := IsLocalRing.maximalIdeal R
    have hm : x ∈ ⨅ n : ℕ, I ^ n := by
      apply Ideal.mem_iInf.mpr
      intro n
      obtain ⟨w, hw⟩ := hx n
      rw [show I = Ideal.span {(p : R)} from hR, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨w, by simpa only [nsmul_eq_mul, Nat.cast_pow] using hw⟩
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing I (IsLocalRing.maximalIdeal.isMaximal R).ne_top,
      Ideal.mem_bot] at hm
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  apply sepR
  intro n
  obtain ⟨w, hw⟩ := hf n
  exact ⟨w.ofConv x, congrArg (fun f : WithConv (A →ₗ[R] R) ↦ f.ofConv x) hw⟩
theorem convolution_addTorsionFree {R A : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [AddCommGroup A] [Module R A] [Coalgebra R A] : IsAddTorsionFree (WithConv (A →ₗ[R] R)) := by
  constructor
  intro n hn f g _ e
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  exact nsmul_right_injective (M := R) hn (congrArg (fun w : WithConv (A →ₗ[R] R) ↦ w.ofConv x) e)
/-- Dividing the values of a functional by a fixed integer preserves
linearity because scalar multiplication by the integer is injective. -/
theorem exists_divided_functional {R A : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [AddCommGroup A] [Module R A] [Coalgebra R A]
    (n : ℕ) (hn : n ≠ 0) (δ : WithConv (A →ₗ[R] R))
    (hdiv : ∀ x : A, ∃ u : R, δ.ofConv x = n • u) :
    ∃ d : WithConv (A →ₗ[R] R), δ = n • d := by
  classical
  choose d hd using hdiv
  have hinj := nsmul_right_injective (M := R) hn
  let z : A →ₗ[R] R :=
    { toFun := d
      map_add' := fun x y ↦ hinj (by dsimp only; rw [smul_add, ← hd, ← hd, ← hd, map_add])
      map_smul' := fun r x ↦ hinj (by dsimp only; rw [smul_comm, ← hd, ← hd, map_smul]; rfl) }
  refine ⟨toConv z, ?_⟩
  apply WithConv.ext
  exact LinearMap.ext hd
/-- An odd prime-order character of a bialgebra over an unramified
Noetherian local characteristic-zero domain specializes nontrivially
whenever it is nontrivial. -/
theorem odd_prime_character_of_trivial_reduction {R A : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [IsNoetherianRing R] [IsLocalRing R] [CommRing A] [Bialgebra R A]
    (p : ℕ) (hp : p.Prime) (ho : 2 < p)
    (hR : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    (s : WithConv (A →ₐ[R] R)) (hs : s ^ p = 1)
    (hred : ∀ x : A, IsLocalRing.residue R (s x) =
      IsLocalRing.residue R ((1 : WithConv (A →ₐ[R] R)) x)) : s = 1 := by
  classical
  let D := WithConv (A →ₗ[R] R)
  let L : D := toConv s.ofConv.toLinearMap
  have : IsAddTorsionFree D := convolution_addTorsionFree
  have hdiv (x : A) : ∃ w : R, L.ofConv x - (1 : D).ofConv x = p • w := by
    have e := (Ideal.Quotient.eq (I := IsLocalRing.maximalIdeal R)).mp (hred x)
    rw [hR, Ideal.mem_span_singleton] at e
    obtain ⟨w, hw⟩ := e
    refine ⟨w, ?_⟩
    rw [show (1 : D) = toConv (1 : WithConv (A →ₐ[R] R)).ofConv.toLinearMap from
      AlgHom.toLinearMap_convOne.symm, nsmul_eq_mul]
    exact hw
  obtain ⟨z, hz⟩ := exists_divided_functional p hp.ne_zero (L - 1) hdiv
  have he : L = 1 := by
    apply eq_one_of_prime_order_congruence p hp ho (convolution_separated p hR) L
      ⟨z, (sub_eq_iff_eq_add.mp hz).trans (add_comm _ _)⟩
    rw [show L = toConv s.ofConv.toLinearMap from rfl, ← AlgHom.toLinearMap_convPow, hs,
      AlgHom.toLinearMap_convOne]
  apply WithConv.ext
  apply AlgHom.toLinearMap_injective
  apply WithConv.toConv_injective
  exact he.trans AlgHom.toLinearMap_convOne.symm
open AlgebraicGeometry CategoryTheory MonObj
universe u
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian
