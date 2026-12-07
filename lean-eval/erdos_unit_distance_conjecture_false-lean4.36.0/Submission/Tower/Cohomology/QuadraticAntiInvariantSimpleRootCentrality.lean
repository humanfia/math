import Submission.Tower.Cohomology.QuadraticAntiInvariantSimpleRoot
import Submission.Tower.Cohomology.GaloisFieldUnitPullback

/-!
# Centrality of the anti-invariant Kummer involution

Let `beta³ = a`, and let a `K`-automorphism `s` restrict to `g` on `E`.
If `g(a) / a = b³`, then `s(beta)` differs from `b * beta` by a cube root
of unity.  An involution which inverts `beta`, `b`, and the cube roots of
unity therefore commutes with `s`.  Agreement on `E` and `beta` then gives
agreement on the whole simple extension.
-/

open IntermediateField Polynomial

namespace Submission.Tower.Cohomology

set_option linter.style.haveILetI false

/-- The anti-invariant semilinear involution commutes with a root-span
automorphism whose Kummer power ratio has an anti-invariant root. -/
theorem semilinear_involution_commutes_of_power_ratio
    (F K E R : Type*) [Field F] [Field K] [Field E] [Field R]
    [Algebra F E] [Algebra F R] [Algebra K E] [Algebra K R]
    [Algebra E R] [IsScalarTower F E R] [IsScalarTower K E R]
    (tau : E ≃ₐ[F] E)
    (zeta : E) (hzeta : IsPrimitiveRoot zeta 3)
    (htauZeta : tau zeta = zeta⁻¹)
    (a : Eˣ) (beta : R)
    (hbeta : beta ^ 3 = algebraMap E R (a : E))
    (htop : adjoin E ({beta} : Set R) = ⊤)
    (T : R ≃ₐ[F] R)
    (hTbase : ∀ x : E,
      T (algebraMap E R x) = algebraMap E R (tau x))
    (hTbeta : T beta = beta⁻¹)
    (s : R ≃ₐ[K] R) (g : E ≃ₐ[K] E)
    (hsbase : ∀ x : E,
      s (algebraMap E R x) = algebraMap E R (g x))
    (hcomm : ∀ x : E, tau (g x) = g (tau x))
    (b : Eˣ)
    (hb : Units.map g.toMonoidHom a / a = b ^ 3)
    (htauB : Units.map tau.toMonoidHom b = b⁻¹) :
    ∀ x : R, T (s x) = s (T x) := by
  have hbVal : g (a : E) = (b : E) ^ 3 * (a : E) := by
    change g.toMulEquiv.toMonoidHom (a : E) = (b : E) ^ 3 * (a : E)
    have h := congrArg Units.val (eq_mul_of_div_eq hb)
    simpa only [Units.coe_map, Units.val_mul, Units.val_pow_eq_pow_val] using h
  have htauBVal : tau (b : E) = (b : E)⁻¹ := by
    change tau.toMulEquiv.toMonoidHom (b : E) = (b : E)⁻¹
    simpa only [Units.coe_map, Units.val_inv_eq_inv_val] using
      congrArg Units.val htauB
  have hbeta0 : beta ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (by norm_num : 3 ≠ 0)] at hbeta
    exact Units.ne_zero a
      ((algebraMap E R).injective (by simpa using hbeta.symm))
  have hib0 : algebraMap E R (b : E) ≠ 0 := by
    intro hzero
    exact Units.ne_zero b
      ((map_eq_zero_iff _ (algebraMap E R).injective).mp hzero)
  let q : R := s beta / (algebraMap E R (b : E) * beta)
  have hsBetaPow : (s beta) ^ 3 =
      (algebraMap E R (b : E) * beta) ^ 3 := by
    calc
      (s beta) ^ 3 = s (beta ^ 3) := (map_pow s beta 3).symm
      _ = s (algebraMap E R (a : E)) := congrArg s hbeta
      _ = algebraMap E R (g (a : E)) := hsbase (a : E)
      _ = algebraMap E R ((b : E) ^ 3 * (a : E)) := by rw [hbVal]
      _ = algebraMap E R (b : E) ^ 3 * algebraMap E R (a : E) := by
        rw [map_mul, map_pow]
      _ = algebraMap E R (b : E) ^ 3 * beta ^ 3 := by rw [hbeta]
      _ = (algebraMap E R (b : E) * beta) ^ 3 :=
        (mul_pow _ _ 3).symm
  have hq : q ^ 3 = 1 := by
    dsimp [q]
    rw [div_pow, hsBetaPow, div_self]
    exact pow_ne_zero 3 (mul_ne_zero hib0 hbeta0)
  have hzetaR : IsPrimitiveRoot (algebraMap E R zeta) 3 :=
    hzeta.map_of_injective (algebraMap E R).injective
  obtain ⟨j, _hj, hjq⟩ := hzetaR.eq_pow_of_pow_eq_one hq
  have hTq : T q = q⁻¹ := by
    rw [← hjq, map_pow, hTbase, htauZeta, map_inv₀]
    exact inv_pow (algebraMap E R zeta) j
  have hsRecover : s beta = q * (algebraMap E R (b : E) * beta) := by
    dsimp [q]
    exact (div_mul_cancel₀ (s beta) (mul_ne_zero hib0 hbeta0)).symm
  have hgen : T (s beta) = s (T beta) := by
    rw [hsRecover, map_mul, hTq, map_mul, hTbase, htauBVal,
      map_inv₀, hTbeta, map_inv₀, hsRecover]
    rw [mul_inv_rev, mul_inv_rev]
    ring
  intro x
  have hx : x ∈ adjoin E ({beta} : Set R) := by
    rw [htop]
    exact mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
      simp only [Set.mem_singleton_iff] at hy
      subst y
      exact hgen
  | algebraMap y => rw [hsbase, hTbase, hTbase, hsbase, hcomm]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | inv x _ hx => simp only [map_inv₀, hx]
  | mul x y _ _ hx hy => simp only [map_mul, hx, hy]

/-- In a normal finite root span, the preceding criterion applies
simultaneously to every `K`-automorphism via the Galois restriction map. -/
theorem finiteRootSpan_semilinear_involution_central
    (F K E : Type*) [Field F] [Field K] [Field E]
    [Algebra F E] [Algebra K E]
    [FiniteDimensional F E] [FiniteDimensional K E]
    [IsGalois K E] [CharZero K]
    (tau : E ≃ₐ[F] E)
    (zeta : K) (hzeta : IsPrimitiveRoot zeta 3)
    (htauZeta : tau (algebraMap K E zeta) =
      (algebraMap K E zeta)⁻¹)
    (a : Eˣ)
    (b : Gal(E/K) → Eˣ)
    (hb : ∀ g, Units.map g.toMonoidHom a / a = b g ^ 3)
    (htauB : ∀ g, Units.map tau.toMonoidHom (b g) = (b g)⁻¹)
    (hcomm : ∀ (g : Gal(E/K)) (x : E), tau (g x) = g (tau x)) :
    let R := finiteRootSpan K E 3 (by norm_num) a
    letI : Algebra F R := Algebra.restrictScalars F E R
    ∀ (T : R ≃ₐ[F] R),
      (∀ x : E, T (algebraMap E R x) = algebraMap E R (tau x)) →
      T (chosenPowerRootInSpan K E 3 (by norm_num) a) =
        (chosenPowerRootInSpan K E 3 (by norm_num) a)⁻¹ →
      ∀ (s : R ≃ₐ[K] R) (x : R), T (s x) = s (T x) := by
  dsimp only
  let R := finiteRootSpan K E 3 (by norm_num) a
  let beta : R := chosenPowerRootInSpan K E 3 (by norm_num) a
  letI : Algebra F R := Algebra.restrictScalars F E R
  letI : IsScalarTower F E R := IsScalarTower.of_algebraMap_eq' rfl
  let hinv : ∀ g : Gal(E/K), ∃ u : Eˣ,
      Units.map g.toMonoidHom a / a = u ^ 3 :=
    fun g ↦ ⟨b g, hb g⟩
  letI : IsGalois K R :=
    finiteRootSpan_isGalois_of_cube_invariant
      K E zeta hzeta a hinv
  have hthree : 0 < (3 : ℕ) := by norm_num
  intro T hTbase hTbeta s x
  let g : Gal(E/K) := AlgEquiv.restrictNormalHom E s
  have hsbase : ∀ y : E,
      s (algebraMap E R y) = algebraMap E R (g y) := by
    intro y
    exact (AlgEquiv.restrictNormal_commutes s E y).symm
  exact semilinear_involution_commutes_of_power_ratio
    F K E R tau (algebraMap K E zeta)
      (hzeta.map_of_injective (algebraMap K E).injective)
      htauZeta a beta
      (by
        apply Subtype.ext
        exact chosenPowerRoot_spec K E 3 hthree a)
      (finiteRootSpan_adjoin_chosenPowerRoot_eq_top
        K E 3 hthree a)
      T hTbase hTbeta s g hsbase (hcomm g) (b g) (hb g) (htauB g) x

end Submission.Tower.Cohomology
