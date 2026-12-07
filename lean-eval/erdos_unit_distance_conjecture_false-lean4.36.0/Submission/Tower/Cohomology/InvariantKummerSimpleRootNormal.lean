import Submission.Tower.Cohomology.GaloisRootClosure
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Normality of an invariant simple Kummer extension

Let `E/K` be finite Galois, suppose that `K` contains a primitive cube root
of unity, and let `a : Eˣ`.  If the class of `a` modulo cubes is fixed by
`Gal(E/K)`, adjoining just one cube root of `a` already gives a normal
extension of `K`.  Thus there is no need to pass to the potentially much
larger normal closure constructed in `GaloisRootClosure`.

The proof is deliberately explicit.  An absolute `K`-automorphism restricts
to an automorphism `τ` of the embedded copy of `E`.  Invariance supplies
`b : Eˣ` with `τ(a) = b³a`, so the image of the chosen root differs from
`i(b)` times that root by a cube root of unity.  Every such root of unity is a
power of the primitive root already in `K`.
-/

open IntermediateField

namespace Submission.Tower.Cohomology

set_option linter.unusedSectionVars false

variable (K E : Type*) [Field K] [Field E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E] [CharZero K]

/-- The finite span used before taking a normal closure is finite-dimensional
over the base. -/
noncomputable instance finiteRootSpan_finiteDimensional
    (n : ℕ) (hn : 0 < n) (a : Eˣ) :
    FiniteDimensional K (finiteRootSpan K E n hn a) := by
  let _ : FiniteDimensional K
      (algebraicClosureEmbedding K E).fieldRange :=
    (algebraicClosureEmbedding K E).toLinearMap.finiteDimensional_range
  let _ : FiniteDimensional K K⟮chosenPowerRoot K E n hn a⟯ :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (chosenPowerRoot K E n hn a))
  exact IntermediateField.finiteDimensional_sup _ _

/-- The embedded copy of `E` inside the simple root span. -/
noncomputable def finiteRootSpanInclusion
    (n : ℕ) (hn : 0 < n) (a : Eˣ) :
    E →ₐ[K] finiteRootSpan K E n hn a :=
  (algebraicClosureEmbedding K E).codRestrict
    (finiteRootSpan K E n hn a).toSubalgebra fun x ↦
      (le_sup_left :
        (algebraicClosureEmbedding K E).fieldRange ≤
          finiteRootSpan K E n hn a)
        (show algebraicClosureEmbedding K E x ∈
            (algebraicClosureEmbedding K E).fieldRange from ⟨x, rfl⟩)

noncomputable instance finiteRootSpan_algebra
    (n : ℕ) (hn : 0 < n) (a : Eˣ) :
    Algebra E (finiteRootSpan K E n hn a) :=
  (finiteRootSpanInclusion K E n hn a).toRingHom.toAlgebra

noncomputable instance finiteRootSpan_isScalarTower
    (n : ℕ) (hn : 0 < n) (a : Eˣ) :
    IsScalarTower K E (finiteRootSpan K E n hn a) := by
  apply IsScalarTower.of_algebraMap_eq'
  ext x
  rw [RingHom.algebraMap_toAlgebra]
  exact congrArg Subtype.val
    ((finiteRootSpanInclusion K E n hn a).commutes x).symm

noncomputable instance finiteRootSpan_finiteDimensional_over_extension
    (n : ℕ) (hn : 0 < n) (a : Eˣ) :
    FiniteDimensional E (finiteRootSpan K E n hn a) :=
  FiniteDimensional.right K E (finiteRootSpan K E n hn a)

/-- The chosen root as an element of the simple root span. -/
noncomputable def chosenPowerRootInSpan
    (n : ℕ) (hn : 0 < n) (a : Eˣ) :
    finiteRootSpan K E n hn a :=
  ⟨chosenPowerRoot K E n hn a,
    (le_sup_right :
      K⟮chosenPowerRoot K E n hn a⟯ ≤ finiteRootSpan K E n hn a)
      (IntermediateField.mem_adjoin_simple_self K
        (chosenPowerRoot K E n hn a))⟩

/-- The chosen root in the simple span is nonzero. -/
theorem chosenPowerRootInSpan_ne_zero
    (n : ℕ) (hn : 0 < n) (a : Eˣ) :
    chosenPowerRootInSpan K E n hn a ≠ 0 := by
  intro h
  have hroot : chosenPowerRoot K E n hn a = 0 := by
    simpa [chosenPowerRootInSpan] using congrArg
      (fun x : finiteRootSpan K E n hn a ↦
        (x : AlgebraicClosure K)) h
  have hpow := chosenPowerRoot_spec K E n hn a
  rw [hroot, zero_pow hn.ne'] at hpow
  have heq :
      algebraicClosureEmbedding K E (a : E) =
        algebraicClosureEmbedding K E (0 : E) := by
    simpa using hpow.symm
  exact Units.ne_zero a ((algebraicClosureEmbedding K E).injective heq)

/-- The chosen root as a unit of the simple root span. -/
noncomputable def chosenUnitRootInSpan
    (n : ℕ) (hn : 0 < n) (a : Eˣ) :
    (finiteRootSpan K E n hn a)ˣ :=
  Units.mk0 (chosenPowerRootInSpan K E n hn a)
    (chosenPowerRootInSpan_ne_zero K E n hn a)

/-- The defining power identity inside the simple root span. -/
theorem chosenUnitRootInSpan_spec
    (n : ℕ) (hn : 0 < n) (a : Eˣ) :
    chosenUnitRootInSpan K E n hn a ^ n =
      Units.map
        (algebraMap E (finiteRootSpan K E n hn a)).toMonoidHom a := by
  apply Units.ext
  apply Subtype.ext
  exact chosenPowerRoot_spec K E n hn a

/-- Over the embedded extension field `E`, the finite root span is generated
by the one chosen power root. -/
theorem finiteRootSpan_adjoin_chosenPowerRoot_eq_top
    (n : ℕ) (hn : 0 < n) (a : Eˣ) :
    IntermediateField.adjoin E
        ({chosenPowerRootInSpan K E n hn a} :
          Set (finiteRootSpan K E n hn a)) = ⊤ := by
  let R := finiteRootSpan K E n hn a
  let beta : R := chosenPowerRootInSpan K E n hn a
  let iR : E →ₐ[K] R := finiteRootSpanInclusion K E n hn a
  let E0 : IntermediateField K R := iR.fieldRange
  let e0 : E ≃ₐ[K] E0 := iR.equivFieldRange
  let j : R →ₐ[K] AlgebraicClosure K := R.val
  apply IntermediateField.restrictScalars_injective K
  have hbase : algebraMap E R = (algebraMap E0 R) ∘ e0 := by
    ext x
    rfl
  rw [IntermediateField.restrictScalars_adjoin_of_algEquiv e0 hbase]
  rw [IntermediateField.restrictScalars_top]
  rw [IntermediateField.restrictScalars_adjoin_eq_sup K E0]
  apply IntermediateField.map_injective j
  rw [IntermediateField.map_sup, ← AlgHom.fieldRange_eq_map]
  change
    E0.map j ⊔
        (IntermediateField.adjoin K ({beta} : Set R)).map j =
      j.fieldRange
  have hleft :
      E0.map j = (algebraicClosureEmbedding K E).fieldRange := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨e, he⟩ := hy
      subst y
      exact ⟨e, rfl⟩
    · rintro ⟨e, rfl⟩
      refine ⟨iR e, ?_, ?_⟩
      · exact ⟨e, rfl⟩
      · rfl
  have hright :
      (IntermediateField.adjoin K ({beta} : Set R)).map j =
        K⟮chosenPowerRoot K E n hn a⟯ := by
    rw [IntermediateField.adjoin_map]
    simp only [Set.image_singleton]
    rfl
  rw [hleft, hright]
  rw [show j.fieldRange = R by simp [j]]
  rfl

/-- Adjoining an `n`th root gives relative degree at most `n`; in particular,
the normal simple cubic refinement has relative degree at most three. -/
theorem finiteRootSpan_finrank_over_extension_le
    (n : ℕ) (hn : 0 < n) (a : Eˣ) :
    Module.finrank E (finiteRootSpan K E n hn a) ≤ n := by
  let R := finiteRootSpan K E n hn a
  let beta : R := chosenPowerRootInSpan K E n hn a
  have htop : IntermediateField.adjoin E ({beta} : Set R) = ⊤ := by
    simpa [R, beta] using
      finiteRootSpan_adjoin_chosenPowerRoot_eq_top K E n hn a
  have hbeta : beta ^ n = algebraMap E R (a : E) := by
    apply Subtype.ext
    exact chosenPowerRoot_spec K E n hn a
  let p : Polynomial E := Polynomial.X ^ n - Polynomial.C (a : E)
  have hp : Polynomial.aeval beta p = 0 := by
    simp [p, hbeta]
  have hdvd : minpoly E beta ∣ p := minpoly.dvd E beta hp
  calc
    Module.finrank E R = Module.finrank E (⊤ : IntermediateField E R) :=
      (IntermediateField.finrank_top' (F := E) (E := R)).symm
    _ = Module.finrank E E⟮beta⟯ := by rw [htop]
    _ = (minpoly E beta).natDegree :=
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral beta)
    _ ≤ p.natDegree := Polynomial.natDegree_le_of_dvd hdvd
      (Polynomial.X_pow_sub_C_ne_zero hn (a : E))
    _ = n := Polynomial.natDegree_X_pow_sub_C _

/-- If the Kummer class of `a` is Galois-invariant modulo cubes and the base
contains the cube roots of unity, the simple root span is normal over the
base. -/
theorem finiteRootSpan_normal_of_cube_invariant
    (ζ : K) (hζ : IsPrimitiveRoot ζ 3)
    (a : Eˣ)
    (hinv : ∀ σ : E ≃ₐ[K] E, ∃ b : Eˣ,
      Units.map σ.toMonoidHom a / a = b ^ 3) :
    Normal K (finiteRootSpan K E 3 (by norm_num) a) := by
  let i : E →ₐ[K] AlgebraicClosure K := algebraicClosureEmbedding K E
  let R : IntermediateField K (AlgebraicClosure K) :=
    finiteRootSpan K E 3 (by norm_num) a
  let e : E ≃ₐ[K] i.fieldRange := i.equivFieldRange
  let _ : Normal K i.fieldRange := Normal.of_algEquiv e
  rw [show finiteRootSpan K E 3 (by norm_num) a = R by rfl]
  apply (IntermediateField.normal_iff_forall_map_le').2
  intro σ
  rw [show R = i.fieldRange ⊔ K⟮chosenPowerRoot K E 3 (by norm_num) a⟯ by rfl,
    IntermediateField.map_sup]
  apply sup_le
  · exact (IntermediateField.normal_iff_forall_map_le').1 inferInstance σ |>.trans le_sup_left
  · rw [IntermediateField.map_le_iff_le_comap]
    apply IntermediateField.adjoin_le_iff.2
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    change σ (chosenPowerRoot K E 3 (by norm_num) a) ∈ R
    let τR : i.fieldRange ≃ₐ[K] i.fieldRange := σ.restrictNormal i.fieldRange
    let τ : E ≃ₐ[K] E := (e.trans τR).trans e.symm
    have hτ (x : E) : i (τ x) = σ (i x) := by
      change (e (((e.trans τR).trans e.symm) x) : AlgebraicClosure K) =
        σ (i x)
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, e.apply_symm_apply]
      exact AlgEquiv.restrictNormal_commutes σ i.fieldRange (e x)
    obtain ⟨b, hb⟩ := hinv τ
    let β : AlgebraicClosure K := chosenPowerRoot K E 3 (by norm_num) a
    have hβ : β ^ 3 = i (a : E) := chosenPowerRoot_spec K E 3 (by norm_num) a
    have hτa : i (τ (a : E)) = i ((b : E) ^ 3 * (a : E)) := by
      congr 1
      have hbval := congrArg Units.val hb
      simp only [Units.val_div_eq_div_val, Units.coe_map,
        Units.val_pow_eq_pow_val] at hbval
      field_simp at hbval
      simpa [mul_comm] using hbval
    have hσβ : (σ β) ^ 3 = (i (b : E) * β) ^ 3 := by
      calc
        (σ β) ^ 3 = σ (β ^ 3) := (map_pow σ β 3).symm
        _ = σ (i (a : E)) := congrArg σ hβ
        _ = i (τ (a : E)) := (hτ (a : E)).symm
        _ = i ((b : E) ^ 3 * (a : E)) := hτa
        _ = i (b : E) ^ 3 * i (a : E) := by rw [map_mul, map_pow]
        _ = i (b : E) ^ 3 * β ^ 3 := by rw [hβ]
        _ = (i (b : E) * β) ^ 3 := (mul_pow _ _ 3).symm
    have hβ0 : β ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num : 3 ≠ 0)] at hβ
      exact Units.ne_zero a (i.injective (by simpa using hβ.symm))
    have hib0 : i (b : E) ≠ 0 := by
      intro hb0
      apply Units.ne_zero b
      apply i.injective
      simp at hb0
    let q : AlgebraicClosure K := σ β / (i (b : E) * β)
    have hq : q ^ 3 = 1 := by
      dsimp [q]
      rw [div_pow, hσβ, div_self]
      exact pow_ne_zero 3 (mul_ne_zero hib0 hβ0)
    let ζ' : AlgebraicClosure K := algebraMap K (AlgebraicClosure K) ζ
    have hζ' : IsPrimitiveRoot ζ' 3 :=
      hζ.map_of_injective (algebraMap K (AlgebraicClosure K)).injective
    obtain ⟨j, _hj, hjq⟩ := hζ'.eq_pow_of_pow_eq_one hq
    have hζmem : ζ' ∈ R := R.algebraMap_mem ζ
    have hqmem : q ∈ R := by
      rw [← hjq]
      exact R.toSubalgebra.pow_mem hζmem j
    have hibmem : i (b : E) ∈ R :=
      (le_sup_left : i.fieldRange ≤ R) ⟨b, rfl⟩
    have hβmem : β ∈ R :=
      (le_sup_right : K⟮β⟯ ≤ R)
        (IntermediateField.mem_adjoin_simple_self K β)
    have hprodmem : i (b : E) * β ∈ R := R.mul_mem hibmem hβmem
    have hrecover : σ β = q * (i (b : E) * β) := by
      dsimp [q]
      exact (div_mul_cancel₀ (σ β) (mul_ne_zero hib0 hβ0)).symm
    rw [hrecover]
    exact R.mul_mem hqmem hprodmem

/-- Under the same hypotheses, the simple root span is a finite Galois
extension of the base. -/
theorem finiteRootSpan_isGalois_of_cube_invariant
    (ζ : K) (hζ : IsPrimitiveRoot ζ 3)
    (a : Eˣ)
    (hinv : ∀ σ : E ≃ₐ[K] E, ∃ b : Eˣ,
      Units.map σ.toMonoidHom a / a = b ^ 3) :
    IsGalois K (finiteRootSpan K E 3 (by norm_num) a) := by
  rw [isGalois_iff]
  exact ⟨inferInstance,
    finiteRootSpan_normal_of_cube_invariant K E ζ hζ a hinv⟩

/-- Restriction from the simple Kummer span to the embedded copy of `E`.
This is the small-field analogue of `galoisRestrictionHom` for the normal
closure. -/
noncomputable def finiteRootSpanRestrictionHom
    (ζ : K) (hζ : IsPrimitiveRoot ζ 3)
    (a : Eˣ)
    (hinv : ∀ σ : E ≃ₐ[K] E, ∃ b : Eˣ,
      Units.map σ.toMonoidHom a / a = b ^ 3) :
    Gal(finiteRootSpan K E 3 (by norm_num) a/K) →* Gal(E/K) := by
  let _ : IsGalois K (finiteRootSpan K E 3 (by norm_num) a) :=
    finiteRootSpan_isGalois_of_cube_invariant K E ζ hζ a hinv
  exact AlgEquiv.restrictNormalHom E

/-- The restriction map from the simple normal root span is surjective. -/
theorem finiteRootSpanRestrictionHom_surjective
    (ζ : K) (hζ : IsPrimitiveRoot ζ 3)
    (a : Eˣ)
    (hinv : ∀ σ : E ≃ₐ[K] E, ∃ b : Eˣ,
      Units.map σ.toMonoidHom a / a = b ^ 3) :
    Function.Surjective
      (finiteRootSpanRestrictionHom K E ζ hζ a hinv) := by
  let _ : IsGalois K (finiteRootSpan K E 3 (by norm_num) a) :=
    finiteRootSpan_isGalois_of_cube_invariant K E ζ hζ a hinv
  exact AlgEquiv.restrictNormalHom_surjective
    (F := K) (K₁ := E)
    (E := finiteRootSpan K E 3 (by norm_num) a)

end Submission.Tower.Cohomology
