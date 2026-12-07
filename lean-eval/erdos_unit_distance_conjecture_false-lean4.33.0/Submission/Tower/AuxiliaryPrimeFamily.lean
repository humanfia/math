import Submission.Tower.SplitCompletelyPrimes

/-!
Construct a finite family of rational primes which split completely in a
given finite Galois number field and are congruent to one modulo four.  The
proof embeds that field and the fourth cyclotomic field into one algebraic
closure, takes a finite Galois overfield of their compositum, and applies the
Kummer--Dedekind infinitude theorem from `SplitCompletelyPrimes`.
-/

namespace Submission.Tower

open NumberField

set_option linter.style.haveILetI false

/-- Absolute complete splitting in two consecutive number fields forces
relative inertia degree one in the upper field. -/
theorem relative_inertia_one_of_abs_split
    (F M : Type) [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra F M] [IsScalarTower ℚ F M]
    (q : ℕ)
    (hsplitF :
      ∀ 𝔭 ∈ (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 F),
        𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1)
    (hsplitM :
      ∀ 𝔓 ∈ (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 M),
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1) :
    ∀ (𝔭 : Ideal (𝓞 F)),
      𝔭 ∈ (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 F) →
      ∀ 𝔓 ∈ 𝔭.primesOver (𝓞 M), 𝔓.inertiaDeg (𝓞 F) = 1 := by
  intro 𝔭 h𝔭 𝔓 h𝔓
  let p0 : Ideal ℤ := Ideal.span {(q : ℤ)}
  letI : 𝔭.IsPrime := h𝔭.1
  letI : 𝔭.LiesOver p0 := h𝔭.2
  letI : 𝔓.IsPrime := h𝔓.1
  letI : 𝔓.LiesOver 𝔭 := h𝔓.2
  letI : 𝔓.LiesOver p0 := Ideal.LiesOver.trans 𝔓 𝔭 p0
  have h𝔓abs : 𝔓 ∈ p0.primesOver (𝓞 M) := ⟨inferInstance, inferInstance⟩
  have hf𝔭 : 𝔭.inertiaDeg ℤ = 1 := (hsplitF 𝔭 h𝔭).2
  have hf𝔓 : 𝔓.inertiaDeg ℤ = 1 :=
    (hsplitM 𝔓 (by simpa [p0] using h𝔓abs)).2
  rw [Ideal.inertiaDeg_tower
    (R := ℤ) (S := 𝓞 F) (T := 𝓞 M) (q := 𝔭) (r := 𝔓), hf𝔭,
    one_mul] at hf𝔓
  exact hf𝔓

/-- Arbitrarily many distinct rational primes split completely in `M` and are
congruent to one modulo four. -/
theorem exists_auxiliary_prime_family
    (M : Type) [Field M] [NumberField M]
    (t : ℕ) :
    ∃ q : Fin t → ℕ,
      Function.Injective q ∧
      ∀ b,
        (q b).Prime ∧ q b % 4 = 1 ∧
          ((∀ 𝔓 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 M),
              𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1) ∧
            ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 M)).ncard =
              Module.finrank ℚ M) := by
  classical
  let A := AlgebraicClosure ℚ
  letI : IsAlgClosure ℚ A := AlgebraicClosure.instIsAlgClosure ℚ
  let iM : M →ₐ[ℚ] A := IsAlgClosed.lift
  let KM : IntermediateField ℚ A := iM.fieldRange
  letI : FiniteDimensional ℚ KM :=
    LinearEquiv.finiteDimensional iM.equivFieldRange.toLinearEquiv
  letI : NumberField KM :=
    { to_charZero := inferInstance
      to_finiteDimensional := inferInstance }

  let C := CyclotomicField 4 ℚ
  letI : Algebra ℚ C := by
    dsimp [C]
    exact CyclotomicField.algebra 4 ℚ
  letI : IsCyclotomicExtension ({4} : Set ℕ) ℚ C := by infer_instance
  let iC : C →ₐ[ℚ] A := IsAlgClosed.lift
  let KC : IntermediateField ℚ A := iC.fieldRange
  letI : FiniteDimensional ℚ KC :=
    LinearEquiv.finiteDimensional iC.equivFieldRange.toLinearEquiv
  letI : NumberField KC :=
    { to_charZero := inferInstance
      to_finiteDimensional := inferInstance }

  obtain ⟨L, hML, hCL⟩ :=
    finiteGaloisIntermediateField_contains_two_subfields KM KC
  letI : IsGalois ℚ L := L.isGalois
  letI : NumberField L :=
    { to_charZero := inferInstance
      to_finiteDimensional := inferInstance }
  letI : Algebra KM L := (IntermediateField.inclusion hML).toAlgebra
  letI : IsScalarTower ℚ KM L := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra KC L := (IntermediateField.inclusion hCL).toAlgebra
  letI : IsScalarTower ℚ KC L := IsScalarTower.of_algebraMap_eq' rfl

  let P : ℕ → Prop := fun q =>
    q.Prime ∧
      ∀ 𝔓 ∈ (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 L),
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1
  have hP : {q : ℕ | P q}.Infinite := by
    simpa [P] using
      (splitCompletely_primes_infinite_via_kummerDedekind (L := L))
  obtain ⟨q, hq_inj, hqP, _⟩ :=
    exists_injective_fin_away_of_infinite_pred P hP t ∅
  refine ⟨q, hq_inj, ?_⟩
  intro b
  rcases hqP b with ⟨hqprime, hsplitL⟩
  have hsplitKM :
      ∀ 𝔓 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 KM),
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
    primewise_split_descends_of_tower KM L (q b) hqprime hsplitL
  have hsplitM :
      ∀ 𝔓 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 M),
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
    primewise_split_transport_of_algEquiv M KM iM.equivFieldRange
      (q b) hqprime hsplitKM
  have hsplitKC :
      ∀ 𝔓 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 KC),
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
    primewise_split_descends_of_tower KC L (q b) hqprime hsplitL
  have hsplitC :
      ∀ 𝔓 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 C),
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
    primewise_split_transport_of_algEquiv C KC iC.equivFieldRange
      (q b) hqprime hsplitKC
  have hmod : q b % 4 = 1 :=
    primewise_split_in_cyclotomic4_implies_mod4 C (q b) hqprime hsplitC
  have hncard :=
    splitCompletely_primesOver_ncard_eq_finrank_of_abs_split M (q b) hqprime hsplitM
  exact ⟨hqprime, hmod, hsplitM, hncard⟩

end Submission.Tower
