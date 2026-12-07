import Submission.Tower.KilledAuxiliaryData
import Submission.Tower.KernelRetainedRank
import Submission.Tower.GolodShafarevichQuotient

/-!
All group-theoretic and prime-selection steps of the fixed construction,
parameterized only by the remaining Shafarevich relation bound.
-/

namespace Submission.Tower

open NumberField

set_option linter.style.haveILetI false

theorem exists_infinite_auxiliary_quotient_of_absolute_relation_bound
    (F : Type) [Field F] [NumberField F]
    (M : Type) [Field M] [NumberField M] [Algebra F M]
    [IsGalois F M] [FiniteDimensional F M] [IsGalois ℚ M]
    (b k t : ℕ)
    (hcubic : Module.finrank ℚ F = 3)
    (hunr : IsEverywhereUnramified F M)
    (hp : IsPGroup 3 (M ≃ₐ[F] M))
    (helem : Nonempty
      ((M ≃ₐ[F] M) ≃* Multiplicative (Fin k → ZMod 3)))
    (hkpos : 0 < k)
    (hG2 : H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3))
    (hrel : relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤ b)
    (hnumeric :
      4 * (b + 3 * t) ≤ k ^ 2) :
    ∃ (q : Fin t → ℕ)
      (Q : ProPQuotient 3 (MaxUnramifiedProPGaloisGroup F 3)),
      Function.Injective q ∧
      (∀ b, (q b).Prime) ∧
      (∀ b, q b % 4 = 1) ∧
      (∀ b,
        (∀ 𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F),
            𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1) ∧
          ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)).ncard =
            Module.finrank ℚ F) ∧
      Infinite Q.Q ∧
      (∀ b (𝔭 : Ideal (𝓞 F)) (h𝔭 : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥),
        𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F) →
          Q.map (splittingDetectorAt F 3 𝔭 h𝔭 hne) = 1) := by
  classical
  let G := MaxUnramifiedProPGaloisGroup F 3
  let hG : IsFinitelyGeneratedProPGroup 3 G :=
    FiniteTopologicalRank.hyp_FiniteTopologicalRank_proved F 3
  let E : EmbeddedElementaryExtension F 3 k :=
    Classical.choice
      (exists_embeddedElementaryExtension F 3 k M hunr hp helem)
  obtain ⟨q, g, hqinj, hqprime, hqmod, hqsplitF, hgkill, hgcover⟩ :=
    exists_killed_auxiliary_data F hcubic t k E

  letI : IsGalois F (maximalUnramifiedProPF F 3) :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F 3
  letI : TopologicalSpace (E.N ≃ₐ[F] E.N) := krullTopology F E.N
  letI : DiscreteTopology (E.N ≃ₐ[F] E.N) :=
    krullTopology_discreteTopology_of_finiteDimensional F E.N
  have hψcont : Continuous E.quotientMap := by
    simpa [EmbeddedElementaryExtension.quotientMap] using
      (InfiniteGalois.restrictNormalHom_continuous
        (k := F) (K := maximalUnramifiedProPF F 3) E.N)
  let a : (E.N ≃ₐ[F] E.N) ≃*
      Multiplicative (Fin k → ZMod 3) := Classical.choice E.elementary
  let φ : G →* Multiplicative (Fin k → ZMod 3) :=
    a.toMonoidHom.comp E.quotientMap
  have hφsurj : Function.Surjective φ :=
    a.surjective.comp E.quotientMap_surjective
  have hφcont : Continuous φ := by
    have ha : Continuous
        (a : (E.N ≃ₐ[F] E.N) → Multiplicative (Fin k → ZMod 3)) :=
      continuous_of_discreteTopology
    exact ha.comp hψcont
  have hφkill : ∀ i, φ (g i) = 1 := by
    intro i
    simp [φ, hgkill i]
  have hgen : k ≤ generatorRank (G ⧸ closedNormalClosureRange g) :=
    generatorRank_closedNormalClosure_ge_of_elementary_quotient
      G 3 hG g φ hφsurj hφcont hφkill
  letI : Nontrivial (G ⧸ closedNormalClosureRange g) :=
    nontrivial_closedNormalClosure_of_elementary_quotient
      G 3 g hkpos φ hφsurj hφcont hφkill
  have hinfinite : Infinite (G ⧸ closedNormalClosureRange g) :=
    infinite_closedNormalClosure_quotient_of_absolute_relation_bound
      G hG hG2 g b k hrel hgen
      (by simpa [Nat.add_assoc] using hnumeric)
  let Q : ProPQuotient 3 G := proPQuotientOfElements G 3 hG g
  have hQInfinite : Infinite Q.Q := by
    simpa [Q, G, proPQuotientOfElements] using hinfinite
  have hQKilled : ∀ b (𝔭 : Ideal (𝓞 F))
      (h𝔭 : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥),
      𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F) →
        Q.map (splittingDetectorAt F 3 𝔭 h𝔭 hne) = 1 := by
    intro b 𝔭 h𝔭 hne hmem
    obtain ⟨i, hi⟩ := hgcover b 𝔭 h𝔭 hne hmem
    rw [← hi]
    simp [Q, G, proPQuotientOfElements_map_generator G 3 hG g i]
  exact ⟨q, Q, hqinj, hqprime, hqmod, hqsplitF,
    hQInfinite, hQKilled⟩

/-- Backwards-compatible specialization to the original class-number
relation bound. -/
theorem exists_infinite_auxiliary_quotient_of_relation_bound
    (F : Type) [Field F] [NumberField F]
    (M : Type) [Field M] [NumberField M] [Algebra F M]
    [IsGalois F M] [FiniteDimensional F M] [IsGalois ℚ M]
    (k t : ℕ)
    (hcubic : Module.finrank ℚ F = 3)
    (hunr : IsEverywhereUnramified F M)
    (hp : IsPGroup 3 (M ≃ₐ[F] M))
    (helem : Nonempty
      ((M ≃ₐ[F] M) ≃* Multiplicative (Fin k → ZMod 3)))
    (hkpos : 0 < k)
    (hG2 : H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3))
    (hrel : relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤
      Nat.clog 3 (NumberField.classNumber F) + 2)
    (hnumeric :
      4 * (Nat.clog 3 (NumberField.classNumber F) + 2 + 3 * t) ≤
        k ^ 2) :
    ∃ (q : Fin t → ℕ)
      (Q : ProPQuotient 3 (MaxUnramifiedProPGaloisGroup F 3)),
      Function.Injective q ∧
      (∀ b, (q b).Prime) ∧
      (∀ b, q b % 4 = 1) ∧
      (∀ b,
        (∀ 𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F),
            𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1) ∧
          ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)).ncard =
            Module.finrank ℚ F) ∧
      Infinite Q.Q ∧
      (∀ b (𝔭 : Ideal (𝓞 F)) (h𝔭 : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥),
        𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F) →
          Q.map (splittingDetectorAt F 3 𝔭 h𝔭 hne) = 1) := by
  exact exists_infinite_auxiliary_quotient_of_absolute_relation_bound
    F M (Nat.clog 3 (NumberField.classNumber F) + 2) k t hcubic hunr hp
      helem hkpos hG2 hrel hnumeric

end Submission.Tower
