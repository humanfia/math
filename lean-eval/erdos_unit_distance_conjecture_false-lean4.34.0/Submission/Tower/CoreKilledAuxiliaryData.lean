import Submission.Tower.IndexPCore
import Submission.Tower.AuxiliaryPrimeFamily
import Submission.Tower.FiniteTopologicalRank
import Mathlib.Data.Fintype.EquivFin

/-!
# Auxiliary splitting detectors in the index-three core

Take the fixed field of the finite intersection of all open normal
index-three subgroups.  Rational primes that split completely in this field
have all of their compatible splitting detectors in that intersection.
-/

set_option linter.style.haveILetI false

namespace Submission.Tower

open NumberField

/-- Enumerate the three primes of a cubic base above each of `t` rational
primes, choosing the rational primes so that all detectors lie in the
index-three core. -/
theorem exists_core_killed_auxiliary_data
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (t : ℕ) :
    ∃ (q : Fin t → ℕ)
      (g : Fin (3 * t) → MaxUnramifiedProPGaloisGroup F 3),
      Function.Injective q ∧
      (∀ b, (q b).Prime) ∧
      (∀ b, q b % 4 = 1) ∧
      (∀ b,
        (∀ 𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F),
            𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1) ∧
          ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)).ncard =
            Module.finrank ℚ F) ∧
      (∀ i, g i ∈ indexPCore 3 (MaxUnramifiedProPGaloisGroup F 3)) ∧
      (∀ b (𝔭 : Ideal (𝓞 F)) (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥),
        𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F) →
          ∃ i, g i = splittingDetectorAt F 3 𝔭 hp hne) := by
  classical
  let G := MaxUnramifiedProPGaloisGroup F 3
  let K := maximalUnramifiedProPF F 3
  haveI : IsGalois F K :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F 3
  let hIndexFinite :
      {H : Subgroup G |
        H.Normal ∧ IsOpen (H : Set G) ∧ H.index = 3}.Finite :=
    FiniteTopologicalRank.finite_index_p_open_normal_subgroups F 3
  let _ : Finite (IndexPOpenNormalSubgroup 3 G) := hIndexFinite.to_subtype
  have hcoreOpen : IsOpen (indexPCore 3 G : Set G) :=
    indexPCore_isOpen 3 G
  let C : OpenNormalSubgroup G :=
    { toOpenSubgroup := ⟨indexPCore 3 G, hcoreOpen⟩
      isNormal' := inferInstance }
  let S : IntermediateField F K :=
    IntermediateField.fixedField (C : Subgroup G)
  have hSfinGal : FiniteDimensional F S ∧ IsGalois F S := by
    simpa [S, K, G] using
      (fixedField_openNormal_finiteGalois (k := F) (K := K) C)
  letI : FiniteDimensional F S := hSfinGal.1
  letI : IsGalois F S := hSfinGal.2
  letI : NumberField S := NumberField.of_module_finite F S
  letI : IsScalarTower ℚ F S :=
    IsScalarTower.of_algebraMap_eq' (by ext x; simp)

  obtain ⟨q, hqinj, hqdata⟩ := exists_auxiliary_prime_family S t
  have hqprime : ∀ b, (q b).Prime := fun b => (hqdata b).1
  have hqmod : ∀ b, q b % 4 = 1 := fun b => (hqdata b).2.1
  have hsplitS : ∀ b,
      ∀ 𝔓 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 S),
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
    fun b => (hqdata b).2.2.1
  have hsplitF : ∀ b,
      ∀ 𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F),
        𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1 :=
    fun b => primewise_split_descends_of_tower F S
      (q b) (hqprime b) (hsplitS b)
  have hqsplitF : ∀ b,
      (∀ 𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F),
          𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1) ∧
        ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)).ncard =
          Module.finrank ℚ F := by
    intro b
    exact ⟨hsplitF b,
      splitCompletely_primesOver_ncard_eq_finrank_of_abs_split
        F (q b) (hqprime b) (hsplitF b)⟩

  let I := Σ b : Fin t,
    (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)
  have hfinite : ∀ b : Fin t,
      ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)).Finite := by
    intro b
    apply Set.finite_of_ncard_ne_zero
    rw [(hqsplitF b).2, hcubic]
    decide
  letI : ∀ b : Fin t, Finite
      ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)) :=
    fun b => hfinite b
  letI : Finite I := inferInstance
  have hcardI : Nat.card I = 3 * t := by
    rw [Nat.card_sigma]
    calc
      (∑ b : Fin t, Nat.card
          ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F))) =
          ∑ _b : Fin t, 3 := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Nat.card_coe_set_eq, (hqsplitF b).2, hcubic]
      _ = 3 * t := by simp [Nat.mul_comm]
  let e : Fin (3 * t) ≃ I := (Finite.equivFinOfCardEq hcardI).symm
  let g : Fin (3 * t) → G := fun i =>
    splittingDetectorAt F 3 (e i).2.1 (e i).2.2.1
      (Ideal.ne_bot_of_mem_primesOver
        (by
          exact Ideal.span_singleton_eq_bot.not.mpr (by
            exact_mod_cast (hqprime (e i).1).ne_zero))
        (e i).2.2)

  let Hc : ClosedSubgroup G :=
    { toSubgroup := indexPCore 3 G
      isClosed' := Subgroup.isClosed_of_isOpen _ hcoreOpen }
  have hHcNormal : (Hc : Subgroup G).Normal := by
    change (indexPCore 3 G).Normal
    infer_instance
  letI : (Hc : Subgroup G).Normal := hHcNormal
  have hquotP : IsPGroup 3 (G ⧸ (indexPCore 3 G)) :=
    FiniteTopologicalRank.isPGroup_quotient_of_open_normal
      F 3 (indexPCore 3 G) hcoreOpen
  let eQ : (G ⧸ (indexPCore 3 G)) ≃* (S ≃ₐ[F] S) := by
    simpa [S, Hc, G, K] using
      (InfiniteGalois.normalAutEquivQuotient Hc)
  have hSP : IsPGroup 3 (S ≃ₐ[F] S) :=
    IsPGroup.of_equiv hquotP eQ
  have hfix : S.fixingSubgroup = indexPCore 3 G := by
    simpa [S, Hc, G, K] using
      (InfiniteGalois.fixingSubgroup_fixedField (k := F) (K := K) Hc)
  have hgcore : ∀ i, g i ∈ indexPCore 3 G := by
    intro i
    let x : I := e i
    have hrel : ∀ 𝔓 ∈ x.2.1.primesOver (𝓞 S),
        𝔓.inertiaDeg (𝓞 F) = 1 :=
      relative_inertia_one_of_abs_split F S (q x.1)
        (hsplitF x.1) (hsplitS x.1) x.2.1 x.2.2
    have hres :
        AlgEquiv.restrictNormalHom S
            (splittingDetectorAt F 3 x.2.1 x.2.2.1
              (Ideal.ne_bot_of_mem_primesOver
                (by
                  exact Ideal.span_singleton_eq_bot.not.mpr (by
                    exact_mod_cast (hqprime x.1).ne_zero))
                x.2.2)) = 1 :=
      (splittingDetectorAt_spec F 3 x.2.1 x.2.2.1
        (Ideal.ne_bot_of_mem_primesOver
          (by
            exact Ideal.span_singleton_eq_bot.not.mpr (by
              exact_mod_cast (hqprime x.1).ne_zero))
          x.2.2) S hSP).2 hrel
    change splittingDetectorAt F 3 x.2.1 x.2.2.1 _ ∈ indexPCore 3 G
    rw [← hfix, ← S.restrictNormalHom_ker]
    exact hres
  have hgcover : ∀ b (𝔭 : Ideal (𝓞 F))
      (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥),
      𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F) →
        ∃ i, g i = splittingDetectorAt F 3 𝔭 hp hne := by
    intro b 𝔭 hp hne hmem
    let x : I := ⟨b, ⟨𝔭, hmem⟩⟩
    refine ⟨e.symm x, ?_⟩
    have hx : e (e.symm x) = x := e.apply_symm_apply x
    change splittingDetectorAt F 3 (e (e.symm x)).2.1 _ _ =
      splittingDetectorAt F 3 𝔭 hp hne
    rw [hx]
  exact ⟨q, g, hqinj, hqprime, hqmod, hqsplitF, hgcore, hgcover⟩

end Submission.Tower
