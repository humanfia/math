import Submission.RepeatedLargeOrbit
import Submission.SquarefreeLargePrime
import Submission.PrimeSelection
import Submission.ThreeRootReality
import Submission.TwoPowerReality

namespace Submission.ConductorLargeOrbit

open NumberField

set_option maxHeartbeats 800000

universe u

def HouseConclusion {K : Type*} [Field K] [NumberField K] (x : K) : Prop :=
  house x = (Real.sqrt 7 + Real.sqrt 3) / 2 ∨
    house x = Real.sqrt 5 ∨
    house x = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
    house x = (1 + Real.sqrt 5) / Real.sqrt 2 ∨
    house x = (1 + Real.sqrt 13) / 2

def SmallOddSquarefreeStep
    {K : Type u} [Field K] [NumberField K] [Algebra ℚ K]
    [DecidableEq K] : Prop :=
  ∀ (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K],
    Odd p → p ≠ 3 → p < 11 → p.Coprime m →
    (∀ q : ℕ, q.Prime → Odd q → q ∣ m → q < p) →
    (∀ q : ℕ, q.Prime → Odd q → ¬q ^ 2 ∣ m) →
    ∀ {β : K} (f : Polynomial ℤ),
      (∑ r ∈ Finset.range p,
          IsCyclotomicExtension.zeta (p * m) ℚ K ^ r *
            (CyclotomicRepresentation.residuePart p r f).eval₂ (algebraMap ℤ K)
              (IsCyclotomicExtension.zeta (p * m) ℚ K ^ p) = β) →
      IsIntegral ℤ β → β ≠ 0 →
      β ∈ NumberField.maximalRealSubfield K →
      (2 < house β ∧ house β < (76 : ℝ) / 33) →
      ∀ (ι : K →+* ℂ),
        (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
            ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10 →
        ∀ (g a b c : K ≃ₐ[ℚ] K),
          g β ≠ β → a β ≠ β → a β ≠ g β →
          b β ≠ β → b β ≠ g β → b β ≠ a β →
          c β ≠ β → c β ≠ g β → c β ≠ a β → c β ≠ b β →
          β ∈ Cassels.lowerCyclotomicField (K := K) p m ∨
            house β ≤ 2 ∨
            house β = 1 + 2 * Real.cos (2 * Real.pi / 7)

theorem conclusion_of_small_odd_squarefree_step
    (hsmall : ∀ {K : Type u} [Field K] [NumberField K] [Algebra ℚ K]
      [DecidableEq K], SmallOddSquarefreeStep (K := K))
    (n : ℕ) :
    ∀ {K : Type u} [Field K] [NumberField K] [Algebra ℚ K]
      [NeZero n] [IsCyclotomicExtension {n} ℚ K] {β : K},
      IsIntegral ℤ β →
      β ∈ NumberField.maximalRealSubfield K →
      (2 < house β ∧ house β < (76 : ℝ) / 33) →
      (ι : K →+* ℂ) →
      (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
          ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < (39 : ℝ) / 10 →
      ∀ (g a b c : K ≃ₐ[ℚ] K),
        g β ≠ β → a β ≠ β → a β ≠ g β →
        b β ≠ β → b β ≠ g β → b β ≠ a β →
        c β ≠ β → c β ≠ g β → c β ≠ a β → c β ≠ b β →
        HouseConclusion β := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro K _ _ _ _ _ β hβ_int hβ_real hβ_bounds ι hM
        g a b c hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne
          hc_ne hcg_ne hca_ne hcb_ne
      classical
      letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
      have hβ_ne : β ≠ 0 := by
        intro hzero
        subst β
        exact hg_ne (map_zero g)
      rcases PrimeSelection.refined_conductor_cases n (NeZero.ne n) with
          htwo | hthree | hodd
      · obtain ⟨k, rfl⟩ := htwo
        apply TwoPowerReality.conclusion_of_two_power_conductor
          k hβ_int hβ_real hβ_bounds ι
        linarith
      · obtain ⟨k, rfl⟩ := hthree
        apply ThreeRootReality.conclusion_of_three_two_power_conductor
          k hβ_int hβ_real hβ_bounds ι
        linarith
      · obtain ⟨p, m, hp, hpodd, rfl, hp_use⟩ := hodd
        letI : NeZero p := ⟨hp.ne_zero⟩
        letI : Fact p.Prime := ⟨hp⟩
        have hm_ne : m ≠ 0 := by
          intro hm
          subst m
          exact (NeZero.ne (p * 0)) (by simp)
        letI : NeZero m := ⟨hm_ne⟩
        have hm_lt : m < p * m := by
          simpa using (Nat.mul_lt_mul_right (NeZero.pos m)).2 hp.one_lt
        obtain ⟨f, -, hdecomp⟩ :=
          CyclotomicRepresentation.exists_int_polynomial_residue_decomposition
            (p * m) hβ_int
        have hβ_decomp := hdecomp p hp.pos
        let F := Cassels.lowerCyclotomicField (K := K) p m
        letI : IsCyclotomicExtension {m} ℚ F :=
          Cassels.lowerCyclotomicField_isCyclotomic p m
        letI : IsGalois ℚ F := IsCyclotomicExtension.isGalois {m} ℚ F
        have hp_three : 3 ≤ p := by
          have hp_two := hp.two_le
          rcases hpodd with ⟨q, hq⟩
          omega
        have hMfour :
            (Fintype.card (K ≃ₐ[ℚ] K) : ℝ)⁻¹ *
                ∑ u : K ≃ₐ[ℚ] K, ‖ι (u β)‖ ^ 2 < 4 := by
          linarith
        have hstep :
            β ∈ F ∨ house β ≤ 2 ∨
              house β = 1 + 2 * Real.cos (2 * Real.pi / 7) := by
          rcases hp_use with hpm | ⟨hp_ne_three, hcop, hlower, hsquarefree⟩
          · exact RepeatedLargeOrbit.repeated_odd_prime_step
              p m hp_three hpm f hβ_decomp hβ_int hβ_ne hβ_real
                hβ_bounds ι hMfour
          · by_cases hp_large : 11 ≤ p
            · exact SquarefreeLargeOrbit.squarefree_large_prime_step
                p m hp_large hcop f hβ_decomp hβ_int hβ_ne hβ_real
                  hβ_bounds ι hM g a b c hg_ne ha_ne hag_ne
                    hb_ne hbg_ne hba_ne hc_ne hcg_ne hca_ne hcb_ne
            · exact hsmall (K := K) p m hpodd hp_ne_three (by omega) hcop
                hlower hsquarefree (β := β) f hβ_decomp hβ_int hβ_ne
                  hβ_real hβ_bounds ι hM g a b c hg_ne ha_ne hag_ne
                    hb_ne hbg_ne hba_ne hc_ne hcg_ne hca_ne hcb_ne
        rcases hstep with hβ_lower | hβ_small | hcos
        · let γ : F := ⟨β, hβ_lower⟩
          have hγ_coe : algebraMap F K γ = β := rfl
          have hγ_int : IsIntegral ℤ γ :=
            Cassels.isIntegral_intermediateField_of_isIntegral_val F γ hβ_int
          have hγ_real : γ ∈ NumberField.maximalRealSubfield F := by
            rw [NumberField.mem_maximalRealSubfield_iff]
            intro σ
            let τ : K →+* ℂ := NumberField.ComplexEmbedding.lift K σ
            have hτ := (NumberField.mem_maximalRealSubfield_iff β).mp hβ_real τ
            have hτγ : τ (algebraMap F K γ) = σ γ :=
              NumberField.ComplexEmbedding.lift_algebraMap_apply K σ γ
            rw [← hγ_coe, hτγ] at hτ
            exact hτ
          have hhouse : house γ = house β := by
            rw [← hγ_coe, SmallHouse.house_algebraMap_eq]
          have hγ_bounds : 2 < house γ ∧ house γ < (76 : ℝ) / 33 := by
            rwa [hhouse]
          let ιF : F →+* ℂ := ι.comp (algebraMap F K)
          have hγM :
              (Fintype.card (F ≃ₐ[ℚ] F) : ℝ)⁻¹ *
                  ∑ u : F ≃ₐ[ℚ] F, ‖ιF (u γ)‖ ^ 2 < (39 : ℝ) / 10 := by
            rw [← Cassels.absolute_moment_algebraMap_eq (p * m) m F γ ι,
              hγ_coe]
            exact hM
          let gF : F ≃ₐ[ℚ] F := g.restrictNormal F
          let aF : F ≃ₐ[ℚ] F := a.restrictNormal F
          let bF : F ≃ₐ[ℚ] F := b.restrictNormal F
          let cF : F ≃ₐ[ℚ] F := c.restrictNormal F
          have hcomm (u : K ≃ₐ[ℚ] K) :
              algebraMap F K ((u.restrictNormal F) γ) = u β := by
            rw [AlgEquiv.restrictNormal_commutes, hγ_coe]
          have hne_of_map_ne (u v : K ≃ₐ[ℚ] K) (huv : u β ≠ v β) :
              u.restrictNormal F γ ≠ v.restrictNormal F γ := by
            intro huvF
            apply huv
            rw [← hcomm u, ← hcomm v, huvF]
          have hne_one (u : K ≃ₐ[ℚ] K) (hu : u β ≠ β) :
              u.restrictNormal F γ ≠ γ := by
            intro huF
            apply hu
            rw [← hcomm u, ← hγ_coe, huF]
          have hrec := ih m hm_lt hγ_int hγ_real hγ_bounds ιF hγM
            gF aF bF cF
            (hne_one g hg_ne) (hne_one a ha_ne) (hne_of_map_ne a g hag_ne)
            (hne_one b hb_ne) (hne_of_map_ne b g hbg_ne)
            (hne_of_map_ne b a hba_ne) (hne_one c hc_ne)
            (hne_of_map_ne c g hcg_ne) (hne_of_map_ne c a hca_ne)
            (hne_of_map_ne c b hcb_ne)
          rcases hrec with hfirst | hfive | hcosine | hfourth | hthirteen
          · exact Or.inl (hhouse.symm.trans hfirst)
          · exact Or.inr (Or.inl (hhouse.symm.trans hfive))
          · exact Or.inr (Or.inr (Or.inl (hhouse.symm.trans hcosine)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              (hhouse.symm.trans hfourth))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              (hhouse.symm.trans hthirteen))))
        · exact (not_le_of_gt hβ_bounds.1 hβ_small).elim
        · exact Or.inr (Or.inr (Or.inl hcos))

end Submission.ConductorLargeOrbit
