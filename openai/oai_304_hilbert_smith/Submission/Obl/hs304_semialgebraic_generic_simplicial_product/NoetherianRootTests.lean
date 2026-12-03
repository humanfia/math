import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.PrimeRootStrata

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

/-- A polynomial is either identically zero in its vertical variable, or its
real roots form one complete ordered family of continuous sections. -/
def PolynomialDelineableOn {ι : Type} (P : Polynomial (MvPolynomial ι ℝ))
    (T : Set (ι → ℝ)) : Prop :=
  (∀ (x : T) (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval x.val) t P = 0) ∨
    ∃ (n : ℕ) (g : Fin n → C(T, ℝ)),
      (∀ x : T, StrictMono (fun i => g i x)) ∧
      ∀ (x : T) (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval x.val) t P = 0 ↔
        ∃ i, g i x = t

/-- Finitely many coefficient-polynomial zero tests control the real roots
on every preconnected subset of the given parameter set. This includes every
lower discriminant stratum. The proof uses Noetherian induction on vanishing
ideals: prime coordinate domains have a simple replacement off one proper
zero locus; nonprime ideals split into two strictly smaller zero subsets. -/
theorem exists_finite_polynomial_root_tests_on
    {ι : Type} [Fintype ι] (P : Polynomial (MvPolynomial ι ℝ))
    (S : Set (ι → ℝ)) :
    ∃ H : Finset (MvPolynomial ι ℝ),
      ∀ T : Set (ι → ℝ), T ⊆ S → IsPreconnected T →
        (∀ p ∈ H, (∀ x ∈ T, MvPolynomial.eval x p = 0) ∨
          (∀ x ∈ T, MvPolynomial.eval x p ≠ 0)) → PolynomialDelineableOn P T := by
  classical
  suffices h : ∀ I : Ideal (MvPolynomial ι ℝ),
      ∀ S : Set (ι → ℝ), MvPolynomial.vanishingIdeal ℝ S = I →
        ∃ H : Finset (MvPolynomial ι ℝ),
          ∀ T : Set (ι → ℝ), T ⊆ S → IsPreconnected T →
            (∀ p ∈ H, (∀ x ∈ T, MvPolynomial.eval x p = 0) ∨
              (∀ x ∈ T, MvPolynomial.eval x p ≠ 0)) → PolynomialDelineableOn P T by
    exact h _ S rfl
  intro I
  induction I using
      (wellFounded_gt : WellFounded
        ((· > ·) : Ideal (MvPolynomial ι ℝ) → Ideal (MvPolynomial ι ℝ) → Prop)).induction with
  | h I ih =>
    intro S hI
    by_cases hS : S.Nonempty
    · by_cases hprime : (MvPolynomial.vanishingIdeal ℝ S).IsPrime
      · rcases polynomial_replacement_on_prime_vanishing P S hS hprime with hzero |
          ⟨Q, E, hE, hspec⟩
        · refine ⟨∅, ?_⟩
          intro T hTS _ _
          exact Or.inl (fun x t => hzero ⟨x.val, hTS x.property⟩ t)
        · let B := {x ∈ S | MvPolynomial.eval x E = 0}
          have hEB : E ∈ MvPolynomial.vanishingIdeal ℝ B :=
            fun x hx => hx.2
          have hlt : I < MvPolynomial.vanishingIdeal ℝ B := by
            rw [← hI]
            exact lt_iff_le_not_ge.mpr
              ⟨MvPolynomial.vanishingIdeal_anti_mono (fun x hx => hx.1),
                fun h => hE (h hEB)⟩
          obtain ⟨H, hH⟩ := ih _ hlt B rfl
          refine ⟨insert E H, ?_⟩
          intro T hTS hT hstatus
          rcases hstatus E (Finset.mem_insert_self _ _) with hEz | hEn
          · exact hH T (fun x hx => ⟨hTS hx, hEz x hx⟩) hT
              (fun p hp => hstatus p (Finset.mem_insert_of_mem hp))
          · let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hT
            have hlead (x : T) : MvPolynomial.eval x.val Q.leadingCoeff ≠ 0 :=
              (hspec ⟨x.val, hTS x.property⟩ (hEn x.val x.property)).1
            obtain ⟨n, g, hg, hroot⟩ := exists_global_ordered_sheets_of_local
              (fun x : T => {t : ℝ | Polynomial.eval₂ (MvPolynomial.eval x.val) t Q = 0})
              (fun x => exists_ordered_polynomial_root_sheets Q
                (Subtype.val : T → (ι → ℝ)) continuous_subtype_val hlead x
                (hspec ⟨x.val, hTS x.property⟩ (hEn x.val x.property)).2.2)
            refine Or.inr ⟨n, g, hg, ?_⟩
            intro x t
            exact ((hspec ⟨x.val, hTS x.property⟩ (hEn x.val x.property)).2.1 t).trans
              (hroot x t)
      · rcases Ideal.not_isPrime_iff.mp hprime with htop | ⟨f, hf, g, hg, hfg⟩
        · obtain ⟨x, hx⟩ := hS
          have hone : (1 : MvPolynomial ι ℝ) ∈ MvPolynomial.vanishingIdeal ℝ S := by
            rw [htop]
            trivial
          have hz := hone x hx
          simp at hz
        · let A := {x ∈ S | MvPolynomial.eval x f = 0}
          let B := {x ∈ S | MvPolynomial.eval x g = 0}
          have hfA : f ∈ MvPolynomial.vanishingIdeal ℝ A := fun x hx => hx.2
          have hgB : g ∈ MvPolynomial.vanishingIdeal ℝ B := fun x hx => hx.2
          have hltA : I < MvPolynomial.vanishingIdeal ℝ A := by
            rw [← hI]
            exact lt_iff_le_not_ge.mpr
              ⟨MvPolynomial.vanishingIdeal_anti_mono (fun x hx => hx.1),
                fun h => hf (h hfA)⟩
          have hltB : I < MvPolynomial.vanishingIdeal ℝ B := by
            rw [← hI]
            exact lt_iff_le_not_ge.mpr
              ⟨MvPolynomial.vanishingIdeal_anti_mono (fun x hx => hx.1),
                fun h => hg (h hgB)⟩
          obtain ⟨Hf, hHf⟩ := ih _ hltA A rfl
          obtain ⟨Hg, hHg⟩ := ih _ hltB B rfl
          refine ⟨insert f (Hf ∪ Hg), ?_⟩
          intro T hTS hT hstatus
          rcases hstatus f (Finset.mem_insert_self _ _) with hfz | hfn
          · exact hHf T (fun x hx => ⟨hTS hx, hfz x hx⟩) hT
              (fun p hp => hstatus p
                (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)))
          · have hgzero (x : ι → ℝ) (hx : x ∈ T) : MvPolynomial.eval x g = 0 := by
              have hz : MvPolynomial.eval x (f * g) = 0 := hfg x (hTS hx)
              rw [map_mul] at hz
              exact (mul_eq_zero.mp hz).resolve_left (hfn x hx)
            exact hHg T (fun x hx => ⟨hTS hx, hgzero x hx⟩) hT
              (fun p hp => hstatus p
                (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp)))
    · refine ⟨∅, ?_⟩
      intro T hTS _ _
      exact Or.inl (fun x _ => (hS ⟨x.val, hTS x.property⟩).elim)

/-- The projection tests can be chosen once for the entire parameter space. -/
theorem exists_finite_polynomial_root_tests
    {ι : Type} [Fintype ι] (P : Polynomial (MvPolynomial ι ℝ)) :
    ∃ H : Finset (MvPolynomial ι ℝ),
      ∀ T : Set (ι → ℝ), IsPreconnected T →
        (∀ p ∈ H, (∀ x ∈ T, MvPolynomial.eval x p = 0) ∨
          (∀ x ∈ T, MvPolynomial.eval x p ≠ 0)) → PolynomialDelineableOn P T := by
  obtain ⟨H, hH⟩ := exists_finite_polynomial_root_tests_on P Set.univ
  exact ⟨H, fun T hT => hH T (Set.subset_univ _) hT⟩

end
end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
