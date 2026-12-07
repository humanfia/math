import Mathlib
import Submission.Obl.hs304_first_nonzero_hurewicz

namespace Submission.Obl.hs304_cw_first_postnikov_stage

/-- A finite initial vanishing range at one basepoint of a simply connected
space holds at every basepoint. Induction allows the first Hurewicz theorem
to compare each next group with the same singular homology group. -/
theorem lower_vanishing_at_every_point (B : TopCat.{0}) [SimplyConnectedSpace B]
    (b : B) (r : ℕ)
    (hb : ∀ i : ℕ, i < r → Subsingleton (HomotopyGroup.Pi (i + 2) B b)) :
    ∀ (w : B) (i : ℕ), i < r → Subsingleton (HomotopyGroup.Pi (i + 2) B w) := by
  have hall : ∀ i : ℕ, i < r → ∀ w : B,
      Subsingleton (HomotopyGroup.Pi (i + 2) B w) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hconn : ∀ (w : B) (m : ℕ), 0 < m → m < i + 2 →
          Subsingleton (HomotopyGroup.Pi m B w) := by
        intro w m hm hmi
        by_cases hmone : m = 1
        · subst m
          exact (HomotopyGroup.pi1EquivFundamentalGroup (X := B) (x := w)).injective.subsingleton
        · have hdegree : m - 2 + 2 = m := by omega
          simpa only [hdegree] using ih (m - 2) (by omega) (by omega) w
      obtain ⟨eb⟩ := Submission.hs304_first_nonzero_hurewicz i B inferInstance hconn b
      let : Subsingleton (HomotopyGroup.Pi (i + 2) B b) := hb i hi
      let : Subsingleton (Multiplicative
          (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
            (ModuleCat.{0} ℤ) (i + 2)).obj (ModuleCat.of ℤ ℤ)).obj B)) :=
        eb.symm.injective.subsingleton
      intro w
      obtain ⟨ew⟩ := Submission.hs304_first_nonzero_hurewicz i B inferInstance hconn w
      exact ew.injective.subsingleton
  exact fun w i hi => hall i hi w

end Submission.Obl.hs304_cw_first_postnikov_stage
