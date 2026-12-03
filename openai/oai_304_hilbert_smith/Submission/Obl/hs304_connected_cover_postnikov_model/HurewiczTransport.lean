import Mathlib
import Submission.Obl.hs304_first_nonzero_hurewicz

namespace Submission.Obl.hs304_connected_cover_postnikov_model

/-- The integral singular homology module used by the frozen statement. -/
noncomputable abbrev IntegralHomology (X : TopCat.{0}) (q : ℕ) :=
  (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
    (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj X)

private theorem pi_one_subsingleton (X : TopCat.{0}) [SimplyConnectedSpace X] (x : X) :
    Subsingleton (HomotopyGroup.Pi 1 X x) := by
  let e := HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)
  exact ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩

private theorem vanishing_below (X : TopCat.{0}) [SimplyConnectedSpace X] (n : ℕ)
    (h : ∀ (w : X) (i : ℕ), i < n → Subsingleton (HomotopyGroup.Pi (i + 2) X w)) :
    ∀ (w : X) (m : ℕ), 0 < m → m < n + 2 → Subsingleton (HomotopyGroup.Pi m X w) := by
  intro w m hm hmn
  by_cases hmone : m = 1
  · subst m
    exact pi_one_subsingleton X w
  · have hdegree : m - 2 + 2 = m := by omega
    simpa only [hdegree] using h w (m - 2) (by omega)

/-- In simply connected spaces, the first Hurewicz theorem transfers a lower
vanishing range across abstract positive integral homology isomorphisms. -/
theorem lower_vanishing_of_homology_comparison
    (X Z : TopCat.{0}) [SimplyConnectedSpace X] [SimplyConnectedSpace Z]
    (x : X) (r : ℕ)
    (hX : ∀ (w : X) (i : ℕ), i < r → Subsingleton (HomotopyGroup.Pi (i + 2) X w))
    (hhom : ∀ q : ℕ, 0 < q → Nonempty (IntegralHomology Z q ≃ₗ[ℤ] IntegralHomology X q)) :
    ∀ (w : Z) (i : ℕ), i < r → Subsingleton (HomotopyGroup.Pi (i + 2) Z w) := by
  have h : ∀ i : ℕ, i < r → ∀ w : Z, Subsingleton (HomotopyGroup.Pi (i + 2) Z w) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hconnX := vanishing_below X i (fun w j hj => hX w j (by omega))
      obtain ⟨eX⟩ := Submission.hs304_first_nonzero_hurewicz i X inferInstance hconnX x
      let : Subsingleton (HomotopyGroup.Pi (i + 2) X x) := hX x i hi
      let : Subsingleton (IntegralHomology X (i + 2)) :=
        ⟨fun a b => eX.symm.injective (Subsingleton.elim _ _)⟩
      obtain ⟨eH⟩ := hhom (i + 2) (by omega)
      let : Subsingleton (IntegralHomology Z (i + 2)) :=
        ⟨fun a b => eH.injective (Subsingleton.elim _ _)⟩
      have hconnZ := vanishing_below Z i
        (fun w j hj => ih j hj (by omega) w)
      intro w
      obtain ⟨eZ⟩ := Submission.hs304_first_nonzero_hurewicz i Z inferInstance hconnZ w
      exact ⟨fun a b => eZ.injective (Subsingleton.elim _ _)⟩
  exact fun w i hi => h i hi w

/-- Degree-zero integral homology of a path connected space is a finite module. -/
theorem integralHomology_zero_finite (Z : TopCat.{0}) [PathConnectedSpace Z] :
    Module.Finite ℤ (IntegralHomology Z 0) := by
  let e := CategoryTheory.Iso.toLinearEquiv
    (CategoryTheory.asIso (TopCat.singularHomology₀ε Z (ModuleCat.of ℤ ℤ)))
  exact Module.Finite.equiv e.symm

end Submission.Obl.hs304_connected_cover_postnikov_model
