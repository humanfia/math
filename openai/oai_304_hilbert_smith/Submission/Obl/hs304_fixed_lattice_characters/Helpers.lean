import Submission.Lib.HS304CharacterLattice
import Submission.Lib.HS304Characters

namespace Submission.Obl.hs304_fixed_lattice_characters

open Submission.Lib.HS304CharacterLattice

/- Adapted from this same obligation, x0097 commit c54ae49,
Submission/Obl/hs304_fixed_lattice_characters/Helpers.lean.
The coset coordinates and root character are imported from the accepted
HS304Characters library rather than copied. -/

theorem image_fiber {B G : Type*} [AddCommGroup B] [CommGroup G]
    (χ : AddChar B G) (c : G → B)
    (hc : ∀ b g, c (χ b * g) = b + c g) (a i : B) :
    (fun g => χ a * g) '' {g | c g = i} = {g | c g = a + i} := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    change c (χ a * x) = a + i
    rw [hc, hx]
  · intro hg
    obtain ⟨x, rfl⟩ := (Equiv.mulLeft (χ a)).surjective g
    refine ⟨x, ?_, rfl⟩
    change c x = i
    change c (χ a * x) = a + i at hg
    rw [hc] at hg
    exact add_left_cancel hg

/-- Finite additivity computes the total mass of the fibers of any finite
coordinate. No countable additivity is asserted or used. -/
theorem sum_fibers {Γ I A : Type*} [Fintype I] [AddCommGroup A]
    (μ : Set Γ → A) (hμ : IsFinitelyAdditive μ) (c : Γ → I) :
    (∑ i : I, μ {g | c g = i}) = μ Set.univ := by
  classical
  have hfin (s : Finset I) :
      μ (c ⁻¹' (s : Set I)) = ∑ i ∈ s, μ {g | c g = i} := by
    induction s using Finset.induction_on with
    | empty => simpa using hμ.1
    | @insert i s hi ih =>
      have hd : Disjoint {g | c g = i} (c ⁻¹' (s : Set I)) := by
        rw [Set.disjoint_left]
        intro g hg hs
        exact hi (hg ▸ hs)
      have heq : c ⁻¹' ((insert i s : Finset I) : Set I) =
          {g | c g = i} ∪ c ⁻¹' (s : Set I) := by ext g; simp
      rw [heq, hμ.2 _ _ hd, ih, Finset.sum_insert hi]
  simpa using (hfin Finset.univ).symm


end Submission.Obl.hs304_fixed_lattice_characters
