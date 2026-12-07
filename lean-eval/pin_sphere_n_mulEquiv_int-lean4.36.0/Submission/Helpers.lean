import Mathlib

namespace Submission.Helpers

theorem nonemptyMulEquivIntOfInfiniteCyclic
    (G : Type*) [Group G] [Infinite G] [IsCyclic G] :
    Nonempty (G ≃* Multiplicative ℤ) :=
  ⟨intCyclicMulEquiv.symm⟩

theorem nonemptyMulEquivIntOfZPowersHomBijective
    (G : Type*) [Group G] (g : G)
    (hg : Function.Bijective (zpowersHom G g)) :
    Nonempty (G ≃* Multiplicative ℤ) :=
  ⟨(MulEquiv.ofBijective (zpowersHom G g) hg).symm⟩

theorem nonempty_mulEquiv_int_iff_infinite_and_isCyclic
    (G : Type*) [Group G] :
    Nonempty (G ≃* Multiplicative ℤ) ↔ Infinite G ∧ IsCyclic G := by
  constructor
  · rintro ⟨e⟩
    exact ⟨Infinite.of_injective e.symm e.symm.injective,
      e.isCyclic.mpr inferInstance⟩
  · rintro ⟨hInfinite, hCyclic⟩
    letI := hInfinite
    letI := hCyclic
    exact nonemptyMulEquivIntOfInfiniteCyclic G

end Submission.Helpers
