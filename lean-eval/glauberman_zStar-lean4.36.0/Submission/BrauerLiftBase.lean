import Mathlib

namespace Submission

abbrev BrauerField : Type := AlgebraicClosure (ZMod 2)

namespace BrauerField

noncomputable instance instField : Field BrauerField := inferInstance

noncomputable instance instIsAlgClosed : IsAlgClosed BrauerField := inferInstance

noncomputable instance instCharP : CharP BrauerField 2 := inferInstance

end BrauerField

def oddTorsionUnits (K : Type*) [Field K] : Subgroup Kˣ where
  carrier := {ζ | Odd (orderOf ζ)}
  one_mem' := by simp
  mul_mem' := by
    intro ζ η hζ hη
    apply Odd.of_dvd_nat (hζ.mul hη)
    exact (Commute.all ζ η).orderOf_mul_dvd_mul_orderOf
  inv_mem' := by
    intro ζ hζ
    show Odd (orderOf ζ⁻¹)
    simpa only [orderOf_inv] using (show Odd (orderOf ζ) from hζ)

theorem exists_oddRootsEquiv (n : ℕ) (hn : Odd n) :
    Nonempty (rootsOfUnity n BrauerField ≃* rootsOfUnity n ℂ) := by
  letI : NeZero n := ⟨(Odd.pos hn).ne'⟩
  letI : NeZero (n : ZMod 2) := ⟨ZMod.natCast_ne_zero_iff_odd.mpr hn⟩
  letI : NeZero (n : ℂ) := ⟨by exact_mod_cast (Odd.pos hn).ne'⟩
  exact ⟨mulEquivOfCyclicCardEq (by
    rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity,
      HasEnoughRootsOfUnity.natCard_rootsOfUnity])⟩

end Submission
