import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.Algebra.Star.Basic
import Mathlib.RingTheory.Nilpotent.Defs

set_option autoImplicit false

namespace Submission.Obl.hs304_concrete_character_measures.NilKernelStar

variable {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)

/-- A homomorphism with nil kernel reflects nilpotence. -/
theorem nilpotent_of_map_nilpotent
    (hn : ∀ x : R, φ x = 0 → IsNilpotent x) {x : R}
    (hx : IsNilpotent (φ x)) : IsNilpotent x := by
  obtain ⟨n, hnx⟩ := hx
  obtain ⟨m, hm⟩ := hn (x ^ n) (by rw [map_pow, hnx])
  exact ⟨n * m, by rw [pow_mul, hm]⟩

variable [StarRing R]

/-- The inverse image of a two-sided ideal under the ring anti-involution. -/
def starIdeal (I : TwoSidedIdeal R) : TwoSidedIdeal R :=
  .mk' {x | star x ∈ I}
    (by simpa only [Set.mem_ofPred_eq, star_zero] using I.zero_mem)
    (by intro x y hx hy; simpa only [Set.mem_ofPred_eq, star_add] using I.add_mem hx hy)
    (by intro x hx; simpa only [Set.mem_ofPred_eq, star_neg] using I.neg_mem hx)
    (by intro x y hy; simpa only [Set.mem_ofPred_eq, star_mul] using
      I.mul_mem_right (star y) (star x) hy)
    (by intro x y hx; simpa only [Set.mem_ofPred_eq, star_mul] using
      I.mul_mem_left (star y) (star x) hx)

theorem mem_starIdeal (I : TwoSidedIdeal R) (x : R) :
    x ∈ starIdeal I ↔ star x ∈ I := by
  simp only [starIdeal, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]

/-- Enlarge an evaluation kernel by all adjoints of its elements. -/
def symmetrizedKernel : TwoSidedIdeal R :=
  TwoSidedIdeal.ker φ ⊔ starIdeal (TwoSidedIdeal.ker φ)

/-- The adjoint enlargement of a nil kernel is still a nil ideal.
No compatibility between evaluation and adjoint is assumed. -/
theorem symmetrizedKernel_nilpotent
    (hn : ∀ x : R, φ x = 0 → IsNilpotent x)
    (x : R) (hx : x ∈ symmetrizedKernel φ) : IsNilpotent x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := TwoSidedIdeal.mem_sup.mp hx
  have ha0 : φ a = 0 := (TwoSidedIdeal.mem_ker φ).mp ha
  have hsb : φ (star b) = 0 :=
    (TwoSidedIdeal.mem_ker φ).mp ((mem_starIdeal _ _).mp hb)
  obtain ⟨n, hn'⟩ := hn (star b) hsb
  have hbNil : IsNilpotent b := ⟨n, by
    simpa only [star_pow, star_star, star_zero] using congrArg star hn'⟩
  apply nilpotent_of_map_nilpotent φ hn
  simpa only [map_add, ha0, zero_add] using hbNil.map φ

/-- The quotient map used for correction modulo adjoint-stable errors. -/
def quotientMap : R →+* (symmetrizedKernel φ).ringCon.Quotient :=
  (symmetrizedKernel φ).ringCon.mk'

theorem quotientMap_nilpotent_ker
    (hn : ∀ x : R, φ x = 0 → IsNilpotent x)
    (x : R) (hx : quotientMap φ x = 0) : IsNilpotent x := by
  apply symmetrizedKernel_nilpotent φ hn x
  have h : x ∈ TwoSidedIdeal.ker (quotientMap φ) :=
    (TwoSidedIdeal.mem_ker (quotientMap φ)).mpr hx
  simpa only [quotientMap, TwoSidedIdeal.ker_ringCon_mk'] using h

theorem quotientMap_eq_of_mem {x y : R}
    (h : x - y ∈ symmetrizedKernel φ) : quotientMap φ x = quotientMap φ y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (TwoSidedIdeal.mem_ker (quotientMap φ)).mp
  simpa only [quotientMap, TwoSidedIdeal.ker_ringCon_mk'] using h

/-- Every equality detected by the original evaluation survives this quotient. -/
theorem quotientMap_eq_of_evaluation {x y : R} (h : φ x = φ y) :
    quotientMap φ x = quotientMap φ y := by
  apply quotientMap_eq_of_mem φ
  apply TwoSidedIdeal.mem_sup_left
  exact (TwoSidedIdeal.mem_ker φ).mpr (by rw [map_sub, h, sub_self])

/-- Adjoints of evaluation errors also vanish in the enlarged quotient. -/
theorem quotientMap_star_eq_of_evaluation {x y : R} (h : φ x = φ y) :
    quotientMap φ (star x) = quotientMap φ (star y) := by
  apply quotientMap_eq_of_mem φ
  apply TwoSidedIdeal.mem_sup_right
  apply (mem_starIdeal _ _).mpr
  exact (TwoSidedIdeal.mem_ker φ).mpr
    (by rw [star_sub, star_star, star_star, map_sub, h, sub_self])

/-- A cohomological approximation by a self-adjoint map supplies precisely
the evaluated adjoint identity needed by nil-kernel projector correction. -/
theorem quotientMap_selfAdjoint_of_approx {e q : R}
    (hq : star q = q) (heq : φ e = φ q) :
    quotientMap φ (star e) = quotientMap φ e := by
  calc
    quotientMap φ (star e) = quotientMap φ (star q) :=
      quotientMap_star_eq_of_evaluation φ heq
    _ = quotientMap φ q := congrArg (quotientMap φ) hq
    _ = quotientMap φ e := (quotientMap_eq_of_evaluation φ heq).symm

/-- The actual adjoint defect is nilpotent, even when evaluation does not
intertwine the adjoint. -/
theorem adjoint_defect_nilpotent_of_approx
    (hn : ∀ x : R, φ x = 0 → IsNilpotent x) {e q : R}
    (hq : star q = q) (heq : φ e = φ q) : IsNilpotent (e - star e) := by
  apply quotientMap_nilpotent_ker φ hn
  rw [map_sub, quotientMap_selfAdjoint_of_approx φ hq heq, sub_self]

end Submission.Obl.hs304_concrete_character_measures.NilKernelStar
