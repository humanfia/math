-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, PrimeBaseChange.lean at 1ce2afd.
import Mathlib
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open scoped Polynomial
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]
def levelIntegers : Submonoid ℤ where
  carrier := {n | (n:ZMod p) ≠ 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by simpa only [Set.mem_ofPred_eq,Int.cast_mul] using mul_ne_zero ha hb
/-- The denominators for base change to Z_(p). -/
def verticalDenominators (N : Type*) [CommRing N] : Submonoid N :=
  (levelIntegers p).map (Int.castRingHom N)
abbrev atLevel (N : Type*) [CommRing N] := Localization (verticalDenominators p N)
variable {N B : Type*} [CommRing N] [CommRing B]
def atLevelLift (f : N →+* B) (h : ∀ n : ℤ, (n:ZMod p) ≠ 0 → IsUnit (n:B)) :
    atLevel p N →+* B := IsLocalization.lift (M := verticalDenominators p N) (g := f) (by
  rintro ⟨a,n,hn,rfl⟩
  change IsUnit (f (n:N))
  rw [map_intCast]
  exact h n hn)
theorem atLevelLift_algebraMap (f : N →+* B) (h) (a : N) :
    atLevelLift p f h (algebraMap N (atLevel p N) a) = f a := IsLocalization.lift_eq ..
theorem atLevelLift_injective (f : N →+* B) (h) (hf : Function.Injective f) :
    Function.Injective (atLevelLift p f h) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (verticalDenominators p N) _).mpr
  intro a b
  rw [atLevelLift_algebraMap,atLevelLift_algebraMap]
  exact ⟨fun e => (atLevelLift_algebraMap p f h a).symm.trans
    ((congrArg (atLevelLift p f h) e).trans (atLevelLift_algebraMap p f h b)),
    fun e => congrArg _ (hf e)⟩
theorem atLevel_scalar_unit (n : ℤ) (hn : (n:ZMod p) ≠ 0) :
    IsUnit (n:atLevel p N) := by
  have h : (n:N) ∈ verticalDenominators p N := ⟨n,hn,rfl⟩
  exact (map_intCast (algebraMap N (atLevel p N)) n) ▸
    IsLocalization.map_units (atLevel p N) (⟨(n:N),h⟩ : verticalDenominators p N)
theorem atLevel_denominator (a : atLevel p N) :
    ∃ n : ℤ, (n:ZMod p) ≠ 0 ∧ ∃ b : N, algebraMap N (atLevel p N) b = (n:atLevel p N)*a := by
  obtain ⟨⟨b,s⟩,hs⟩ := IsLocalization.surj (verticalDenominators p N) a
  obtain ⟨n,hn,hn'⟩ := s.property
  refine ⟨n,hn,b,?_⟩
  change a * algebraMap N (atLevel p N) s.val = _ at hs
  rw [← hn'] at hs
  simpa only [Int.coe_castRingHom,map_intCast,mul_comm] using hs.symm
theorem mem_atLevelLift_range {f : N →+* B} (h) {x : B} (n : ℤ)
    (hn : (n:ZMod p) ≠ 0) (hx : (n:B)*x ∈ f.range) : x ∈ (atLevelLift p f h).range := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨s,hs⟩ := (atLevel_scalar_unit (N := N) p n hn).exists_right_inv
  let l := atLevelLift p f h
  have e : (n:B)*l s = 1 := by
    rw [← map_intCast l,← map_mul,hs,map_one]
  exact ⟨algebraMap N _ a*s,by
    change l _ = x
    rw [map_mul,atLevelLift_algebraMap,ha,mul_right_comm, e,one_mul]⟩
theorem atLevelLift_ker (f : N →+* B) (h) (hf : RingHom.ker f = Ideal.span {(p:N)}) :
    RingHom.ker (atLevelLift p f h) = Ideal.span {(p:atLevel p N)} := by
  let l := atLevelLift p f h
  let i := algebraMap N (atLevel p N)
  have hπ : f (p:N) = 0 := by
    change (p:N) ∈ RingHom.ker f
    rw [hf]; exact Ideal.mem_span_singleton_self _
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
    change l (p:atLevel p N) = 0
    rw [map_natCast]; simpa only [map_natCast] using hπ)))
  intro x hx
  obtain ⟨n,hn,b,hb⟩ := atLevel_denominator p x
  have hb' := congrArg l hb
  change l (i b) = l _ at hb'
  rw [atLevelLift_algebraMap,map_mul,show l x = 0 from hx,mul_zero] at hb'
  have hmem : b ∈ Ideal.span {(p:N)} := hf ▸ (show b ∈ RingHom.ker f from hb')
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hmem
  obtain ⟨s,hs⟩ := (atLevel_scalar_unit (N := N) p n hn).exists_right_inv
  change i b = _ at hb
  rw [hc,map_mul,map_natCast] at hb
  apply Ideal.mem_span_singleton.mpr
  exact ⟨i c*s,by linear_combination -x*hs-s*hb⟩
/-- Every invertible residue scalar already has an inverse lifted from Z.
Consequently localization leaves a reduction map's image unchanged. -/
theorem atLevelLift_range [Algebra (ZMod p) B] (f : N →+* B) (h) :
    (atLevelLift p f h).range = f.range := by
  apply le_antisymm _ (by rintro _ ⟨a,rfl⟩; exact ⟨_,atLevelLift_algebraMap p f h a⟩)
  rintro _ ⟨x,rfl⟩
  let l := atLevelLift p f h
  obtain ⟨n,hn,b,hb⟩ := atLevel_denominator p x
  obtain ⟨s,hs⟩ := ZMod.intCast_surjective ((n:ZMod p)⁻¹)
  have he : (s:B)*(n:B)=1 := by
    have H := congrArg (algebraMap (ZMod p) B) (show (s:ZMod p)*n=1 by rw [hs,inv_mul_cancel₀ hn])
    simpa only [map_mul,map_one,map_intCast] using H
  have H := congrArg l hb
  rw [atLevelLift_algebraMap,map_mul,map_intCast] at H
  refine ⟨(s:N)*b,?_⟩
  rw [map_mul,map_intCast,H,← mul_assoc,he,one_mul]
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
