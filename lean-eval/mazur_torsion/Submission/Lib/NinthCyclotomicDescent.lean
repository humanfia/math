-- Adapted from: here:o019
import Submission.Lib.NinthCyclotomicDescent.HesseTest
namespace Submission.Lib.NinthCyclotomicDescent
open NumberField Ideal Coeff
open scoped nonZeroDivisors
/-- Normalize projective coordinates over the cyclotomic PID. -/
theorem integral_projective {ι : Type*} [Finite ι] (f : ι → L) (hf : ∃ i, f i ≠ 0) :
    ∃ (g : ι → O) (c : L), c ≠ 0 ∧ (∀ i, (g i : L) = c*f i) ∧
      ∀ p : O, (∀ i, p ∣ g i) → IsUnit p := by
  classical
  have := pid_ninth
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite O⁰ f
  choose h hh using hb
  change ∀ i, (h i : L) = ((b.val : O) : L)*f i at hh
  have hb0 : ((b.val : O) : L) ≠ 0 := by
    exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp b.prop
  let I := span (Set.range h)
  obtain ⟨d,hd⟩ := Submodule.IsPrincipal.principal I
  change I = span {d} at hd
  have hdv (i : ι) : d ∣ h i :=
    mem_span_singleton.mp (hd ▸ show h i ∈ I from subset_span ⟨i,rfl⟩)
  choose g hg using hdv
  have hd0 : d ≠ 0 := by
    obtain ⟨i,hi⟩ := hf
    intro he
    specialize hh i
    simp only [hg i,he,zero_mul] at hh
    exact (mul_ne_zero hb0 hi) hh.symm
  have hdL : (d : L) ≠ 0 := by exact_mod_cast hd0
  refine ⟨g, (b.val : L)/d, div_ne_zero hb0 hdL, ?_, ?_⟩
  · intro i
    have hi := hh i
    rw [hg i] at hi
    push_cast at hi
    field_simp [hdL]
    linear_combination hi
  · intro p hp
    have hle : I ≤ span {d*p} := span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact mem_span_singleton.mpr (hg i ▸ mul_dvd_mul_left _ (hp i)))
    have hmul := mem_span_singleton.mp (hle (hd ▸ mem_span_singleton_self d))
    exact isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hd0).mp (by simpa using hmul))
private theorem hesse_scale {R : Type*} [CommRing R] (b A c x y w : R) :
    hesse b A (c*x) (c*y) (c*w) = c^3*hesse b A x y w := by unfold hesse; ring
private theorem integral_chart (b A x y w : O) (h : hesse b A x y w = 0)
    (primitive : ¬ uniformizer ∣ x ∨ ¬ uniformizer ∣ y ∨ ¬ uniformizer ∣ w) :
    ∃ (c : Fin 3) (u v : O),
      uniformizer^11 ∣ chart c 1 u v (hesse b A) := by
  have := pid_ninth
  let I : Ideal O := span {uniformizer^11}
  let q := Ideal.Quotient.mk I
  have hinv (z : O) (hz : ¬ uniformizer ∣ z) : ∃ t : O, q (t*z) = 1 := by
    obtain ⟨s,t,hst⟩ := (uniformizer_prime.coprime_iff_not_dvd.mpr hz).pow_left (m := 11)
    refine ⟨t,?_⟩
    have h0 : q (uniformizer^11) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)
    simpa only [map_add,map_mul,h0,mul_zero,zero_add,map_one] using congrArg q hst
  have hq (t : O) : hesse (q b) (q A) (q (t*x)) (q (t*y)) (q (t*w)) = 0 := by
    have hs := congrArg q (hesse_scale b A t x y w)
    rw [h,mul_zero,map_zero] at hs
    simpa only [hesse,map_sub,map_mul,map_pow,map_ofNat] using hs
  rcases primitive with h | h | h
  · obtain ⟨t,ht⟩ := hinv x h
    refine ⟨0,t*y,t*w,mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
    change q (hesse b A 1 (t*y) (t*w)) = 0
    simpa only [ht,hesse,map_sub,map_mul,map_pow,map_ofNat,map_one] using hq t
  · obtain ⟨t,ht⟩ := hinv y h
    refine ⟨1,t*x,t*w,mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
    change q (hesse b A (t*x) 1 (t*w)) = 0
    simpa only [ht,hesse,map_sub,map_mul,map_pow,map_ofNat,map_one] using hq t
  · obtain ⟨t,ht⟩ := hinv w h
    refine ⟨2,t*x,t*y,mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
    change q (hesse b A (t*x) (t*y) 1) = 0
    simpa only [ht,hesse,map_sub,map_mul,map_pow,map_ofNat,map_one] using hq t
noncomputable abbrev unitRep (i j k : Fin 3) : O := zetaInt^i.val*rUnit^j.val*sUnit^k.val
/-- A projective point gives a branch that survives all five digit lifts. -/
private theorem test_of_point (b : ℤ) (i j k : Fin 3) {x y w : L}
    (hn : x ≠ 0 ∨ y ≠ 0 ∨ w ≠ 0) (h : hesse (b : L) (unitRep i j k : L) x y w = 0) :
    ∃ c : Fin 3, liftTest b (unitCoeffs i j k) c 0 (int 1) (int 0) (int 0) 5 = true := by
  let f : Fin 3 → L := ![x,y,w]
  have hf : ∃ a, f a ≠ 0 := by
    rcases hn with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨g,c,_,hc,hp⟩ := integral_projective f hf
  have hg : hesse (b : O) (unitRep i j k) (g 0) (g 1) (g 2) = 0 := by
    apply IsFractionRing.injective O L
    simp only [hesse,map_sub,map_pow,map_mul,map_ofNat,map_intCast,map_zero]
    change hesse (b : L) (unitRep i j k : L) (g 0 : L) (g 1 : L) (g 2 : L) = 0
    rw [hc,hc,hc]
    change hesse (b : L) (unitRep i j k : L) (c*x) (c*y) (c*w) = 0
    rw [hesse_scale,h,mul_zero]
  have hn' : ¬ uniformizer ∣ g 0 ∨ ¬ uniformizer ∣ g 1 ∨ ¬ uniformizer ∣ g 2 := by
    by_contra! hall
    exact uniformizer_prime.not_isUnit (hp _ (by intro a; fin_cases a <;> tauto))
  obtain ⟨c,u,v,hh⟩ := integral_chart _ _ _ _ _ hg hn'
  refine ⟨c,liftTest_complete (a := u) (d := v) b _ _ ?_ (by simp) (by simp) (by simp)⟩
  rwa [value_unitCoeffs]
theorem hesse_minus_two_classes {i j k : Fin 3} {u v w : L}
    (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) (h : hesse (-2) (unitRep i j k : L) u v w = 0) :
    i = 0 ∧ j = 0 ∧ k = 0 := by
  obtain ⟨c,hc⟩ := test_of_point (-2) i j k hn (by simpa using h)
  exact (minus_two_test i j k c).resolve_right (by simp [hc])
theorem hesse_three_classes {i j k : Fin 3} {u v w : L}
    (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) (h : hesse 3 (unitRep i j k : L) u v w = 0) :
    i = 0 ∧ (j.val+k.val)%3 = 0 := by
  obtain ⟨c,hc⟩ := test_of_point 3 i j k hn (by simpa using h)
  exact (three_test i j k c).resolve_right (by simp [hc])
theorem rUnit_cubic : rUnit^3 - 3*rUnit + 1 = 0 := by
  have eq : ((rCoeffs.pow 3).add ((rCoeffs.scale (-3)).add (int 1))) = int 0 := rfl
  have hz : zCoeffs.value = zetaInt := by simp [zCoeffs,value,uniformizer]
  simpa [rCoeffs,hz,rUnit,sub_eq_add_neg,add_assoc,add_comm,add_left_comm,mul_add,add_mul] using congrArg value eq
theorem three_eq_unit_mul_cube : (3 : O) = rUnit*sUnit^2*(1+rUnit)^3 := by
  have eq : int 3 = (rCoeffs.mul (sCoeffs.pow 2)).mul (((int 1).add rCoeffs).pow 3) := rfl
  have hz : zCoeffs.value = zetaInt := by simp [zCoeffs,value,uniformizer]
  simpa [rCoeffs,sCoeffs,hz,rUnit,sUnit] using congrArg value eq
theorem real_generators_are_units : IsUnit rUnit ∧ IsUnit sUnit := by
  let t := (zCoeffs.pow 4).add (zCoeffs.pow 5)
  have eq : (rCoeffs.mul sCoeffs).mul t = int (-1) := rfl
  have hz : zCoeffs.value = zetaInt := by simp [zCoeffs,value,uniformizer]
  have he : rUnit*sUnit*t.value = -1 := by simpa [sCoeffs,rCoeffs,rUnit,sUnit,hz] using congrArg value eq
  have hu : IsUnit (rUnit*sUnit*t.value) := he ▸ isUnit_one.neg
  exact ⟨isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu),
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)⟩
end Submission.Lib.NinthCyclotomicDescent
