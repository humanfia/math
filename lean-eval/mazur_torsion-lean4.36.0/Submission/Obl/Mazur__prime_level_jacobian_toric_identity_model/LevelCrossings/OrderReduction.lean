-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, OrderReduction.lean at 1ce2afd.
import Mathlib
import Submission.Lib.NormalLineModel.NormalizationFiber
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open scoped nonZeroDivisors
/-- Extension and contraction across an injective integral homomorphism fix
every radical ideal. -/
theorem comap_map_of_radical_integral {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [FaithfulSMul A B] (I : Ideal A) (hI : I.IsRadical) :
    (I.map (algebraMap A B)).comap (algebraMap A B) = I := by
  apply le_antisymm _ Ideal.le_comap_map
  apply le_trans _ hI.radical.le
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro P ⟨hIP, hP⟩
  obtain ⟨Q⟩ := (inferInstance : Nonempty (P.primesOver B))
  rw [Q.prop.2.over]
  apply Ideal.comap_mono
  apply Ideal.map_le_iff_le_comap.mpr
  exact hIP.trans Q.prop.2.over.le
/-- If a principal quotient of an order is reduced, divisibility by its
generator is detected in the integral extension. -/
theorem saturated_at_reduced_fiber {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] [Algebra.IsIntegral A B]
    (π : A) (hπ : π ≠ 0) [IsReduced (A ⧸ Ideal.span {π})] (x : B)
    (hx : algebraMap A B π * x ∈ (algebraMap A B).range) : x ∈ (algebraMap A B).range := by
  obtain ⟨a, ha⟩ := hx
  let j := algebraMap A B
  let I := Ideal.span {π}
  have hI : I.IsRadical := (Ideal.isRadical_iff_quotient_reduced I).mpr inferInstance
  have hc : a ∈ (I.map j).comap j := by
    change j a ∈ (Ideal.span {π}).map j
    rw [show j a = j π * x from ha, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  rw [comap_map_of_radical_integral I hI] at hc
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hc
  refine ⟨b, mul_left_cancel₀ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hπ) ?_⟩
  simpa only [hb, map_mul] using ha
/-- Clearing denominators in an integral extension of an order may always
use a denominator away from a prime with reduced fiber. -/
theorem denominator_away_of_reduced {D A B : Type*} [CommRing D] [IsDomain D] [WfDvdMonoid D]
    [CommRing A] [CommRing B] [IsDomain B] [Algebra D A] [Algebra A B] [Algebra D B]
    [IsScalarTower D A B] [FaithfulSMul D A] [FaithfulSMul A B] [Algebra.IsIntegral A B]
    (π : D) (hπ : Prime π) [IsReduced (A ⧸ Ideal.span {algebraMap D A π})] (x : B)
    (hx : ∃ d : D, d ≠ 0 ∧ algebraMap D B d * x ∈ (algebraMap A B).range) :
    ∃ d : D, ¬ π ∣ d ∧ algebraMap D B d * x ∈ (algebraMap A B).range := by
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨n, t, htt, eq⟩ := WfDvdMonoid.max_power_factor' hd hπ.not_isUnit
  refine ⟨t, htt, ?_⟩
  let a := algebraMap D A π
  let y := algebraMap D B t * x
  have ha : a ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective D A)).mpr hπ.ne_zero
  have H : (algebraMap A B a)^n * y ∈ (algebraMap A B).range := by
    rw [eq, map_mul, map_pow] at hx
    simpa only [a, y, ← IsScalarTower.algebraMap_apply, mul_assoc, mul_comm, mul_left_comm] using hx
  change y ∈ (algebraMap A B).range
  clear eq
  induction n with
  | zero => simpa using H
  | succ n ih =>
    apply ih
    apply saturated_at_reduced_fiber a ha
    rwa [pow_succ', mul_assoc] at H
/-- A map to a field extends across an overring whenever every element has
a denominator on which the map is nonzero. -/
private theorem extend_to_field_of_denominators {A B K : Type*} [CommRing A] [CommRing B]
    [Field K] (j : A →+* B) (hj : Function.Injective j) (f : A →+* K)
    (hd : ∀ x : B, ∃ s a : A, f s ≠ 0 ∧ j a = j s * x) :
    ∃ F : B →+* K, F.comp j = f := by
  classical
  choose d n hdn he using hd
  let F (x : B) := f (n x) / f (d x)
  have spec (x : B) (s a : A) (hs : f s ≠ 0) (h : j a = j s * x) : F x = f a / f s := by
    apply (div_eq_div_iff (hdn _) hs).mpr
    rw [← map_mul, ← map_mul]
    apply congrArg f
    apply hj
    rw [map_mul, map_mul, he, h]
    ring
  have hs (a : A) : F (j a) = f a := by
    simpa using spec (j a) 1 a (by simp) (by simp)
  let G : B →+* K := {
    toFun := F
    map_one' := by rw [← j.map_one, hs, f.map_one]
    map_zero' := by rw [← j.map_zero, hs, f.map_zero]
    map_mul' x y := by
      rw [spec (x*y) (d x*d y) (n x*n y) (by rw [map_mul]; exact mul_ne_zero (hdn x) (hdn y)) (by
        rw [map_mul, he, he, map_mul]; ring), map_mul, map_mul, mul_div_mul_comm]
    map_add' x y := by
      rw [spec (x+y) (d x*d y) (n x*d y + n y*d x)
        (by rw [map_mul]; exact mul_ne_zero (hdn x) (hdn y)) (by
          rw [map_add, map_mul, map_mul, he, he, map_mul]; ring)]
      simp only [map_add, map_mul, F]
      field_simp [hdn x, hdn y] }
  exact ⟨G, RingHom.ext hs⟩
/-- A map from an order into a normal domain extends across an integral
overring if it does so at the generic point of the target. -/
theorem extend_normal_map_of_denominators {A B V : Type*} [CommRing A] [CommRing B]
    [CommRing V] [IsDomain V] [IsIntegrallyClosed V] [Algebra A B] [Algebra.IsIntegral A B]
    (hj : Function.Injective (algebraMap A B)) (f : A →+* V)
    (hd : ∀ x : B, ∃ s a : A, f s ≠ 0 ∧ algebraMap A B a = algebraMap A B s * x) :
    ∃ F : B →+* V, F.comp (algebraMap A B) = f := by
  let K := FractionRing V
  let i := algebraMap V K
  have hi : Function.Injective i := IsFractionRing.injective V K
  obtain ⟨g, hg⟩ := extend_to_field_of_denominators (algebraMap A B) hj (i.comp f) fun x => by
    obtain ⟨s, a, hs, h⟩ := hd x
    exact ⟨s, a, (map_ne_zero_iff i hi).mpr hs, h⟩
  have hh (x : B) : g x ∈ i.range := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.map_of_comp_eq f g hg.symm (Algebra.IsIntegral.isIntegral x))
  let e := RingEquiv.ofLeftInverse (f := i) (Function.leftInverse_invFun hi)
  let F := e.symm.toRingHom.comp (g.codRestrict i.range hh)
  refine ⟨F, RingHom.ext fun a => hi ?_⟩
  change i (e.symm (g.codRestrict i.range hh (algebraMap A B a))) = _
  exact (congrArg Subtype.val (e.apply_symm_apply _)).trans (DFunLike.congr_fun hg a)
/-- The branches of a reduced plane order extend to its normalization. The
special fiber embeds in their product when it is torsion-free over the
special base line. -/
theorem order_reduction_in_normal_branches {D A B V : Type*} [CommRing D] [IsDomain D]
    [WfDvdMonoid D] [CommRing A] [CommRing B] [IsDomain B] [CommRing V] [IsDomain V]
    [IsIntegrallyClosed V] [Algebra D A] [Algebra A B] [Algebra D B] [IsScalarTower D A B]
    [FaithfulSMul D A] [FaithfulSMul A B] [Algebra.IsIntegral A B]
    (π : D) (hπ : Prime π) (r : A →+* V × V)
    (hr : RingHom.ker r = Ideal.span {algebraMap D A π})
    (hbase : ∀ d : D, ¬ π ∣ d →
      (r (algebraMap D A d)).1 ≠ 0 ∧ (r (algebraMap D A d)).2 ≠ 0)
    (clear : ∀ x : B, ∃ d : D, d ≠ 0 ∧ algebraMap D B d * x ∈ (algebraMap A B).range)
    (sat : ∀ d : D, ¬ π ∣ d → ∀ x : B, algebraMap D B π ∣ algebraMap D B d * x →
      algebraMap D B π ∣ x) :
    ∃ F : B →+* V × V, F.comp (algebraMap A B) = r ∧
      RingHom.ker F = Ideal.span {algebraMap D B π} ∧
      ∀ x : B, ∃ d : D, ¬π ∣ d ∧ algebraMap D B d * x ∈ (algebraMap A B).range := by
  let I : Ideal A := Ideal.span {algebraMap D A π}
  let J : Ideal B := Ideal.span {algebraMap D B π}
  let j := algebraMap A B
  have hI : I.IsRadical := by
    change (Ideal.span {algebraMap D A π}).IsRadical
    rw [← hr]
    rintro a ⟨n, hn⟩
    exact isNilpotent_iff_eq_zero.mp ⟨n, (r.map_pow a n).symm.trans hn⟩
  have : IsReduced (A ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hI
  have hIJ : I.map j = J := by
    change (Ideal.span {algebraMap D A π}).map j = _
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun z : B => Ideal.span {z}) (IsScalarTower.algebraMap_apply D A B π).symm
  have hJI : J.comap j = I := hIJ ▸ comap_map_of_radical_integral I hI
  let C := A ⧸ J.comap j
  let E := B ⧸ J
  let q := Ideal.Quotient.mk (J.comap j)
  let q' := Ideal.Quotient.mk J
  let t := algebraMap C E
  have ht : Function.Injective t := Ideal.quotientMap_injective
  have hzr : J.comap j ≤ RingHom.ker r := hJI.trans hr.symm |>.le
  let f : C →+* V × V := Ideal.Quotient.lift _ r hzr
  have hf : Function.Injective f := RingHom.lift_injective_of_ker_le_ideal _ _ (hr.trans hJI.symm).le
  have den (x : B) : ∃ d : D, ¬π ∣ d ∧ algebraMap D B d * x ∈ j.range :=
    denominator_away_of_reduced π hπ x (clear x)
  have hden (x : E) : ∃ s a : C, (f s).1 ≠ 0 ∧ (f s).2 ≠ 0 ∧ t a = t s * x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨d, hd, a, ha⟩ := den b
    obtain ⟨h₁, h₂⟩ := hbase d hd
    refine ⟨q (algebraMap D A d), q a, h₁, h₂, ?_⟩
    change q' (j a) = q' (algebraMap A B (algebraMap D A d)) * q' b
    rw [← map_mul, ← IsScalarTower.algebraMap_apply]
    exact congrArg q' ha
  obtain ⟨F₁, h₁⟩ := extend_normal_map_of_denominators ht ((RingHom.fst V V).comp f) fun x => by
    obtain ⟨s, a, hs, -, ha⟩ := hden x
    exact ⟨s, a, hs, ha⟩
  obtain ⟨F₂, h₂⟩ := extend_normal_map_of_denominators ht ((RingHom.snd V V).comp f) fun x => by
    obtain ⟨s, a, -, hs, ha⟩ := hden x
    exact ⟨s, a, hs, ha⟩
  let G := F₁.prod F₂
  have hG (a : C) : G (t a) = f a := Prod.ext (DFunLike.congr_fun h₁ a) (DFunLike.congr_fun h₂ a)
  let F := G.comp q'
  have he (a : A) : F (j a) = r a := hG (q a)
  refine ⟨F, RingHom.ext he, ?_, den⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨d, hd, a, ha⟩ := den x
    have hz : r a = 0 := by rw [← he, ha, map_mul, show F x = 0 from hx, mul_zero]
    have hq : q a = 0 := hf (by rw [map_zero]; exact hz)
    have hm : algebraMap D B d * x ∈ J := by
      rw [← ha]
      exact (Ideal.Quotient.eq_zero_iff_mem.mp hq : a ∈ J.comap j)
    exact Ideal.mem_span_singleton.mpr (sat d hd x (Ideal.mem_span_singleton.mp hm))
  · exact fun x hx => show G (q' x) = 0 from
      (congrArg G (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans G.map_zero
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
