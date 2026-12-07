import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.EisensteinFibers
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.HeckeFieldSupport
open AlgebraicGeometry CategoryTheory Submodule
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PointedAlbanese
open Submission.Lib.AbelianImageQuotient Submission.Lib.GeometricDivisors
noncomputable section
/-- A nonzero saturated cyclic quotient over an Artinian localization
contains an integral multiple with rationally maximal annihilator. -/
theorem exists_maximal_annihilator {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Submonoid R) [IsLocalization D A] [IsArtinianRing A]
    (K : Ideal R) (hk : K ≠ ⊤) (hs : ∀ (d : D) (r : R), d.val * r ∈ K → r ∈ K) :
    ∃ (s : R) (P : Ideal A), s ∉ K ∧ P.IsMaximal ∧
      ∀ r : R, algebraMap R A r ∈ P ↔ r * s ∈ K := by
  let f := algebraMap R A
  let J := K.map f
  have contract (x : R) : f x ∈ J ↔ x ∈ K := by
    refine ⟨?_, Ideal.mem_map_of_mem f⟩
    intro hx
    obtain ⟨d,hd,he⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff D A K x).mp hx
    exact hs ⟨d,hd⟩ x he
  have hJ : J ≠ ⊤ := fun h ↦ hk ((Ideal.eq_top_iff_one K).mpr ((contract 1).mp (h ▸ trivial)))
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  obtain ⟨P, hp⟩ := associatedPrimes.nonempty A (A ⧸ J)
  obtain ⟨hp',y,hy⟩ := isAssociatedPrime_iff.mp hp
  have hm : P.IsMaximal := IsArtinianRing.isMaximal_of_isPrime P
  let π := Ideal.Quotient.mk J
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨⟨s,d⟩, hd⟩ := IsLocalization.surj D a
  have hz (z : A) : z ∈ P ↔ z * f s ∈ J := by
    rw [hy, mem_colon_singleton, mem_bot, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    change z * a ∈ J ↔ z * f s ∈ J
    rw [← hd, ← mul_assoc]
    exact ⟨fun h ↦ J.mul_mem_right (f d.val) h, fun h ↦
      (J.mul_unit_mem_iff_mem (IsLocalization.map_units A d)).mp h⟩
  have hP (r : R) : f r ∈ P ↔ r*s ∈ K := by rw [hz, ← map_mul, contract]
  refine ⟨s,P,fun hs' ↦ hp'.one_notMem ?_,hm,hP⟩
  simpa only [map_one] using (hP 1).mpr (by simpa only [one_mul] using hs')
open scoped MonObj
variable {p : ℕ} (M : Model p) {B : AbelianScheme baseQ}
open HeckeProjection
theorem projection_saturated (h : M.J.group ⟶ B.group) (z : ℤ) (hz : z ≠ 0)
    (t : M.T) (ht : (z : M.T)*t ∈ projectionIdeal M h) : t ∈ projectionIdeal M h := by
  have surj : Function.Surjective (fun x : geometricGroup M.J ↦ z • x) := by
    cases z with
    | ofNat n =>
      simpa using EisensteinFibers.geometric_nsmul_surjective M.J n (by simpa using hz)
    | negSucc n =>
      intro x
      obtain ⟨y,hy⟩ := EisensteinFibers.geometric_nsmul_surjective M.J (n+1) (Nat.succ_ne_zero n) (-x)
      exact ⟨y, by simpa using congrArg Neg.neg hy⟩
  intro x
  obtain ⟨y,rfl⟩ := surj x
  have H := ht y
  rw [mul_comm, map_mul, map_intCast] at H
  exact H
open scoped TensorProduct nonZeroDivisors
/-- The rational field of scalars on a nonzero Hecke translate of a projection. -/
structure FieldSupport (M : Model p) (B : AbelianScheme baseQ) where
  F : Type
  [field : Field F]
  [algebra : Algebra ℚ F]
  [finite : Module.Finite ℚ F]
  character : M.T →+* F
  lift_multiple : ∀ y : F, ∃ (u : M.T) (n : ℕ), 0 < n ∧ y*(n : F) = character u
  projection : M.J.group ⟶ B.group
  nonzero : projection.hom.hom ≠ 1
  kernel : ∀ t, character t = 0 ↔ t ∈ projectionIdeal M projection
attribute [local instance] FieldSupport.field FieldSupport.algebra FieldSupport.finite
private theorem clear_integer {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [IsLocalization (Algebra.algebraMapSubmonoid R ℤ⁰) A] (P : Ideal A) (y : A ⧸ P) :
    ∃ (u : R) (n : ℕ), 0 < n ∧ y * (n : A ⧸ P) = Ideal.Quotient.mk P (algebraMap R A u) := by
  let π := Ideal.Quotient.mk P
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨⟨u,d⟩,hd⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid R ℤ⁰) a
  obtain ⟨z,hz,he⟩ := d.property
  have H := congrArg π hd
  change π (a * algebraMap R A d.val) = π (algebraMap R A u) at H
  rw [← he] at H
  change π (a * algebraMap R A (z : R)) = _ at H
  rw [map_mul, map_intCast, map_intCast] at H
  have hz' : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  cases z with
  | ofNat n => exact ⟨u,n,Nat.pos_of_ne_zero (by simpa using hz'), by simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using H⟩
  | negSucc n =>
    refine ⟨-u,n+1,Nat.succ_pos _,?_⟩
    simpa only [Int.cast_negSucc, mul_neg, neg_neg, Nat.cast_succ, map_neg] using congrArg Neg.neg H
/-- Every nonzero modular projection admits a nonzero rational Hecke
translate whose annihilator is the kernel of a number-field character. -/
theorem exists_fieldSupport [Module.Finite ℚ (ℚ ⊗[ℤ] M.T)] (h : M.J.group ⟶ B.group)
    (hn : h.hom.hom ≠ 1) : Nonempty (FieldSupport M B) := by
  let A := ℚ ⊗[ℤ] M.T
  let D := Algebra.algebraMapSubmonoid M.T ℤ⁰
  let : Algebra M.T A := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization D A := IsLocalization.tensorRight ℚ ℤ⁰
  have : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  let K := projectionIdeal M h
  have hk : K ≠ ⊤ := fun e ↦ hn ((one_mem_projection_iff M h).mp (show (1 : M.T) ∈ K from e ▸ trivial))
  have hs (d : D) (r : M.T) (hr : d.val*r ∈ K) : r ∈ K := by
    obtain ⟨z,hz,he⟩ := d.property
    rw [← he] at hr
    exact projection_saturated M h z (mem_nonZeroDivisors_iff_ne_zero.mp hz) r hr
  obtain ⟨s,P,hsK,hm,hP⟩ := exists_maximal_annihilator (A := A) D K hk hs
  let := Ideal.Quotient.field P
  let π := Ideal.Quotient.mk P
  obtain ⟨v,hv⟩ := exists_hecke_endomorphism M s
  let g := v ≫ h
  have ideal_g (t : M.T) : t ∈ projectionIdeal M g ↔ t*s ∈ K := by
    change (∀ x, onPoints g (M.action t x) = 0) ↔ ∀ x, onPoints h (M.action (t*s) x) = 0
    rw [mul_comm, map_mul]
    rw [hv]
    apply forall_congr'
    intro x
    change (_ ≫ v.hom.hom ≫ h.hom.hom = _) ↔ ((_ ≫ v.hom.hom) ≫ h.hom.hom = _)
    rw [Category.assoc]
    rfl
  refine ⟨{ F := A ⧸ P, character := π.comp (algebraMap M.T A),
            lift_multiple := clear_integer P, projection := g, nonzero := ?_, kernel := ?_ }⟩
  · intro hg
    exact hsK (by simpa using (ideal_g 1).mp ((one_mem_projection_iff M g).mpr hg))
  · intro t
    exact (Ideal.Quotient.eq_zero_iff_mem.trans (hP t)).trans (ideal_g t).symm
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.HeckeFieldSupport
