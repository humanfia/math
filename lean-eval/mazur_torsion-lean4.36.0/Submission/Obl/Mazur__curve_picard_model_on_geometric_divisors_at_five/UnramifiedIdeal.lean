import Mathlib
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.UnramifiedIdeal
open scoped Pointwise
noncomputable section
variable {U B : Type*} [CommRing U] [CommRing B] [Algebra U B]
theorem le_contraction_sup_square (I : Ideal B) [Algebra.FormallyUnramified U B]
    (hs : Function.Surjective (algebraMap U (B ⧸ I))) :
    I ≤ (I.comap (algebraMap U B)).map (algebraMap U B) ⊔ I ^ 2 := by
  let J := I.comap (algebraMap U B)
  let K := J.map (algebraMap U B) ⊔ I ^ 2
  let m := Ideal.Quotient.mkₐ U K
  let q := Ideal.Quotient.mkₐ U I
  let u := Algebra.ofId U (B ⧸ I)
  have hker : J = RingHom.ker u.toRingHom := by
    ext x
    exact (Ideal.Quotient.eq_zero_iff_mem (I := I) (a := algebraMap U B x)).symm
  let e : (U ⧸ J) ≃ₐ[U] (B ⧸ I) := (Ideal.quotientEquivAlgOfEq U hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := u) hs)
  let v : U ⧸ J →ₐ[U] B ⧸ K := Ideal.Quotient.liftₐ J (Algebra.ofId U (B ⧸ K)) fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx))
  let s : B ⧸ I →ₐ[U] B ⧸ K := v.comp e.symm.toAlgHom
  let L := I.map (Ideal.Quotient.mk K)
  have hL : L ^ 2 = ⊥ := by
    rw [show L = _ from rfl, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact le_sup_right
  have heq : m = s.comp q := by
    apply Algebra.FormallyUnramified.comp_injective L hL
    ext1 x
    obtain ⟨r,hr⟩ := hs (q x)
    have hq : q (algebraMap U B r) = q x := hr
    have hdiff : x - algebraMap U B r ∈ I := Ideal.Quotient.eq.mp hq.symm
    change Ideal.Quotient.mk L (m x) = Ideal.Quotient.mk L (s (q x))
    rw [← hr, s.commutes]
    apply Ideal.Quotient.eq.mpr
    exact (m.map_sub x (algebraMap U B r)) ▸ Ideal.mem_map_of_mem _ hdiff
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change m x = 0
  rw [heq, AlgHom.comp_apply, show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
/-- The equation cutting out the finite quotient on the base generates its
ideal upstairs on a principal open containing the entire subscheme. -/
theorem exists_generator (I : Ideal B) (hfg : I.FG) [Algebra.FormallyUnramified U B]
    (hs : Function.Surjective (algebraMap U (B ⧸ I))) (y : U)
    (hy : I.comap (algebraMap U B) = Ideal.span {y}) :
    ∃ r : B, r - 1 ∈ I ∧ r • I ≤ Ideal.span {algebraMap U B y} := by
  have H := le_contraction_sup_square I hs
  rw [hy, Ideal.map_span, Set.image_singleton, pow_two, ← Ideal.smul_eq_mul] at H
  exact Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hfg le_rfl H
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.UnramifiedIdeal
