import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtaleChart
import Submission.Lib.AbelianTorsionPoints
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace CoordinateValues
open AlgebraicGeometry CategoryTheory Limits Polynomial IsLocalRing
open Algebra.TensorProduct EtaleChart
open scoped Polynomial TensorProduct
universe u
noncomputable section
variable {R A k : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A]
  [Field k] [Algebra R k]
theorem specialization_ne_zero (h : R[X]) (hh : h.map (residue R) ≠ 0) :
    h.map (algebraMap R k) ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, (h.map (residue R)).coeff i ≠ 0 := by
    by_contra! ha
    exact hh (by ext i; exact (ha i).trans (Polynomial.coeff_zero ..).symm)
  rw [coeff_map] at hi
  have hu := (((residue_ne_zero_iff_isUnit _).mp hi).map (algebraMap R k)).ne_zero
  intro hz
  exact hu ((coeff_map ..).symm.trans ((congrArg (fun p : k[X] ↦ p.coeff i) hz).trans (Polynomial.coeff_zero ..)))
theorem many_values [Infinite k] (h : R[X]) (hh : h.map (residue R) ≠ 0) (n : ℕ) :
    ∃ z : Fin n → k, Function.Injective z ∧ ∀ i, eval₂ (algebraMap R k) (z i) h ≠ 0 := by
  classical
  let p := h.map (algebraMap R k)
  let b : Set k := (p.roots.toFinset : Set k)
  have hb : b.Finite := p.roots.toFinset.finite_toSet
  let v := hb.infinite_compl.natEmbedding bᶜ
  refine ⟨fun i ↦ (v i.val).val,fun _ _ he ↦ Fin.ext (v.injective (Subtype.ext he)),?_⟩
  intro i he
  apply (v i.val).prop
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (specialization_ne_zero h hh)).mpr
    (show p.eval (v i.val).val = 0 from (eval₂_eq_eval_map ..).symm.trans he))
omit [IsLocalRing R] in
theorem lift_value [IsAlgClosed k] (a : A) (h : R[X])
    (q : Spec (.of A) ⟶ Spec (.of (Localization.Away h))) [Surjective q] [LocallyOfFiniteType q]
    (he : Spec.map (CommRingCat.ofHom (aeval (R := R) a).toRingHom) = q ≫ lineInclusion h)
    (z : k) (hz : eval₂ (algebraMap R k) z h ≠ 0) :
    ∃ v : k ⊗[R] A →ₐ[k] k, v (1 ⊗ₜ[R] a) = z := by
  let L := Localization.Away h
  let ρ := eval₂RingHom (algebraMap R k) z
  let τ : L →+* k := IsLocalization.Away.lift h (g := ρ) (isUnit_iff_ne_zero.mpr hz)
  let t := Spec.map (CommRingCat.ofHom τ)
  let b : Over.mk q ⟶ Over.mk (𝟙 (Spec (.of L))) := Over.homMk q
  have : Surjective b.left := ‹Surjective q›
  have : LocallyOfFiniteType b.left := ‹LocallyOfFiniteType q›
  obtain ⟨u,hu⟩ := Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective b t (Over.homMk t)
  let s := Spec.preimage u.left
  have hq : u.left ≫ q = t := u.w
  have ht : τ.comp (algebraMap R[X] L) = ρ := IsLocalization.Away.lift_comp _ _
  have hv : s.hom.comp (aeval (R := R) a).toRingHom = ρ := by
    apply congrArg CommRingCat.Hom.hom (a₁ := CommRingCat.ofHom (aeval (R := R) a).toRingHom ≫ s) (a₂ := CommRingCat.ofHom ρ)
    apply Spec.map_injective
    rw [Spec.map_comp,he,Spec.map_preimage,← Category.assoc,hq]
    have ht' : CommRingCat.ofHom (algebraMap R[X] L) ≫ CommRingCat.ofHom τ = CommRingCat.ofHom ρ := CommRingCat.hom_ext ht
    exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map ht')
  let v : A →ₐ[R] k := {s.hom with
    commutes' := fun r ↦ by
      have e := RingHom.congr_fun hv (Polynomial.C r)
      change s.hom (aeval a (Polynomial.C r)) = eval₂ (algebraMap R k) z (Polynomial.C r) at e
      simpa using e}
  refine ⟨Algebra.TensorProduct.lift (Algebra.ofId k k) v (fun _ _ ↦ .all _ _),?_⟩
  change (1 : k) * v a = z
  rw [one_mul]
  have e := RingHom.congr_fun hv Polynomial.X
  change s.hom (aeval a Polynomial.X) = eval₂ (algebraMap R k) z Polynomial.X at e
  simpa [v] using e
theorem distinct [IsAlgClosed k] (a : A) (h : R[X]) (hh : h.map (residue R) ≠ 0)
    (q : Spec (.of A) ⟶ Spec (.of (Localization.Away h))) [Surjective q] [LocallyOfFiniteType q]
    (he : Spec.map (CommRingCat.ofHom (aeval (R := R) a).toRingHom) = q ≫ lineInclusion h)
    (n : ℕ) : ∃ y : Fin n → (k ⊗[R] A →ₐ[k] k), Function.Injective (fun i ↦ y i (1 ⊗ₜ[R] a)) := by
  obtain ⟨z,hz,heval⟩ := many_values (k := k) h hh n
  choose y hy using fun i ↦ lift_value a h q he (z i) (heval i)
  exact ⟨y,fun i j hij ↦ hz ((hy i).symm.trans (hij.trans (hy j)))⟩
end
end CoordinateValues
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
