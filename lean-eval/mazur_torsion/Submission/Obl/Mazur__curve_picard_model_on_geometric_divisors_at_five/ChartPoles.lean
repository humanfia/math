import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PencilSections
import Submission.Lib.FiniteProjectiveLineFiber.AffineClosedFiber
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace ChartPoles
open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial
open Submission.Lib.FiniteProjectiveLineFiber
open scoped Polynomial
universe u
noncomputable section
/-- The rational function is regular away from the indicated set, and at
each point of that set its reciprocal is regular with vanishing residue. -/
structure HasPoles {Y : Scheme.{u}} [IsIntegral Y] (Z : Set Y) (F : Y.functionField) : Prop where
  regular (y : Y) (hy : y ∉ Z) : F ∈ (algebraMap (Y.presheaf.stalk y) Y.functionField).range
  pole (y : Y) (hy : y ∈ Z) : ∃ a : Y.presheaf.stalk y, ¬ IsUnit a ∧
    algebraMap (Y.presheaf.stalk y) Y.functionField a * F = 1
private theorem regular_expression {R A L D F : Type*} [CommRing R] [CommRing A]
    [CommRing L] [CommRing D] [Field F] [Algebra R D] [Algebra R A]
    (f : A →ₐ[R] D) (v : D →+* F) (q : A →+* L) (k : L →+* F)
    (w : ∀ a, v (f a) = k (q a)) (t e z a : A) (x : D)
    (ht : IsUnit (f t)) (hx : x * f t = f e) (hz : e * (e - 1) = t * z)
    (hu : IsUnit (q (e - 1))) (n : ℕ) (p : R[X]) :
    v (x ^ n - aeval x p - f a) ∈ k.range := by
  let l := q z * (↑hu.unit⁻¹ : L)
  have hxz : x * f (e - 1) = f z := by
    apply ht.mul_right_cancel
    calc x * f (e - 1) * f t = (x * f t) * f (e - 1) := by ring
         _ = f z * f t := by rw [hx, ← map_mul, hz, mul_comm t z, map_mul]
  have hl : k l = v x := by
    apply (hu.map k).mul_right_cancel
    calc k l * k (q (e - 1)) = k (q z) := by
           rw [← map_mul]
           congr 1
           change (q z * _) * _ = q z
           rw [mul_assoc, show (↑hu.unit⁻¹ : L) * q (e-1) = 1 from hu.unit.inv_mul, mul_one]
         _ = v x * k (q (e - 1)) := by rw [← w, ← w, ← map_mul, hxz]
  let r := q.comp (algebraMap R A)
  have hcomp : k.comp r = v.comp (algebraMap R D) := by
    ext b
    exact (w (algebraMap R A b)).symm.trans (congrArg v (f.commutes b))
  refine ⟨l ^ n - p.eval₂ r l - q a, ?_⟩
  simp only [map_sub, map_pow, aeval_def, Polynomial.hom_eval₂, hcomp, hl, w]
private theorem pole_expression {L F : Type*} [CommRing L] [IsLocalRing L] [Field F]
    (k : L →+* F) (t e z : L) (w : F) {n : ℕ} (hn : 0 < n)
    (ht : ¬ IsUnit t) (he : IsUnit e) (hw : w * k t ^ n = k (e ^ n + t * z)) :
    ∃ a : L, ¬ IsUnit a ∧ k a * w = 1 := by
  have hr : residue L t = 0 := not_not.mp (fun h ↦ ht ((residue_ne_zero_iff_isUnit _).mp h))
  have hnum : IsUnit (e ^ n + t * z) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa [hr] using pow_ne_zero n ((residue_ne_zero_iff_isUnit e).mpr he)
  let a := t ^ n * (↑hnum.unit⁻¹ : L)
  refine ⟨a, ?_, ?_⟩
  · intro h
    exact ht ((isUnit_pow_iff hn.ne').mp (isUnit_of_mul_isUnit_left h))
  · calc k a * w = (w * k t ^ n) * k (↑hnum.unit⁻¹ : L) := by simp only [a, map_mul, map_pow]; ring
         _ = 1 := by rw [hw, ← map_mul, show (e^n+t*z) * (↑hnum.unit⁻¹ : L) = 1 from hnum.unit.mul_inv, map_one]
variable {Y : Scheme.{u}} [IsIntegral Y] {R : Type u} [CommRing R]
/-- An isolated component of the parameter's zero locus is the exact polar
locus of a rational function provided the two-chart obstruction is Noetherian. -/
theorem functions_of_large_order (s : Y ⟶ Spec (.of R)) {U V : Y.Opens}
    [Nonempty U] [Nonempty V] [Nonempty (U ⊓ V : Y.Opens)]
    (hU : IsAffineOpen U) (hcov : U ⊔ V = ⊤) (hN : noetherianOverlap s U V)
    (t e d : Γ(Y,U)) (ht : U ⊓ V = Y.basicOpen t) (he : e * (e - 1) = t * d)
    (Z : Set Y) (hZU : Z ⊆ U) (hZV : Disjoint Z (V : Set Y))
    (hcut : ∀ (y : Y) (hy : y ∈ U), y ∉ V →
      (IsUnit (Y.presheaf.germ U y hy e) ↔ y ∈ Z)) :
    ∃ k : ℕ, ∀ n ≥ k, ∃ (F : Y.functionField) (z : Γ(Y,U)), HasPoles Z F ∧
      F * Y.germToFunctionField U t ^ n = Y.germToFunctionField U (e ^ n + t * z) := by
  let W := U ⊓ V
  let := openScalars s U
  let := openScalars s V
  let := openScalars s W
  let f := restrictOver s (inf_le_left : W ≤ U)
  let g := restrictOver s (inf_le_right : W ≤ V)
  let ρ := (Y.germToFunctionField W).hom
  have hρ (a : Γ(Y,U)) : ρ (f a) = Y.germToFunctionField U a :=
    Y.presheaf.germ_res_apply _ _ _ _
  have hρ' (b : Γ(Y,V)) : ρ (g b) = Y.germToFunctionField V b :=
    Y.presheaf.germ_res_apply _ _ _ _
  have htu : IsUnit (f t) := by
    let := (Y.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op).hom.toAlgebra
    have := hU.isLocalization_of_eq_basicOpen t (homOfLE inf_le_left) ht
    exact IsLocalization.Away.algebraMap_isUnit t
  let x := f e * (↑htu.unit⁻¹ : Γ(Y,W))
  have hx : x * f t = f e := by
    change (f e * _) * _ = _
    rw [mul_assoc, show (↑htu.unit⁻¹ : Γ(Y,W)) * f t = 1 from htu.unit.inv_mul, mul_one]
  have : IsNoetherian R (Γ(Y,W) ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range)) := hN
  obtain ⟨k,hk⟩ := PencilSections.pole_data_eventually f g t e x hx
  refine ⟨k+1, fun n hnk ↦ ?_⟩
  obtain ⟨p,a,z,b,hb,hnz⟩ := hk n (by omega)
  have hn : 0 < n := by omega
  let F := Y.germToFunctionField V b
  have hFN : F * Y.germToFunctionField U t ^ n = Y.germToFunctionField U (e ^ n + t * z) := by
    simpa only [map_mul, map_pow, hρ', hρ] using congrArg ρ hnz
  refine ⟨F, z, ⟨?_,?_⟩, hFN⟩
  · intro y hy
    by_cases hyV : y ∈ V
    · exact ⟨Y.presheaf.germ V y hyV b, Y.algebraMap_germ_eq_germToFunctionField hyV b⟩
    have hyU : y ∈ U := (show y ∈ U ∨ y ∈ V from hcov.ge (Set.mem_univ y)).resolve_right hyV
    let q := (Y.presheaf.germ U y hyU).hom
    have hu₀ : ¬IsUnit (q e) := (hcut y hyU hyV).not.mpr hy
    have hu : IsUnit (q (e - 1)) := by
      rw [map_sub, map_one, ← neg_sub]
      exact (isUnit_one_sub_self_of_mem_nonunits _ hu₀).neg
    change Y.germToFunctionField V b ∈ _
    rw [← hρ', hb]
    exact regular_expression f ρ q _ (fun a ↦ (hρ a).trans
      (Y.algebraMap_germ_eq_germToFunctionField hyU a).symm) t e d a x htu hx he hu n p
  · intro y hy
    let hyU := hZU hy
    have hyV : y ∉ V := fun h ↦ Set.disjoint_left.mp hZV hy h
    let q := (Y.presheaf.germ U y hyU).hom
    let k := algebraMap (Y.presheaf.stalk y) Y.functionField
    have hq (a : Γ(Y,U)) : ρ (f a) = k (q a) := (hρ a).trans
      (Y.algebraMap_germ_eq_germToFunctionField hyU a).symm
    have hqt : ¬IsUnit (q t) := by
      intro h
      have h' := (Y.mem_basicOpen t y hyU).mpr h
      rw [← ht] at h'
      exact hyV h'.2
    apply pole_expression k (q t) (q e) (q z) F hn hqt ((hcut y hyU hyV).mpr hy)
    have hh := congrArg ρ hnz
    change ρ (g b * (f t) ^ n) = ρ (f (e ^ n + t * z)) at hh
    simpa only [map_mul, map_pow, hρ', hq, map_add] using hh
end
end ChartPoles
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
