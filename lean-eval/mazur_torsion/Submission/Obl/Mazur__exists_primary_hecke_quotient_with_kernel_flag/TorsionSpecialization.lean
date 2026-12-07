import Submission.Lib.EisensteinWeakDescent.ProperDescent
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.TorsionSpecialization
open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.EisensteinWeakDescent AdicGroup AdicCongruence
universe u
private theorem mem_of_coprime_power {A : Type*} [Group A] (H : Subgroup A) {s : A}
    {n k : ℕ} (ht : s^n = 1) (hc : n.Coprime k) (hk : s^k ∈ H) : s ∈ H := by
  have hz : (1 : ℤ) = (n : ℤ) * n.gcdA k + (k : ℤ) * n.gcdB k := by
    simpa only [hc.gcd_eq_one, Nat.cast_one] using Nat.gcd_eq_gcd_ab n k
  have h := congrArg (fun z : ℤ ↦ s^z) hz
  simp only [zpow_one,zpow_add,zpow_mul,zpow_natCast,ht,one_zpow,_root_.one_mul] at h
  exact h ▸ H.zpow_mem hk (n.gcdB k)
variable {R : CommRingCat.{u}} [IsLocalRing R] [IsNoetherianRing R]
/-- A torsion section of order prime to the residue characteristic is
determined by its reduction. This uses only the separated adic filtration. -/
theorem eq_one_of_reduction {r n : ℕ} (hmax : maximalIdeal R = Ideal.span {(r:R)})
    (hc : n.Coprime r) (G : Over (Spec R)) [GrpObj G] (s : 𝟙_ (Over (Spec R)) ⟶ G)
    (ht : s^n = 1) (hred : Spec.map (CommRingCat.ofHom (residue R)) ≫ s.left =
      Spec.map (CommRingCat.ofHom (residue R)) ≫ η[G].left) : s = 1 := by
  have hr : (r:R) ∈ maximalIdeal R := hmax ▸ Ideal.subset_span rfl
  have hi : maximalIdeal R ≤ Ideal.span ({(r:R)^1} : Set R) := by rw [pow_one,hmax]
  let f : Spec (.of (R ⧸ Ideal.span {(r:R)^1})) ⟶ Spec (.of (ResidueField R)) :=
    Spec.map (CommRingCat.ofHom (show ResidueField R →+* R ⧸ Ideal.span {(r:R)^1} from Ideal.Quotient.factor hi))
  have hf : thickening (r:R) 1 = f ≫ Spec.map (CommRingCat.ofHom (residue R)) := by
    rw [thickening,← Spec.map_comp]
    rfl
  have h₀ : s ∈ depth (r:R) G 0 := by
    apply (mem_depth_iff ..).mpr
    change thickening (r:R) 1 ≫ s.left = thickening (r:R) 1 ≫ η[G].left
    rw [hf,Category.assoc,Category.assoc]
    exact congrArg (f ≫ ·) hred
  apply Subgroup.mem_bot.mp
  rw [← separated_depth (r:R) hr G,Subgroup.mem_iInf]
  exact fun j ↦ mem_of_coprime_power _ ht (hc.pow_right j) (pow_mem_depth r hr G j s h₀)
/-- Reduction separates arbitrary pairs of prime-to-residue torsion sections. -/
theorem eq_of_torsion_reduction {r n : ℕ} (hmax : maximalIdeal R = Ideal.span {(r:R)})
    (hc : n.Coprime r) (G : Over (Spec R)) [GrpObj G] [IsCommMonObj G]
    (x y : 𝟙_ (Over (Spec R)) ⟶ G) (hx : x^n = 1) (hy : y^n = 1)
    (hred : restrict (Spec.map (CommRingCat.ofHom (residue R))) G x =
      restrict (Spec.map (CommRingCat.ofHom (residue R))) G y) : x = y := by
  apply div_eq_one.mp
  apply eq_one_of_reduction hmax hc G
  · rw [div_pow,hx,hy,div_self']
  · let red := restrict (Spec.map (CommRingCat.ofHom (residue R))) G
    have he : red (x/y) = 1 := by rw [map_div,show red x = red y from hred,div_self']
    exact congrArg (fun v ↦ v.left) he
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.TorsionSpecialization
