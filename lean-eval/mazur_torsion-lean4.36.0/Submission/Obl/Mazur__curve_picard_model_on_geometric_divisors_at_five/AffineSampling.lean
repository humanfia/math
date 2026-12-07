import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GeometricSampling
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CyclotomicAvoidance
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace GeometricSampling
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace MvPolynomial
universe u
noncomputable section
variable {R D : CommRingCat.{u}} {n : ℕ}
def vector (r : R ⟶ D) (x : Fin n → D) : Over.mk (Spec.map r) ⟶ affine R n :=
  Over.homMk (Spec.map (CommRingCat.ofHom (eval₂Hom r.hom x))) (by
    change Spec.map _ ≫ Spec.map (coeff R n) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (eval₂Hom_comp_C ..)))
theorem fiberLift_vector {K : Type u} [Field K] {t : Spec (.of K) ⟶ Spec R} (r : R ⟶ D)
    (x : Fin n → D) (b : Over.mk t ⟶ Over.mk (Spec.map r)) :
    fiberLift (b ≫ vector r x) = Spec.map (CommRingCat.ofHom (eval (fun i => Spec.homEquiv b.left (x i)))) ≫
      (polynomial_square t n).isoPullback.hom := by
  let s := Spec.homEquiv b.left
  have sb : Spec.map s = b.left := Spec.homEquiv.symm_apply_apply b.left
  have rs : r ≫ s = Spec.homEquiv t := Spec.map_injective <| by
    rw [Spec.map_comp, sb, show Spec.map (Spec.homEquiv t) = t from Spec.homEquiv.symm_apply_apply t]
    exact b.w
  apply pullback.hom_ext
  · rw [fiberLift_fst,Category.assoc,IsPullback.isoPullback_hom_fst]
    change b.left ≫ Spec.map (CommRingCat.ofHom (eval₂Hom r.hom x)) = _
    rw [← sb, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply ringHom_ext'
    · apply RingHom.ext
      intro z
      change s ((eval₂Hom r.hom x) (C z)) = (MvPolynomial.eval _) ((map (Spec.homEquiv t).hom) (C z))
      rw [eval₂Hom_C, map_C, eval_C]
      exact congr($(rs) z)
    · intro j
      change s ((eval₂Hom r.hom x) (X j)) = (MvPolynomial.eval _) ((map (Spec.homEquiv t).hom) (X j))
      simp
  · rw [fiberLift_snd,Category.assoc,IsPullback.isoPullback_hom_snd,← Spec.map_comp,← Spec.map_id]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun z => (eval_C ..).symm)
theorem samples_affine (R : CommRingCat.{u}) [IsLocalRing R] (n : ℕ) : Samples (affine R n) := by
  classical
  intro ι _ K _ _ t U hU
  let r i := Spec.homEquiv (t i)
  let (i : ι) := (r i).hom.toAlgebra
  let e i := (polynomial_square (t i) n).isoPullback
  let V i := (e i).hom ⁻¹ᵁ U i
  have has (i : ι) : ∃ p : MvPolynomial (Fin n) (K i), p ≠ 0 ∧ PrimeSpectrum.basicOpen p ≤ V i := by
    obtain ⟨x,hx⟩ := (hU i).preimage (e i).hom.homeomorph.surjective
    obtain ⟨_,⟨p,rfl⟩,hp,hi⟩ := Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens (show x ∈ V i from hx)
    exact ⟨p,fun hz => (PrimeSpectrum.mem_basicOpen p x).mp hp (hz ▸ x.asIdeal.zero_mem),hi⟩
  choose p hp hV using has
  obtain ⟨B,_,_,hfin,het,hff,x,good⟩ := CyclotomicAvoidance.exists_parameter (R := R) K p hp
  let rB := CommRingCat.ofHom (algebraMap R B)
  let T := Over.mk (Spec.map rB)
  have fin : IsFinite T.hom := (IsFinite.SpecMap_iff rB).mpr (RingHom.finite_algebraMap.mpr hfin)
  have et : Etale T.hom := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr het)
  have sur : Surjective T.hom := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  refine ⟨T,fin,et,sur,vector rB x,fun i b => ?_⟩
  let s := Spec.homEquiv b.left
  have rs : rB ≫ s = r i := Spec.map_injective (by
    rw [Spec.map_comp,show Spec.map s = b.left from Spec.homEquiv.symm_apply_apply b.left]
    exact b.w.trans (Spec.homEquiv.symm_apply_apply (t i)).symm)
  let a : B →ₐ[R] K i := { s.hom with commutes' := fun z => congr($(rs) z) }
  rw [fiberLift_vector]
  apply hV i
  change (MvPolynomial.eval (fun j => a (x j)) (p i)) ∉ (IsLocalRing.closedPoint (K i)).asIdeal
  exact Ideal.notMem_of_isUnit _ (isUnit_iff_ne_zero.mpr (good i a))
end
end GeometricSampling
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
