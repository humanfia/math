import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ComplexBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartComplex
open scoped TensorProduct
noncomputable section
variable {R V W F : Type*} [CommRing R] [AddCommGroup V] [AddCommGroup W] [AddCommGroup F]
  [Module R V] [Module R W] [Module R F]
/-- When the original differential splits, its augmented kernel consists
of its kernel and one independent copy of the augmentation. -/
def augmentEquiv (d : V →ₗ[R] W) (k : F →ₗ[R] W) (s : W →ₗ[R] V)
    (hs : d.comp s = LinearMap.id) : (d.coprod k).ker ≃ₗ[R] d.ker × F where
  toFun x := (⟨x.val.1 + s (k x.val.2), by
    change d (_ + _) = 0
    rw [map_add, show d (s (k x.val.2)) = k x.val.2 from DFunLike.congr_fun hs _]
    exact x.prop⟩,x.val.2)
  invFun x := ⟨(x.1.val - s (k x.2), x.2), by
    change d (x.1.val - s (k x.2)) + k x.2 = 0
    rw [map_sub, show d (s (k x.2)) = k x.2 from DFunLike.congr_fun hs _,
      LinearMap.mem_ker.mp x.1.prop, sub_add_cancel]⟩
  left_inv x := by apply Subtype.ext; exact Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv x := Prod.ext (Subtype.ext (sub_add_cancel ..)) rfl
  map_add' x y := by
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    change (x.val.1 + y.val.1) + s (k (x.val.2 + y.val.2)) = (x.val.1 + s (k x.val.2)) + (y.val.1 + s (k y.val.2))
    rw [map_add, map_add]; abel
  map_smul' a x := by
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    change a • x.val.1 + s (k (a • x.val.2)) = a • (x.val.1 + s (k x.val.2))
    rw [map_smul, map_smul, smul_add]
variable {S : Type*} [CommRing S] [Algebra R S]
  {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W'] [Module R V'] [Module R W']
  [Module S V'] [Module S W'] [IsScalarTower R S V'] [IsScalarTower R S W']
theorem finite_kernel_baseChange (d : V →ₗ[R] W) (d' : V' →ₗ[S] W')
    (u : V →ₗ[R] V') (v : W →ₗ[R] W') (h : ∀ x, d' (u x) = v (d x))
    (hu : IsBaseChange S u) (hv : IsBaseChange S v)
    {n : ℕ} (k : (Fin n → R) →ₗ[R] W) (s : W →ₗ[R] V × (Fin n → R))
    (hs : (d.coprod k).comp s = LinearMap.id)
    (t : W' →ₗ[S] V') (ht : d'.comp t = LinearMap.id) :
    Nonempty ((S ⊗[R] (d.coprod k).ker) ≃ₗ[S] d'.ker × (Fin n → S)) := by
  let uF := (Algebra.linearMap R S).compLeft (Fin n)
  have huF : IsBaseChange S uF := IsBaseChange.finitePow _ (IsBaseChange.linearMap R S)
  let k' := huF.lift (v.comp k)
  have hk' (x : Fin n → R) : k' (uF x) = v (k x) := huF.lift_eq .. 
  let h' (x : V × (Fin n → R)) : (d'.coprod k') ((u.prodMap uF) x) = v ((d.coprod k) x) := by
    change d' (u x.1) + k' (uF x.2) = v (d x.1 + k x.2)
    rw [map_add,h,hk']
  have hK := (split_baseChange (d.coprod k) (d'.coprod k') (u.prodMap uF) v h'
    (IsBaseChange.prodMap _ _ hu huF) hv s hs).2
  exact ⟨hK.equiv.trans (augmentEquiv d' k' t ht)⟩
/-- All fiber ranks on the surjectivity locus are determined by the rank
of the finite projective augmented kernel. -/
theorem rank_fiber (d : V →ₗ[R] W) {n : ℕ} (k : (Fin n → R) →ₗ[R] W)
    (s : W →ₗ[R] V × (Fin n → R)) (hs : (d.coprod k).comp s = LinearMap.id)
    [Module.Finite R (d.coprod k).ker] [Module.Projective R (d.coprod k).ker]
    (p : PrimeSpectrum R) (hd : Function.Surjective (d.baseChange p.asIdeal.ResidueField)) :
    Module.rankAtStalk (d.coprod k).ker p =
      Module.finrank p.asIdeal.ResidueField (d.baseChange p.asIdeal.ResidueField).ker + n := by
  let K := p.asIdeal.ResidueField
  let d' := d.baseChange K
  obtain ⟨t,ht⟩ := d'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  obtain ⟨e⟩ := finite_kernel_baseChange d d' (TensorProduct.mk R K V 1) (TensorProduct.mk R K W 1)
    (fun x => by simp [d']) (TensorProduct.isBaseChange R V K) (TensorProduct.isBaseChange R W K)
    k s hs t ht
  have : Module.Free K d'.ker := Module.Free.of_divisionRing (K := p.asIdeal.ResidueField) (V := d'.ker)
  have : Module.Finite K d'.ker :=
    Module.Finite.of_surjective ((LinearMap.fst K _ _).comp e.toLinearMap)
      (fun x => ⟨e.symm (x,0), by simp⟩)
  rw [Module.rankAtStalk_eq]
  change Module.finrank K (K ⊗[R] (d.coprod k).ker) = Module.finrank K d'.ker + n
  rw [e.finrank_eq, Module.finrank_prod]
  simp
/-- The locus of field fibers with zero cokernel and prescribed kernel
dimension is open. For effective divisor charts the prescribed dimension is one. -/
theorem isOpen_nonspecial (d : V →ₗ[R] W) [Module.Finite R (W ⧸ d.range)]
    {n : ℕ} (k : (Fin n → R) →ₗ[R] W) (s : W →ₗ[R] V × (Fin n → R))
    (hs : (d.coprod k).comp s = LinearMap.id)
    [Module.Finite R (d.coprod k).ker] [Module.Projective R (d.coprod k).ker] (m : ℕ) :
    IsOpen {p : PrimeSpectrum R | Function.Surjective (d.baseChange p.asIdeal.ResidueField) ∧
      Module.finrank p.asIdeal.ResidueField (d.baseChange p.asIdeal.ResidueField).ker = m} := by
  have := Module.finitePresentation_of_projective R (d.coprod k).ker
  convert! (isOpen_fiber_surjective d).inter
    ((Module.isLocallyConstant_rankAtStalk (R := R) (M := (d.coprod k).ker)).isOpen_fiber (m+n)) using 1
  ext p
  exact and_congr_right fun hp => by change _ ↔ Module.rankAtStalk (d.coprod k).ker p = m + n; rw [rank_fiber d k s hs p hp]; omega
theorem surjective_of_all_fibers (d : V →ₗ[R] W) [Module.Finite R (W ⧸ d.range)]
    (hd : ∀ p : PrimeSpectrum R, Function.Surjective (d.baseChange p.asIdeal.ResidueField)) :
    Function.Surjective d := by
  rw [surjective_iff_cokernel, ← Module.support_eq_empty_iff (R := R)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p
  let K := p.asIdeal.ResidueField
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  exact (surjective_iff d (d.baseChange K) (TensorProduct.mk R K V 1) (TensorProduct.mk R K W 1)
    (fun _ => by simp) (TensorProduct.isBaseChange R V K) (TensorProduct.isBaseChange R W K)).mp (hd p)
/-- On an affine contained in the nonspecial locus the global sections form
a finite projective module of the indicated rank. Their formation commutes
with arbitrary base change by the displayed splitting and `split_baseChange`. -/
theorem kernel_on_nonspecial (d : V →ₗ[R] W) [Module.Projective R V] [Module.Projective R W]
    [Module.Finite R (W ⧸ d.range)] {n : ℕ} (k : (Fin n → R) →ₗ[R] W)
    [Module.Finite R (d.coprod k).ker] {m : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Function.Surjective (d.baseChange p.asIdeal.ResidueField) ∧
      Module.finrank p.asIdeal.ResidueField (d.baseChange p.asIdeal.ResidueField).ker = m) :
    (∃ t : W →ₗ[R] V, d.comp t = LinearMap.id) ∧ Module.Finite R d.ker ∧
      Module.Projective R d.ker ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk d.ker p = m := by
  obtain ⟨t,ht⟩ := d.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (surjective_of_all_fibers d fun p => (hd p).1))
  let e := augmentEquiv d k t ht
  have hf : Module.Finite R d.ker :=
    Module.Finite.of_surjective ((LinearMap.fst R _ _).comp e.toLinearMap)
      (fun x => ⟨e.symm (x,0), by simp⟩)
  have hp := projective_kernel d t ht
  refine ⟨⟨t,ht⟩,hf,hp,fun p => ?_⟩
  let K := p.asIdeal.ResidueField
  have hK := (split_baseChange d (d.baseChange K) (TensorProduct.mk R K V 1)
    (TensorProduct.mk R K W 1) (fun _ => by simp) (TensorProduct.isBaseChange R V K)
    (TensorProduct.isBaseChange R W K) t ht).2
  rw [Module.rankAtStalk_eq]
  exact hK.equiv.finrank_eq.trans (hd p).2
theorem FiniteModel.isOpen {d : V →ₗ[R] W} (h : FiniteModel d) (m : ℕ) :
    IsOpen {p : PrimeSpectrum R | Function.Surjective (d.baseChange p.asIdeal.ResidueField) ∧
      Module.finrank p.asIdeal.ResidueField (d.baseChange p.asIdeal.ResidueField).ker = m} := by
  have := h.cokernel_finite
  obtain ⟨n,k,s,hs,hf,hp⟩ := h.augmentation
  exact isOpen_nonspecial d k s hs m
theorem FiniteModel.kernel {d : V →ₗ[R] W} (h : FiniteModel d) {m : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Function.Surjective (d.baseChange p.asIdeal.ResidueField) ∧
      Module.finrank p.asIdeal.ResidueField (d.baseChange p.asIdeal.ResidueField).ker = m) :
    (∃ t : W →ₗ[R] V, d.comp t = LinearMap.id) ∧ Module.Finite R d.ker ∧
      Module.Projective R d.ker ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk d.ker p = m := by
  obtain ⟨hV,hW,hQ,n,k,s,hs,hK,hP⟩ := h
  exact kernel_on_nonspecial d k hd
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartComplex
