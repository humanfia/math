import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GeometricEuler
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.NonspecialLocus
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height
namespace EulerIndex
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open scoped TensorProduct
noncomputable section
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [AddCommGroup W]
  [Module R V] [Module R W]
private theorem index_augment {k V W F : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup F] [Module k F] [Module.Finite k F]
    (d : V →ₗ[k] W) (a : F →ₗ[k] W) (hs : Function.Surjective (d.coprod a))
    [Module.Finite k (d.coprod a).ker] :
    d.index = (Module.finrank k (d.coprod a).ker : ℤ) - Module.finrank k F := by
  let i := LinearMap.inl k V F
  let p := LinearMap.snd k V F
  have hi : Function.Injective i := LinearMap.inl_injective
  have eq : i.range = p.ker := LinearMap.range_inl k V F
  let e := (Submodule.quotEquivOfEq _ _ eq).trans (p.quotKerEquivOfSurjective
    LinearMap.snd_surjective)
  have : Module.Finite k ((V × F) ⧸ i.range) := Module.Finite.equiv e.symm
  have : Module.Finite k i.ker := by rw [LinearMap.ker_eq_bot.mpr hi]; infer_instance
  have : Module.Finite k (W ⧸ (d.coprod a).range) := by
    rw [LinearMap.range_eq_top.mpr hs]; infer_instance
  have he : (d.coprod a).comp i = d := by ext v; simp [i]
  nth_rw 1 [← he]
  rw [LinearMap.index_comp, LinearMap.index_of_surjective hs,
    LinearMap.index_of_injective hi, e.finrank_eq, sub_eq_add_neg]
private theorem index_field {K : Type*} [Field K] [Algebra R K]
    {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W'] [Module R V'] [Module R W']
    [Module K V'] [Module K W'] [IsScalarTower R K V'] [IsScalarTower R K W']
    (d : V →ₗ[R] W) (d' : V' →ₗ[K] W') (u : V →ₗ[R] V') (v : W →ₗ[R] W')
    (h : ∀ x, d' (u x) = v (d x)) (hu : IsBaseChange K u) (hv : IsBaseChange K v)
    {n : ℕ} (a : (Fin n → R) →ₗ[R] W) (s : W →ₗ[R] V × (Fin n → R))
    (hs : (d.coprod a).comp s = LinearMap.id) [Module.Finite R (d.coprod a).ker]
    [Module.Projective R (d.coprod a).ker] :
    d'.index = (Module.rankAtStalk (d.coprod a).ker
      ((PrimeSpectrum.comap (algebraMap R K)) ⟨⊥, Ideal.isPrime_bot⟩) : ℤ) - n := by
  let uF := (Algebra.linearMap R K).compLeft (Fin n)
  have hF : IsBaseChange K uF := IsBaseChange.finitePow _ (IsBaseChange.linearMap R K)
  let b := hF.lift (v.comp a)
  have hab (z : V × (Fin n → R)) :
      (d'.coprod b) ((u.prodMap uF) z) = v ((d.coprod a) z) := by
    change d' (u z.1) + b (uF z.2) = v (d z.1 + a z.2)
    rw [map_add,h,hF.lift_eq]
    rfl
  obtain ⟨⟨t,ht⟩,hb⟩ := ChartComplex.split_baseChange (d.coprod a) (d'.coprod b)
    (u.prodMap uF) v hab (IsBaseChange.prodMap _ _ hu hF) hv s hs
  have surj : Function.Surjective (d'.coprod b) := fun w ↦ ⟨t w, DFunLike.congr_fun ht w⟩
  have : Module.Finite K (d'.coprod b).ker := Module.Finite.equiv hb.equiv
  have hr := Module.rankAtStalk_isBaseChange hb (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  rw [Module.rankAtStalk_eq_finrank_of_free] at hr
  rw [index_augment d' b surj, ← hr]
  simp
theorem index_of_baseChange {K : Type*} [Field K] [Algebra R K]
    {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W'] [Module R V'] [Module R W']
    [Module K V'] [Module K W'] [IsScalarTower R K V'] [IsScalarTower R K W']
    (d : V →ₗ[R] W) (hd : ChartComplex.FiniteModel d) (d' : V' →ₗ[K] W')
    (u : V →ₗ[R] V') (v : W →ₗ[R] W') (h : ∀ x, d' (u x) = v (d x))
    (hu : IsBaseChange K u) (hv : IsBaseChange K v) :
    d'.index = (d.baseChange K).index := by
  obtain ⟨n,a,s,hs,hF,hP⟩ := hd.augmentation
  exact (index_field d d' u v h hu hv a s hs).trans
    (index_field d (d.baseChange K) (TensorProduct.mk R K V 1) (TensorProduct.mk R K W 1)
      (fun x ↦ by simp) (TensorProduct.isBaseChange R V K) (TensorProduct.isBaseChange R W K) a s hs).symm
/-- Any specialization to a field of a finite-model differential over a
domain has the same index, including specializations with nonzero cokernel. -/
theorem constant [IsDomain R] (d : V →ₗ[R] W) (hd : ChartComplex.FiniteModel d) :
    ∃ i : ℤ, ∀ (K : Type*) [Field K] [Algebra R K], (d.baseChange K).index = i := by
  obtain ⟨n,a,s,hs,hF,hP⟩ := hd.augmentation
  let G := (d.coprod a).ker
  let p : PrimeSpectrum R := ⟨⊥,Ideal.isPrime_bot⟩
  refine ⟨(Module.rankAtStalk G p : ℤ) - n, fun K _ _ ↦ ?_⟩
  rw [index_field d (d.baseChange K) (TensorProduct.mk R K V 1) (TensorProduct.mk R K W 1)
    (fun x ↦ by simp) (TensorProduct.isBaseChange R V K) (TensorProduct.isBaseChange R W K) a s hs]
  let q : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R K) ⟨⊥,Ideal.isPrime_bot⟩
  exact congrArg (fun z : ℕ ↦ (z : ℤ) - n)
    (Module.rankAtStalk_eq_of_le_of_finite_of_flat G (p := p) (q := q) (show (⊥ : Ideal R) ≤ _ from bot_le)).symm
end
end EulerIndex
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height
