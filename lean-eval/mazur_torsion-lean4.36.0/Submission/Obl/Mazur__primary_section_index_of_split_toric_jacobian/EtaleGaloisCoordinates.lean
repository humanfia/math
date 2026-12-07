import Mathlib
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer.EtaleCoordinates
open scoped TensorProduct
open Module
universe u
noncomputable section
variable {K L C : Type u} [Field K] [Field L] [Algebra K L]
  [CommRing C] [Algebra K C] [Module.Finite K C] [Algebra.Etale K C]
private abbrev evaluate (x : C →ₐ[K] L) : L ⊗[K] C →ₐ[L] L := AlgHom.liftEquiv K L C L x
variable (K L C) [IsAlgClosed L]
/-- After base change to an algebraically closed field, a finite étale algebra
is the algebra of functions on its geometric points. -/
def coordinates : L ⊗[K] C ≃ₐ[L] (C →ₐ[K] L) → L := by
  let P := L ⊗[K] C
  let e := (AlgHom.liftEquiv K L C L).trans (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum L P)
  exact (Algebra.FormallyEtale.equivPiOfIsSepClosed L P).trans
    (AlgEquiv.piCongrLeft' L (fun _ ↦ L) e.symm)
variable {K L C}
omit [Module.Finite K C] in
private theorem coordinates_apply (z : L ⊗[K] C) (x : C →ₐ[K] L) :
    coordinates K L C z x = evaluate x z := by
  let f := evaluate x
  let p : PrimeSpectrum L := ⊥
  have he : Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum L _ f = p.comap f := by
    ext : 1
    rfl
  change Algebra.FormallyEtale.equivPiOfIsSepClosed L _ z
    (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum L _ f) = f z
  rw [he, Algebra.FormallyEtale.equivPiOfIsSepClosed_comap,
    Algebra.FormallyEtale.equivPiOfIsSepClosed_self_apply]
omit [Module.Finite K C] in
/-- Geometric evaluations detect equality in a finite étale algebra. -/
theorem ext {c d : C} (eq : ∀ x : C →ₐ[K] L, x c = x d) : c = d := by
  apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap K L).injective
  apply (coordinates K L C).injective
  ext x
  simpa only [coordinates_apply, Algebra.TensorProduct.includeRight_apply, evaluate,
    AlgHom.liftEquiv_tmul, one_smul] using eq x
private abbrev conjugate (g : Gal(L/K)) : L ⊗[K] C →ₐ[K] L ⊗[K] C :=
  Algebra.TensorProduct.map g.toAlgHom (AlgHom.id K C)
omit [Algebra.Etale K C] [Module.Finite K C] [IsAlgClosed L] in
private theorem conjugate_eval (z : L ⊗[K] C) (g : Gal(L/K)) (x : C →ₐ[K] L) :
    evaluate (g.toAlgHom.comp x) (conjugate g z) = g (evaluate x z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    simp only [conjugate, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, evaluate,
      AlgHom.liftEquiv_tmul, smul_eq_mul, AlgHom.comp_apply, map_mul]
    rfl
  | add z w hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]
omit [Algebra.Etale K C] [Module.Finite K C] [IsAlgClosed L] in
private theorem conjugate_coord {ι : Type*} (b : Basis ι K C) (i : ι)
    (z : L ⊗[K] C) (g : Gal(L/K)) :
    (b.baseChange L).coord i (conjugate g z) = g ((b.baseChange L).coord i z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    simp only [conjugate, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Basis.coord_apply,
      Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul, g.commutes]
    rfl
  | add z w hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]
variable [IsGalois K L]
omit [Algebra.Etale K C] [IsAlgClosed L] in
private theorem descends {z : L ⊗[K] C} (hz : ∀ g : Gal(L/K), conjugate g z = z) :
    ∃ c : C, z = (1 : L) ⊗ₜ[K] c := by
  classical
  let I := Module.Free.ChooseBasisIndex K C
  let b := Module.Free.chooseBasis K C
  let v (i : I) := (b.baseChange L).coord i z
  have hv (i : I) : v i ∈ Set.range (algebraMap K L) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun g ↦
      (conjugate_coord b i z g).symm.trans (congrArg ((b.baseChange L).coord i) (hz g))
  choose w hw using hv
  let c := b.equivFun.symm w
  have hc (i : I) : b.repr c i = w i := congrFun (b.equivFun.apply_symm_apply w) i
  refine ⟨c, (b.baseChange L).repr.injective ?_⟩
  ext i
  rw [Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, hc]
  exact (hw i).symm
/-- A Galois-equivariant function on the geometric points of a finite étale
algebra is evaluation at a unique element of the algebra. -/
theorem interpolate (f : (C →ₐ[K] L) → L)
    (hf : ∀ (g : Gal(L/K)) x, f (g.toAlgHom.comp x) = g (f x)) :
    ∃! c : C, ∀ x : C →ₐ[K] L, x c = f x := by
  let z := (coordinates K L C).symm f
  have hz (x : C →ₐ[K] L) : evaluate x z = f x :=
    (coordinates_apply z x).symm.trans (congrFun ((coordinates K L C).apply_symm_apply f) x)
  have fixed (g : Gal(L/K)) : conjugate g z = z := by
    apply (coordinates K L C).injective
    ext x
    let y := g.symm.toAlgHom.comp x
    have hy : g.toAlgHom.comp y = x := AlgHom.ext fun a ↦ g.apply_symm_apply (x a)
    rw [coordinates_apply, coordinates_apply, ← hy, conjugate_eval, hz y, hz (g.toAlgHom.comp y)]
    exact (hf g y).symm
  obtain ⟨c, hc⟩ := descends fixed
  have H (x : C →ₐ[K] L) : x c = f x := by
    have hx := hz x
    rwa [hc, evaluate, AlgHom.liftEquiv_tmul, one_smul] at hx
  exact ⟨c, H, fun d hd ↦ ext (fun x ↦ (hd x).trans (H x).symm)⟩
variable {D : Type u} [CommRing D] [Algebra K D]
/-- Galois-equivariant maps out of the geometric points of a finite étale
algebra are induced by algebra homomorphisms in the opposite direction. -/
theorem hom_of_equivariant (f : (C →ₐ[K] L) → (D →ₐ[K] L))
    (hf : ∀ (g : Gal(L/K)) x, f (g.toAlgHom.comp x) = g.toAlgHom.comp (f x)) :
    ∃ t : D →ₐ[K] C, ∀ x, x.comp t = f x := by
  classical
  have hf' (d : D) := interpolate (fun x ↦ f x d)
    (fun g x ↦ DFunLike.congr_fun (hf g x) d)
  choose t ht using fun d ↦ (hf' d).exists
  let u : D →ₐ[K] C := {
    toFun := t
    map_zero' := ext (L := L) fun x ↦ (ht 0 x).trans (by simp)
    map_one' := ext (L := L) fun x ↦ (ht 1 x).trans (by simp)
    map_add' d e := ext (L := L) fun x ↦ by
      rw [ht, map_add, map_add, ht, ht]
    map_mul' d e := ext (L := L) fun x ↦ by
      rw [ht, map_mul, map_mul, ht, ht]
    commutes' k := ext (L := L) fun x ↦ (ht _ x).trans
      (((f x).commutes k).trans (x.commutes k).symm) }
  exact ⟨u, fun x ↦ AlgHom.ext fun d ↦ ht d x⟩
/-- Isomorphisms of the geometric point sets respecting Galois action
induce isomorphisms of finite étale coordinate algebras. -/
theorem equiv_of_equivariant [Module.Finite K D] [Algebra.Etale K D]
    (f : (C →ₐ[K] L) ≃ (D →ₐ[K] L))
    (hf : ∀ (g : Gal(L/K)) x, f (g.toAlgHom.comp x) = g.toAlgHom.comp (f x)) :
    ∃ t : D ≃ₐ[K] C, ∀ x, x.comp t.toAlgHom = f x := by
  obtain ⟨u, hu⟩ := hom_of_equivariant f hf
  obtain ⟨v, hv⟩ := hom_of_equivariant f.symm (fun g x ↦ by
    apply f.injective
    rw [Equiv.apply_symm_apply, hf, Equiv.apply_symm_apply])
  let e : D ≃ₐ[K] C := AlgEquiv.ofAlgHom u v
    (AlgHom.ext fun c ↦ ext (L := L) fun x ↦ by
      have eq := (congrArg (·.comp v) (hu x)).trans ((hv (f x)).trans (f.symm_apply_apply x))
      exact DFunLike.congr_fun eq c)
    (AlgHom.ext fun d ↦ ext (L := L) fun x ↦ by
      have eq := (congrArg (·.comp u) (hv x)).trans ((hu (f.symm x)).trans (f.apply_symm_apply x))
      exact DFunLike.congr_fun eq d)
  exact ⟨e, hu⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer.EtaleCoordinates
