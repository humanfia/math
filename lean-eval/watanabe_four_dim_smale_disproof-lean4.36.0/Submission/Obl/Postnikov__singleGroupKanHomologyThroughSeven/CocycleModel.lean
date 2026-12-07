import Submission.Lib.FiniteEMHomology

/-! Normalized cocycles on standard simplices form a simplicial abelian group.
Its normalized Moore complex is concentrated in the degree of the cocycles. -/

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial
open Submission.Lib.FiniteEMHomology

namespace Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven
noncomputable section

variable (A : Ab.{0}) (k : ℕ)

/-- A normalized cocycle on the simplex with ordered vertex set d. -/
def simplexCocycles (d : SimplexCategory) : AddSubgroup ((⦋k⦌ ⟶ d) → A) where
  carrier := {c | (∀ f : ⦋k⦌ ⟶ d, ¬ Function.Injective f.toOrderHom → c f = 0) ∧
    ∀ f : ⦋k+1⦌ ⟶ d, ∑ i : Fin (k+2), (-1 : ℤ)^i.val • c (SimplexCategory.δ i ≫ f) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro c e ⟨hc,hc'⟩ ⟨he,he'⟩
    exact ⟨fun f h ↦ by simp [hc f h,he f h], fun f ↦ by
      simp only [Pi.add_apply, smul_add,Finset.sum_add_distrib,hc' f,he' f,add_zero]⟩
  neg_mem' := by
    rintro c ⟨hc,hc'⟩
    exact ⟨fun f h ↦ by simp [hc f h], fun f ↦ by
      simp only [Pi.neg_apply, smul_neg,Finset.sum_neg_distrib,hc' f,neg_zero]⟩

def cocycleGroup : SimplicialObject Ab.{0} where
  obj d := AddCommGrpCat.of (simplexCocycles A k d.unop)
  map f := AddCommGrpCat.ofHom {
    toFun c := ⟨fun θ ↦ c.val (θ ≫ f.unop), fun θ h ↦ c.property.1 _ (fun hi ↦ h (fun a b hab ↦ hi (congrArg f.unop.toOrderHom hab))),
      fun θ ↦ by simpa only [Category.assoc] using c.property.2 (θ ≫ f.unop)⟩
    map_zero' := rfl
    map_add' _ _ := rfl }
  map_id d := by ext c θ; simp
  map_comp f g := by ext c θ; simp

abbrev cocycleSet := cocycleGroup A k ⋙ forget Ab

theorem cocycle_eq_small {m : ℕ} (hm : m < k) :
    Subsingleton ((cocycleGroup A k) _⦋m⦌) := by
  refine ⟨fun c e ↦ Subtype.ext (funext (fun θ ↦ ?_))⟩
  have h : ¬ Function.Injective θ.toOrderHom := by
    intro hi
    simpa using (not_le.mpr hm) (by simpa using Fintype.card_le_of_injective θ.toOrderHom hi)
  exact (c.property.1 θ h).trans (e.property.1 θ h).symm

theorem cocycle_eval_injective :
    Function.Injective (fun c : (cocycleGroup A k) _⦋k⦌ ↦ c.val (𝟙 ⦋k⦌)) := by
  intro c e h
  apply Subtype.ext
  funext θ
  by_cases hi : Function.Injective θ.toOrderHom
  · have : Mono θ := SimplexCategory.mono_iff_injective.mpr hi
    rwa [SimplexCategory.eq_id_of_mono θ]
  · exact (c.property.1 θ hi).trans (e.property.1 θ hi).symm

theorem cocycle_faces_ext {m : ℕ} (hm : k < m+1) {c e : (cocycleGroup A k) _⦋m+1⦌}
    (h : ∀ i : Fin (m+2), (cocycleGroup A k).δ i c = (cocycleGroup A k).δ i e) : c = e := by
  apply Subtype.ext
  funext θ
  have hθ : ¬ Function.Surjective θ.toOrderHom := by
    intro hs
    have := Fintype.card_le_of_surjective θ.toOrderHom hs
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨i,ψ,rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hθ
  exact congrArg (fun y : (cocycleGroup A k) _⦋m⦌ ↦ y.val ψ) (h i)

private theorem normalized_high {m : ℕ} (hm : k < m+1) (c : (cocycleGroup A k) _⦋m+1⦌)
    (h : ∀ i : Fin (m+1), (cocycleGroup A k).δ i.succ c = 0) : c = 0 := by
  let G := cocycleGroup A k
  apply cocycle_faces_ext A k hm
  intro i
  rw [map_zero]
  refine Fin.cases ?_ h i
  by_cases he : m = k
  · subst m
    apply cocycle_eval_injective
    have hc := c.property.2 (𝟙 ⦋k+1⦌)
    rw [Fin.sum_univ_succ] at hc
    simp only [Category.comp_id,Fin.val_zero,pow_zero,one_smul] at hc
    have hx (i : Fin (k+1)) : c.val (SimplexCategory.δ i.succ) = 0 := by
      have he := congrArg (fun v : G _⦋k⦌ ↦ v.val (𝟙 _)) (h i)
      change c.val (𝟙 _ ≫ SimplexCategory.δ i.succ) = 0 at he
      simpa only [Category.id_comp] using he
    change c.val (𝟙 _ ≫ SimplexCategory.δ 0) = 0
    simpa only [Category.id_comp, hx, smul_zero, Finset.sum_const_zero, add_zero] using hc
  · have hk : k < m := by omega
    obtain _|m := m
    · omega
    apply cocycle_faces_ext A k hk
    intro i
    rw [map_zero]
    have hc := CategoryTheory.congr_fun (G.δ_comp_δ (i := (0 : Fin (m+2))) (j := i)
      (Fin.zero_le i)) c
    change G.δ i (G.δ 0 c) = 0
    exact hc.symm.trans (by change G.δ 0 ((cocycleGroup A k).δ i.succ c) = 0; rw [h i,map_zero])

private abbrev moore := (normalizedMooreComplex Ab).obj (cocycleGroup A k)

/-- The coefficient group recovered in the cocycle degree. -/
abbrev coefficient := (moore A k).X k

theorem coefficient_finite [Finite A] : Finite (coefficient A k) := by
  let G := cocycleGroup A k
  have : Finite (G _⦋k⦌) := Finite.of_injective _ (cocycle_eval_injective A k)
  let i := (NormalizedMooreComplex.objX G k).arrow
  exact Finite.of_injective i ((AddCommGrpCat.mono_iff_injective i).mp inferInstance)

private theorem normalized_zero (m : ℕ) (hm : m ≠ k) : IsZero ((moore A k).X m) := by
  let G := cocycleGroup A k
  let a := (NormalizedMooreComplex.objX G m).arrow
  have ha := (AddCommGrpCat.mono_iff_injective a).mp inferInstance
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  by_cases hmk : m < k
  · have : Subsingleton (G _⦋m⦌) := cocycle_eq_small A k hmk
    exact ha.subsingleton
  obtain _|m := m
  · omega
  suffices h : ∀ x, a x = 0 from ⟨fun x y ↦ ha ((h x).trans (h y).symm)⟩
  intro x
  apply normalized_high A k (by omega)
  intro i
  have hh : a ≫ G.δ i.succ = 0 := by
    dsimp only [a, NormalizedMooreComplex.objX_add_one]
    rw [← Subobject.factorThru_arrow _ _ (Subobject.finset_inf_arrow_factors Finset.univ
      (fun j : Fin (m+1) ↦ kernelSubobject (G.δ j.succ)) i (Finset.mem_univ _)),
      Category.assoc,kernelSubobject_arrow_comp,comp_zero]
    rfl
  exact CategoryTheory.congr_fun hh x

theorem cocycleModel_iso : Nonempty (cocycleGroup A k ≅ em (coefficient A k) k) := by
  let C := moore A k
  let S := (HomologicalComplex.single Ab (ComplexShape.down ℕ) k).obj (C.X k)
  have e (i : ℕ) : Nonempty (C.X i ≅ S.X i) := by
    by_cases hi : i = k
    · subst i
      exact ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) k _).symm⟩
    · exact ⟨(normalized_zero A k i hi).iso
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) k _ i hi)⟩
  let iso : C ≅ S := HomologicalComplex.Hom.isoOfComponents (fun i ↦ (e i).some) (by
    intro i j hij
    by_cases hi : i = k
    · have hj : j ≠ k := by change j+1 = i at hij; omega
      apply (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) k _ j hj).eq_of_tgt
    · apply (normalized_zero A k i hi).eq_of_src)
  exact ⟨Abelian.DoldKan.equivalence.unitIso.app _ ≪≫ Abelian.DoldKan.equivalence.inverse.mapIso iso⟩

end
end Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven
