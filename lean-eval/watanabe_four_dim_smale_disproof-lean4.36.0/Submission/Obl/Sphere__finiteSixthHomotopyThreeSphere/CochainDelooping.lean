import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFibration

/-! # Delooping normalized cocycles by the coboundary

Normalized cochains on the standard simplices form a contractible simplicial
abelian group. Its coboundary is onto in every degree, and the kernel is the
simplicial group of normalized cocycles in the previous degree. -/

open CategoryTheory Opposite SSet AlgebraicTopology MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
open Submission.Lib.KanPostnikovSection

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFibration

noncomputable section

variable (A : Type) [AddCommGroup A] (k : ℕ)

/-- Normalized simplicial k-cochains on one standard simplex. -/
def simplexCochains (d : SimplexCategory) : AddSubgroup ((⦋k⦌ ⟶ d) → A) where
  carrier := {z | ∀ θ : ⦋k⦌ ⟶ d, ¬ Function.Injective θ.toOrderHom → z θ = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy θ h; simp [hx θ h, hy θ h]
  neg_mem' := by intro x hx θ h; simp [hx θ h]

def pullCochain {d e : SimplexCategory} (f : d ⟶ e) :
    simplexCochains A k e →+ simplexCochains A k d where
  toFun x := ⟨fun g ↦ x.val (g ≫ f), fun g h ↦ x.property _ (fun inj ↦
    h (Function.Injective.of_comp (f := f.toOrderHom) (g := g.toOrderHom) inj))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def cochainGroup : SimplicialObject Ab.{0} where
  obj d := AddCommGrpCat.of (simplexCochains A k d.unop)
  map f := AddCommGrpCat.ofHom (pullCochain A k f.unop)
  map_id d := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    funext f
    change x.val (f ≫ 𝟙 _) = x.val f
    rw [Category.comp_id]
  map_comp _ _ := rfl

abbrev cochains := cochainGroup A k ⋙ forget Ab

private def allCochains (d : SimplexCategory) : CosimplicialObject Ab.{0} where
  obj t := AddCommGrpCat.of ((t ⟶ d) → A)
  map f := AddCommGrpCat.ofHom {
    toFun x g := x (f ≫ g)
    map_zero' := rfl
    map_add' _ _ := rfl }
  map_id t := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    funext g
    exact congrArg x (Category.id_comp g)
  map_comp _ _ := rfl

variable {A k}

private def differential {d : SimplexCategory} (z : (⦋k⦌ ⟶ d) → A) (f : ⦋k+1⦌ ⟶ d) : A :=
  ∑ i : Fin (k+2), (-1 : ℤ)^i.val • z (SimplexCategory.δ i ≫ f)

private theorem differential_eq {d : SimplexCategory} (z : (⦋k⦌ ⟶ d) → A) (f : ⦋k+1⦌ ⟶ d) :
    differential z f = (AlternatingCofaceMapComplex.objD (allCochains A d) k z) f := by
  let ev : ((allCochains A d).obj ⦋k⦌ ⟶ (allCochains A d).obj ⦋k+1⦌) →+ A :=
    ⟨⟨fun t ↦ t z f, rfl⟩, fun _ _ ↦ rfl⟩
  change _ = ev (∑ i : Fin (k+2), (-1 : ℤ)^i.val • (allCochains A d).δ i)
  rw [map_sum]
  simp_rw [map_zsmul]
  rfl

private theorem differential_closed {d : SimplexCategory} (z : (⦋k⦌ ⟶ d) → A)
    (f : ⦋k+2⦌ ⟶ d) :
    differential (differential z) f = 0 := by
  rw [differential_eq, show differential z = AlternatingCofaceMapComplex.objD (allCochains A d) k z
    from funext (differential_eq z)]
  exact congrFun (CategoryTheory.congr_fun (AlternatingCofaceMapComplex.d_squared (allCochains A d) k) z) f

/-- Except for its two sections, composing a face with a basic degeneracy
identifies a pair of distinct vertices. -/
private theorem degenerate_other_face (i : Fin (k+2)) (j : Fin (k+1))
    (h₁ : i ≠ j.castSucc) (h₂ : i ≠ j.succ) :
    ¬ Function.Injective ((SimplexCategory.δ i ≫ SimplexCategory.σ j).toOrderHom) := by
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq (Ne.symm h₁)
  obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq (Ne.symm h₂)
  intro hi
  have he : a = b := hi (show j.predAbove (i.succAbove a) = j.predAbove (i.succAbove b) by
    rw [ha, hb]; simp)
  exact (show j.castSucc ≠ j.succ from (show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne) (ha.symm.trans (he ▸ hb))

private theorem differential_normalized {d : SimplexCategory} (z : simplexCochains A k d)
    (θ : ⦋k+1⦌ ⟶ d) (hn : ¬ Function.Injective θ.toOrderHom) : differential z.val θ = 0 := by
  obtain ⟨j,f,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hn
  let t (i : Fin (k+2)) := (-1 : ℤ)^i.val • z.val (SimplexCategory.δ i ≫ SimplexCategory.σ j ≫ f)
  have vanish (i : Fin (k+2)) (h₁ : i ≠ j.castSucc) (h₂ : i ≠ j.succ) : t i = 0 := by
    apply smul_eq_zero_of_right
    exact z.property _ (fun hi ↦ degenerate_other_face i j h₁ h₂
      (Function.Injective.of_comp (f := f.toOrderHom) hi))
  change ∑ i, t i = 0
  rw [← Finset.add_sum_erase _ t (Finset.mem_univ j.castSucc)]
  rw [Finset.sum_eq_single j.succ]
  · simp [t, SimplexCategory.δ_comp_σ_self_assoc, SimplexCategory.δ_comp_σ_succ_assoc, pow_succ]
  · intro i hi h₂
    exact vanish i (by simpa using hi) h₂
  · simp [(show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne']

/-- The coboundary at a single standard simplex. -/
def coboundaryAt (d : SimplexCategory) : simplexCochains A k d →+ simplexCocycles A (k+1) d where
  toFun z := ⟨differential z.val, differential_normalized z, differential_closed z.val⟩
  map_zero' := by apply Subtype.ext; funext f; simp [differential]
  map_add' a b := by apply Subtype.ext; funext f; simp [differential, smul_add, Finset.sum_add_distrib]

/-- Coboundary as a morphism of simplicial abelian groups. -/
def coboundary (A : Type) [AddCommGroup A] (k : ℕ) : cochainGroup A k ⟶ targetGroup A (k+1) where
  app d := AddCommGrpCat.ofHom (coboundaryAt d.unop)
  naturality d e f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    apply Subtype.ext
    funext θ
    rfl

private abbrev cone {m : ℕ} {d : SimplexCategory} (f : ⦋m⦌ ⟶ d) :=
  SSet.Augmented.StandardSimplex.shift f

private theorem cone_face_zero {m : ℕ} {d : SimplexCategory} (f : ⦋m⦌ ⟶ d) :
    SimplexCategory.δ 0 ≫ cone f = f := by
  apply SimplexCategory.Hom.ext
  ext i : 2
  change Augmented.StandardSimplex.shiftFun f.toOrderHom ((0 : Fin (m+2)).succAbove i) = _
  simp

private theorem cone_face_succ {m : ℕ} {d : SimplexCategory}
    (f : ⦋m+1⦌ ⟶ d) (i : Fin (m+2)) :
    SimplexCategory.δ i.succ ≫ cone f = cone (SimplexCategory.δ i ≫ f) := by
  apply SimplexCategory.Hom.ext
  ext j : 2
  dsimp [SimplexCategory.δ, cone]
  cases j using Fin.cases <;> simp <;> rfl

private theorem cone_noninjective {m : ℕ} {d : SimplexCategory} (f : ⦋m⦌ ⟶ d)
    (hn : ¬ Function.Injective f.toOrderHom) : ¬ Function.Injective (cone f).toOrderHom := by
  intro hi
  exact hn (fun a b h ↦ Fin.succ_injective _ (hi (a₁ := a.succ) (a₂ := b.succ) h))

/-- Coning a simplex to its initial vertex gives a primitive of a positive-degree cocycle. -/
theorem coboundary_surjective (d : SimplexCategoryᵒᵖ) :
    Function.Surjective ((coboundary A k).app d) := by
  intro z
  refine ⟨⟨fun f ↦ z.val (cone f), fun f h ↦ z.property.1 _ (cone_noninjective f h)⟩, ?_⟩
  apply Subtype.ext
  funext θ
  have h := z.property.2 (cone θ)
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, pow_zero, one_smul, cone_face_zero, Fin.val_succ, pow_succ,
    mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, cone_face_succ] at h
  change differential (fun f ↦ z.val (cone f)) θ = z.val θ
  apply Eq.symm
  apply eq_of_sub_eq_zero
  simpa only [sub_eq_add_neg, differential] using h

/-- Regard a cocycle as a cochain. -/
def cocycleInclusion (A : Type) [AddCommGroup A] (k : ℕ) : targetGroup A k ⟶ cochainGroup A k where
  app _ := AddCommGrpCat.ofHom {
    toFun x := ⟨x.val, x.property.1⟩
    map_zero' := rfl
    map_add' _ _ := rfl }
  naturality _ _ _ := rfl

theorem cocycleInclusion_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((cocycleInclusion A k).app d) := fun _ _ e ↦ Subtype.ext (congrArg (fun z : (cochainGroup A k).obj d ↦ z.val) e)

theorem coboundary_exact (d : SimplexCategoryᵒᵖ) (x : (cochainGroup A k).obj d) :
    (coboundary A k).app d x = 0 ↔ x ∈ Set.range ((cocycleInclusion A k).app d) := by
  constructor
  · intro h
    exact ⟨⟨x.val, x.property, fun f ↦ congrFun (congrArg Subtype.val h) f⟩, rfl⟩
  · rintro ⟨z,rfl⟩
    exact Subtype.ext (funext z.property.2)

/-- Switch on a cochain when the first vertex of the restricted simplex has time one. -/
def cochainContraction (A : Type) [AddCommGroup A] (k : ℕ) :
    cochains A k ⊗ Δ[1] ⟶ cochains A k where
  app d := ↾fun z ↦ ⟨fun f ↦ if (stdSimplex.objEquiv z.2) (f 0) = 0 then 0 else z.1.val f,
    fun f h ↦ by simp [z.1.property _ h]⟩
  naturality _ _ _ := rfl

theorem cochainContraction_zero :
    cylinderEnd (cochains A k) 0 ≫ cochainContraction A k =
      SSet.const (0 : (cochainGroup A k) _⦋0⦌) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  funext θ
  rfl

theorem cochainContraction_one :
    cylinderEnd (cochains A k) 1 ≫ cochainContraction A k = 𝟙 _ := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  funext θ
  rfl

variable (A) (k)

/-- Cocycles valued in a product are tuples of cocycles. -/
def coefficientPiAt (ι : Type) (d : SimplexCategory) :
    simplexCocycles (ι → A) k d ≃+ (ι → simplexCocycles A k d) where
  toFun z i := ⟨fun θ ↦ z.val θ i, fun θ h ↦ congrFun (z.property.1 θ h) i,
    fun θ ↦ by simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
      using congrFun (z.property.2 θ) i⟩
  invFun z := ⟨fun θ i ↦ (z i).val θ, fun θ h ↦ funext (fun i ↦ (z i).property.1 θ h),
    fun θ ↦ by
      funext i
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using (z i).property.2 θ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Objectwise products of copies of a simplicial set, with componentwise operators. -/
def power (Y : SSet.{0}) (ι : Type) : SSet.{0} where
  obj d := ι → Y.obj d
  map f := ↾fun z i ↦ Y.map f (z i)
  map_id _ := by ext z i; exact Y.map_id_apply _ _
  map_comp _ _ := by ext z i; exact Y.map_comp_apply _ _ _

/-- The normalized cocycle model commutes with powers of the coefficient group. -/
def coefficientPiIso (ι : Type) : target (ι → A) k ≅ power (target A k) ι :=
  NatIso.ofComponents (fun d ↦ (coefficientPiAt A k ι d.unop).toEquiv.toIso)
    (fun _ ↦ rfl)

end
end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFibration
