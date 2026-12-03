import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Group.ForwardDiff
import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.TensorPowerAcyclic

/-!
# The levelwise group algebra of a simplicial abelian group

For a simplicial abelian group `A`, the free rational module on its simplices,
`groupAlgebra A = (A ⋙ forget) ⋙ ModuleCat.free ℚ`, is levelwise the group algebra
`ℚ[A_p]`. Its alternating face complex computes the rational homology of the
underlying simplicial set.

The diagonal `x ↦ x ⊗ x`, the multiplication `x ⊗ y ↦ x + y`, the augmentation
`x ↦ 1` and the unit `1 ↦ 0` are simplicial maps. The `r`-th cross effect
`∑ₖ (-1)^(r-k) C(r,k) [k]` of the multiplication maps `[k] : x ↦ k • x` satisfies
`Π (r + 1) = diag ≫ (Π r ⊗ e) ≫ mul`, where `e = 1 - unit ∘ aug`, so it factors
through the `r`-th tensor power of the augmentation ideal. When `A` has a single
vertex the augmentation ideal vanishes in degree zero, and tensor connectivity
kills the cross effect on homology below degree `r`.
-/

open CategoryTheory MonoidalCategory Limits Opposite
open scoped Simplicial

noncomputable section

namespace Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
namespace GroupRing

/-! ### Structure maps on free modules -/

/-- Maps out of a tensor product of free modules agree if they agree on generators. -/
lemma free_tensor_ext {S T : Type} {M : ModuleCat.{0} ℚ}
    {φ ψ : (ModuleCat.free ℚ).obj S ⊗ (ModuleCat.free ℚ).obj T ⟶ M}
    (h : ∀ s t, φ (ModuleCat.freeMk s ⊗ₜ ModuleCat.freeMk t) =
      ψ (ModuleCat.freeMk s ⊗ₜ ModuleCat.freeMk t)) :
    φ = ψ := by
  rw [← cancel_epi (Functor.OplaxMonoidal.δ (ModuleCat.free ℚ) S T)]
  ext ⟨s, t⟩
  simpa using h s t

/-- The diagonal `x ↦ x ⊗ x` of a free module. -/
def diagApp (S : Type) :
    (ModuleCat.free ℚ).obj S ⟶ (ModuleCat.free ℚ).obj S ⊗ (ModuleCat.free ℚ).obj S :=
  (ModuleCat.free ℚ).map (↾fun x => (x, x)) ≫ Functor.OplaxMonoidal.δ (ModuleCat.free ℚ) S S

@[simp]
lemma diagApp_freeMk (S : Type) (x : S) :
    diagApp S (ModuleCat.freeMk x) = ModuleCat.freeMk x ⊗ₜ ModuleCat.freeMk x := by
  simp only [diagApp, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.free_map_apply]
  exact ModuleCat.free_δ_freeMk (R := ℚ) (X := S) (Y := S) (x, x)

/-- The multiplication `x ⊗ y ↦ x + y` of a group algebra. -/
def mulApp (G : AddCommGrpCat.{0}) :
    (ModuleCat.free ℚ).obj G ⊗ (ModuleCat.free ℚ).obj G ⟶ (ModuleCat.free ℚ).obj G :=
  Functor.LaxMonoidal.μ (ModuleCat.free ℚ) G G ≫
    (ModuleCat.free ℚ).map (↾fun z : G × G => z.1 + z.2)

@[simp]
lemma mulApp_freeMk (G : AddCommGrpCat.{0}) (x y : G) :
    mulApp G (ModuleCat.freeMk x ⊗ₜ ModuleCat.freeMk y) = ModuleCat.freeMk (x + y) := by
  simp only [mulApp, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [ModuleCat.free_μ_freeMk_tmul_freeMk]
  exact ModuleCat.free_map_apply (R := ℚ) _ (x, y)

/-- The augmentation `x ↦ 1` of a free module. -/
def augApp (S : Type) : (ModuleCat.free ℚ).obj S ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
  (ModuleCat.free ℚ).map (↾fun _ => PUnit.unit) ≫ Functor.OplaxMonoidal.η (ModuleCat.free ℚ)

@[simp]
lemma augApp_freeMk (S : Type) (x : S) : augApp S (ModuleCat.freeMk x) = (1 : ℚ) := by
  simp only [augApp, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.free_map_apply]
  exact ModuleCat.free_η_freeMk (R := ℚ) PUnit.unit

/-- The unit `1 ↦ 0` of a group algebra. -/
def unitApp (G : AddCommGrpCat.{0}) : 𝟙_ (ModuleCat.{0} ℚ) ⟶ (ModuleCat.free ℚ).obj G :=
  Functor.LaxMonoidal.ε (ModuleCat.free ℚ) ≫ (ModuleCat.free ℚ).map (↾fun _ => (0 : G))

@[simp]
lemma unitApp_one (G : AddCommGrpCat.{0}) :
    unitApp G (1 : ℚ) = ModuleCat.freeMk (0 : G) := by
  simp only [unitApp, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [ModuleCat.free_ε_one]
  exact ModuleCat.free_map_apply (R := ℚ) _ PUnit.unit

/-! ### The simplicial group algebra -/

variable (A : SimplicialObject AddCommGrpCat.{0})

/-- The free rational simplicial module on the simplices of `A`. -/
abbrev groupAlgebra : SimplicialObject (ModuleCat.{0} ℚ) :=
  (A ⋙ forget AddCommGrpCat.{0}) ⋙ ModuleCat.free ℚ

/-- The map induced by a morphism of simplicial abelian groups. -/
abbrev groupAlgebraMap {A B : SimplicialObject AddCommGrpCat.{0}} (f : A ⟶ B) :
    groupAlgebra A ⟶ groupAlgebra B :=
  Functor.whiskerRight (Functor.whiskerRight f (forget AddCommGrpCat.{0})) (ModuleCat.free ℚ)

/-- The generator of the group algebra given by a simplex. -/
abbrev gen {p : SimplexCategoryᵒᵖ} (x : A.obj p) : (groupAlgebra A).obj p :=
  ModuleCat.freeMk x

lemma groupAlgebra_hom_ext {p : SimplexCategoryᵒᵖ} {M : ModuleCat.{0} ℚ}
    {f g : (groupAlgebra A).obj p ⟶ M} (h : ∀ x : A.obj p, f (gen A x) = g (gen A x)) :
    f = g :=
  ModuleCat.free_hom_ext h

lemma groupAlgebraMap_freeMk {A B : SimplicialObject AddCommGrpCat.{0}} (f : A ⟶ B)
    (p : SimplexCategoryᵒᵖ) (x : A.obj p) :
    (groupAlgebraMap f).app p (ModuleCat.freeMk x) = ModuleCat.freeMk (f.app p x) := by
  dsimp [groupAlgebraMap]
  simp

lemma groupAlgebra_map_freeMk {p p' : SimplexCategoryᵒᵖ} (g : p ⟶ p') (x : A.obj p) :
    (groupAlgebra A).map g (ModuleCat.freeMk x) = ModuleCat.freeMk (A.map g x) := by
  dsimp
  simp

/-- Multiplication by `k` on `A`, on the group algebra. -/
abbrev power (k : ℕ) : groupAlgebra A ⟶ groupAlgebra A := groupAlgebraMap (k • 𝟙 A)

lemma power_freeMk (k : ℕ) (p : SimplexCategoryᵒᵖ) (x : A.obj p) :
    (power A k).app p (ModuleCat.freeMk x) = ModuleCat.freeMk (k • x) := by
  rw [groupAlgebraMap_freeMk]
  rfl

/-- The levelwise diagonal. -/
def diag : groupAlgebra A ⟶ groupAlgebra A ⊗ groupAlgebra A where
  app p := diagApp _
  naturality p p' g := by
    dsimp
    apply ModuleCat.free_hom_ext
    intro x
    simp

/-- The levelwise multiplication of group algebras. -/
def mul : groupAlgebra A ⊗ groupAlgebra A ⟶ groupAlgebra A where
  app p := mulApp (A.obj p)
  naturality p p' g := by
    dsimp
    apply free_tensor_ext
    intro x y
    simp

/-- The levelwise augmentation. -/
def aug : groupAlgebra A ⟶ 𝟙_ (SimplicialObject (ModuleCat.{0} ℚ)) where
  app p := augApp _
  naturality p p' g := by
    dsimp
    apply ModuleCat.free_hom_ext
    intro x
    simp

/-- The levelwise unit. -/
def unit : 𝟙_ (SimplicialObject (ModuleCat.{0} ℚ)) ⟶ groupAlgebra A where
  app p := unitApp (A.obj p)
  naturality p p' g := by
    dsimp
    ext
    change unitApp (A.obj p') (1 : ℚ) = (ModuleCat.free ℚ).map _ (unitApp (A.obj p) (1 : ℚ))
    rw [unitApp_one, unitApp_one, ModuleCat.free_map_apply]
    simp

lemma diag_freeMk (p : SimplexCategoryᵒᵖ) (x : A.obj p) :
    (diag A).app p (ModuleCat.freeMk x) = ModuleCat.freeMk x ⊗ₜ ModuleCat.freeMk x :=
  diagApp_freeMk _ x

lemma mul_freeMk (p : SimplexCategoryᵒᵖ) (x y : A.obj p) :
    (mul A).app p (ModuleCat.freeMk x ⊗ₜ ModuleCat.freeMk y) = ModuleCat.freeMk (x + y) :=
  mulApp_freeMk _ x y

lemma aug_freeMk (p : SimplexCategoryᵒᵖ) (x : A.obj p) :
    (aug A).app p (ModuleCat.freeMk x) = (1 : ℚ) :=
  augApp_freeMk _ x

lemma unit_one (p : SimplexCategoryᵒᵖ) :
    (unit A).app p (1 : ℚ) = ModuleCat.freeMk (0 : A.obj p) :=
  unitApp_one _

/-! ### Cross effects and their factorization -/

/-- The augmentation idempotent `x ↦ x - 0`. -/
def e : groupAlgebra A ⟶ groupAlgebra A := 𝟙 _ - aug A ≫ unit A

lemma e_freeMk (p : SimplexCategoryᵒᵖ) (x : A.obj p) :
    (e A).app p (gen A x) = gen A x - gen A (0 : A.obj p) := by
  simp only [e, NatTrans.app_sub, NatTrans.id_app, NatTrans.comp_app]
  change gen A x - (unit A).app p ((aug A).app p (gen A x)) = _
  rw [aug_freeMk, unit_one]

lemma unit_aug : unit A ≫ aug A = 𝟙 _ := by
  ext p : 2
  apply LinearMap.ext_ring
  change (aug A).app p ((unit A).app p (1 : ℚ)) = (1 : ℚ)
  rw [unit_one, aug_freeMk]

lemma e_aug : e A ≫ aug A = 0 := by
  rw [e, Preadditive.sub_comp, Category.id_comp, Category.assoc, unit_aug, Category.comp_id,
    sub_self]

/-- The `r`-th cross effect `∑ₖ (-1)^(r-k) C(r,k) [k]` of the multiplication maps. -/
def crossEffect (r : ℕ) : groupAlgebra A ⟶ groupAlgebra A :=
  ∑ k ∈ Finset.range (r + 1), ((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ)) • power A k

/-- The cross effects, defined recursively by multiplication with the augmentation ideal. -/
def cross : ℕ → (groupAlgebra A ⟶ groupAlgebra A)
  | 0 => aug A ≫ unit A
  | r + 1 => diag A ≫ (cross r ⊗ₘ e A) ≫ mul A

/-- Additive maps commute with iterated forward differences. -/
lemma map_fwdDiff_iter {M N : Type*} [AddCommGroup M] [AddCommGroup N] (L : M →+ N)
    (n : ℕ) : ∀ (g : ℕ → M) (y : ℕ),
      L ((fwdDiff 1)^[n] g y) = (fwdDiff 1)^[n] (fun k => L (g k)) y := by
  induction n with
  | zero => intro g y; rfl
  | succ n ih =>
    intro g y
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    have h : (fun k => L (fwdDiff 1 g k)) = fwdDiff 1 (fun k => L (g k)) := by
      funext k
      simp [fwdDiff]
    rw [h]

/-- The values of the recursive cross effects on generators are forward differences. -/
lemma cross_freeMk (r : ℕ) (p : SimplexCategoryᵒᵖ) (x : A.obj p) :
    (cross A r).app p (gen A x) = (fwdDiff 1)^[r] (fun k : ℕ => gen A (k • x)) 0 := by
  induction r with
  | zero =>
    change (unit A).app p ((aug A).app p (gen A x)) = _
    rw [aug_freeMk, unit_one]
    simp
  | succ r ih =>
    let L : (groupAlgebra A).obj p →+ (groupAlgebra A).obj p :=
      AddMonoidHom.mk' (fun y => (mul A).app p (y ⊗ₜ (gen A x - gen A (0 : A.obj p))))
        (by intro y z; rw [TensorProduct.add_tmul]; exact map_add ((mul A).app p).hom _ _)
    have hstep : (cross A (r + 1)).app p (gen A x) = L ((cross A r).app p (gen A x)) := by
      change (mul A).app p (((cross A r).app p ⊗ₘ (e A).app p)
        ((diag A).app p (gen A x))) = _
      rw [diag_freeMk, ModuleCat.MonoidalCategory.tensorHom_tmul, e_freeMk]
      rfl
    have hL : (fun k : ℕ => L (gen A (k • x))) = fwdDiff 1 (fun k : ℕ => gen A (k • x)) := by
      funext k
      change (mul A).app p (gen A (k • x) ⊗ₜ (gen A x - gen A (0 : A.obj p))) = _
      have h1 : (mul A).app p (gen A (k • x) ⊗ₜ (gen A x - gen A (0 : A.obj p))) =
          (mul A).app p (gen A (k • x) ⊗ₜ gen A x) -
            (mul A).app p (gen A (k • x) ⊗ₜ gen A (0 : A.obj p)) := by
        rw [TensorProduct.tmul_sub]
        exact map_sub ((mul A).app p).hom _ _
      rw [h1, mul_freeMk, mul_freeMk, add_zero, fwdDiff, succ_nsmul]
    rw [hstep, ih, map_fwdDiff_iter L r, hL, Function.iterate_succ_apply]

lemma crossEffect_freeMk (r : ℕ) (p : SimplexCategoryᵒᵖ) (x : A.obj p) :
    (crossEffect A r).app p (gen A x) = (fwdDiff 1)^[r] (fun k : ℕ => gen A (k • x)) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [crossEffect, NatTrans.app_sum, NatTrans.app_zsmul, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [power_freeMk]
  simp

lemma crossEffect_eq_cross (r : ℕ) : crossEffect A r = cross A r := by
  ext1 p
  apply groupAlgebra_hom_ext
  intro x
  rw [crossEffect_freeMk, cross_freeMk]

/-! ### The augmentation ideal -/

/-- The augmentation ideal of the simplicial group algebra. -/
abbrev ideal : SimplicialObject (ModuleCat.{0} ℚ) := kernel (aug A)

/-- The inclusion of the augmentation ideal. -/
abbrev idealι : ideal A ⟶ groupAlgebra A := kernel.ι (aug A)

/-- The projection `x ↦ x - 0` onto the augmentation ideal. -/
def toIdeal : groupAlgebra A ⟶ ideal A := kernel.lift (aug A) (e A) (e_aug A)

@[reassoc (attr := simp)]
lemma toIdeal_ι : toIdeal A ≫ idealι A = e A := kernel.lift_ι _ _ _

/-- The cross effects map into the tensor powers of the augmentation ideal. -/
def down : (r : ℕ) → (groupAlgebra A ⟶ tensorPower (ideal A) r)
  | 0 => aug A
  | r + 1 => diag A ≫ (down r ⊗ₘ toIdeal A)

/-- Multiplication out of the tensor powers of the augmentation ideal. -/
def up : (r : ℕ) → (tensorPower (ideal A) r ⟶ groupAlgebra A)
  | 0 => unit A
  | r + 1 => (up r ⊗ₘ idealι A) ≫ mul A

lemma down_up (r : ℕ) : down A r ≫ up A r = cross A r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (diag A ≫ (down A r ⊗ₘ toIdeal A)) ≫ (up A r ⊗ₘ idealι A) ≫ mul A =
      diag A ≫ (cross A r ⊗ₘ e A) ≫ mul A
    rw [Category.assoc, ← Category.assoc (down A r ⊗ₘ toIdeal A),
      MonoidalCategory.tensorHom_comp_tensorHom, ih, toIdeal_ι]

/-- The augmentation is injective on a group algebra of a subsingleton group. -/
lemma augApp_injective (G : AddCommGrpCat.{0}) [Subsingleton G] :
    Function.Injective (augApp G) := by
  have h : augApp G ≫ unitApp G = 𝟙 _ := by
    apply ModuleCat.free_hom_ext
    intro x
    rw [CategoryTheory.comp_apply, augApp_freeMk, unitApp_one, Subsingleton.elim (0 : G) x]
    rfl
  have hu : ∀ u, unitApp G (augApp G u) = u := fun u => by
    rw [← CategoryTheory.comp_apply, h]
    rfl
  intro u v huv
  rw [← hu u, ← hu v, huv]

/-- With a single vertex, the augmentation ideal vanishes in degree zero. -/
lemma ideal_isZero_obj_zero [Subsingleton (A.obj (op ⦋0⦌))] :
    IsZero ((ideal A).obj (op ⦋0⦌)) := by
  have hmono : Mono ((aug A).app (op ⦋0⦌)) :=
    (ModuleCat.mono_iff_injective _).2 (augApp_injective (A.obj (op ⦋0⦌)))
  have hι : (idealι A).app (op ⦋0⦌) = 0 := by
    rw [← cancel_mono ((aug A).app (op ⦋0⦌)), zero_comp, ← NatTrans.comp_app,
      kernel.condition, NatTrans.app_zero]
  rw [IsZero.iff_id_eq_zero, ← cancel_mono ((idealι A).app (op ⦋0⦌)), hι, comp_zero,
    comp_zero]

/-- Below degree `r`, the `r`-th cross effect vanishes on the homology of a simplicial
abelian group with a single vertex. -/
theorem crossEffect_homology_eq_zero [Subsingleton (A.obj (op ⦋0⦌))] (r q : ℕ)
    (hq : q < r) :
    HomologicalComplex.homologyMap (rationalAF.map (crossEffect A r)) q = 0 := by
  rw [crossEffect_eq_cross, ← down_up, Functor.map_comp, HomologicalComplex.homologyMap_comp]
  have hZ := tensorPower_homology_isZero (ideal A) (ideal_isZero_obj_zero A) r q hq
  rw [hZ.eq_of_tgt (HomologicalComplex.homologyMap (rationalAF.map (down A r)) q) 0,
    zero_comp]

end GroupRing
end Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
