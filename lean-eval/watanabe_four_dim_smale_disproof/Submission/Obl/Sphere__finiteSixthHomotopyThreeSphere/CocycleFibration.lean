import Submission.Lib.FiniteEMHomology
import Submission.Lib.KanPostnikovSection

/-! # The Postnikov map defined by a normalized cocycle

A normalized cocycle assigns a value to each simplex of dimension `k`.
Restricting a simplex to its `k`-faces gives a map to the simplicial abelian
group of normalized cocycles on standard simplices. For a Kan source with
constant lower skeleton it suffices that all values be realized to obtain
a Kan fibration. -/

open CategoryTheory Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFibration

noncomputable section

variable (A : Type) [AddCommGroup A] (k : ℕ)

/-- Normalized cocycles on an ordinal simplex. Values are recorded on all
monotone maps, with zero on every degenerate face. -/
def simplexCocycles (d : SimplexCategory) : AddSubgroup ((⦋k⦌ ⟶ d) → A) where
  carrier := {z | (∀ (θ : ⦋k⦌ ⟶ d), ¬ Function.Injective θ.toOrderHom → z θ = 0) ∧
    ∀ (θ : ⦋k+1⦌ ⟶ d), ∑ i : Fin (k+2), (-1 : ℤ)^i.val • z (SimplexCategory.δ i ≫ θ) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨fun f h ↦ by simp [hx f h, hy f h],
      fun f ↦ by simp [smul_add, Finset.sum_add_distrib, hx' f, hy' f]⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨fun f h ↦ by simp [hx f h], fun f ↦ by simp [hx' f]⟩

/-- Precomposition pulls back normalized cocycles. -/
def pull {d e : SimplexCategory} (f : d ⟶ e) : simplexCocycles A k e →+ simplexCocycles A k d where
  toFun x := ⟨fun g ↦ x.val (g ≫ f), fun g h ↦ x.property.1 _ (fun inj ↦
    h (Function.Injective.of_comp (f := f.toOrderHom) (g := g.toOrderHom) inj)),
    fun g ↦ by simpa only [Category.assoc] using x.property.2 (g ≫ f)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The simplicial abelian group of normalized cocycles. -/
def targetGroup : SimplicialObject Ab.{0} where
  obj d := AddCommGrpCat.of (simplexCocycles A k d.unop)
  map f := AddCommGrpCat.ofHom (pull A k f.unop)
  map_id d := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    funext f
    change x.val (f ≫ 𝟙 _) = x.val f
    rw [Category.comp_id]
  map_comp _ _ := rfl

abbrev target : SSet.{0} := (targetGroup A k) ⋙ forget Ab

/-- The cocycle model has finite positive integral homology for finite coefficients. -/
theorem finite_target_homology [Finite A] (j : ℕ) :
    Finite ((target A k).homology (ModuleCat.of ℤ ℤ) (j+1) : ModuleCat ℤ) := by
  have (n : ℕ) : Finite ((targetGroup A k) _⦋n⦌) :=
    inferInstanceAs (Finite (simplexCocycles A k ⦋n⦌))
  exact Submission.Lib.FiniteEMHomology.finite_homology_succ _ _

variable {A k}

theorem target_subsingleton {d : ℕ} (hd : d < k) : Subsingleton ((target A k) _⦋d⦌) := by
  constructor
  intro x y
  apply Subtype.ext
  funext θ
  have hn : ¬ Function.Injective θ.toOrderHom := fun hi ↦ by
    have := SimplexCategory.mono_iff_injective.mpr hi
    exact (Nat.not_le_of_gt hd) (SimplexCategory.le_of_mono θ)
  exact (x.property.1 _ hn).trans (y.property.1 _ hn).symm

/-- On the standard simplex of dimension k the value on the identity
determines the cocycle. -/
theorem ext_degree {x y : (target A k) _⦋k⦌} (h : x.val (𝟙 _) = y.val (𝟙 _)) : x = y := by
  apply Subtype.ext
  funext θ
  by_cases hi : Function.Injective θ.toOrderHom
  · have := SimplexCategory.mono_iff_injective.mpr hi
    simpa only [SimplexCategory.eq_id_of_mono θ] using h
  · exact (x.property.1 _ hi).trans (y.property.1 _ hi).symm

variable {X : SSet.{0}}

/-- A normalized cocycle on a simplicial set. -/
structure Cocycle (X : SSet.{0}) (A : Type) [AddCommGroup A] (k : ℕ) where
  value : X _⦋k⦌ → A
  degenerate : ∀ {d : SimplexCategory} (x : X.obj (op d)) (f : ⦋k⦌ ⟶ d),
    ¬ Function.Injective f.toOrderHom → value (X.map f.op x) = 0
  closed : ∀ x : X _⦋k+1⦌, ∑ i : Fin (k+2), (-1 : ℤ)^i.val • value (X.δ i x) = 0

/-- The classifying map evaluates the cocycle on all k-faces of a simplex. -/
def Cocycle.classify (c : Cocycle X A k) : X ⟶ target A k where
  app d := ↾fun x ↦ ⟨fun f ↦ c.value (X.map f.op x), c.degenerate x,
    fun f ↦ by
      convert c.closed (X.map f.op x) using 1
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (fun t ↦ (-1 : ℤ)^i.val • c.value t)
        (X.map_comp_apply f.op (SimplexCategory.δ i).op x)⟩
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext θ
    exact congrArg c.value (X.map_comp_apply f θ.op x).symm

private theorem face_value {n : ℕ} {x y : (target A k) _⦋n+1⦌} {i : Fin (n+2)}
    (h : (target A k).δ i x = (target A k).δ i y) (f : ⦋k⦌ ⟶ ⦋n⦌) :
    x.val (f ≫ SimplexCategory.δ i) = y.val (f ≫ SimplexCategory.δ i) :=
  congrArg (fun z : (target A k) _⦋n⦌ ↦ z.val f) h

/-- In dimension k+1 the cocycle identity recovers the omitted face of a horn. -/
private theorem last_face {x y : (target A k) _⦋k+1⦌} (i : Fin (k+2))
    (h : ∀ j ≠ i, (target A k).δ j x = (target A k).δ j y) :
    (target A k).δ i x = (target A k).δ i y := by
  apply ext_degree
  change x.val (𝟙 _ ≫ SimplexCategory.δ i) = y.val (𝟙 _ ≫ SimplexCategory.δ i)
  simp only [Category.id_comp]
  let z := x - y
  have hz (j : Fin (k+2)) (hj : j ≠ i) : z.val (SimplexCategory.δ j) = 0 := by
    apply sub_eq_zero.mpr
    simpa only [Category.id_comp] using face_value (h j hj) (𝟙 _)
  have hs := z.property.2 (𝟙 _)
  simp only [Category.comp_id] at hs
  rw [Finset.sum_eq_single i] at hs
  · have hu : IsUnit ((-1 : ℤ)^i.val) := IsUnit.pow _ isUnit_neg_one
    exact sub_eq_zero.mp ((hu.smul_eq_zero).mp hs)
  · intro j _ hj; rw [hz j hj, smul_zero]
  · simp

/-- Outside dimension k, a simplex of the cocycle model is determined by a horn. -/
theorem horn_rigid {n : ℕ} (hne : n+1 ≠ k) (i : Fin (n+2)) {x y : (target A k) _⦋n+1⦌}
    (h : ∀ j ≠ i, (target A k).δ j x = (target A k).δ j y) : x = y := by
  by_cases hn : n+1 < k
  · exact (target_subsingleton hn).elim x y
  apply Subtype.ext
  funext θ
  by_cases he : n = k
  · subst n
    have hns : ¬ Function.Surjective θ.toOrderHom := fun hs ↦ by
      have := SimplexCategory.epi_iff_surjective.mpr hs
      have := SimplexCategory.le_of_epi θ
      omega
    obtain ⟨j,f,rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hns
    exact face_value (if hj : j = i then hj ▸ last_face i h else h j hj) f
  · have hh : SSet.stdSimplex.objEquiv.symm θ ∈ (horn.{0} (n+1) i).obj _ := by
      rw [horn_obj_eq_univ i k (by omega)]
      trivial
    obtain ⟨j,hj,hθ⟩ := (mem_horn_iff_notMem_range _ _).mp hh
    obtain ⟨f,hf⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' θ j
      (fun a ha ↦ hθ ⟨a,ha⟩)
    rw [hf]
    exact face_value (h j hj) f

/-- A Kan source with constant lower simplices and a surjective value cocycle
fibers over the cocycle model. -/
theorem Cocycle.fibration (c : Cocycle X A k) [KanComplex X]
    (low : ∀ n < k, Subsingleton (X _⦋n⦌)) (onto : Function.Surjective c.value) :
    Fibration c.classify := by
  rw [modelCategoryQuillen.fibration_iff]
  intro U V u hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  by_cases hn : n+1 = k
  · subst k
    obtain ⟨x,hx⟩ := onto ((SSet.yonedaEquiv b).val (𝟙 _))
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm x, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply horn.hom_ext'
      intro j hj
      exact SSet.yonedaEquiv.injective ((low n (Nat.lt_succ_self _)).elim _ _)
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      apply ext_degree
      refine Eq.trans ?_ hx
      apply congrArg c.value
      simp
  · obtain ⟨g,hg⟩ := KanComplex.hornFilling a
    refine ⟨⟨{ l := g, fac_left := hg.symm, fac_right := ?_ }⟩⟩
    apply SSet.yonedaEquiv.injective
    apply horn_rigid hn i
    intro j hj
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
      ← horn.ι_ι i j hj, Category.assoc, Category.assoc, ← Category.assoc (horn (n+1) i).ι,
      ← hg, sq.w]

end
end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CocycleFibration
