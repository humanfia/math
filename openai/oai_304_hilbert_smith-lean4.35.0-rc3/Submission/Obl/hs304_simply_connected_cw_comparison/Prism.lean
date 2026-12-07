import Mathlib
import Submission.Obl.hs304_simply_connected_cw_comparison.SemiSimplicial

/-!
# The prism decomposition of `Δⁿ × I`

The `i`-th prism simplex `Δⁿ⁺¹ → Δⁿ × I` is the affine map sending the vertex `k` to
`(k, 0)` for `k ≤ i` and to `(k - 1, 1)` for `k > i`. A family of homotopies
`H x : Δⁿ × I → Z`, indexed by the singular simplices `x` of `X` and compatible with the
face maps, gives a semi-simplicial homotopy (`SemiHomotopy`) between the families of
its two ends, hence a chain homotopy of singular chains.
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open CategoryTheory Convexity Opposite
open scoped Simplicial unitInterval

/-- The topological `n`-simplex. -/
abbrev Simplex (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

theorem weights_map_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ)
    (t : StdSimplex ℝ ι) (k : κ) :
    (t.map f).weights k = ∑ i ∈ Finset.univ.filter (fun i => f i = k), t.weights i := by
  classical
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum,
    Finset.sum_apply, ← Finset.sum_eq_of_subset (s₁ := Finset.univ.filter (fun i => f i = k))
      (by simp) _ (fun i _ hi => Finsupp.single_eq_of_ne' (by simpa using hi))]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  obtain rfl : f i = k := by simpa using hi
  simp

theorem weights_nonneg {ι : Type*} (t : StdSimplex ℝ ι) (i : ι) : 0 ≤ t.weights i :=
  t.nonneg i

theorem sum_weights {ι : Type*} [Fintype ι] (t : StdSimplex ℝ ι) :
    ∑ i, t.weights i = 1 := by
  classical
  rw [← t.total, Finsupp.sum_fintype _ _ (by simp)]

theorem sum_weights_filter_le_one {ι : Type*} [Fintype ι] (t : StdSimplex ℝ ι)
    (p : ι → Prop) [DecidablePred p] :
    ∑ i ∈ Finset.univ.filter p, t.weights i ≤ 1 := by
  rw [← sum_weights t]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ => weights_nonneg t i)

theorem continuous_weights {ι : Type*} [Fintype ι] (i : ι) :
    Continuous (fun t : StdSimplex ℝ ι => t.weights i) := by
  fun_prop

/-- The face map `δⁱ : Δⁿ → Δⁿ⁺¹`. -/
noncomputable def face {n : ℕ} (i : Fin (n + 2)) : C(Simplex n, Simplex (n + 1)) :=
  ⟨StdSimplex.map i.succAbove, by fun_prop⟩

@[simp] theorem face_apply {n : ℕ} (i : Fin (n + 2)) (t : Simplex n) :
    face i t = t.map i.succAbove := rfl

/-- The time coordinate of the `i`-th prism simplex: the total weight of the vertices
`k > i`. -/
noncomputable def prismTime {n : ℕ} (i : Fin (n + 1)) (t : Simplex (n + 1)) : I :=
  ⟨∑ k ∈ Finset.univ.filter (fun k : Fin (n + 2) => i.val < k.val), t.weights k,
    Finset.sum_nonneg (fun k _ => weights_nonneg t k), sum_weights_filter_le_one t _⟩

theorem continuous_prismTime {n : ℕ} (i : Fin (n + 1)) : Continuous (prismTime i) := by
  apply Continuous.subtype_mk
  exact continuous_finsetSum _ (fun k _ => continuous_weights k)

theorem prismTime_map {n m : ℕ} (i : Fin (n + 1)) (g : Fin (m + 1) → Fin (n + 2))
    (t : Simplex m) :
    (prismTime i (t.map g) : ℝ) =
      ∑ l ∈ Finset.univ.filter (fun l => i.val < (g l).val), t.weights l := by
  simp only [prismTime, weights_map_apply]
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext l; simp
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl hl'
    exact hab (hl.symm.trans hl')

/-- The `i`-th prism simplex `Δⁿ⁺¹ → Δⁿ × I`. -/
noncomputable def prism {n : ℕ} (i : Fin (n + 1)) : C(Simplex (n + 1), Simplex n × I) :=
  ⟨fun t => (t.map i.predAbove, prismTime i t), by
    refine Continuous.prodMk ?_ (continuous_prismTime i)
    fun_prop⟩

@[simp] theorem prism_fst {n : ℕ} (i : Fin (n + 1)) (t : Simplex (n + 1)) :
    (prism i t).1 = t.map i.predAbove := rfl

@[simp] theorem prism_snd {n : ℕ} (i : Fin (n + 1)) (t : Simplex (n + 1)) :
    (prism i t).2 = prismTime i t := rfl

theorem unitInterval_ext {a b : I} (h : (a : ℝ) = b) : a = b := Subtype.ext h

theorem sum_filter_congr' {m : ℕ} (t : Simplex m) (p q : Fin (m + 1) → Prop) [DecidablePred p]
    [DecidablePred q] (h : ∀ l, p l ↔ q l) :
    ∑ l ∈ Finset.univ.filter p, t.weights l = ∑ l ∈ Finset.univ.filter q, t.weights l := by
  congr 1; ext l; simp [h l]

theorem prism_zero_face_zero {n : ℕ} (s : Simplex n) :
    prism (n := n) 0 (face 0 s) = (s, 1) := by
  refine Prod.ext ?_ (unitInterval_ext ?_)
  · simp only [prism_fst, face_apply, StdSimplex.map_map]
    convert StdSimplex.map_id s using 2
    funext k; simp
  · rw [prism_snd, face_apply, prismTime_map]
    rw [sum_filter_congr' s _ (fun _ => True) (fun l => by simp [Fin.succAbove_zero])]
    simpa using sum_weights s

theorem prism_last_face_last {n : ℕ} (s : Simplex n) :
    prism (Fin.last n) (face (Fin.last (n + 1)) s) = (s, 0) := by
  refine Prod.ext ?_ (unitInterval_ext ?_)
  · simp only [prism_fst, face_apply, StdSimplex.map_map]
    convert StdSimplex.map_id s using 2
    funext k; simp
  · rw [prism_snd, face_apply, prismTime_map]
    rw [sum_filter_congr' s _ (fun _ => False) (fun l => by
      simp only [Fin.succAbove_last, Fin.val_castSucc, Fin.val_last, iff_false, not_lt]
      exact Nat.lt_succ_iff.mp l.isLt)]
    simp

theorem prism_succ_face_castSucc_of_le {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (hij : i ≤ j.castSucc) (s : Simplex (n + 1)) :
    prism j.succ (face i.castSucc s) = ((prism j s).1.map i.succAbove, (prism j s).2) := by
  refine Prod.ext ?_ (unitInterval_ext ?_)
  · simp only [prism_fst, face_apply, StdSimplex.map_map]
    congr 1
    funext k
    have := congrArg (fun f => (SimplexCategory.Hom.toOrderHom f) k)
      (SimplexCategory.δ_comp_σ_of_le hij)
    simpa [SimplexCategory.δ, SimplexCategory.σ] using this
  · rw [prism_snd, prism_snd, face_apply, prismTime_map]
    simp only [prismTime]
    apply sum_filter_congr'
    intro l
    rw [Fin.le_def, Fin.val_castSucc] at hij
    simp only [Fin.val_succ, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs with h
    · simp only [Fin.val_castSucc]; omega
    · simp only [Fin.val_succ]; omega

theorem prism_succ_face_eq_castSucc {n : ℕ} (j : Fin (n + 1)) (s : Simplex (n + 1)) :
    prism j.succ (face j.castSucc.succ s) = prism j.castSucc (face j.castSucc.succ s) := by
  refine Prod.ext ?_ (unitInterval_ext ?_)
  · simp only [prism_fst, face_apply, StdSimplex.map_map]
    congr 1
    funext k
    have h1 := congrArg (fun f => (SimplexCategory.Hom.toOrderHom f) k)
      (SimplexCategory.δ_comp_σ_self (i := j.succ))
    have h2 := congrArg (fun f => (SimplexCategory.Hom.toOrderHom f) k)
      (SimplexCategory.δ_comp_σ_succ (i := j.castSucc))
    simp [SimplexCategory.δ, SimplexCategory.σ] at h1 h2
    rw [h2]
    convert h1 using 2
  · rw [prism_snd, prism_snd, face_apply, prismTime_map, prismTime_map]
    apply sum_filter_congr'
    intro l
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs with h
    · simp only [Fin.val_castSucc]; omega
    · simp only [Fin.val_succ]; omega

theorem prism_castSucc_face_succ_of_lt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (hji : j.castSucc < i) (s : Simplex (n + 1)) :
    prism j.castSucc (face i.succ s) = ((prism j s).1.map i.succAbove, (prism j s).2) := by
  refine Prod.ext ?_ (unitInterval_ext ?_)
  · simp only [prism_fst, face_apply, StdSimplex.map_map]
    congr 1
    funext k
    have := congrArg (fun f => (SimplexCategory.Hom.toOrderHom f) k)
      (SimplexCategory.δ_comp_σ_of_gt hji)
    simpa [SimplexCategory.δ, SimplexCategory.σ] using this
  · rw [prism_snd, prism_snd, face_apply, prismTime_map]
    simp only [prismTime]
    apply sum_filter_congr'
    intro l
    rw [Fin.lt_def, Fin.val_castSucc] at hji
    simp only [Fin.val_succ, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs with h <;> simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def] <;> omega

section Family

/-- The singular `n`-simplices of `X`, in Mathlib's form. -/
abbrev Sing (X : TopCat.{0}) (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌

/-- A singular simplex as a continuous map. -/
noncomputable abbrev smap {X : TopCat.{0}} {n : ℕ} (x : Sing X n) : C(Simplex n, X) :=
  X.toSSetObjEquiv (op ⦋n⦌) x

/-- A continuous map as a singular simplex. -/
noncomputable abbrev ssimp {X : TopCat.{0}} {n : ℕ} (g : C(Simplex n, X)) : Sing X n :=
  (X.toSSetObjEquiv (op ⦋n⦌)).symm g

@[simp] theorem smap_ssimp {X : TopCat.{0}} {n : ℕ} (g : C(Simplex n, X)) :
    smap (ssimp g) = g := (X.toSSetObjEquiv (op ⦋n⦌)).apply_symm_apply g

@[simp] theorem ssimp_smap {X : TopCat.{0}} {n : ℕ} (x : Sing X n) :
    ssimp (smap x) = x := (X.toSSetObjEquiv (op ⦋n⦌)).symm_apply_apply x

theorem smap_injective {X : TopCat.{0}} {n : ℕ} : Function.Injective (smap (X := X) (n := n)) :=
  (X.toSSetObjEquiv (op ⦋n⦌)).injective

theorem smap_δ {X : TopCat.{0}} {n : ℕ} (i : Fin (n + 2)) (x : Sing X (n + 1)) :
    smap ((TopCat.toSSet.obj X).δ i x) = (smap x).comp (face i) := by
  rfl

variable {X Z : TopCat.{0}}

/-- A face-compatible family of homotopies from `φ` to `ψ`. -/
structure HomotopyFamily (φ ψ : SemiMap (TopCat.toSSet.obj X) (TopCat.toSSet.obj Z)) where
  H : ∀ {n : ℕ}, Sing X n → C(Simplex n × I, Z)
  zero : ∀ {n : ℕ} (x : Sing X n) (t : Simplex n), H x (t, 0) = smap (φ.app n x) t
  one : ∀ {n : ℕ} (x : Sing X n) (t : Simplex n), H x (t, 1) = smap (ψ.app n x) t
  face_compat : ∀ {n : ℕ} (i : Fin (n + 2)) (x : Sing X (n + 1)) (t : Simplex n) (s : I),
    H ((TopCat.toSSet.obj X).δ i x) (t, s) = H x (face i t, s)

namespace HomotopyFamily

variable {φ ψ : SemiMap (TopCat.toSSet.obj X) (TopCat.toSSet.obj Z)} (F : HomotopyFamily φ ψ)

/-- The prism simplices of a homotopy family. -/
noncomputable def h {n : ℕ} (i : Fin (n + 1)) (x : Sing X n) : Sing Z (n + 1) :=
  ssimp ((F.H x).comp (prism i))

theorem smap_δ_h {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) (x : Sing X n)
    (s : Simplex n) :
    smap ((TopCat.toSSet.obj Z).δ k (F.h i x)) s = F.H x (prism i (face k s)) := by
  rw [smap_δ]; simp [h]

/-- The semi-simplicial homotopy of a homotopy family. -/
noncomputable def toSemiHomotopy : SemiHomotopy φ ψ where
  h i x := F.h i x
  h_zero_comp_δ_zero n x := by
    apply smap_injective; ext s
    rw [smap_δ_h, prism_zero_face_zero, F.one]
  h_last_comp_δ_last n x := by
    apply smap_injective; ext s
    rw [smap_δ_h, prism_last_face_last, F.zero]
  h_succ_comp_δ_castSucc_of_lt i j hij x := by
    apply smap_injective; ext s
    rw [smap_δ_h, prism_succ_face_castSucc_of_le i j hij]
    simp only [h, smap_ssimp, ContinuousMap.comp_apply]
    rw [F.face_compat]; rfl
  h_succ_comp_δ_castSucc_succ j x := by
    apply smap_injective; ext s
    rw [smap_δ_h, smap_δ_h, prism_succ_face_eq_castSucc]
  h_castSucc_comp_δ_succ_of_lt i j hji x := by
    apply smap_injective; ext s
    rw [smap_δ_h, prism_castSucc_face_succ_of_lt i j hji]
    simp only [h, smap_ssimp, ContinuousMap.comp_apply]
    rw [F.face_compat]; rfl

end HomotopyFamily

end Family

end Submission.Obl.hs304_simply_connected_cw_comparison
