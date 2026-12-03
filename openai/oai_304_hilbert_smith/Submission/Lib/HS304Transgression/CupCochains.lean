-- Adapted from: here:o040
import Submission.Lib.HS304Transgression.CupGeometry

/-!
# Simplicial cochains and their cup product

All functions on the simplices are allowed. In particular these definitions
apply to the singular simplicial set, without finite type hypotheses.
-/

namespace Submission.Lib.HS304Transgression.CupProduct

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite
open scoped Simplicial

variable (R : Type*) [CommRing R] (X : SSet)

/-- Simplicial cochains in degree `p`. -/
abbrev Cochain (p : ℕ) := X.obj (op ⦋p⦌) → R

/-- Cochains form a cosimplicial module by precomposition. -/
def cosimplicialCochains : CosimplicialObject (ModuleCat R) where
  obj n := ModuleCat.of R (X.obj (op n) → R)
  map f := ModuleCat.ofHom
    { toFun := fun c => c ∘ X.map f.op
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id n := by ext c σ; simp
  map_comp f g := by ext c σ; simp [Function.comp_def]

/-- Alternating face coboundary. -/
def differential {p : ℕ} (c : Cochain R X p) : Cochain R X (p + 1) :=
  fun σ => ∑ i : Fin (p + 2), (-1 : R) ^ i.val * c (X.map (SimplexCategory.δ i).op σ)

/-- The raw alternating formula is the differential of Mathlib's
cosimplicial cochain complex. -/
theorem differential_eq_objD {p : ℕ} (c : Cochain R X p) :
    differential R X c = (AlgebraicTopology.AlternatingCofaceMapComplex.objD
      (cosimplicialCochains R X) p) c := by
  ext σ
  change (∑ i : Fin (p + 2), (-1 : R) ^ i.val * c (X.map (SimplexCategory.δ i).op σ)) =
    ((∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
      (cosimplicialCochains R X).δ i).hom c) σ
  rw [ModuleCat.hom_sum]
  simp_rw [ModuleCat.hom_zsmul]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  simp [cosimplicialCochains, CosimplicialObject.δ, zsmul_eq_mul]

theorem differential_squared {p : ℕ} (c : Cochain R X p) :
    differential R X (differential R X c) = 0 := by
  rw [differential_eq_objD, differential_eq_objD]
  exact ConcreteCategory.congr_hom
    (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (cosimplicialCochains R X) p) c

/-- Restrict a simplex to consecutive vertices. -/
def restrict {N : ℕ} (a b : ℕ) (h : a + b ≤ N) (σ : X.obj (op ⦋N⦌)) :
    X.obj (op ⦋b⦌) := X.map (segment N a b h).op σ

/-- The Alexander--Whitney cup product, with one shared vertex. -/
def cup {p q : ℕ} (c : Cochain R X p) (e : Cochain R X q) : Cochain R X (p + q) :=
  fun σ => c (restrict X 0 p (by omega) σ) * e (restrict X p q le_rfl σ)

theorem restrict_comp {N : ℕ} (a b c d : ℕ) (h : a + b ≤ N) (h' : c + d ≤ b)
    (σ : X.obj (op ⦋N⦌)) :
    restrict X c d h' (restrict X a b h σ) = restrict X (a + c) d (by omega) σ := by
  have hm := congrArg (fun f => X.map f.op σ) (segment_comp N a b c d h h')
  simpa only [restrict, op_comp, Functor.map_comp, types_comp_apply] using hm

theorem restrict_face_before {N : ℕ} (a b : ℕ) (h : a + b ≤ N)
    (i : Fin (N + 2)) (hi : i.val ≤ a) (σ : X.obj (op ⦋N + 1⦌)) :
    restrict X a b h (X.map (SimplexCategory.δ i).op σ) =
      restrict X (a + 1) b (by omega) σ := by
  have hm := congrArg (fun f => X.map f.op σ) (segment_δ_before N a b h i hi)
  simpa only [restrict, op_comp, Functor.map_comp, types_comp_apply] using hm

theorem restrict_face_after {N : ℕ} (a b : ℕ) (h : a + b ≤ N)
    (i : Fin (N + 2)) (hi : a + b < i.val) (σ : X.obj (op ⦋N + 1⦌)) :
    restrict X a b h (X.map (SimplexCategory.δ i).op σ) =
      restrict X a b (by omega) σ := by
  have hm := congrArg (fun f => X.map f.op σ) (segment_δ_after N a b h i hi)
  simpa only [restrict, op_comp, Functor.map_comp, types_comp_apply] using hm

theorem restrict_face_inside {N : ℕ} (a b : ℕ) (h : a + b ≤ N)
    (i : Fin (N + 2)) (hi₀ : a ≤ i.val) (hi₁ : i.val ≤ a + b + 1)
    (σ : X.obj (op ⦋N + 1⦌)) :
    restrict X a b h (X.map (SimplexCategory.δ i).op σ) =
      X.map (SimplexCategory.δ (⟨i.val - a, by omega⟩ : Fin (b + 2))).op
        (restrict X a (b + 1) (by omega) σ) := by
  have hm := congrArg (fun f => X.map f.op σ) (segment_δ_inside N a b h i hi₀ hi₁)
  simpa only [restrict, op_comp, Functor.map_comp, types_comp_apply] using hm

theorem face_last_restrict {N : ℕ} (a b : ℕ) (h : a + (b + 1) ≤ N)
    (σ : X.obj (op ⦋N⦌)) :
    X.map (SimplexCategory.δ (Fin.last (b + 1))).op (restrict X a (b + 1) h σ) =
      restrict X a b (by omega) σ := by
  have hm := congrArg (fun f => X.map f.op σ) (δ_last_comp_segment N a b h)
  simpa only [restrict, op_comp, Functor.map_comp, types_comp_apply] using hm

theorem face_zero_restrict {N : ℕ} (a b : ℕ) (h : a + (b + 1) ≤ N)
    (σ : X.obj (op ⦋N⦌)) :
    X.map (SimplexCategory.δ (0 : Fin (b + 2))).op (restrict X a (b + 1) h σ) =
      restrict X (a + 1) b (by omega) σ := by
  have hm := congrArg (fun f => X.map f.op σ) (δ_zero_comp_segment N a b h)
  simpa only [restrict, op_comp, Functor.map_comp, types_comp_apply] using hm

variable {R X}

/-- Pullback along a simplicial map. -/
def pullback {Y : SSet} (f : X ⟶ Y) {p : ℕ} (c : Cochain R Y p) : Cochain R X p :=
  fun σ => c (f.app (op ⦋p⦌) σ)

theorem differential_pullback {Y : SSet} (f : X ⟶ Y) {p : ℕ} (c : Cochain R Y p) :
    differential R X (pullback f c) = pullback f (differential R Y c) := by
  ext σ
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact congrArg c (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) σ)

theorem cup_pullback {Y : SSet} (f : X ⟶ Y) {p q : ℕ}
    (c : Cochain R Y p) (e : Cochain R Y q) :
    cup R X (pullback f c) (pullback f e) = pullback f (cup R Y c e) := by
  ext σ
  change c (f.app _ (X.map _ σ)) * e (f.app _ (X.map _ σ)) =
    c (Y.map _ (f.app _ σ)) * e (Y.map _ (f.app _ σ))
  congr 1
  · exact congrArg c (ConcreteCategory.congr_hom (f.naturality _) σ)
  · exact congrArg e (ConcreteCategory.congr_hom (f.naturality _) σ)

end Submission.Lib.HS304Transgression.CupProduct
