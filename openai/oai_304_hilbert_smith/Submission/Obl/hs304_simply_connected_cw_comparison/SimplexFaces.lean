import Mathlib
import Submission.Obl.hs304_simply_connected_cw_comparison.Prism

/-!
# Faces of the topological simplex, and gluing along its boundary

* `faceRetract i`: a left inverse of the face map `face i`, which is a right inverse on the
  face `{t | t.weights i = 0}`;
* `SBdry m`: the boundary of `Δᵐ`, the union of its faces;
* `glueFaces`: maps on the faces `Δⁿ × P → W`, compatible on overlaps, glue to a
  continuous map on `∂Δⁿ⁺¹ × P`.
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open Convexity
open scoped unitInterval

/-- The boundary of `Δᵐ`: some barycentric weight vanishes. -/
def SBdry (m : ℕ) : Set (Simplex m) := {t | ∃ i, t.weights i = 0}

theorem isClosed_weight_eq_zero {m : ℕ} (i : Fin (m + 1)) :
    IsClosed {t : Simplex m | t.weights i = 0} :=
  isClosed_eq (continuous_weights i) continuous_const

theorem isClosed_sBdry (m : ℕ) : IsClosed (SBdry m) := by
  have : SBdry m = ⋃ i, {t : Simplex m | t.weights i = 0} := by ext; simp [SBdry]
  rw [this]
  exact isClosed_iUnion_of_finite isClosed_weight_eq_zero

theorem map_eq_self_of {ι : Type*} (t : StdSimplex ℝ ι) (g : ι → ι)
    (hg : ∀ l, t.weights l ≠ 0 → g l = l) : t.map g = t := by
  have : Finsupp.mapDomain g t.weights = t.weights := by
    rw [Finsupp.mapDomain_congr (g := id) (fun l hl => hg l (Finsupp.mem_support_iff.mp hl)),
      Finsupp.mapDomain_id]
  ext k
  simp only [StdSimplex.weights_map, this]

/-- The index map of `faceRetract`: delete the vertex `i`, merging it with a neighbour. -/
def delIdx {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.val < i.val then ⟨k.val, by omega⟩ else ⟨k.val - 1, by omega⟩

theorem delIdx_succAbove {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    delIdx i (i.succAbove j) = j := by
  rcases lt_or_ge j.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rw [Fin.lt_def, Fin.val_castSucc] at h
    ext; simp [delIdx, h]
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    rw [Fin.le_def, Fin.val_castSucc] at h
    have : ¬ (j.val + 1 < i.val) := by omega
    ext; simp [delIdx, this]

theorem succAbove_delIdx {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 2)) (hk : k ≠ i) :
    i.succAbove (delIdx i k) = k := by
  have hk' : k.val ≠ i.val := fun h => hk (Fin.ext h)
  by_cases h : k.val < i.val
  · have e : delIdx i k = ⟨k.val, by omega⟩ := by simp [delIdx, h]
    rw [e, Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa using h)]
    ext; simp
  · have e : delIdx i k = ⟨k.val - 1, by omega⟩ := by simp [delIdx, h]
    rw [e, Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]
    ext; simp; omega

/-- A left inverse of `face i`. -/
noncomputable def faceRetract {n : ℕ} (i : Fin (n + 2)) : C(Simplex (n + 1), Simplex n) :=
  ⟨StdSimplex.map (delIdx i), by fun_prop⟩

@[simp] theorem faceRetract_apply {n : ℕ} (i : Fin (n + 2)) (t : Simplex (n + 1)) :
    faceRetract i t = t.map (delIdx i) := rfl

theorem faceRetract_face {n : ℕ} (i : Fin (n + 2)) (s : Simplex n) :
    faceRetract i (face i s) = s := by
  simp only [faceRetract_apply, face_apply, StdSimplex.map_map]
  conv_rhs => rw [← StdSimplex.map_id s]
  congr 1
  funext j
  exact delIdx_succAbove i j

theorem face_faceRetract {n : ℕ} (i : Fin (n + 2)) (t : Simplex (n + 1))
    (ht : t.weights i = 0) : face i (faceRetract i t) = t := by
  simp only [faceRetract_apply, face_apply, StdSimplex.map_map]
  apply map_eq_self_of
  intro l hl
  apply succAbove_delIdx
  rintro rfl
  exact hl ht

theorem face_injective {n : ℕ} (i : Fin (n + 2)) : Function.Injective (face (n := n) i) :=
  fun s s' h => by rw [← faceRetract_face i s, h, faceRetract_face]

theorem face_weights_self {n : ℕ} (i : Fin (n + 2)) (s : Simplex n) : (face i s).weights i = 0 := by
  classical
  rw [face_apply, weights_map_apply]
  apply Finset.sum_eq_zero
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  exact absurd hl (Fin.succAbove_ne i l)

theorem face_mem_sBdry {n : ℕ} (i : Fin (n + 2)) (s : Simplex n) : face i s ∈ SBdry (n + 1) :=
  ⟨i, face_weights_self i s⟩

/-- The weight of `faceRetract b t` at the image of another vacant vertex vanishes. -/
theorem faceRetract_weights_eq_zero {n : ℕ} (a b : Fin (n + 2)) (t : Simplex (n + 1))
    (hab : a ≠ b) (ha : t.weights a = 0) (hb : t.weights b = 0) :
    (faceRetract b t).weights (delIdx b a) = 0 := by
  classical
  rw [faceRetract_apply, weights_map_apply]
  apply Finset.sum_eq_zero
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  by_cases hlb : l = b
  · rw [hlb, hb]
  · have := congrArg (fun k => b.succAbove k) hl
    rw [succAbove_delIdx b l hlb, succAbove_delIdx b a hab] at this
    rw [this, ha]

/-- Compatibility of a family of maps on the faces, on the overlaps of faces. -/
def FacesCompat {P W : Type} [TopologicalSpace P] [TopologicalSpace W] {n : ℕ}
    (g : Fin (n + 2) → C(Simplex n × P, W)) : Prop :=
  ∀ (i j : Fin (n + 2)) (t : Simplex (n + 1)) (p : P), t.weights i = 0 → t.weights j = 0 →
    g i (faceRetract i t, p) = g j (faceRetract j t, p)

theorem continuous_of_finite_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} [Finite ι] (F : ι → Set X) (hF : ∀ i, IsClosed (F i))
    (hcov : ∀ x, ∃ i, x ∈ F i) (g : X → Y) (hg : ∀ i, ContinuousOn g (F i)) : Continuous g := by
  have hcov' : (⋃ i, F i) = Set.univ := Set.eq_univ_of_forall fun x => by
    obtain ⟨i, hi⟩ := hcov x; exact Set.mem_iUnion.mpr ⟨i, hi⟩
  exact (locallyFinite_of_finite F).continuous hcov' hF hg

/-- Gluing maps on the faces into a map on the boundary. -/
noncomputable def glueFaces {P W : Type} [TopologicalSpace P] [TopologicalSpace W] {n : ℕ}
    (g : Fin (n + 2) → C(Simplex n × P, W)) (hg : FacesCompat g) :
    C(SBdry (n + 1) × P, W) where
  toFun q := g q.1.2.choose (faceRetract q.1.2.choose q.1.1, q.2)
  continuous_toFun := by
    apply continuous_of_finite_closed_cover
      (fun i : Fin (n + 2) => {q : SBdry (n + 1) × P | q.1.1.weights i = 0})
    · intro i
      exact isClosed_eq ((continuous_weights i).comp (continuous_subtype_val.comp continuous_fst))
        continuous_const
    · intro q; exact q.1.2
    · intro i
      apply ContinuousOn.congr (f := fun q : SBdry (n + 1) × P => g i (faceRetract i q.1.1, q.2))
      · exact (g i).continuous.comp_continuousOn
          (((faceRetract i).continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            continuous_snd).continuousOn
      · intro q hq
        exact hg _ _ q.1.1 q.2 q.1.2.choose_spec hq

theorem glueFaces_face {P W : Type} [TopologicalSpace P] [TopologicalSpace W] {n : ℕ}
    (g : Fin (n + 2) → C(Simplex n × P, W)) (hg : FacesCompat g) (i : Fin (n + 2))
    (s : Simplex n) (p : P) :
    glueFaces g hg (⟨face i s, face_mem_sBdry i s⟩, p) = g i (s, p) := by
  have h := (face_mem_sBdry i s).choose_spec
  change g _ (faceRetract _ (face i s), p) = _
  rw [hg _ i (face i s) p h (face_weights_self i s), faceRetract_face]

theorem glueFaces_apply {P W : Type} [TopologicalSpace P] [TopologicalSpace W] {n : ℕ}
    (g : Fin (n + 2) → C(Simplex n × P, W)) (hg : FacesCompat g) (q : SBdry (n + 1) × P)
    (i : Fin (n + 2)) (hi : q.1.1.weights i = 0) :
    glueFaces g hg q = g i (faceRetract i q.1.1, q.2) :=
  hg _ _ q.1.1 q.2 q.1.2.choose_spec hi

/-- The cosimplicial identity `δʲ⁺¹ ∘ δⁱ = δⁱ ∘ δʲ` for `i ≤ j`. -/
theorem face_face {n : ℕ} (i j : Fin (n + 2)) (hij : i ≤ j) (u : Simplex n) :
    face j.succ (face i u) = face i.castSucc (face j u) := by
  simp only [face_apply, StdSimplex.map_map]
  congr 1
  funext k
  have := congrArg (fun f => (SimplexCategory.Hom.toOrderHom f) k)
    (SimplexCategory.δ_comp_δ hij)
  simpa [SimplexCategory.δ] using this

/-- The simplicial form of compatibility implies `FacesCompat`. -/
theorem facesCompat_of {P W : Type} [TopologicalSpace P] [TopologicalSpace W] {n : ℕ}
    (g : Fin (n + 3) → C(Simplex (n + 1) × P, W))
    (hg : ∀ (i j : Fin (n + 2)), i ≤ j → ∀ (u : Simplex n) (p : P),
      g j.succ (face i u, p) = g i.castSucc (face j u, p)) : FacesCompat g := by
  -- the case `a < b`
  have key : ∀ (a b : Fin (n + 3)) (t : Simplex (n + 2)) (p : P), a < b →
      t.weights a = 0 → t.weights b = 0 →
      g a (faceRetract a t, p) = g b (faceRetract b t, p) := by
    intro a b t p hab ha hb
    have ha' : a ≠ Fin.last (n + 2) := Fin.ne_last_of_lt hab
    have hb' : b ≠ 0 := Fin.ne_zero_of_lt hab
    set i : Fin (n + 2) := a.castPred ha' with hi
    set j : Fin (n + 2) := b.pred hb' with hj
    have hai : a = i.castSucc := by simp [i]
    have hbj : b = j.succ := by simp [j]
    have hij : i ≤ j := by
      rw [Fin.le_def]; rw [Fin.lt_def] at hab; simp only [i, j, Fin.coe_castPred, Fin.val_pred]
      omega
    have hdel : delIdx b a = i := by
      ext; simp only [delIdx, i, Fin.coe_castPred]; rw [Fin.lt_def] at hab; simp [hab]
    set u : Simplex n := faceRetract i (faceRetract b t) with hu
    have hw : (faceRetract b t).weights i = 0 := by
      rw [← hdel]; exact faceRetract_weights_eq_zero a b t (ne_of_lt hab) ha hb
    have hfu : face i u = faceRetract b t := face_faceRetract i _ hw
    have hfj : face j u = faceRetract a t := by
      apply face_injective a
      rw [face_faceRetract a t ha, hai, ← face_face i j hij u, hfu, ← hbj,
        face_faceRetract b t hb]
    rw [← hfj, ← hfu, hai, hbj]
    exact (hg i j hij u p).symm
  intro a b t p ha hb
  rcases lt_trichotomy a b with h | rfl | h
  · exact key a b t p h ha hb
  · rfl
  · exact (key b a t p h hb ha).symm

end Submission.Obl.hs304_simply_connected_cw_comparison
