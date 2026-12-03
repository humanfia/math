import Mathlib
import Submission.Obl.hs304_simply_connected_cw_comparison.SimplexModel
import Submission.Obl.hs304_simply_connected_cw_comparison.HomotopyPart

/-!
# Tools for constructing face-compatible families dimension by dimension

* `exists_seq`: dependent choice along `ℕ`;
* simplicial identities for singular simplices, in the form used by `facesCompat_of`;
* `facesCompat_zero`: faces of a `1`-simplex never overlap;
* `glueBdry`: compatible face data of a singular simplex glue to a map on its boundary.
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open CategoryTheory Convexity Opposite
open scoped Simplicial unitInterval

/-- Dependent choice along `ℕ`. -/
theorem exists_seq {A : ℕ → Type*} (good : ∀ n, A n → Prop) (R : ∀ n, A n → A (n + 1) → Prop)
    (h0 : ∃ a, good 0 a) (hstep : ∀ n a, good n a → ∃ b, good (n + 1) b ∧ R n a b) :
    ∃ a : ∀ n, A n, ∀ n, good n (a n) ∧ R n (a n) (a (n + 1)) := by
  let seq : ∀ n, {a : A n // good n a} := fun n => Nat.rec ⟨h0.choose, h0.choose_spec⟩
    (fun n a => ⟨(hstep n a.1 a.2).choose, (hstep n a.1 a.2).choose_spec.1⟩) n
  refine ⟨fun n => (seq n).1, fun n => ⟨(seq n).2, ?_⟩⟩
  exact (hstep n (seq n).1 (seq n).2).choose_spec.2

theorem sBdry_zero_empty (t : Simplex 0) : t ∉ SBdry 0 := by
  rintro ⟨i, hi⟩
  have := sum_weights t
  have hi0 : i = 0 := Fin.ext (by omega)
  rw [Fin.sum_univ_one, ← hi0, hi] at this
  exact zero_ne_one this

theorem facesCompat_zero {P W : Type} [TopologicalSpace P] [TopologicalSpace W]
    (g : Fin 2 → C(Simplex 0 × P, W)) : FacesCompat g := by
  intro i j t p hi hj
  by_cases hij : i = j
  · rw [hij]
  · exfalso
    have h01 : t.weights 0 + t.weights 1 = 1 := by
      have := sum_weights t; rwa [Fin.sum_univ_two] at this
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [Fin.zero_eta, Fin.mk_one] at hi hj; linarith
    · simp only [Fin.zero_eta, Fin.mk_one] at hi hj; linarith
    · exact hij rfl

/-- The simplicial identity `δᵢ ∘ δⱼ₊₁ = δⱼ ∘ δᵢ` (`i ≤ j`) for simplicial sets. -/
theorem sset_δ_δ {K : SSet.{0}} {n : ℕ} (i j : Fin (n + 2)) (hij : i ≤ j) (x : K _⦋n + 2⦌) :
    K.δ i (K.δ j.succ x) = K.δ j (K.δ i.castSucc x) := by
  have := congrArg (fun m => m x) (SimplicialObject.δ_comp_δ K hij)
  simpa using this

/-- A face of a singular simplex as a map. -/
theorem smap_δ_apply {X : TopCat.{0}} {n : ℕ} (i : Fin (n + 2)) (x : Sing X (n + 1))
    (t : Simplex n) : smap ((TopCat.toSSet.obj X).δ i x) t = smap x (face i t) := rfl

/-- The singular simplex of `Y` induced by a map, as a map. -/
theorem smap_toSSet_map {X Z : TopCat.{0}} (g : X ⟶ Z) {n : ℕ} (x : Sing X n) :
    smap ((TopCat.toSSet.map g).app (op ⦋n⦌) x) = g.hom.comp (smap x) := rfl

/-- The boundary datum of an `(n+1)`-simplex from maps on its faces, with a parameter. -/
noncomputable def glueBdry {P W : Type} [TopologicalSpace P] [TopologicalSpace W] {n : ℕ}
    (g : Fin (n + 2) → C(Simplex n × P, W)) (hg : FacesCompat g) : C(SBdry (n + 1) × P, W) :=
  glueFaces g hg

end Submission.Obl.hs304_simply_connected_cw_comparison
