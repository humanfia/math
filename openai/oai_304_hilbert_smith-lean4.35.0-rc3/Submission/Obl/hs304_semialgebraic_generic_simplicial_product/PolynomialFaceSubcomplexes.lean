import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.PolynomialAnchorPatterns
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.CoefficientFaceTopology

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- If projection-test zero sets are subcomplexes, anchor collisions and
whole-band selection are constant on each parameterized open coefficient face. -/
theorem anchor_patterns_on_coefficient_faces
    {B ι I A Λ : Type} [TopologicalSpace B] [PreconnectedSpace B]
    [Fintype ι] [Fintype I] {n : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n))
    (P : I → Polynomial (MvPolynomial ι ℝ)) (Q : Polynomial (MvPolynomial ι ℝ))
    (H : Finset (MvPolynomial ι ℝ)) (hcontrol : ControlsAnchorBandPatterns P Q H)
    (u : C(B × realization K, ι → ℝ))
    (D : MvPolynomial ι ℝ → PreAbstractSimplicialComplex (Fin n))
    (hD : ∀ p ∈ H, ∀ b (x : realization K),
      MvPolynomial.eval (u (b, x)) p = 0 ↔ x.val ∈ realization (D p))
    (a : A → C(B × realization K, ℝ))
    (hQ : ∀ z, Q.map (MvPolynomial.eval (u z)) ≠ 0)
    (ha : ∀ i z, Polynomial.eval₂ (MvPolynomial.eval (u z)) (a i z) Q = 0)
    (S : Λ → Set ((B × realization K) × ℝ))
    (hS : ∀ k z w,
      (∀ i, (0 < Polynomial.eval₂ (MvPolynomial.eval (u z.1)) z.2 (P i) ↔
        0 < Polynomial.eval₂ (MvPolynomial.eval (u w.1)) w.2 (P i))) →
      (z ∈ S k ↔ w ∈ S k))
    (b c : B) (x y : realization K) (hxy : x.val.weights.support = y.val.weights.support) :
    (∀ i j, a i (b, x) = a j (b, x) ↔ a i (c, y) = a j (c, y)) ∧
      ∀ k i j, (b, x) ∈ fullBandSupport (a i) (a j) (S k) ↔
        (c, y) ∈ fullBandSupport (a i) (a j) (S k) := by
  classical
  let s := x.val.weights.support
  let F := coefficientOpenFace K s
  let : PreconnectedSpace F :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_coefficientOpenFace K s)
  let Φ : C(B × F, B × realization K) :=
    ⟨fun z => (z.1, z.2.val), continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
  let v : C(B × F, ι → ℝ) := u.comp Φ
  have hstatus (p : MvPolynomial ι ℝ) (hp : p ∈ H) :
      (∀ z : B × F, MvPolynomial.eval (v z) p = 0) ∨
      (∀ z : B × F, MvPolynomial.eval (v z) p ≠ 0) := by
    have hzero (z : B × F) : MvPolynomial.eval (v z) p = 0 ↔ s ∈ (D p).faces := by
      have hh := hD p hp z.1 z.2.val
      change MvPolynomial.eval (v z) p = 0 ↔ z.2.val.val.weights.support ∈ (D p).faces at hh
      rw [show z.2.val.val.weights.support = s from z.2.property] at hh
      exact hh
    by_cases hs : s ∈ (D p).faces
    · exact Or.inl (fun z => (hzero z).mpr hs)
    · exact Or.inr (fun z hz => hs ((hzero z).mp hz))
  let a' : A → C(B × F, ℝ) := fun i => (a i).comp Φ
  let S' : Λ → Set ((B × F) × ℝ) :=
    fun k => (fun z => (Φ z.1, z.2)) ⁻¹' S k
  have hS' : ∀ k (z w : (B × F) × ℝ),
      (∀ i, (0 < Polynomial.eval₂ (MvPolynomial.eval (v z.1)) z.2 (P i) ↔
        0 < Polynomial.eval₂ (MvPolynomial.eval (v w.1)) w.2 (P i))) →
      (z ∈ S' k ↔ w ∈ S' k) := fun k z w hz => hS k (Φ z.1, z.2) (Φ w.1, w.2) hz
  let bx : B × F := (b, ⟨x, rfl⟩)
  let cy : B × F := (c, ⟨y, hxy.symm⟩)
  have hpattern := hcontrol v v.continuous hstatus a'
    (fun z => hQ (Φ z)) (fun i z => ha i (Φ z)) S' hS' bx
  exact ⟨fun i j => hpattern.1 i j bx cy, fun k i j => hpattern.2 k i j bx cy⟩

/-- Closed facewise collision and full-band-support predicates produce all
the actual subcomplexes needed by the simultaneous parameter stack model. -/
theorem exists_collision_and_support_subcomplexes
    {B Λ : Type} [TopologicalSpace B] [Nonempty B] {n k : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n))
    (r : Fin (k + 2) → C(B × realization K, ℝ))
    (hr : ∀ z, Monotone (fun j => r j z))
    (S : Λ → Set ((B × realization K) × ℝ)) (hS : ∀ i, IsClosed (S i))
    (hinv : ∀ (b c : B) (x y : realization K),
      x.val.weights.support = y.val.weights.support →
      (∀ i j, r i (b, x) = r j (b, x) ↔ r i (c, y) = r j (c, y)) ∧
        ∀ i j l, (b, x) ∈ fullBandSupport (r j) (r l) (S i) ↔
          (c, y) ∈ fullBandSupport (r j) (r l) (S i)) :
    ∃ (D : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n))
      (E : Λ → Fin (k + 1) → PreAbstractSimplicialComplex (Fin n)),
      (∀ j, (D j).faces ⊆ K.faces) ∧
      (∀ j b (x : realization K), r j.castSucc (b, x) = r j.succ (b, x) ↔
        x.val ∈ realization (D j)) ∧
      (∀ i j, (E i j).faces ⊆ K.faces) ∧
      (∀ i j b (x : realization K),
        (b, x) ∈ fullBandSupport (r j.castSucc) (r j.succ) (S i) ↔
          x.val ∈ realization (E i j)) := by
  classical
  have hcoll (j : Fin (k + 1)) :=
    exists_subcomplex_of_closed_parameter_support_invariant K
      {z | r j.castSucc z = r j.succ z}
      (isClosed_eq (r j.castSucc).continuous (r j.succ).continuous)
      (fun b c x y hxy => (hinv b c x y hxy).1 j.castSucc j.succ)
  choose D hDK hD using hcoll
  have hsupp (i : Λ) (j : Fin (k + 1)) :=
    exists_subcomplex_fullBandSupport K (r j.castSucc) (r j.succ)
      (fun z => hr z (show j.castSucc ≤ j.succ by change j.val ≤ j.val + 1; omega))
      (S i) (hS i) (fun b c x y hxy => (hinv b c x y hxy).2 i j.castSucc j.succ)
  choose E hEK hE using hsupp
  exact ⟨D, E, hDK, hD, hEK, hE⟩

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
