import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.CylinderFamilyProducts
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.PolynomialFaceSubcomplexes
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.ProjectionFamilyModels
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.ParametricStackModels
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.DuplicatedStackSupports

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- The geometric step of source-coordinate induction. Algebraic weak
anchors and sign tests are converted to an actual compatible family product
by modeling finitely many projection-test zero sets in the lower dimension. -/
theorem generic_family_product_of_algebraic_stack
    {B κ I J : Type} [TopologicalSpace B] [T2Space B] [LocallyConnectedSpace B]
    [Fintype κ] [Fintype J] {n k : ℕ}
    (ih : GenericCompatibleFamilyTriangulation n)
    (u : B → (κ → ℝ)) (hu : Continuous u)
    (S : I → Set (B × (Fin (n + 1) → ℝ))) (hclosed : ∀ i, IsClosed (S i))
    (M : ℝ) (hbox : ∀ i z, z ∈ S i → z.2 ∈ sourceBox (n + 1) M)
    (V : TopologicalSpace.Opens B) (hV : (V : Set B).Nonempty)
    (P : J → Polynomial (MvPolynomial (Fin n ⊕ κ) ℝ))
    (Q : Polynomial (MvPolynomial (Fin n ⊕ κ) ℝ))
    (r : Fin (k + 2) → C(V × (Fin n → ℝ), ℝ))
    (hr : ∀ z, Monotone (fun j => r j z))
    (hfirst : ∀ z, r 0 z = -M) (hlast : ∀ z, r (Fin.last (k + 1)) z = M)
    (hQ : ∀ z : V × (Fin n → ℝ), Q.map (MvPolynomial.eval (Sum.elim z.2 (u z.1.val))) ≠ 0)
    (hann : ∀ j (z : V × (Fin n → ℝ)),
      Polynomial.eval₂ (MvPolynomial.eval (Sum.elim z.2 (u z.1.val))) (r j z) Q = 0)
    (hsign : ∀ i (z w : V × (Fin (n + 1) → ℝ)),
      (∀ j, (0 < Polynomial.eval₂ (MvPolynomial.eval (Sum.elim (Fin.tail z.2) (u z.1.val)))
        (z.2 0) (P j) ↔
        0 < Polynomial.eval₂ (MvPolynomial.eval (Sum.elim (Fin.tail w.2) (u w.1.val)))
          (w.2 0) (P j))) →
      ((z.1.val, z.2) ∈ S i ↔ (w.1.val, w.2) ∈ S i))
    (hgap : ∀ i (z : V × (Fin n → ℝ)) (j : Fin (k + 1)) a b,
      r j.castSucc z < a → a < r j.succ z →
      r j.castSucc z < b → b < r j.succ z →
      ((z.1.val, Fin.cons a z.2) ∈ S i ↔ (z.1.val, Fin.cons b z.2) ∈ S i)) :
    ∃ W : TopologicalSpace.Opens B, W ≤ V ∧ (W : Set B).Nonempty ∧
      Nonempty (CompatibleFamilyProduct S W) := by
  classical
  obtain ⟨H, hH⟩ := exists_finite_tests_anchor_collisions_and_band_support P Q
  obtain ⟨W, hWV, hW, hWconn, F, hcoords, htests⟩ :=
    generic_projection_test_family_model n ih M u hu H V hV
  let : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hWconn
  obtain ⟨b₀, hb₀⟩ := hW
  let : Nonempty W := ⟨⟨b₀, hb₀⟩⟩
  let inc : C(W, V) := ⟨Set.inclusion hWV, continuous_subtype_val.subtype_mk _⟩
  let φ : C(W × realization F.complex, V × (Fin n → ℝ)) :=
    ⟨fun z => (inc z.1, F.sourceCoordinates z),
      (inc.continuous.comp continuous_fst).prodMk F.sourceCoordinates.continuous⟩
  let a : Fin (k + 2) → C(W × realization F.complex, ℝ) := fun j => (r j).comp φ
  let rr := BandSupports.duplicate a
  have harr : ∀ z, Monotone (fun j => rr j z) :=
    BandSupports.duplicate_monotone a (fun z => hr (φ z))
  let v : C(W × realization F.complex, (Fin n ⊕ κ) → ℝ) :=
    ⟨fun z => Sum.elim (F.sourceCoordinates z) (u z.1.val), by
      apply continuous_pi
      intro j
      cases j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop⟩
  let lift : C((W × realization F.complex) × ℝ, B × (Fin (n + 1) → ℝ)) :=
    ⟨fun z => (z.1.1.val, Fin.cons z.2 (F.sourceCoordinates z.1)), by
      apply ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
      apply continuous_pi
      intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · exact continuous_snd
      · exact (continuous_apply l).comp (F.sourceCoordinates.continuous.comp continuous_fst)⟩
  let A : I → Set ((W × realization F.complex) × ℝ) := fun i => lift ⁻¹' S i
  have hAclosed (i : I) : IsClosed (A i) := (hclosed i).preimage lift.continuous
  have hAsign : ∀ i z w,
      (∀ j, (0 < Polynomial.eval₂ (MvPolynomial.eval (v z.1)) z.2 (P j) ↔
        0 < Polynomial.eval₂ (MvPolynomial.eval (v w.1)) w.2 (P j))) →
      (z ∈ A i ↔ w ∈ A i) := by
    intro i z w hzw
    apply hsign i (inc z.1.1, Fin.cons z.2 (F.sourceCoordinates z.1))
      (inc w.1.1, Fin.cons w.2 (F.sourceCoordinates w.1))
    simpa only [Fin.tail_cons, Fin.cons_zero, v, inc, ContinuousMap.coe_mk,
      Set.inclusion_mk] using hzw
  let Dtest : MvPolynomial (Fin n ⊕ κ) ℝ → PreAbstractSimplicialComplex (Fin F.vertices) :=
    fun p => if hp : p ∈ H then F.subcomplex (some ⟨p, hp⟩) else ⊥
  have hDtest : ∀ p ∈ H, ∀ b (x : realization F.complex),
      MvPolynomial.eval (v (b, x)) p = 0 ↔ x.val ∈ realization (Dtest p) := by
    intro p hp b x
    simpa only [Dtest, dite_eq_left hp, v, ContinuousMap.coe_mk] using htests ⟨p, hp⟩ (b, x)
  have hinv := anchor_patterns_on_coefficient_faces F.complex P Q H hH v Dtest hDtest rr
    (fun z => hQ (φ z)) (fun j z => hann (BandSupports.duplicateIndex j) (φ z)) A hAsign
  obtain ⟨D, E, _, hD, hEK, hE⟩ :=
    exists_collision_and_support_subcomplexes F.complex rr harr A hAclosed hinv
  have hArepr (i : I) : A i = SupportedStacks.region rr
      (fun j => {z | z.2.val ∈ realization (E i j)}) := by
    ext z
    change z ∈ A i ↔ ∃ j, z.1.2.val ∈ realization (E i j) ∧
      z ∈ closedBand (rr j.castSucc) (rr j.succ)
    have hbound (x : W × realization F.complex) (t : ℝ) (ht : (x, t) ∈ A i) :
        a 0 x ≤ t ∧ t ≤ a (Fin.last (k + 1)) x := by
      have hh := hbox i (lift (x, t)) ht
      have hh' : -M ≤ t ∧ t ≤ M := ⟨hh.1 0, hh.2 0⟩
      simpa only [a, ContinuousMap.comp_apply, hfirst, hlast] using hh'
    have hg := fun x j s t hls hsu hlt htu => hgap i (φ x) j s t hls hsu hlt htu
    have hz := BandSupports.mem_iff_duplicated_entire_bands (A i) (hAclosed i) a hbound hg z.1 z.2
    exact hz.trans (exists_congr fun j => and_congr (hE i j z.1.1 z.1.2) Iff.rfl)
  obtain ⟨m, L, e, he, hmodel⟩ :=
    ParametricStacks.exists_simultaneous_model_of_subcomplex_collisions
      (⟨b₀, hb₀⟩ : W) F.complex rr harr D hD
  have hmodels (i : I) := hmodel (E i) (hEK i)
  choose D' hD'L hmem using hmodels
  have hC (w : W) (x : Fin n → ℝ) :
      (∃ j, (w.val, x) ∈ projectionTestFamily n M u H j) ↔ x ∈ sourceBox n M :=
    projectionTestFamily_union_iff n M u H w.val x
  let C := F.cylinderHomeomorph (sourceBox n M) hC
  have hback (z : (W × realization F.complex) × ℝ) :
      (((C.symm z).val.1.val, (C.symm z).val.2) : B × (Fin (n + 1) → ℝ)) = lift z := by
    apply Prod.ext
    · exact congrArg Subtype.val (F.cylinderHomeomorph_inverse_base (sourceBox n M) hC z)
    · exact F.cylinderHomeomorph_inverse_coordinates (sourceBox n M) hC z
  have hmem' (i : I) (z : SupportedStacks.region rr (fun _ => univ)) :
      (((C.symm z.val).val.1.val, (C.symm z.val).val.2) ∈ S i) ↔
        (e z).2.val ∈ realization (D' i) := by
    rw [hback]
    change z.val ∈ A i ↔ _
    rw [hArepr]
    exact hmem i z
  have hcover (i : I)
      (z : {z : W × (Fin (n + 1) → ℝ) // Fin.tail z.2 ∈ sourceBox n M})
      (hz : (z.val.1.val, z.val.2) ∈ S i) : C z ∈ SupportedStacks.region rr (fun _ => univ) := by
    have hh : C z ∈ A i := by
      change lift (C z) ∈ S i
      rw [← hback, C.symm_apply_apply]
      exact hz
    rw [hArepr] at hh
    obtain ⟨j, _, hj⟩ := hh
    exact ⟨j, trivial, hj⟩
  refine ⟨W, hWV, ⟨b₀, hb₀⟩, ⟨?_⟩⟩
  exact compatibleFamilyProduct_of_cylinder_model F (sourceBox n M) hC S
    (fun i z hz => sourceBox_tail (hbox i (z.1.val, z.2) hz))
    (SupportedStacks.region rr (fun _ => univ)) hcover L D' hD'L e he hmem'

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
