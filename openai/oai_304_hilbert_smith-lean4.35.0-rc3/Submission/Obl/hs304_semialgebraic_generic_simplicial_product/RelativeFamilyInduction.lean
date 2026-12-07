import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.StackFamilyProducts
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativeSourceAnchors
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.PointwiseGapSigns

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set

noncomputable section

/-- Normalize one finite relative family, cut it by global bounded algebraic
anchors, and apply the lower-dimensional projection-test model. -/
theorem genericCompatibleFamilyTriangulation_succ {n : ℕ}
    (ih : GenericCompatibleFamilyTriangulation n) : GenericCompatibleFamilyTriangulation (n + 1) := by
  intro B κ I _ _ _ _ _ u hu S hpoly hclosed hbound V hV
  classical
  obtain ⟨U, hUV, hU, P, s, q, a, _, hlead, ha, hinactive, hprod, hsign⟩ :=
    exists_normalized_relative_family_sign_data n u hu S hpoly V hV
  let θ := sourceNormalizationHomeomorph q
  let T : I → Set (B × (Fin (n + 1) → ℝ)) :=
    fun i => (fun z => (z.1, θ z.2)) ⁻¹' S i
  have hTclosed (i : I) : IsClosed (T i) :=
    (hclosed i).preimage (continuous_fst.prodMk (θ.continuous.comp continuous_snd))
  obtain ⟨C, hC, hCbound⟩ := hbound
  have hC' : IsCompact (θ ⁻¹' C) := θ.isCompact_preimage.mpr hC
  obtain ⟨M, hM, hCbox, _⟩ := exists_positive_sourceBox_of_isCompact (θ ⁻¹' C) hC'
  have hTbox (i : I) (z : B × (Fin (n + 1) → ℝ)) (hz : z ∈ T i) :
      z.2 ∈ sourceBox (n + 1) M := hCbox (hCbound i (z.1, θ z.2) hz)
  let v : U → (κ → ℝ) := fun b => u b.val
  have hv : Continuous v := hu.comp continuous_subtype_val
  let tests : P → Polynomial (MvPolynomial (Fin n ⊕ κ) ℝ) :=
    fun p => normalizedVerticalSourceTest q p.val
  have hTsign : ∀ i (z w : U × (Fin (n + 1) → ℝ)),
      (∀ p, (0 < Polynomial.eval₂ (MvPolynomial.eval (Sum.elim (Fin.tail z.2) (u z.1.val)))
        (z.2 0) (tests p) ↔
        0 < Polynomial.eval₂ (MvPolynomial.eval (Sum.elim (Fin.tail w.2) (u w.1.val)))
          (w.2 0) (tests p))) →
      ((z.1.val, z.2) ∈ T i ↔ (w.1.val, w.2) ∈ T i) := by
    intro i z w hzw
    apply hsign i z w
    intro p
    simpa only [tests, normalizedVerticalSourceTest, verticalPolynomialOfSource_eval,
      Fin.cons_self_tail] using hzw p
  obtain ⟨k, r, Q, _, hQ, hr, hfirst, hlast, hcover, hann⟩ :=
    exists_relative_normalized_source_anchors q a v hv hlead ha M hM.le
  have hzero := normalized_tests_bounded_zero_incidence q v (fun p : P => p.val) s
    hinactive hprod r M hfirst hlast hcover
  let g : P → C((U × (Fin n → ℝ)) × ℝ, ℝ) := fun p =>
    ⟨fun z => Polynomial.eval₂ (MvPolynomial.eval (Sum.elim z.1.2 (v z.1.1))) z.2 (tests p),
      (contDiff_polynomial_family (tests p) 0).continuous.comp
        (((continuous_source_parameter_coordinates v hv).comp continuous_fst).prodMk continuous_snd)⟩
  let A : I → Set ((U × (Fin n → ℝ)) × ℝ) :=
    fun i => {z | (z.1.1.val, Fin.cons z.2 z.1.2) ∈ T i}
  have hAsign (i : I) (z w : (U × (Fin n → ℝ)) × ℝ)
      (hzw : ∀ p, 0 < g p z ↔ 0 < g p w) : (z ∈ A i ↔ w ∈ A i) := by
    apply hTsign i (z.1.1, Fin.cons z.2 z.1.2) (w.1.1, Fin.cons w.2 w.1.2)
    simpa only [Fin.tail_cons, Fin.cons_zero, g, v, ContinuousMap.coe_mk] using hzw
  have hgap := fun i => RootBandSigns.pointwise_gap_membership_iff_of_bounded_zeros
    r hr g hzero (A i) (hAsign i)
  obtain ⟨W, hWU, hW, ⟨F⟩⟩ := generic_family_product_of_algebraic_stack ih u hu T hTclosed
    M hTbox U hU tests Q r hr hfirst hlast hQ (fun j z => hann z j) hTsign hgap
  exact ⟨W, hWU.trans hUV, hW, ⟨CompatibleFamilyProduct.transportSource S W θ F⟩⟩

/-- Every finite closed bounded relative polynomial family has a generic
simultaneous finite coefficient model, in every source dimension. -/
theorem genericCompatibleFamilyTriangulation_all (n : ℕ) : GenericCompatibleFamilyTriangulation n := by
  induction n with
  | zero => exact genericCompatibleFamilyTriangulation_zero
  | succ n ih => exact genericCompatibleFamilyTriangulation_succ ih

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
