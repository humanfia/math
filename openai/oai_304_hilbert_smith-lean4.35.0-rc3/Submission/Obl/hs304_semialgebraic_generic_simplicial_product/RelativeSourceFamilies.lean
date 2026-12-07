import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RelativeNoetherShears
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.GenericOpen

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

/-- Finitely many source polynomial supports can be made stable over one
relative parameter open without changing any specialization. -/
theorem exists_open_finite_source_support_nonvanishing
    {B I σ κ : Type} [TopologicalSpace B] [Finite I]
    (p : I → MvPolynomial σ (MvPolynomial κ ℝ))
    (u : B → (κ → ℝ)) (hu : Continuous u)
    (V : TopologicalSpace.Opens B) (hV : (V : Set B).Nonempty) :
    ∃ W : TopologicalSpace.Opens B, W ≤ V ∧ (W : Set B).Nonempty ∧
      ∃ q : I → MvPolynomial σ (MvPolynomial κ ℝ),
        (∀ (i : I) (w : W), MvPolynomial.map (MvPolynomial.eval (u w.val)) (q i) =
          MvPolynomial.map (MvPolynomial.eval (u w.val)) (p i)) ∧
        ∀ (i : I) (w : W) (v : σ →₀ ℕ), v ∈ (q i).support →
          MvPolynomial.eval (u w.val) ((q i).coeff v) ≠ 0 := by
  let Good (i : I) (W : TopologicalSpace.Opens B) : Prop :=
    ∃ q : MvPolynomial σ (MvPolynomial κ ℝ),
      (∀ w : W, MvPolynomial.map (MvPolynomial.eval (u w.val)) q =
        MvPolynomial.map (MvPolynomial.eval (u w.val)) (p i)) ∧
      ∀ (w : W) (v : σ →₀ ℕ), v ∈ q.support →
        MvPolynomial.eval (u w.val) (q.coeff v) ≠ 0
  have hmono (i : I) (U W : TopologicalSpace.Opens B) (hUW : U ≤ W)
      (h : Good i W) : Good i U := by
    obtain ⟨q, hq, hc⟩ := h
    exact ⟨q, fun w => hq ⟨w.val, hUW w.property⟩,
      fun w v hv => hc ⟨w.val, hUW w.property⟩ v hv⟩
  obtain ⟨W, hWV, hW, hall⟩ := exists_open_all_finite_generic Good hmono
    (fun i V hV => exists_open_source_support_nonvanishing (p i) u hu V hV) V hV
  choose q hq hc using hall
  exact ⟨W, hWV, hW, q, hq, hc⟩

/-- One relative parameter open determines exactly which source tests are
identically zero. The product of the remaining tests admits one common
triangular normalization with a scalar leading coefficient nonzero on that
whole open, independently of every lower source coordinate. -/
theorem exists_open_relative_active_source_family
    {B I κ : Type} [TopologicalSpace B] [Fintype I] (n : ℕ)
    (p : I → MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
    (u : B → (κ → ℝ)) (hu : Continuous u)
    (V : TopologicalSpace.Opens B) (hV : (V : Set B).Nonempty) :
    ∃ W : TopologicalSpace.Opens B, W ≤ V ∧ (W : Set B).Nonempty ∧
      ∃ (s : Finset I) (q : MvPolynomial (Fin (n + 1)) (MvPolynomial κ ℝ))
        (a : MvPolynomial κ ℝ),
        (∀ (i : I), i ∉ s → ∀ w : W,
          MvPolynomial.map (MvPolynomial.eval (u w.val)) (p i) = 0) ∧
        (∀ i ∈ s, ∀ w : W,
          MvPolynomial.map (MvPolynomial.eval (u w.val)) (p i) ≠ 0) ∧
        q ≠ 0 ∧
        (∀ w : W, MvPolynomial.map (MvPolynomial.eval (u w.val)) q =
          MvPolynomial.map (MvPolynomial.eval (u w.val)) (∏ i ∈ s, p i)) ∧
        (∀ w : W, MvPolynomial.eval (u w.val) a ≠ 0) ∧
        (MvPolynomial.finSuccEquiv (MvPolynomial κ ℝ) n
          (NoetherShears.equivalence q q)).leadingCoeff = MvPolynomial.C a := by
  classical
  obtain ⟨U, hUV, hU, r, hr, hrc⟩ :=
    exists_open_finite_source_support_nonvanishing p u hu V hV
  let s := Finset.univ.filter fun i => r i ≠ 0
  have hactive (i : I) (hi : i ∈ s) (w : U) :
      MvPolynomial.map (MvPolynomial.eval (u w.val)) (p i) ≠ 0 := by
    rw [← hr i w]
    obtain ⟨v, hv⟩ := MvPolynomial.support_nonempty.mpr (Finset.mem_filter.mp hi).2
    intro hz
    apply hrc i w v hv
    rw [← MvPolynomial.coeff_map, hz]
    rfl
  have hinactive (i : I) (hi : i ∉ s) (w : U) :
      MvPolynomial.map (MvPolynomial.eval (u w.val)) (p i) = 0 := by
    have hri : r i = 0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [← hr i w, hri, map_zero]
  obtain ⟨W, hWU, hW, hnorm⟩ :=
    exists_open_relative_source_normalization n (∏ i ∈ s, p i) u hu U hU
  have hprod (w : W) :
      MvPolynomial.map (MvPolynomial.eval (u w.val)) (∏ i ∈ s, p i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i hi => hactive i hi ⟨w.val, hWU w.property⟩)
  rcases hnorm with hzero | ⟨q, a, hq, hqp, ha, hlead, _⟩
  · obtain ⟨w, hw⟩ := hW
    exact (hprod ⟨w, hw⟩ (hzero ⟨w, hw⟩)).elim
  · exact ⟨W, hWU.trans hUV, hW, s, q, a,
      fun i hi w => hinactive i hi ⟨w.val, hWU w.property⟩,
      fun i hi w => hactive i hi ⟨w.val, hWU w.property⟩, hq, hqp, ha, hlead⟩

end
end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
