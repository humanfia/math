import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RootCovering
import Mathlib.Topology.ContinuousMap.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Filter Topology

noncomputable section

/-- Around a simple polynomial fibre all roots are enumerated by finitely many
continuous, pairwise distinct functions. This also allows zero functions when
the root fibre is empty. -/
theorem exists_continuous_polynomial_root_sheets_of_evenlyCovered
    {𝕜 : Type*} [RCLike 𝕜] [ProperSpace 𝕜] {ι : Type*} [Fintype ι]
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactlyCoherentSpace X]
    (P : Polynomial (MvPolynomial ι 𝕜)) (A : X → (ι → 𝕜)) (_hA : Continuous A)
    (hlead : ∀ x, MvPolynomial.eval (A x) P.leadingCoeff ≠ 0) (x : X)
    (hcov : IsEvenlyCovered (fun r : {w : X × 𝕜 //
      Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 P = 0} => r.val.1) x
      ((fun r : {w : X × 𝕜 //
        Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 P = 0} => r.val.1) ⁻¹' {x})) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ ∃ (m : ℕ) (g : Fin m → C(U, 𝕜)),
      (∀ u : U, Function.Injective (fun i => g i u)) ∧
      ∀ (u : U) (t : 𝕜), Polynomial.eval₂ (MvPolynomial.eval (A u.val)) t P = 0 ↔
        ∃ i, g i u = t := by
  classical
  let R : Set (X × 𝕜) :=
    {w | Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 P = 0}
  let p : R → X := fun r => r.val.1
  let I := p ⁻¹' {x}
  have hIfin : I.Finite := polynomial_root_fibre_finite P A x (hlead x)
  let : Fintype I := hIfin.fintype
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  obtain ⟨_, U, hxU, hU, _, H, hH⟩ := hcov
  have hfirst (u : U) (i : I) : (H.symm (u, i)).val.val.1 = u.val := by
    have hh := hH (H.symm (u, i))
    simpa only [Homeomorph.apply_symm_apply] using hh.symm
  let g : Fin (Fintype.card I) → C(U, 𝕜) := fun i =>
    ⟨fun u => (H.symm (u, e i)).val.val.2, by fun_prop⟩
  refine ⟨⟨U, hU⟩, hxU, Fintype.card I, g, ?_, ?_⟩
  · intro u i j hij
    have hh : H.symm (u, e i) = H.symm (u, e j) := by
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext ((hfirst u (e i)).trans (hfirst u (e j)).symm) hij
    have hh' := congrArg (fun r => (H r).2) hh
    exact e.injective (by simpa only [Homeomorph.apply_symm_apply] using hh')
  · intro u t
    constructor
    · intro ht
      let r : p ⁻¹' U := ⟨⟨(u.val, t), ht⟩, u.property⟩
      let i := e.symm (H r).2
      have heq : H.symm (u, e i) = r := by
        apply H.injective
        rw [Homeomorph.apply_symm_apply]
        apply Prod.ext
        · apply Subtype.ext
          exact (hH r).symm
        · exact e.apply_symm_apply _
      exact ⟨i, congrArg (fun r : p ⁻¹' U => r.val.val.2) heq⟩
    · rintro ⟨i, rfl⟩
      change Polynomial.eval₂ (MvPolynomial.eval (A u.val))
        (H.symm (u, e i)).val.val.2 P = 0
      have hh := (H.symm (u, e i)).val.property
      simpa only [hfirst] using hh

/-- Simple polynomial roots provide the finite continuous root sheets. -/
theorem exists_continuous_polynomial_root_sheets
    {𝕜 : Type*} [RCLike 𝕜] [ProperSpace 𝕜] {ι : Type*} [Fintype ι]
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactlyCoherentSpace X]
    (P : Polynomial (MvPolynomial ι 𝕜)) (A : X → (ι → 𝕜)) (hA : Continuous A)
    (hlead : ∀ x, MvPolynomial.eval (A x) P.leadingCoeff ≠ 0) (x : X)
    (hs : ∀ t, Polynomial.eval₂ (MvPolynomial.eval (A x)) t P = 0 →
      Polynomial.eval₂ (MvPolynomial.eval (A x)) t P.derivative ≠ 0) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ ∃ (m : ℕ) (g : Fin m → C(U, 𝕜)),
      (∀ u : U, Function.Injective (fun i => g i u)) ∧
      ∀ (u : U) (t : 𝕜), Polynomial.eval₂ (MvPolynomial.eval (A u.val)) t P = 0 ↔
        ∃ i, g i u = t :=
  exists_continuous_polynomial_root_sheets_of_evenlyCovered P A hA hlead x
    (polynomial_root_projection_evenlyCovered P A hA hlead x hs)

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
