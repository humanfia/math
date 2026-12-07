import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RootSheets
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Filter Topology

noncomputable section

/-- A finite family of continuous real functions with distinct values at a
point admits one ordering on a neighborhood of that point. -/
theorem finite_continuous_sheets_locally_ordered
    {X : Type*} [TopologicalSpace X] (m : ℕ) (g : Fin m → C(X, ℝ))
    (x : X) (hx : Function.Injective (fun i => g i x)) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ ∃ σ : Equiv.Perm (Fin m),
      ∀ y ∈ U, StrictMono (fun i => g (σ i) y) := by
  classical
  let S : Finset ℝ := Finset.univ.image (fun i => g i x)
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ hx]
    simp
  let a : Fin m → S := fun i => ⟨g i x, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have ha : Function.Bijective a := by
    constructor
    · intro i j hij
      exact hx (congrArg Subtype.val hij)
    · intro s
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp s.property
      exact ⟨i, Subtype.ext hi⟩
  let e : Fin m ≃ S := Equiv.ofBijective a ha
  let σ : Equiv.Perm (Fin m) := (S.orderIsoOfFin hcard).toEquiv.trans e.symm
  have hσ (i : Fin m) : g (σ i) x = S.orderEmbOfFin hcard i := by
    exact congrArg Subtype.val (e.apply_symm_apply (S.orderIsoOfFin hcard i))
  have hmono : StrictMono (fun i => g (σ i) x) := by
    simpa only [hσ] using (S.orderEmbOfFin hcard).strictMono
  have hp (i j : Fin m) : ∀ᶠ y in 𝓝 x, i < j → g (σ i) y < g (σ j) y := by
    by_cases hij : i < j
    · have hh : ∀ᶠ y in 𝓝 x, g (σ i) y < g (σ j) y :=
        (isOpen_lt (g (σ i)).continuous (g (σ j)).continuous).mem_nhds (hmono hij)
      exact hh.mono fun _ hy _ => hy
    · exact Filter.Eventually.of_forall fun _ h => (hij h).elim
  have hall : ∀ᶠ y in 𝓝 x, StrictMono (fun i => g (σ i) y) := by
    exact Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hp i)
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hall
  exact ⟨⟨U, hU⟩, hxU, σ, fun y hy => hUsub hy⟩

/-- Every simple real polynomial fibre admits a complete ordered list of
continuous root functions on a neighborhood. -/
theorem exists_ordered_polynomial_root_sheets_of_evenlyCovered
    {ι : Type*} [Fintype ι]
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactlyCoherentSpace X]
    (P : Polynomial (MvPolynomial ι ℝ)) (A : X → (ι → ℝ)) (hA : Continuous A)
    (hlead : ∀ x, MvPolynomial.eval (A x) P.leadingCoeff ≠ 0) (x : X)
    (hcov : IsEvenlyCovered (fun r : {w : X × ℝ //
      Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 P = 0} => r.val.1) x
      ((fun r : {w : X × ℝ //
        Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 P = 0} => r.val.1) ⁻¹' {x})) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ ∃ (m : ℕ) (g : Fin m → C(U, ℝ)),
      (∀ u : U, StrictMono (fun i => g i u)) ∧
      ∀ (u : U) (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval (A u.val)) t P = 0 ↔
        ∃ i, g i u = t := by
  obtain ⟨U, hxU, m, g, hginj, hgroot⟩ :=
    exists_continuous_polynomial_root_sheets_of_evenlyCovered P A hA hlead x hcov
  obtain ⟨V, hxV, σ, hσ⟩ :=
    finite_continuous_sheets_locally_ordered m g ⟨x, hxU⟩ (hginj ⟨x, hxU⟩)
  let W : TopologicalSpace.Opens X :=
    ⟨Subtype.val '' (V : Set U), U.isOpen.isOpenMap_subtype_val _ V.isOpen⟩
  have hWU : W ≤ U := by
    rintro _ ⟨u, hu, rfl⟩
    exact u.property
  let j : C(W, U) := ⟨Set.inclusion hWU, by fun_prop⟩
  have hj (w : W) : j w ∈ V := by
    obtain ⟨u, hu, heq⟩ := w.property
    have hw : j w = u := Subtype.ext heq.symm
    rwa [hw]
  refine ⟨W, ⟨⟨x, hxU⟩, hxV, rfl⟩, m, fun i => (g (σ i)).comp j,
    fun w => hσ (j w) (hj w), ?_⟩
  intro w t
  constructor
  · intro ht
    obtain ⟨i, hi⟩ := (hgroot (j w) t).mp ht
    exact ⟨σ.symm i, by simpa using hi⟩
  · rintro ⟨i, hi⟩
    exact (hgroot (j w) t).mpr ⟨σ i, hi⟩

/-- The ordered-sheet specialization for simple real polynomial roots. -/
theorem exists_ordered_polynomial_root_sheets
    {ι : Type*} [Fintype ι]
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactlyCoherentSpace X]
    (P : Polynomial (MvPolynomial ι ℝ)) (A : X → (ι → ℝ)) (hA : Continuous A)
    (hlead : ∀ x, MvPolynomial.eval (A x) P.leadingCoeff ≠ 0) (x : X)
    (hs : ∀ t, Polynomial.eval₂ (MvPolynomial.eval (A x)) t P = 0 →
      Polynomial.eval₂ (MvPolynomial.eval (A x)) t P.derivative ≠ 0) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ ∃ (m : ℕ) (g : Fin m → C(U, ℝ)),
      (∀ u : U, StrictMono (fun i => g i u)) ∧
      ∀ (u : U) (t : ℝ), Polynomial.eval₂ (MvPolynomial.eval (A u.val)) t P = 0 ↔
        ∃ i, g i u = t :=
  exists_ordered_polynomial_root_sheets_of_evenlyCovered P A hA hlead x
    (polynomial_root_projection_evenlyCovered P A hA hlead x hs)

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
