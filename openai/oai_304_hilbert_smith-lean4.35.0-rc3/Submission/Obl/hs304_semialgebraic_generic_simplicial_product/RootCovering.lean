import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RootProjection
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.GraphCharts
import Mathlib.Topology.Covering.Basic
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Filter Topology

noncomputable section

/-- A simple polynomial root gives a projection chart, also after arbitrary
continuous change of parameters. -/
theorem polynomial_root_projection_chart
    {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    {X : Type*} [TopologicalSpace X]
    (P : Polynomial (MvPolynomial ι 𝕜)) (A : X → (ι → 𝕜)) (hA : Continuous A)
    (z : {w : X × 𝕜 // Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 P = 0})
    (hs : Polynomial.eval₂ (MvPolynomial.eval (A z.val.1)) z.val.2 P.derivative ≠ 0) :
    ∃ e : OpenPartialHomeomorph
        {w : X × 𝕜 // Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 P = 0} X,
      z ∈ e.source ∧ (e : _ → X) = (fun r => r.val.1) := by
  obtain ⟨g, hg, hg₀, hgr, huniq⟩ :=
    exists_local_polynomial_root P (A z.val.1) z.val.2 z.property hs
  have hgc : ∀ᶠ a in 𝓝 (A z.val.1), ContinuousAt g a :=
    (hg.eventually (by norm_num)).mono fun a ha => ha.continuousAt
  obtain ⟨U, hUsub, hU, hzU⟩ := mem_nhds_iff.mp (hgc.and hgr)
  have hgU : ContinuousOn g U :=
    continuousOn_of_forall_continuousAt fun a ha => (hUsub ha).1
  have hgR : ∀ a ∈ U, Polynomial.eval₂ (MvPolynomial.eval a) (g a) P = 0 :=
    fun a ha => (hUsub ha).2
  have hc : Continuous (fun w : X × 𝕜 => (A w.1, w.2)) :=
    (hA.comp continuous_fst).prodMk continuous_snd
  have huniq' : ∀ᶠ w : X × 𝕜 in 𝓝 z.val,
      Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 P = 0 ↔ g (A w.1) = w.2 :=
    hc.continuousAt huniq
  obtain ⟨T, hTsub, hT, hzT⟩ := mem_nhds_iff.mp huniq'
  exact graph_projection_chart _ z (fun x => g (A x))
    (A ⁻¹' U) (hU.preimage hA) hzU
    (hgU.comp hA.continuousOn (fun _ h => h))
    (fun x hx => hgR (A x) hx) hg₀ T hT hzT
    (fun w hw hroot => (hTsub hw).mp hroot)

/-- A nonzero specialization has finitely many roots in the literal zero-set
projection, regardless of multiplicities. -/
theorem polynomial_root_fibre_finite
    {𝕜 : Type*} [Field 𝕜] {ι X : Type*}
    (P : Polynomial (MvPolynomial ι 𝕜)) (A : X → (ι → 𝕜)) (x : X)
    (hx : MvPolynomial.eval (A x) P.leadingCoeff ≠ 0) :
    ((fun r : {w : X × 𝕜 //
      Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 P = 0} => r.val.1) ⁻¹' {x}).Finite := by
  let Q := P.map (MvPolynomial.eval (A x))
  have hQ : Q ≠ 0 := by
    intro h
    apply hx
    have hh := congrArg (fun q : Polynomial 𝕜 => q.coeff P.natDegree) h
    simpa only [Q, Polynomial.coeff_map, Polynomial.coeff_natDegree,
      Polynomial.coeff_zero] using hh
  have hfin : {t : 𝕜 | Polynomial.eval₂ (MvPolynomial.eval (A x)) t P = 0}.Finite := by
    simpa only [Q, Polynomial.IsRoot.def, Polynomial.eval_map] using
      Polynomial.finite_setOfPred_isRoot hQ
  refine hfin.of_injOn (f := fun r => r.val.2) ?_ ?_
  · intro r hr
    change r.val.1 = x at hr
    change Polynomial.eval₂ (MvPolynomial.eval (A x)) r.val.2 P = 0
    rw [← hr]
    exact r.property
  · intro r hr s hs heq
    change r.val.1 = x at hr
    change s.val.1 = x at hs
    apply Subtype.ext
    exact Prod.ext (hr.trans hs.symm) heq

/-- Every parameter with only simple roots has an actual finite product
neighborhood, including parameters with an empty root fibre. -/
theorem polynomial_root_projection_evenlyCovered
    {𝕜 : Type*} [RCLike 𝕜] [ProperSpace 𝕜] {ι : Type*} [Fintype ι]
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactlyCoherentSpace X]
    (P : Polynomial (MvPolynomial ι 𝕜)) (A : X → (ι → 𝕜)) (hA : Continuous A)
    (hlead : ∀ x, MvPolynomial.eval (A x) P.leadingCoeff ≠ 0) (x : X)
    (hs : ∀ t, Polynomial.eval₂ (MvPolynomial.eval (A x)) t P = 0 →
      Polynomial.eval₂ (MvPolynomial.eval (A x)) t P.derivative ≠ 0) :
    IsEvenlyCovered (fun r : {w : X × 𝕜 //
      Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 P = 0} => r.val.1)
      x ((fun r : {w : X × 𝕜 //
        Polynomial.eval₂ (MvPolynomial.eval (A w.1)) w.2 P = 0} => r.val.1) ⁻¹' {x}) := by
  apply (polynomial_root_projection_isProperMap P A hA hlead).isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
    (polynomial_root_fibre_finite P A x (hlead x))
  intro r hr
  have hrx : r.val.1 = x := hr
  apply polynomial_root_projection_chart P A hA r
  rw [hrx]
  exact hs r.val.2 (by simpa only [hrx] using r.property)

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
