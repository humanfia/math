import Submission.Obl.Root.FiniteConjugate
import Submission.Obl.Root.SubgradientComparison
import Submission.Lib.Brenier.ConvexGradientLaw

open Set MeasureTheory InnerProductSpace

namespace Submission.Obl.Root.WeakMongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma isClosed_subgradientGraph {φ : E → ℝ} (hφ : Continuous φ) :
    IsClosed {p : E × E | ∀ z, φ p.1 + inner ℝ p.2 (z-p.1) ≤ φ z} := by
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro z
  exact isClosed_le ((hφ.comp continuous_fst).add
    (continuous_snd.inner (continuous_const.sub continuous_fst))) continuous_const

/-- Open sets have measurable images under the full subgradient relation. -/
lemma measurableSet_subgradientImage {φ : E → ℝ} (hφ : Continuous φ)
    {s : Set E} (hs : IsOpen s) : MeasurableSet (subgradientImage φ s) := by
  let A : Set (E × E) := {p | p.1 ∈ s ∧ ∀ z, φ p.1 + inner ℝ p.2 (z-p.1) ≤ φ z}
  have hA : IsLocallyClosed A :=
    (hs.preimage continuous_fst).isLocallyClosed.inter (isClosed_subgradientGraph hφ).isLocallyClosed
  letI : LocallyCompactSpace A := hA.locallyCompactSpace
  have hi : IsSigmaCompact (Set.range (fun p : A => p.val.2)) := by
    simpa only [image_univ, Function.comp_def] using IsSigmaCompact.image
      (continuous_snd.comp continuous_subtype_val : Continuous (fun p : A => p.val.2))
      (isSigmaCompact_univ : IsSigmaCompact (univ : Set A))
  have he : subgradientImage φ s = Set.range (fun p : A => p.val.2) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨(x,y),hx,hxy⟩,rfl⟩
    · rintro ⟨⟨⟨x,y⟩,hx,hxy⟩,rfl⟩
      exact ⟨x,hx,hxy⟩
  obtain ⟨K,hK,hcov⟩ := hi
  rw [he, ← hcov]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- Full target support makes the conjugate finite and identifies its
reverse gradient graph with the entire coupling. -/
theorem conjugate_graph_law
    {φ : E → ℝ} {π : Measure (E × E)} {μ ν : Measure E}
    (hfst : Measure.map Prod.fst π = μ) (hsnd : Measure.map Prod.snd π = ν)
    (hνabs : ν ≪ volume) (hsupp : ν.support = univ)
    (hR : ∀ᵐ p ∂π, ∀ z, φ p.1 + inner ℝ p.2 (z-p.1) ≤ φ z) :
    FenchelReal.domain φ = univ ∧
    Measure.map (gradient (FenchelReal.conjugate φ)) ν = μ ∧
    π = Measure.map (fun y => (gradient (FenchelReal.conjugate φ) y, y)) ν := by
  let R : Set (E × E) := {p | ∀ z, φ p.1 + inner ℝ p.2 (z-p.1) ≤ φ z}
  have hdom : FenchelReal.domain φ = univ :=
    FenchelReal.domain_eq_univ_of_dense_support (fun _ hp => hp)
      (FenchelReal.dense_target_projection hsnd hsupp hR)
  let ψ := FenchelReal.conjugate φ
  have hψ : ConvexOn ℝ univ ψ := FenchelReal.conjugate_convex hdom
  have hmψ := Submission.Lib.Brenier.ConvexGradientLaw.measurable_gradient ψ
  let ρ := Measure.map Prod.swap π
  have hρfst : Measure.map Prod.fst ρ = ν := by
    rw [Measure.map_map measurable_fst measurable_swap]
    exact hsnd
  have hρsnd : Measure.map Prod.snd ρ = μ := by
    rw [Measure.map_map measurable_snd measurable_swap]
    exact hfst
  have hρsupport : ∀ᵐ p ∂ρ, ∀ z, ψ p.1 + inner ℝ p.2 (z-p.1) ≤ ψ z := by
    have hψc : Continuous ψ := continuousOn_univ.mp (hψ.continuousOn isOpen_univ)
    apply (ae_map_iff measurable_swap.aemeasurable (isClosed_subgradientGraph hψc).measurableSet).mpr
    filter_upwards [hR] with p hp
    exact FenchelReal.support_conjugate hdom hp
  have hρgraph := Submission.Lib.Brenier.ConvexGradientLaw.coupling_eq_graph_map
    hψ hνabs hρfst hρsupport
  have hψlaw := Submission.Lib.Brenier.ConvexGradientLaw.gradient_map_of_subgradient_coupling
    hψ hνabs hρfst hρsnd hρsupport
  have hπgraph : π = Measure.map (fun y => (gradient ψ y, y)) ν := by
    have hgraphm : Measurable (fun y : E => (y, gradient ψ y)) := measurable_id.prodMk hmψ
    have he := congrArg (Measure.map Prod.swap) hρgraph
    rw [Measure.map_map measurable_swap measurable_swap,
      Measure.map_map measurable_swap hgraphm] at he
    change Measure.map id π = Measure.map (fun y => (gradient ψ y, y)) ν at he
    rwa [Measure.map_id] at he
  exact ⟨hdom, hψlaw, hπgraph⟩

/-- A subgradient coupling with a full-support absolutely continuous target
assigns the expected mass to every subgradient image of a measurable set. -/
theorem subgradientImage_mass_of_coupling
    {φ : E → ℝ} {π : Measure (E × E)} {μ ν : Measure E}
    (hfst : Measure.map Prod.fst π = μ) (hsnd : Measure.map Prod.snd π = ν)
    (hνabs : ν ≪ volume) (hsupp : ν.support = univ)
    (hR : ∀ᵐ p ∂π, ∀ z, φ p.1 + inner ℝ p.2 (z-p.1) ≤ φ z)
    {s : Set E} (hs : MeasurableSet s) :
    ν (subgradientImage φ s) = μ s := by
  obtain ⟨hdom, hψlaw, hπgraph⟩ := conjugate_graph_law hfst hsnd hνabs hsupp hR
  let ψ := FenchelReal.conjugate φ
  have hψ : ConvexOn ℝ univ ψ := FenchelReal.conjugate_convex hdom
  have hmψ := Submission.Lib.Brenier.ConvexGradientLaw.measurable_gradient ψ
  have hgraphR : ∀ᵐ y ∂ν, ∀ z, φ (gradient ψ y) + inner ℝ y (z-gradient ψ y) ≤ φ z := by
    rw [hπgraph] at hR
    exact ae_of_ae_map (hmψ.prodMk measurable_id).aemeasurable hR
  have hdψ : ∀ᵐ y ∂ν, DifferentiableAt ℝ ψ y :=
    hνabs.ae_le (Submission.Lib.Brenier.ConvexGradientLaw.ae_differentiable_convex hψ volume)
  have he : subgradientImage φ s =ᵐ[ν] (gradient ψ ⁻¹' s) := by
    filter_upwards [hdψ,hgraphR] with y hy hxy
    change (y ∈ subgradientImage φ s) = (gradient ψ y ∈ s)
    apply propext
    constructor
    · rintro ⟨x,hx,hxs⟩
      have hh := Submission.Lib.Brenier.ConvexGradientLaw.gradient_eq_of_support hy
        (FenchelReal.support_conjugate hdom hxs)
      simpa only [hh] using hx
    · intro hys
      exact ⟨gradient ψ y,hys,hxy⟩
  rw [measure_congr he, ← Measure.map_apply hmψ hs, hψlaw]

/-- The geometric comparison principle transfers to weighted subgradient masses. -/
theorem subgradient_mass_comparison
    {u v : E → ℝ} (hu : ConvexOn ℝ univ u)
    {s : Set E} (hs : IsOpen s) (hb : Bornology.IsBounded s)
    (hinside : ∀ x ∈ s, u x < v x)
    (hboundary : ∀ x ∈ frontier s, v x ≤ u x)
    {π : Measure (E × E)} {μ ν : Measure E}
    (hfst : Measure.map Prod.fst π = μ) (hsnd : Measure.map Prod.snd π = ν)
    (hνabs : ν ≪ volume) (hsupp : ν.support = univ)
    (hR : ∀ᵐ p ∂π, ∀ z, u p.1 + inner ℝ p.2 (z-p.1) ≤ u z) :
    ν (subgradientImage v s) ≤ μ s := by
  rw [← subgradientImage_mass_of_coupling hfst hsnd hνabs hsupp hR hs.measurableSet]
  exact measure_mono (subgradientImage_mono_of_boundary hu hs hb hinside hboundary)

end Submission.Obl.Root.WeakMongeAmpere
