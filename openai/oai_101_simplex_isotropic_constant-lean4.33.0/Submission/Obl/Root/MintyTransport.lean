import Submission.Obl.Root.MoreauResolvent
import Submission.Obl.Root.LipschitzChangeVariables
import Submission.Lib.Brenier

/-! Lipschitz coordinates and an absolutely continuous sum law for a weak
convex-gradient transport graph. -/

open MeasureTheory Set
open scoped Topology

namespace Submission.Obl.Root.MintyTransport

open Submission.Lib.Brenier Submission.Lib.Brenier.OptimalCoupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The coordinate `z=x+y` parametrizes a convex subgradient coupling by two
1-Lipschitz convex gradients. Its law is absolutely continuous whenever the
first marginal is absolutely continuous. -/
theorem exists_lipschitz_coordinates {μ ν : ProbabilityMeasure E}
    {π : ProbabilityMeasure (E × E)} (hπ : π ∈ couplings μ ν)
    (hμ : (μ : Measure E) ≪ volume) {φ : E → ℝ}
    (hc : ConvexOn ℝ univ φ) (hφ : Continuous φ)
    (hs : ∀ p ∈ (π : Measure (E × E)).support, ∀ y,
      φ p.1 + inner ℝ p.2 (y-p.1) ≤ φ y) :
    ∃ (η : ProbabilityMeasure E) (R S : E → E) (Q W : E → ℝ),
      (η : Measure E) = Measure.map (fun p : E × E => p.1+p.2) (π : Measure (E × E)) ∧
      (η : Measure E) ≪ volume ∧
      LipschitzWith 1 R ∧ LipschitzWith 1 S ∧ (∀ z, R z+S z=z) ∧
      ContDiff ℝ 1 Q ∧ ConvexOn ℝ univ Q ∧ ContDiff ℝ 1 W ∧ ConvexOn ℝ univ W ∧
      (∀ z, gradient Q z = R z) ∧ (∀ z, gradient W z = S z) ∧
      Measure.map (fun z => (R z,S z)) (η : Measure E) = (π : Measure (E × E)) ∧
      Measure.map R (η : Measure E) = (μ : Measure E) ∧
      Measure.map S (η : Measure E) = (ν : Measure E) := by
  obtain ⟨p₀,hp₀⟩ := Measure.nonempty_support (μ := (π : Measure (E × E))) (NeZero.ne _)
  obtain ⟨R,hR,hS,hplanes,hrecover,hmin⟩ :=
    MoreauResolvent.exists_resolvent hc hφ (hs p₀ hp₀)
  obtain ⟨Q,W,hCQ,hQ,hCW,hW,hgQ,hgW⟩ := MoreauResolvent.resolvent_potentials hc hmin
  let S : E → E := fun z => z-R z
  let η : ProbabilityMeasure E := π.map (measurable_fst.add measurable_snd).aemeasurable
  have hmR : Measurable R := hR.continuous.measurable
  have hmS : Measurable S := hS.continuous.measurable
  have hpair : Measurable (fun z => (R z,S z)) := hmR.prodMk hmS
  have hgraph : Measure.map (fun z => (R z,S z)) (η : Measure E) =
      (π : Measure (E × E)) := by
    change Measure.map (fun z => (R z,S z))
      (Measure.map (fun p : E × E => p.1+p.2) (π : Measure (E × E))) = _
    rw [Measure.map_map (f := fun p : E × E => p.1+p.2)
      hpair (measurable_fst.add measurable_snd)]
    have he : ((fun z => (R z,S z)) ∘ (fun p : E × E => p.1+p.2)) =ᵐ[(π : Measure (E × E))] id := by
      filter_upwards [Measure.support_mem_ae (μ := (π : Measure (E × E)))] with p hp
      have hh := hrecover p.1 p.2 (hs p hp)
      simp only [Function.comp_apply, S, hh, add_sub_cancel_left, id_eq, Prod.eta]
    exact (Measure.map_congr he).trans Measure.map_id
  have hmapR : Measure.map R (η : Measure E) = (μ : Measure E) := by
    have hh := (measurePreserving_fst hπ).map_eq
    rw [← hgraph, Measure.map_map measurable_fst hpair] at hh
    exact hh
  have hmapS : Measure.map S (η : Measure E) = (ν : Measure E) := by
    have hh := (measurePreserving_snd hπ).map_eq
    rw [← hgraph, Measure.map_map measurable_snd hpair] at hh
    exact hh
  refine ⟨η,R,S,Q,W,rfl,
    LipschitzChangeVariables.absolutelyContinuous_of_lipschitz_map hR hmapR hμ,
    hR,hS,?_,hCQ,hQ,hCW,hW,hgQ,hgW,hgraph,hmapR,hmapS⟩
  intro z
  dsimp [S]
  abel

/-- In particular every finite-second-moment weak optimal transport with a
full-support absolutely continuous source admits these Lipschitz coordinates. -/
theorem exists_coordinates_of_optimal_coupling {μ ν : ProbabilityMeasure E}
    (hμ : MemLp (id : E → E) 2 (μ : Measure E))
    (hν : MemLp (id : E → E) 2 (ν : Measure E))
    (habs : (μ : Measure E) ≪ volume) (hsupp : (μ : Measure E).support = univ)
    {π : ProbabilityMeasure (E × E)} (hπ : π ∈ couplings μ ν)
    (hmin : ∀ ρ ∈ couplings μ ν,
      (∫ z, ‖z.1-z.2‖^2 ∂(π : Measure (E × E))) ≤
        ∫ z, ‖z.1-z.2‖^2 ∂(ρ : Measure (E × E))) :
    ∃ (η : ProbabilityMeasure E) (R S : E → E),
      (η : Measure E) ≪ volume ∧ LipschitzWith 1 R ∧ LipschitzWith 1 S ∧
      (∀ z, R z+S z=z) ∧
      Measure.map (fun z => (R z,S z)) (η : Measure E) = (π : Measure (E × E)) ∧
      Measure.map R (η : Measure E) = (μ : Measure E) ∧
      Measure.map S (η : Measure E) = (ν : Measure E) := by
  obtain ⟨φ,hc,hcont,_,hs,_,_⟩ := convex_gradient_of_optimal_coupling hμ hν habs hsupp hπ hmin
  obtain ⟨η,R,S,Q,W,_,hη,hR,hS,hsum,_,_,_,_,_,_,hgraph,hmapR,hmapS⟩ :=
    exists_lipschitz_coordinates hπ habs hc hcont hs
  exact ⟨η,R,S,hη,hR,hS,hsum,hgraph,hmapR,hmapS⟩

end Submission.Obl.Root.MintyTransport
