import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalWeights
import Submission.Obl.Surgery__localizedTetrahedronTori.GlobalPrimitives

/-! Pull each of the six global target primitives back by the actual
smooth pair map and multiply it by its own ordered source-room weights.
Overlapping enlarged target products cause no ambiguity. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PhysicalSurgerySystem LinkedSpines Set Filter Topology Function
open Submission.Lib TetrahedronIntegral DiskAngular DiskPages.Placement RoundLink
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped Manifold ContDiff
noncomputable section
variable {S : PhysicalSurgerySystem.System}

namespace Weights
variable (W : Weights S)

def coefficient (a b : Bool) (l : Leaf) (z : Source) :=
  W.valueAt a b (owner l) z.2.1 * W.valueAt a b (owner (other l)) z.2.2

theorem smooth_coefficient (a b : Bool) (l : Leaf) : ContDiff ℝ ∞ (W.coefficient a b l) :=
  ((W.smooth_valueAt a b _).comp (contDiff_fst.comp contDiff_snd)).mul
    ((W.smooth_valueAt a b _).comp (contDiff_snd.comp contDiff_snd))

theorem coefficient_at (a b : Bool) (l k : Leaf) (q : Clocks) {x y : E}
    (hx : x ∈ S.disk.room (owner k)) (hy : y ∈ S.disk.room (owner (other k))) :
    W.coefficient a b l =ᶠ[𝓝 (q,(change S a b).perm x,(change S a b).perm y)] fun _ ↦ if l = k then 1 else 0 := by
  have px : Continuous (fun z : Source ↦ z.2.1) := continuous_fst.comp continuous_snd
  have py : Continuous (fun z : Source ↦ z.2.2) := continuous_snd.comp continuous_snd
  filter_upwards [(W.plateau a b (owner l) (owner k) hx).comp_tendsto px.continuousAt,
    (W.plateau a b (owner (other l)) (owner (other k)) hy).comp_tendsto py.continuousAt] with z hz hw
  change W.valueAt a b (owner l) z.2.1 = _ at hz
  change W.valueAt a b (owner (other l)) z.2.2 = _ at hw
  rw [coefficient,hz,hw]
  by_cases e : l = k
  · subst k; simp
  · by_cases h : owner l = owner k
    · have hh : owner (other l) ≠ owner (other k) := fun g ↦ e (SpatialCutoffs.incidences l k h g)
      simp [e,h,hh]
    · simp [e,h]

theorem coeff_germ_zero (a b : Bool) (l : Leaf) (q : Clocks) (x y : E)
    (h : x ∉ tsupport (W.valueAt a b (owner l)) ∨ y ∉ tsupport (W.valueAt a b (owner (other l)))) :
    W.coefficient a b l =ᶠ[𝓝 (q,x,y)] 0 := by
  rcases h with h | h
  · filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto
      (continuous_fst.comp continuous_snd : Continuous (fun z : Source ↦ z.2.1)).continuousAt] with z hz
    change W.valueAt a b (owner l) z.2.1 = 0 at hz
    simp [coefficient,hz]
  · filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto
      (continuous_snd.comp continuous_snd : Continuous (fun z : Source ↦ z.2.2)).continuousAt] with z hz
    change W.valueAt a b (owner (other l)) z.2.2 = 0 at hz
    simp [coefficient,hz]

end Weights

namespace Selection
variable (F : Selection S) (W : Weights S)

def ordered (a b : Bool) (l : Leaf) (z : Source) : E × E :=
  if l.1 then F.physicalPair a b z else (F.physicalPair a b z).swap

theorem smooth_ordered (a b : Bool) (l : Leaf) : ContDiff ℝ ∞ (F.ordered a b l) := by
  cases l with
  | mk t e =>
    cases t
    · exact ((contDiff_snd.prodMk contDiff_fst) : ContDiff ℝ ∞ (Prod.swap : E × E → E × E)).comp (F.smooth_physicalPair a b)
    · exact F.smooth_physicalPair a b

def pulledPotential (a b : Bool) (l : Leaf) :=
  Prism.pull (F.ordered a b l) (GlobalPrimitives.potential S.disk (positive S.stationary S.moving) l.2)

theorem smooth_pulledPotential (a b : Bool) (l : Leaf) : ContDiff ℝ ∞ (F.pulledPotential a b l) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ Prism.smooth_pull (F.smooth_ordered a b l).contDiffAt
    (GlobalPrimitives.smooth_potential ..).contDiffAt

def correctionPotential (a b : Bool) (z : Source) : Source [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ l : Leaf, W.coefficient a b l z • F.pulledPotential a b l z

theorem smooth_correctionPotential (a b : Bool) : ContDiff ℝ ∞ (F.correctionPotential W a b) := by
  unfold correctionPotential
  exact ContDiff.sum (fun i _ ↦ (W.smooth_coefficient a b i).smul (F.smooth_pulledPotential a b i))

theorem correction_on_room (a b : Bool) (l : Leaf) (q : Clocks) {x y : E}
    (hx : x ∈ S.disk.room (owner l)) (hy : y ∈ S.disk.room (owner (other l))) :
    F.correctionPotential W a b =ᶠ[𝓝 (q,(change S a b).perm x,(change S a b).perm y)] F.pulledPotential a b l := by
  filter_upwards [eventually_all.mpr (fun k ↦ W.coefficient_at a b k l q hx hy)] with z hz
  change (∑ k : Leaf, W.coefficient a b k z • F.pulledPotential a b k z) = _
  rw [Finset.sum_eq_single l]
  · simp only [hz l,ite_true,one_smul]
  · intro j _ hj; rw [hz j,ite_eq_right hj,zero_smul]
  · simp

theorem correction_zero {a b : Bool} {q : Clocks} {x y : E}
    (h : ∀ l : Leaf, x ∉ tsupport (W.valueAt a b (owner l)) ∨ y ∉ tsupport (W.valueAt a b (owner (other l)))) :
    F.correctionPotential W a b =ᶠ[𝓝 (q,x,y)] 0 := by
  filter_upwards [eventually_all.mpr (fun l ↦ W.coeff_germ_zero a b l q x y (h l))] with z hz
  change (∑ k : Leaf, W.coefficient a b k z • F.pulledPotential a b k z) = 0
  simp only [hz,Pi.zero_apply,zero_smul,Finset.sum_const_zero]

theorem correction_diagonal (a b : Bool) (q : Clocks) (x : E) :
    F.correctionPotential W a b =ᶠ[𝓝 (q,x,x)] 0 := by
  apply F.correction_zero
  intro l
  by_cases h : x ∈ tsupport (W.valueAt a b (owner l))
  · exact Or.inr (disjoint_left.mp (W.disjoint_at a b (SpatialCutoffs.different l)) h)
  · exact Or.inl h

/-- The six labelled target products, with the local input coordinates
transported through both switches. -/
theorem physical_product (a b : Bool) (e : Fin 6) (q : Clocks) {x y : E}
    (hx : x ∈ S.disk.room (owner (true,e))) (hy : y ∈ S.disk.room (owner (false,e))) :
    F.physicalPair a b (q,(change S a b).perm x,(change S a b).perm y) ∈ GlobalPrimitives.product S.disk e := by
  rw [physical_eq]
  simp only [Prod.map_apply,input,Equiv.symm_apply_apply]
  let Q := times a b q
  simp only [GlobalPrimitives.product,Set.mem_prod,RawAssembly.System.pair]
  exact ⟨⟨_,F.placed_edge (l := (true,e)) Q hx hy,(S.disk.chart (owner (true,e))).apply_symm_apply (F.rawSystem.point Q x y)⟩,
    ⟨_,F.placed_edge (l := (false,e)) Q hy hx,(S.disk.chart (owner (false,e))).apply_symm_apply (F.rawSystem.point Q y x)⟩⟩

def pairForm (a b : Bool) : ThreeForm Source :=
  pull (chordMap ∘ F.physicalPair a b) normalizedAngular + extDeriv (F.correctionPotential W a b)

private theorem pull_difference (f : Source → E × E) (A B : ThreeForm (E × E)) (z : Source) :
    pull f A z + (B (f z) - A (f z)).compContinuousLinearMap (fderiv ℝ f z) = pull f B z := by
  ext v
  change A (f z) _ + (B (f z) _ - A (f z) _) = B (f z) _
  abel

theorem pairForm_on_room (a b : Bool) (e : Fin 6) (q : Clocks) {x y : E}
    (hx : x ∈ S.disk.room (owner (true,e))) (hy : y ∈ S.disk.room (owner (false,e))) :
    let z : Source := (q,(change S a b).perm x,(change S a b).perm y)
    F.pairForm W a b z = pull (S.disk.model e ∘ F.physicalPair a b) linkProductForm z := by
  intro z
  let H := F.physicalPair a b
  let p := H z
  have hp : p ∈ GlobalPrimitives.product S.disk e := F.physical_product a b e q hx hy
  have hr := positive S.stationary S.moving
  have hv := GlobalPrimitives.valid_product S.disk hr e hp
  have hs : ContDiffAt ℝ ∞ (S.disk.model e) p :=
    (EdgeReadout.leaves_smooth hv.1).comp p (S.disk.smooth_decode e).contDiffAt
  have hg := (F.correction_on_room W a b (true,e) q hx hy).extDeriv_eq
  have dt := Prism.extDeriv_pull (x := z) (a := GlobalPrimitives.potential S.disk hr e)
    (F.smooth_physicalPair a b).contDiffAt (GlobalPrimitives.smooth_potential ..).contDiffAt
  change extDeriv (F.correctionPotential W a b) z = extDeriv (Prism.pull H (GlobalPrimitives.potential S.disk hr e)) z at hg
  change pull (chordMap ∘ H) normalizedAngular z + extDeriv (F.correctionPotential W a b) z = _
  rw [hg,dt]
  change _ + (extDeriv (GlobalPrimitives.potential S.disk hr e) p).compContinuousLinearMap (fderiv ℝ H z) = _
  rw [GlobalPrimitives.on_product S.disk hr e hp]
  have hd : DifferentiableAt ℝ H z := (F.smooth_physicalPair a b).differentiable (by simp) z
  have h₀ := pull_compose linkProductForm hd (hs.differentiableAt (by simp))
  have h₁ := pull_compose normalizedAngular hd (show DifferentiableAt ℝ chordMap p from differentiableAt_snd.sub differentiableAt_fst)
  change pull (chordMap ∘ H) normalizedAngular z +
    (pull (S.disk.model e) linkProductForm p - pull chordMap normalizedAngular p).compContinuousLinearMap (fderiv ℝ H z) = _
  rw [← h₀,← h₁]
  exact pull_difference H (pull chordMap normalizedAngular) (pull (S.disk.model e) linkProductForm) z


end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
