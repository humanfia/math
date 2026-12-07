import Submission.Obl.Surgery__localizedTetrahedronTori.SourcePatch

/-! Changes of base and fiber coordinates preserve the source correction,
including the time components of its exterior derivative. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open Set Filter Topology Function LinkedSpines
open Submission.Lib TetrahedronIntegral DiskAngular DiskPages.Placement
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped Manifold ContDiff
noncomputable section

variable {S : PhysicalSurgerySystem.System} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace Selection
variable (F : Selection S) (W : Weights S)

theorem pull_correctionPotential (a b : Bool) {f : X → Source} {z : X} (hf : DifferentiableAt ℝ f z) :
    Prism.pull f (F.correctionPotential W a b) z =
    ∑ l : Leaf, W.coefficient a b l (f z) • Prism.pull (F.ordered a b l ∘ f)
      (GlobalPrimitives.potential S.disk (PhysicalSurgerySystem.positive S.stationary S.moving) l.2) z := by
  let L := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 2) (F := ℝ) (fderiv ℝ f z)
  change L (∑ k : Leaf, W.coefficient a b k (f z) • F.pulledPotential a b k (f z)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  apply congrArg (W.coefficient a b k (f z) • ·)
  exact Prism.pull_comp _ hf ((F.smooth_ordered a b k).differentiable (by simp) _)

/-- The permutation accounts for exchange of the two endpoints. Its edge
index stays fixed while its orientation can reverse. -/
theorem potential_natural (a b a' b' : Bool) (π : Equiv.Perm Leaf) (edge : ∀ l, (π l).2 = l.2)
    {f g : X → Source} {z : X} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hw : ∀ l, W.coefficient a b l (f z) = W.coefficient a' b' (π l) (g z))
    (he : ∀ l, (F.ordered a b l ∘ f) =ᶠ[𝓝 z] (F.ordered a' b' (π l) ∘ g)) :
    Prism.pull f (F.correctionPotential W a b) z = Prism.pull g (F.correctionPotential W a' b') z := by
  rw [F.pull_correctionPotential W a b hf,F.pull_correctionPotential W a' b' hg]
  let term (l : Leaf) := W.coefficient a' b' l (g z) • Prism.pull (F.ordered a' b' l ∘ g)
    (GlobalPrimitives.potential S.disk (PhysicalSurgerySystem.positive S.stationary S.moving) l.2) z
  change _ = ∑ l : Leaf, term l
  rw [← Equiv.sum_comp π term]
  apply Finset.sum_congr rfl
  intro k _
  unfold term
  rw [hw,edge]
  exact congrArg (_ • ·) (by simp only [Prism.pull,(he k).eq_of_nhds,(he k).fderiv_eq])

theorem derivative_natural (a b a' b' : Bool) (π : Equiv.Perm Leaf) (edge : ∀ l, (π l).2 = l.2)
    {f g : X → Source} {z : X} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hw : ∀ l, W.coefficient a b l ∘ f =ᶠ[𝓝 z] W.coefficient a' b' (π l) ∘ g)
    (he : ∀ l, F.ordered a b l ∘ f =ᶠ[𝓝 z] F.ordered a' b' (π l) ∘ g) :
    Prism.pull f (extDeriv (F.correctionPotential W a b)) z =
      Prism.pull g (extDeriv (F.correctionPotential W a' b')) z := by
  rw [← Prism.extDeriv_pull hf.contDiffAt (F.smooth_correctionPotential W a b).contDiffAt,
    ← Prism.extDeriv_pull hg.contDiffAt (F.smooth_correctionPotential W a' b').contDiffAt]
  apply EventuallyEq.extDeriv_eq
  filter_upwards [eventually_all.mpr hw,eventually_all.mpr (fun l ↦ (he l).eventuallyEq_nhds)] with u h₁ h₂
  exact F.potential_natural W a b a' b' π edge (hf.differentiable (by simp) u)
    (hg.differentiable (by simp) u) h₁ h₂

theorem pairForm_natural (a b a' b' : Bool) {f g : X → Source} {z : X}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hw : ∀ l, W.coefficient a b l ∘ f =ᶠ[𝓝 z] W.coefficient a' b' l ∘ g)
    (he : F.physicalPair a b ∘ f =ᶠ[𝓝 z] F.physicalPair a' b' ∘ g) :
    pull f (F.pairForm W a b) z = pull g (F.pairForm W a' b') z := by
  have hor (l : Leaf) : F.ordered a b l ∘ f =ᶠ[𝓝 z] F.ordered a' b' l ∘ g := by
    cases l with
    | mk t e =>
      cases t <;> simp only [comp_def,ordered,Bool.false_eq_true,ite_false,ite_true]
      · exact he.fun_comp Prod.swap
      · exact he
  have hd := F.derivative_natural W a b a' b' (Equiv.refl _) (fun _ ↦ rfl) hf hg hw hor
  change pull f (fun y ↦ pull (chordMap ∘ F.physicalPair a b) normalizedAngular y +
    extDeriv (F.correctionPotential W a b) y) z = pull g (fun y ↦
    pull (chordMap ∘ F.physicalPair a' b') normalizedAngular y + extDeriv (F.correctionPotential W a' b') y) z
  rw [pull_add,pull_add]
  apply congrArg₂ (·+·) _ hd
  have hs : ContDiff ℝ ∞ chordMap := contDiff_snd.sub contDiff_fst
  rw [pull_compose _ (hf.differentiable (by simp) z) ((hs.comp (F.smooth_physicalPair a b)).differentiable (by simp) _),
    pull_compose _ (hg.differentiable (by simp) z) ((hs.comp (F.smooth_physicalPair a' b')).differentiable (by simp) _)]
  have hh : (chordMap ∘ F.physicalPair a b) ∘ f =ᶠ[𝓝 z] (chordMap ∘ F.physicalPair a' b') ∘ g :=
    he.fun_comp chordMap
  simp only [pull,hh.eq_of_nhds,hh.fderiv_eq]

end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
