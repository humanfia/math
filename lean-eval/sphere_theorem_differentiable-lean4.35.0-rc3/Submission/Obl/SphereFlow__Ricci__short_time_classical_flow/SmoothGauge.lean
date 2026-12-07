import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.EuclideanGauge
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.ParabolicBootstrap
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.TimeComposition

/-! Joint smoothness of the constructed Euclidean gauge flow, through time zero. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff BoundedContinuousFunction Manifold

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace EuclideanGauge

open EulerSmoothBanachFlow EulerFinitePathTensor EulerContinuousTimeIntegral
  EulerVolterraConvolution
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.BootstrapAux
open ParabolicBootstrap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

omit [CompleteSpace E] in
/-- Spatial derivatives of the displacement are continuous jointly in time and
initial position. Smooth dependence into the path Banach space gives uniform
continuity in time, which is stronger than separate pointwise continuity. -/
lemma displacement_jets_joint_continuous (m : ℕ) :
    Continuous (fun p : ℝ × E => iteratedFDeriv ℝ m (displacement T hT A p.1) p.2) := by
  have hpath : Continuous (displacementJetPath T hT A m) :=
    (tensorPathMap m).continuous.comp
      ((displacementFamily_contDiff T hT A).continuous_iteratedFDeriv (by simp))
  have hc : Continuous (fun p : ℝ × E =>
      displacementJetPath T hT A m p.2 (projIcc 0 T hT p.1)) := by
    fun_prop
  exact hc.congr (fun p => displacementJetPath_apply T hT A m p.2 p.1)

/-- An unbundled velocity representative satisfies the actual integral equation
for the constructed displacement on the full closed interval. -/
lemma displacement_integral
    (f : ℝ → E → E) (hf : ∀ (t : Icc (0 : ℝ) T) x, f t x = A.field t x)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) :
    displacement T hT A t x =
      ∫ s in (0 : ℝ)..t, f s (x + displacement T hT A s x) := by
  have he := congrArg (fun u : C(Icc (0 : ℝ) T, E) => u ⟨t, ht⟩)
    (displacementFamily_integral T hT A x)
  have hd : displacement T hT A t x = displacementFamily T hT A x ⟨t, ht⟩ := by
    simp only [displacement, extendPath, projIcc_of_mem hT ht]
  rw [hd, he]
  change (∫ s in (0 : ℝ)..t, extendPath T hT (velocityFamily T hT A x) s) = _
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc 0 T := by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  change velocityFamily T hT A x (projIcc 0 T hT s) = _
  rw [projIcc_of_mem hT hs']
  change A.field ⟨s, hs'⟩ ((flowData T hT A).forward s x) = _
  rw [← hf ⟨s, hs'⟩]
  congr 1
  have hδ := displacement_eq T hT A ⟨s, hs'⟩ x
  change displacement T hT A s x = (flowData T hT A).forward s x - x at hδ
  rw [hδ]
  abel

/-- A jointly smooth velocity makes every spatial derivative of its constructed
flow jointly smooth, with one-sided derivatives at time zero and at the endpoint.
No extension of the velocity to negative time is assumed. -/
theorem displacement_jets_joint_smooth (hTpos : 0 < T)
    (f : ℝ → E → E) (hf : ∀ (t : Icc (0 : ℝ) T) x, f t x = A.field t x)
    (hsm : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ)) :
    ∀ m : ℕ, ContDiffOn ℝ ∞
      (fun p : ℝ × E => iteratedFDeriv ℝ m (displacement T hT A p.1) p.2)
      (Icc (0 : ℝ) T ×ˢ univ) := by
  let w := displacement T hT A
  let F (t : ℝ) (x : E) := f t (x + w t x)
  let Ψ (p : ℝ × (E × E)) := f p.1 (p.2.1 + p.2.2)
  have hΨ : ContDiffOn ℝ ∞ Ψ (Icc (0 : ℝ) T ×ˢ (univ : Set (E × E))) :=
    hsm.comp (contDiffOn_fst.prodMk (contDiffOn_snd.fst.add contDiffOn_snd.snd))
      (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hw (t : ℝ) (_ : t ∈ Icc 0 T) : ContDiffOn ℝ ∞ (w t) univ :=
    (displacement_contDiff T hT A t).contDiffOn
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiffOn ℝ ∞ (F t) univ := by
    have hslice : ContDiff ℝ ∞ (f t) := by
      have heq : f t = A.field ⟨t, ht⟩ := funext (hf ⟨t, ht⟩)
      rw [heq]
      exact A.smooth ⟨t, ht⟩
    exact (hslice.comp (contDiff_id.add (displacement_contDiff T hT A t))).contDiffOn
  have hpreserve (n : ℕ) (h : Good n (Icc (0 : ℝ) T ×ˢ univ) w) :
      Good n (Icc (0 : ℝ) T ×ˢ univ) F := by
    exact good_comp_time_all (uniqueDiffOn_Icc hTpos) isOpen_univ subset_rfl
      isOpen_univ Ψ w hΨ hw (fun _ _ _ _ => mem_univ _) h
  apply smooth_jets_of_integral isOpen_univ w F hw hF
    (fun m => (displacement_jets_joint_continuous T hT A m).continuousOn) hpreserve
  intro t ht x _
  have hz : w 0 x = 0 := congrFun (displacement_zero T hT A) x
  rw [hz, zero_add]
  exact displacement_integral T hT A f hf t ht x

/-- The actual forward flow is jointly smooth on the closed time slab. -/
theorem forward_joint_smooth (hTpos : 0 < T)
    (f : ℝ → E → E) (hf : ∀ (t : Icc (0 : ℝ) T) x, f t x = A.field t x)
    (hsm : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (flowData T hT A).forward)
      (Icc (0 : ℝ) T ×ˢ univ) := by
  have hd := (continuousMultilinearCurryFin0 ℝ E E).contDiff.comp_contDiffOn
    (displacement_jets_joint_smooth T hT A hTpos f hf hsm 0)
  apply (contDiffOn_snd.add hd).congr
  intro p hp
  have he := displacement_eq T hT A ⟨p.1, hp.1⟩ p.2
  change (flowData T hT A).forward p.1 p.2 = p.2 + displacement T hT A p.1 p.2
  rw [he]
  abel

/-- A smooth velocity with common compact spatial support has a jointly smooth
flow of diffeomorphisms on a prescribed compact time interval. All bounded spatial
jet data are constructed from smoothness and compact support. -/
theorem exists_jointlySmooth_compactlySupported_flow
    (hTpos : 0 < T) (f : ℝ → E → E)
    (hsm : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ))
    (K : Set E) (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, Function.support (f t) ⊆ K) :
    ∃ (F : ℝ → E → E) (Φ : Icc (0 : ℝ) T → E ≃ₘ[ℝ] E),
      (∀ x, F 0 x = x) ∧
      ContDiffOn ℝ ∞ (Function.uncurry F) (Icc (0 : ℝ) T ×ˢ univ) ∧
      (∀ (t : Icc (0 : ℝ) T) x, F t x = Φ t x) ∧
      (∀ (t : Icc (0 : ℝ) T) x, HasDerivWithinAt (fun s => F s x)
        (f t (F t x)) (Icc (0 : ℝ) T) t) ∧
      (∀ t x, x ∉ K → F t x = x) := by
  let fI (t : Icc (0 : ℝ) T) (x : E) := f t x
  have hinc : Continuous (fun p : Icc (0 : ℝ) T × E => (p.1.val, p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hIc : Continuous (Function.uncurry fI) :=
    hsm.continuousOn.comp_continuous hinc (fun p => ⟨p.1.property, mem_univ _⟩)
  have hIsm (t : Icc (0 : ℝ) T) : ContDiff ℝ ∞ (fI t) := by
    apply contDiffOn_univ.mp
    exact hsm.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun x _ => ⟨t.property, mem_univ x⟩)
  have hIj (m : ℕ) : Continuous
      (fun p : Icc (0 : ℝ) T × E => iteratedFDeriv ℝ m (fI p.1) p.2) :=
    (spatial_jets_smooth (uniqueDiffOn_Icc hTpos) isOpen_univ f hsm m).continuousOn.comp_continuous
      hinc (fun p => ⟨p.1.property, mem_univ _⟩)
  let A := compactSmoothField fI hIc hIsm hIj K hK (fun t => hsupp t t.property)
  have hA (t : Icc (0 : ℝ) T) (x : E) : f t x = A.field t x := rfl
  refine ⟨(flowData T hTpos.le A).forward, flowDiffeomorph T hTpos.le A,
    (flowData T hTpos.le A).forward_zero,
    forward_joint_smooth T hTpos.le A hTpos f hA hsm, fun _ _ => rfl, ?_, ?_⟩
  · intro t x
    exact flow_hasDerivWithinAt T hTpos.le A x t
  · intro t x hx
    exact flow_fixed_outside T hTpos.le A K (fun s => hsupp s s.property) hx t

end EuclideanGauge
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
