import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalCorrection
import Submission.Obl.Surgery__localizedTetrahedronTori.SwitchedDecks

/-! Both deck laws for the frame, the escaping endpoint, and the full
tangential trace of the corrected three-form on the switched square. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PhysicalSurgerySystem PairMapPolar Set Filter Topology Function
open Submission.Lib TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped Manifold ContDiff
noncomputable section

abbrev horizontalDeck (S : PhysicalSurgerySystem.System) (a b : Bool) := returnMap S a b 2 (by decide)
abbrev verticalDeck (S : PhysicalSurgerySystem.System) (a b : Bool) := returnMap S a b 3 (by decide)

def side (q : ℝ → Base) (d : E → E) (w : ℝ × E × E) : PairChart := (q w.1,d w.2.1,d w.2.2)

theorem smooth_side {q : ℝ → Base} {d : E → E} (hq : ContDiff ℝ ∞ q) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (side q d) :=
  (hq.comp contDiff_fst).prodMk ((hd.comp (contDiff_fst.comp contDiff_snd)).prodMk
    (hd.comp (contDiff_snd.comp contDiff_snd)))

namespace Selection
variable {S : PhysicalSurgerySystem.System} (F : Selection S) (a b : Bool)

theorem frame_horizontal (t : ℝ) (x : E) :
    F.frame a b ((1,t),x) = (F.frame a b ((0,t),horizontalDeck S a b x)).comp
      (fderiv ℝ (horizontalDeck S a b) x) :=
  normal_seam (F.smooth_physicalPair a b) _ _ x ((horizontalDeck S a b).contDiff.differentiable (by simp) x)
    (.of_forall (F.physical_horizontal a b t x))

theorem frame_vertical (s : ℝ) (x : E) :
    F.frame a b ((s,1),x) = (F.frame a b ((s,0),verticalDeck S a b x)).comp
      (fderiv ℝ (verticalDeck S a b) x) :=
  normal_seam (F.smooth_physicalPair a b) _ _ x ((verticalDeck S a b).contDiff.differentiable (by simp) x)
    (.of_forall (F.physical_vertical a b s x))

private theorem far_seam {q₁ q₀ : Base} {d : E ≃ₘ[ℝ] E} (I : MonodromyIsotopy d)
    (h : ∀ x y, F.physicalPair a b (q₁,x,y) = F.physicalPair a b (q₀,d x,d y)) (x : E) :
    F.farField a b (q₁,x) = F.farField a b (q₀,d x) := by
  obtain ⟨R,hR,hfar⟩ := F.physical_exterior a b
  obtain ⟨r,hr,hc⟩ := I.collar
  obtain ⟨v,hv⟩ := NormedSpace.exists_lt_norm ℝ E (max R r)
  have hy : R < ‖v‖ := (le_max_left ..).trans_lt hv
  have he : d v = v := by
    rw [← I.finish]
    exact hc 1 (by simp) v ((le_max_right ..).trans_lt hv)
  have hl := hfar (q₁,x,v) (lt_max_of_lt_right hy)
  have hdv : R < ‖d v‖ := he.symm ▸ hy
  have hr := hfar (q₀,d x,d v) (lt_max_of_lt_right hdv)
  have hp := congrArg (Prod.fst : E × E → E) (hl.symm.trans ((h x v).trans hr))
  simpa only [coordPair] using hp

theorem far_horizontal (t : ℝ) (x : E) :
    F.farField a b ((1,t),x) = F.farField a b ((0,t),horizontalDeck S a b x) :=
  F.far_seam a b (returnIsotopy S a b 2 (by decide)) (F.physical_horizontal a b t) x

theorem far_vertical (s : ℝ) (x : E) :
    F.farField a b ((s,1),x) = F.farField a b ((s,0),verticalDeck S a b x) :=
  F.far_seam a b (returnIsotopy S a b 3 (by decide)) (F.physical_vertical a b s) x

variable (A : Potential) (hA : ContDiff ℝ ∞ A) {z : ℝ × E × E} (hz : z.2.1 ≠ z.2.2)

include hA hz

private theorem corrected_side {q₁ q₀ : ℝ → Base} (h₁ : ContDiff ℝ ∞ q₁) (h₀ : ContDiff ℝ ∞ q₀)
    {d : E ≃ₘ[ℝ] E} (hd : ∀ t x y, F.physicalPair a b (q₁ t,x,y) = F.physicalPair a b (q₀ t,d x,d y))
    (h : Prism.pull (side q₁ id) A =ᶠ[𝓝 z] Prism.pull (side q₀ d) A) :
    pull (side q₁ id) (interior (F.corrected a b A)) z =
      pull (side q₀ d) (interior (F.corrected a b A)) z :=
  F.compare_corrected a b A A (smooth_side h₁ contDiff_id).contDiffAt (smooth_side h₀ d.contDiff).contDiffAt
    hz (d.injective.ne hz) hA.contDiffAt hA.contDiffAt (.of_forall (fun w ↦ hd w.1 w.2.1 w.2.2)) h

theorem corrected_horizontal (h : Prism.pull (side (fun t ↦ (1,t)) id) A =ᶠ[𝓝 z]
    Prism.pull (side (fun t ↦ (0,t)) (horizontalDeck S a b)) A) :
    pull (side (fun t ↦ (1,t)) id) (interior (F.corrected a b A)) z =
      pull (side (fun t ↦ (0,t)) (horizontalDeck S a b)) (interior (F.corrected a b A)) z :=
  F.corrected_side a b A hA hz (contDiff_const.prodMk contDiff_id) (contDiff_const.prodMk contDiff_id)
    (F.physical_horizontal a b) h

theorem corrected_vertical (h : Prism.pull (side (fun s ↦ (s,1)) id) A =ᶠ[𝓝 z]
    Prism.pull (side (fun s ↦ (s,0)) (verticalDeck S a b)) A) :
    pull (side (fun s ↦ (s,1)) id) (interior (F.corrected a b A)) z =
      pull (side (fun s ↦ (s,0)) (verticalDeck S a b)) (interior (F.corrected a b A)) z :=
  F.corrected_side a b A hA hz (contDiff_id.prodMk contDiff_const) (contDiff_id.prodMk contDiff_const)
    (F.physical_vertical a b) h

end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
