import Submission.Obl.Clifford__gaussianProfile.Uniform
import Submission.Obl.Clifford__gaussianProfile.Physical
import Submission.Obl.Clifford__closedOfPhysicalEstimates.Estimates
import Submission.Obl.Clifford__continueProfile.Edge

/-! # Closing the continuation argument with first-order estimates -/
open Set Filter Metric CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordGraph Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordProfile
open Submission.Lib.CliffordJacobi (Point)
open Submission.Lib.CliffordGauge (unitSection)
open Submission.Lib.CliffordTransport
open Submission.Lib.CliffordDisplacement (cylinder)
open Submission.Obl.Clifford__uniformDisplacementCharts (lifted)
open Submission.Obl.Clifford__closedOfPhysicalEstimates
open Submission.Obl.Clifford__continueProfile (compact_section)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile

variable {g f : Scalar} {δ R B : ℝ}
namespace Tilt

theorem oblique {z : Base} {e : X} {U : Profile} (hR : 0 < R)
    (he : Direction e) (h : Graph g U e (chart g z) R B) :
    Orbit.Oblique g z R e U := by
  have hp := h.patch (chart g z) (by simp [cylinder,hR.le])
  refine ⟨he.bound,he.free,hp.sm,h.center,?_,fun p hp' => ?_⟩
  · simpa only [lifted,h.center,zero_smul,add_zero] using hp.ne
  · have hy := (h.patch _ hp').germ.self_of_nhds
    change profile g (p.1 + U p • e,p.2 + U p • (0:ℝ)) = 0 at hy
    simpa using hy

def OnSet (f : Scalar) (δ B : ℝ) (k : ℕ) (S : Set Point) : Prop :=
  ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ g, SmoothOdd g → Prescribed f t g →
    Guard g δ → (∀ z ∈ domain g, ‖oneJet g z‖ ≤ B) →
    ∀ z ∈ domain g, chart g z ∈ S → ‖iteratedFDeriv ℝ k g z‖ ≤ C

def centers : Set Point := unitSection ∩ {o | o.1 1 = 0 ∧ o.1 3 = 0}

theorem on_centers (hf : SmoothOdd f) (hd : 0 < δ) (B : ℝ) (k : ℕ) :
    OnSet f δ B k centers := by
  have hk : IsCompact centers := compact_section.inter_right
    ((isClosed_eq (f := fun o : Point => o.1 1) (g := fun _ => 0) (by fun_prop) continuous_const).inter
      (isClosed_eq (f := fun o : Point => o.1 3) (g := fun _ => 0) (by fun_prop) continuous_const))
  apply hk.induction_on (p := OnSet f δ B k)
  · exact ⟨0,fun _ _ _ _ _ _ _ _ _ he => (notMem_empty _ he).elim⟩
  · rintro _ _ h ⟨C,hC⟩
    exact ⟨C,fun t ht g hg hp hG hj z hz he => hC t ht g hg hp hG hj z hz (h he)⟩
  · rintro _ _ ⟨C,hC⟩ ⟨D,hD⟩
    exact ⟨max C D,fun t ht g hg hp hG hj z hz he =>
      he.elim (fun h => (hC t ht g hg hp hG hj z hz h).trans (le_max_left ..))
        (fun h => (hD t ht g hg hp hG hj z hz h).trans (le_max_right ..))⟩
  · rintro o ⟨⟨hs,hm⟩,h₁,h₃⟩
    obtain ⟨e,R,A,he,hR,hr,hA,h⟩ := around (o := o) hd hs hm h₁ h₃ B
    obtain ⟨T,hT⟩ := chart_estimates hf hA.le hR hr e (2*k)
    obtain ⟨C,hC⟩ := Orbit.oblique_jets k B R T hR
    obtain ⟨S,hS,hS'⟩ := eventually_iff_exists_mem.mp h
    refine ⟨S,mem_nhdsWithin_of_mem_nhds hS,C,fun t ht g hg hp hG hj z hz hq => ?_⟩
    obtain ⟨U,hU⟩ := hS' _ hq g hg hG hj z hz rfl
    have ht' := Transport.guard_shape hG hd hg
    refine hC g hg z hz ?_ e U (oblique hR he hU) (hT _ g t U ht' hp ht hU)
    intro n hn
    have h₀ := hj z hz
    rw [oneJet,Prod.norm_def,max_le_iff] at h₀
    interval_cases n
    · rw [norm_iteratedFDeriv_zero]; exact h₀.1
    · rw [norm_iteratedFDeriv_one]; exact h₀.2

/-- A guard and first jet bounds control every order on the physical domain.
These estimates are simultaneous over all scalar prescription parameters. -/
theorem bounded (hf : SmoothOdd f) (hd : 0 < δ) (B : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ g, SmoothOdd g → Prescribed f t g →
      Guard g δ → (∀ z ∈ domain g, ‖oneJet g z‖ ≤ B) → Patch.Bounded n g C := by
  have h := on_centers hf hd B
  unfold OnSet at h
  choose C hC using h
  obtain ⟨T,hT⟩ := ((finite_Iic n).image C).bddAbove
  refine ⟨max 0 T,le_max_left ..,fun t ht g hg hp hG hj z hz j h' => ?_⟩
  have he : chart g z ∈ centers := ⟨⟨chart_nonneg hz,chart_mass hz⟩,rfl,rfl⟩
  exact (hC j t ht g hg hp hG hj z hz he).trans
    ((hT (mem_image_of_mem C h')).trans (le_max_right ..))

end Tilt

end Submission.Obl.Clifford__gaussianProfile
