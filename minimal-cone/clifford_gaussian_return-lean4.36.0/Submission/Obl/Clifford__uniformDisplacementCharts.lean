import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordDisplacement
import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordTransport
import Submission.Obl.Clifford__uniformDisplacementCharts.Axis
import Submission.Obl.Clifford__uniformDisplacementCharts.Iteration

/-! # Uniform displacement charts for guarded graphs

Choose a spatial axis at the center and preserve half its transversality
margin along all the lifted segments. Only the number of subdivisions can
depend on derivatives off the zero set. -/

open CliffordGaussianReturn Filter Set
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordGraph
open Submission.Lib.CliffordDisplacement (cylinder shift)
open Submission.Obl.Clifford__stripUniformJets.Sol (annulus)
open Submission.Obl.Clifford__uniformDisplacementCharts
open scoped Topology ContDiff

theorem Submission.Clifford.uniformDisplacementCharts : ∀ δ B : ℝ, 0 < δ → ∃ R M : ℝ, 0 < R ∧ ∀ g : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordGraph.SmoothOdd g → Submission.Lib.CliffordTransport.Guard g δ → (∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j g z‖ ≤ B) → ∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∃ (i : Fin 5) (U : Submission.Lib.CliffordProfile.Profile), Submission.Lib.CliffordDisplacement.Chart g z R M i U := by
  intro δ B hd
  obtain ⟨a,ha,ha'⟩ := axis_lower hd
  let d := a/2
  have hd' : 0 < d := half_pos ha
  obtain ⟨C,hC⟩ := profile_jets B
  obtain ⟨A,hA,hstep⟩ := small_step hd' C
  obtain ⟨R,hR,hAR,hkeep⟩ := choose_radius hd' hA
  obtain ⟨M,hM⟩ := implicit_jets hd' C 3 le_rfl
  refine ⟨R,M,hR,fun g hg hδ hb z hz => ?_⟩
  obtain ⟨i,hi⟩ := ha' g hg hδ z hz
  let H := profile g
  let o := chart g z
  let e : Point := (axis i,0)
  let K := region H e d
  have he : ‖e‖ ≤ 1 := by simp [e,Prod.norm_def,axis,Pi.norm_single]
  have hi' : 2*d ≤ |fderiv ℝ H o e| := by
    rw [show 2*d = a by unfold d; ring]
    exact hi
  have ho : o ∈ K := ⟨⟨unit_mem (chart_nonneg hz) (chart_mass hz),chart_zero hz⟩,
    by linarith⟩
  obtain ⟨hp,hs⟩ := hkeep o (chart_nonneg hz) (chart_mass hz)
  have hsm (x : Point) (hx : x ∈ annulus) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ H y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (annulus_ne hx)] with y hy
    exact profile_smooth hy hg.1
  have hK : IsCompact K := region_compact
    (fun x hx => (hsm x hx).self_of_nhds) e d
  have hj (x : Point) (hx : x ∈ K) : Jets 3 C H x :=
    hC g hg hb x hx.1.1 hx.1.2
  obtain ⟨r,W,hr,hw⟩ := hstep K e H hK he (fun _ h => annulus_norm h.1.1)
    (fun _ h => hsm _ h.1.1) (fun _ h => h.1.2) (fun _ h => h.2) hj
  obtain ⟨U,hU,hU0,hu⟩ := hw.run hr (hs H e he hi') (chart_nonneg hz) ho
    (chart_zero hz) he rfl hA hR
  have hshift (p : Point) : shift i U p = lifted e U p :=
    Prod.ext rfl (show p.2 = p.2 + U p * 0 by simp)
  refine ⟨i,U,⟨chart_nonneg hz,hU,hU0,?_,?_⟩,?_,?_⟩
  · intro p h
    rw [hshift]
    exact annulus_rad (hu p h).2.1.1.1
  · intro p h
    obtain ⟨hv,hk,hzero⟩ := hu p h
    exact (hM U H p e (hp p h) he hU.contDiffAt (hv.trans hAR) (hj _ hk)
      hzero hk.2).bd
  · intro p h
    rw [hshift]
    exact (hu p h).2.1.1.2
  · intro p h
    rw [hshift]
    exact abs_pos.mp (hd'.trans_le (hu p h).2.1.2)
