import Submission.Obl.Clifford__gaussianProfile.Sheet
import Submission.Obl.Clifford__gaussianProfile.Test
import Submission.Obl.Clifford__stripCompactness.Assembly

/-! # Smooth compactness on the spatial face of a normalized cylinder -/
open Filter Set Metric CliffordGaussianReturn
open scoped Topology ContDiff
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic Submission.Lib.CliffordJets
open Submission.Obl.Clifford__displacementSpatialBounds.Flow
open Submission.Obl.Clifford__stripCompactness (smooth_limit tlu_tendsto_at)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Regularity

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {q : Model X T} {t : ℕ → T} {u : ℕ → Field X} {D : ℝ}

def project (i : X) : X →L[ℝ] ℝ :=
  ∑ j : Idx, i j • (ContinuousLinearMap.proj j : X →L[ℝ] ℝ)

theorem project_axis (i : X) (j : Idx) : project i (axis j) = i j := by
  simp [project,sum_apply,axis,Pi.single_apply]

def graph (i : X) (u : Field X) (p : Point) (x : X) := cut u p.2 x + project i x

theorem graph_sm {v : Field X} (hv : ContDiff ℝ ∞ v) (i : X) (p : Point) :
    ContDiff ℝ ∞ (graph i v p) := (cut_smooth hv _).add (project i).contDiff

theorem graph_jets (i : X) (hs : ∀ n, Solves q 1 (t n) (u n))
    (hb : ∀ n, ∀ p ∈ box X 1, size (u n) p ≤ D) (j : ℕ) :
    UJ (closedBall (0:X) (1/2)) j (fun n => graph i (u n) 0) := by
  have hk := isCompact_closedBall (0:X) (1/2)
  have hh := all_spatial hs hb zero_lt_one j hk (closedBall_subset_ball
    (by norm_num)) (b := 0) zero_lt_one
  have hc : UJ (closedBall (0:X) (1/2)) j (fun n => cut (u n) 0) := by
    let z (n : ℕ) : ℕ × Icc (0:ℝ) 0 := (n,⟨0,le_rfl,le_rfl⟩)
    refine ⟨fun n => hh.sm (z n),fun m hm => ?_⟩
    obtain ⟨A,hA,ha⟩ := hh.bd m hm
    exact ⟨A,hA,fun n => ha (z n)⟩
  have hd := UJ.fixed ℕ j hk (p := project i) (fun _ _ => (project i).contDiff.contDiffAt)
  exact (hc.pair hd).linear (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem extract (l : Ultrafilter ℕ) (i : X) (hs : ∀ n, Solves q 1 (t n) (u n))
    (hb : ∀ n, ∀ p ∈ box X 1, size (u n) p ≤ D) :
    ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧ ∀ᶠ y in 𝓝 (0:X),
      JetTendsto 3 (l : Filter ℕ) (fun n => graph i (u n) 0) f (fun _ => y) y := by
  let K := closedBall (0:X) (1/2)
  let L := closedBall (0:X) (1/4)
  have hk : IsCompact K := isCompact_closedBall ..
  have hl : IsCompact L := isCompact_closedBall ..
  have hi : L ⊆ interior K := (closedBall_subset_ball (by norm_num : (1:ℝ)/4 < 1/2)).trans
    (interior_maximal ball_subset_closedBall isOpen_ball)
  have h0 : (0:X) ∈ interior L :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by norm_num))
  obtain ⟨φ,hφ,_,hL,hK⟩ := bump hl hi
  let P (n : ℕ) (x : X) := φ x * graph i (u n) 0 x
  have hP (n : ℕ) : ContDiff ℝ ∞ (P n) := hφ.mul (graph_sm (hs n).sm i 0)
  have hp (j : ℕ) : ∃ C : ℝ, ∀ᶠ n in (l : Filter ℕ), ∀ x,
      ‖iteratedFDeriv ℝ j (P n) x‖ ≤ C := by
    have hj := UJ.mul (UJ.fixed ℕ j hk (p := φ) (fun _ _ => hφ.contDiffAt)) (graph_jets i hs hb j)
    obtain ⟨C,hC,hb'⟩ := UJ.bound hj j le_rfl
    refine ⟨C,Eventually.of_forall fun n x => ?_⟩
    by_cases hx : x ∈ K
    · exact hb' n x hx
    have he : P n =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp only [P,hK _ (fun hl => hy (interior_subset hl)),zero_mul]
    rw [(he.iteratedFDeriv ℝ j).self_of_nhds]
    simpa using hC
  obtain ⟨f,hf,h⟩ := smooth_limit l hP hp
  refine ⟨f,hf,?_⟩
  filter_upwards [isOpen_interior.mem_nhds h0] with y hy
  refine ⟨Eventually.of_forall fun n => (graph_sm (hs n).sm i 0).contDiffAt,hf.contDiffAt,
    fun j _ => (tlu_tendsto_at (h j) y).congr' (Eventually.of_forall fun n => ?_)⟩
  have he : P n =ᶠ[𝓝 y] graph i (u n) 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
    simp only [P,hL _ hz,one_mul]
  exact (he.iteratedFDeriv ℝ j).self_of_nhds

variable {v : Field X}
theorem graph_D (hv : ContDiff ℝ ∞ v) (i : X) (p : Point) :
    fderiv ℝ (graph i v p) = fun x =>
      fderiv ℝ (cut v p.2) x + project i := by
  funext x
  unfold graph
  rw [fderiv_fun_add ((cut_smooth hv _).differentiable (by simp) x)
    ((project i).differentiableAt),(project i).fderiv]

theorem graph_dd (hv : ContDiff ℝ ∞ v) (i : X) (p : Point) :
    dd (graph i v p) = dd (cut v p.2) := by
  funext x
  rw [dd,graph_D hv,fderiv_add_const]

def height (f : X → ℝ) (x : X) :=
  max ‖dd f x‖ (Real.sqrt ‖iteratedFDeriv ℝ 1 (dd f) x‖)

theorem height_eq (hv : ContDiff ℝ ∞ v) (i : X) (p : Point) :
    height (graph i v p) p.1 = size v p := by
  rw [height,graph_dd hv,size,mag,mag,dd]
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv,
    ← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]

open Curvature
def width (C : ℝ) (f : Fun) (x w : X) := (C - power f x) * first f x w w

theorem apply_limit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℕ} {G : ℕ → X →L[ℝ] F} {g : X →L[ℝ] F} {p : ℕ → X} {x : X}
    (hg : Tendsto G l (𝓝 g)) (hp : Tendsto p l (𝓝 x)) :
    Tendsto (fun j => G j (p j)) l (𝓝 (g x)) := by
  have hc : Continuous (fun q : (X →L[ℝ] F) × X => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto _).comp (hg.prodMk_nhds hp)

section
variable {l : Filter ℕ} {F : ℕ → Fun} {f : Fun} {x w : X} {v : ℕ → X}
  (h : JetTendsto 3 l F f (fun _ => x) x)
include h

theorem grad_limit : Tendsto (fun n => grad (F n) x) l (𝓝 (grad f x)) :=
  tendsto_pi_nhds.mpr fun i => (h.direction (axis i)).value

theorem power_limit : Tendsto (fun n => power (F n) x) l (𝓝 (power f x)) := by
  have hc : Continuous (fun a : X => dot a a) := by unfold dot; fun_prop
  exact (hc.tendsto _).comp (grad_limit h)

theorem height_limit : Tendsto (fun n => height (F n) x) l (𝓝 (height f x)) := by
  have hd := h.differentiate.differentiate
  exact hd.value.norm.max (hd.jet 1 le_rfl).norm.sqrt

theorem curvature_limit (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun n => dd (F n) x (v n) (v n)) l (𝓝 (dd f x w w)) :=
  apply_limit (apply_limit h.differentiate.differentiate.value hv) hv

theorem minimal_limit : Tendsto (fun n => minimal (F n) x) l (𝓝 (minimal f x)) := by
  have hL : Tendsto (fun n => lap (F n) x) l (𝓝 (lap f x)) :=
    tendsto_finsetSum _ fun i _ => curvature_limit h tendsto_const_nhds
  have hD : Tendsto (fun n => denom (F n) x) l (𝓝 (denom f x)) :=
    tendsto_const_nhds.add (apply_limit h.differentiate.value (grad_limit h))
  exact (hD.mul hL).sub (curvature_limit h (grad_limit h))

theorem width_limit (C : ℝ) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun n => width C (F n) x (v n)) l (𝓝 (width C f x w)) := by
  have hc : Continuous (fun a : X => dot a a) := by unfold dot; fun_prop
  have he := apply_limit h.differentiate.value hv
  exact (tendsto_const_nhds.sub (power_limit h)).mul
    (((hc.tendsto _).comp hv).add (he.mul he))

end

end Submission.Obl.Clifford__gaussianProfile.Regularity
