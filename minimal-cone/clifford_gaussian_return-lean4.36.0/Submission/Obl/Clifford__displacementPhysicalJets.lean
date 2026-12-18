import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordDisplacement
import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordProfile
import Submission.Obl.Clifford__continueProfile.Edge
import Submission.Obl.Clifford__displacementPhysicalJets.Signed

/-! # Physical jets from a single displacement chart

Use families indexed by all admissible charts and their signed extensions.
The estimates on the extensions only use the given jets at the representative.
-/
open Filter Set
open CliffordGaussianReturn hiding chart
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordGraph Submission.Lib.CliffordDisplacement
open Submission.Obl.Clifford__stripUniformJets (Simple Root JB)
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__displacementPhysicalJets

open Submission.Lib.CliffordElliptic (UJ)
open Submission.Obl.Clifford__continueProfile (compact_section)
open Submission.Obl.Clifford__collarJetBounds.CollarMax (unit_basis)

theorem jb_of_squares {I : Type} {k : ℕ} {u : I → Inc → ℝ}
    (hu : ∀ a, ContDiffAt ℝ ∞ (u a) 0)
    (hb : JB (2*k) (fun _ => (0 : Inc)) (fun a => u a ∘ squares)) :
    JB k (fun _ => (0 : Inc)) u := by
  have hs : UJ {0} (2*k) (fun a => u a ∘ squares) := by
    refine ⟨by simpa using hb.sm,fun j hj => ?_⟩
    obtain ⟨C,hC⟩ := hb.bd j hj
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    rintro a x (rfl : x = 0)
    simpa only [Pi.one_apply, mul_one] using (hC a).trans (le_max_left C 0)
  refine ⟨hu,fun j hj => ?_⟩
  obtain ⟨C,_,hC⟩ := UJ.bound (of_squares hu hs) j hj
  exact ⟨C,fun a => hC a 0 rfl⟩

structure Sample (k : ℕ) (B R M A : ℝ) where
  g : Scalar
  z : Base
  i : Fin 5
  U : Profile
  w : Inc → ℝ
  sm : ContDiff ℝ ∞ g
  mem : z ∈ domain g
  low : ∀ j : ℕ, j ≤ 1 → ‖iteratedFDeriv ℝ j g z‖ ≤ B
  graph : Chart g z R M i U
  extn : Branch g (chart g z) i w
  jets : ∀ j : ℕ, j ≤ 2*k → ‖iteratedFDeriv ℝ j U (chart g z)‖ ≤ A

namespace Sample
variable {k : ℕ} {B R M A : ℝ}

def center (d : Sample k B R M A) := chart d.g d.z

theorem on_section (d : Sample k B R M A) :
    d.center ∈ Submission.Lib.CliffordGauge.unitSection :=
  ⟨chart_nonneg d.mem, chart_mass d.mem⟩

theorem fixed {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) {f : Point → V} (hf : ∀ p, p ≠ 0 → ContDiffAt ℝ ∞ f p) :
    JB n (fun d : Sample k B R M A => d.center) (fun _ => f) :=
  JB.fixed n compact_section on_section
    (fun p hp => hf p (Submission.Obl.Clifford__continueProfile.section_ne hp))

theorem low_jets : JB 1 (fun d : Sample k B R M A => d.z) (fun d => d.g) :=
  ⟨fun d => d.sm.contDiffAt, fun j hj => ⟨B, fun d => d.low j hj⟩⟩

theorem coord_jets :
    JB 1 (fun d : Sample k B R M A => d.center) (fun _ => coord) :=
  fixed 1 (fun _ hp => coord_smooth hp)

/-- Only the first jet of g is needed to bound the transverse derivative. -/
theorem profile_jets :
    JB 1 (fun d : Sample k B R M A => d.center) (fun d => profile d.g) := by
  have hL : JB 1 (fun d : Sample k B R M A => d.center)
      (fun _ p => L p.1 / rad p) := by
    apply fixed
    intro p hp
    refine ContDiffAt.div ?_ (rad_smooth hp) (rad_pos hp).ne'
    unfold L Submission.Lib.CliffordGraph.A Submission.Lib.CliffordGraph.B
    fun_prop
  have hr : JB 1 (fun d : Sample k B R M A => d.center) (fun _ => rad) :=
    fixed 1 (fun _ hp => rad_smooth hp)
  have hg : JB 1 (fun d : Sample k B R M A => coord d.center) (fun d => d.g) := by
    rw [show (fun d : Sample k B R M A => coord d.center) = (fun d => d.z)
      from funext fun d => chart_coord d.mem]
    exact low_jets
  have h := coord_jets.thenJ (u := fun d : Sample k B R M A => d.g) hg
  exact (hL.pair (hr.pair h)).post (u := fun y : ℝ × ℝ × ℝ => y.1 + y.2.1 * y.2.2)
    (by fun_prop)

theorem relation_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ d : Sample k B R M A,
      c ≤ |fderiv ℝ (relation d.center d.w) (d.z,d.g d.z) (0,1)| := by
  obtain ⟨C,hC,hh⟩ := (profile_jets (k := k) (B := B) (R := R) (M := M) (A := A)).together
  have hp := zero_lt_one.trans_le hC
  refine ⟨C⁻¹, inv_pos.mpr hp, fun d => ?_⟩
  rw [center, d.extn.relation_deriv d.sm d.mem, abs_inv]
  have hn := d.extn.simple.ne
  rw [defining_deriv d.sm d.mem] at hn
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (abs_pos.mpr hn)
  have h := hh 1 le_rfl d
  rw [norm_iteratedFDeriv_one] at h
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ (profile d.g) d.center).le_opNorm (axis d.i,0)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (unit_basis (some d.i))).trans h)

theorem signed_jets (hr : 0 < R) :
    JB k (fun _ : Sample k B R M A => (0 : Inc)) (fun d => d.w) := by
  apply jb_of_squares (fun d => d.extn.root.sm)
  have hc : JB 0 (fun d : Sample k B R M A => d.center) (fun _ => id) :=
    fixed 0 (fun _ _ => contDiffAt_id)
  have ho := JB.const (2*k) (fun _ : Sample k B R M A => (0 : Inc)) hc.val
  have hs : JB (2*k) (fun _ : Sample k B R M A => (0 : Inc)) (fun _ => spare) :=
    JB.fixed _ isCompact_singleton (fun _ => rfl) (fun _ _ => spare_sm.contDiffAt)
  have hp := (ho.pair hs).post (u := fun y : Point × Point => y.1 + y.2) (by fun_prop)
  have hu : JB (2*k) (fun d : Sample k B R M A => d.center + spare 0) (fun d => d.U) := by
    simp only [spare_zero, add_zero]
    exact ⟨fun d => d.graph.control.smooth.contDiffAt, fun j hj => ⟨A, fun d => d.jets j hj⟩⟩
  exact (hp.thenJ (u := fun d : Sample k B R M A => d.U) hu).congr
    fun d => (d.extn.agree hr d.graph).symm

theorem base_bounded : ∃ C : ℝ, ∀ d : Sample k B R M A, ‖d.z‖ ≤ C := by
  obtain ⟨C,hC⟩ := (coord_jets (k := k) (B := B) (R := R) (M := M) (A := A)).val
  exact ⟨C,fun d => by simpa only [center,chart_coord d.mem] using hC d⟩

theorem relation_jets (hr : 0 < R) :
    JB k (fun d : Sample k B R M A => (d.z, d.g d.z)) (fun d => relation d.center d.w) := by
  let p := fun d : Sample k B R M A => (d.z,d.g d.z)
  have hp : ∃ C : ℝ, ∀ d, ‖p d‖ ≤ C :=
    ((JB.ident (p := fun d : Sample k B R M A => d.z) 1 base_bounded).pair low_jets).val
  have hb : JB 0 (fun d : Sample k B R M A => d.center) (fun _ => blocks) :=
    fixed 0 (fun _ _ => blocks_sm.contDiffAt)
  have hd : JB k p (fun d => delta d.center) :=
    (((JB.ident k hp).post level_sm).pair (JB.const k p hb.val)).post
      (u := fun y : Inc × Inc => y.1 - y.2) (by fun_prop)
  refine hd.thenJ (u := fun d => d.w) ?_
  rw [show (fun d : Sample k B R M A => delta d.center (p d)) = (fun _ => 0)
    from funext fun d => delta_center d.mem]
  exact signed_jets hr

theorem physical (hr : 0 < R) :
    JB k (fun d : Sample k B R M A => d.z) (fun d => d.g) := by
  obtain ⟨c,hc,hd⟩ := relation_lower (k := k) (B := B) (R := R) (M := M) (A := A)
  exact JB.implicit (H := fun d : Sample k B R M A => relation d.center d.w)
    base_bounded low_jets.sm low_jets.val (fun d => d.extn.relation_sm d.mem)
    (fun d => Eventually.of_forall fun _ => d.sm.contDiffAt)
    (fun d => d.extn.relation_eq d.sm d.mem) hc hd (relation_jets hr)

end Sample

end Submission.Obl.Clifford__displacementPhysicalJets

open Submission.Obl.Clifford__displacementPhysicalJets

theorem Submission.Clifford.displacementPhysicalJets : ∀ (k : ℕ) (B R M A : ℝ), 0 < R → ∃ C : ℝ, ∀ g : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordGraph.SmoothOdd g → (∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j g z‖ ≤ B) → ∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∀ (i : Fin 5) (U : Submission.Lib.CliffordProfile.Profile), Submission.Lib.CliffordDisplacement.Chart g z R M i U → (∀ n : ℕ, n ≤ 2*k → ‖iteratedFDeriv ℝ n U (Submission.Lib.CliffordGraph.chart g z)‖ ≤ A) → ‖iteratedFDeriv ℝ k g z‖ ≤ C := by
  intro k B R M A hr
  obtain ⟨C,hC⟩ := (Sample.physical (k := k) (B := B) (M := M) (A := A) hr).bd k le_rfl
  refine ⟨C, fun g hg hl z hz i U h hu => ?_⟩
  obtain ⟨w,hw⟩ := branch_exists hg.1 hz hr h
  exact hC ⟨g,z,i,U,w,hg.1,hz,fun j hj => hl z hz j (by omega),h,hw,hu⟩
