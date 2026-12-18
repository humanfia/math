import Submission.Obl.Clifford__stripUniformJets.Expanded

/-! # Uniform angular jets

Use the two square substitutions to pass from ordinary graph jets to the
expanded graph jets. The upper bound on the spatial gradient and the
identity in Patch.Z_diff give the implicit slope bound for recovering G.
-/

open CliffordGaussianReturn Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordSamples (Word partials basis coord)
open Submission.Lib.CliffordJacobi (space timeDir dir dir_dir)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordCollarForm
open Submission.Obl.Clifford__collarJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripUniformJets
open CliffordAngular.Angular CliffordTriangle.Triangle
open CliffordStripTrials (Low)
open CliffordStationary (mass)
open CliffordPolynomial (lift)
open CliffordPolynomial (embed)
variable {c M l : ℝ} {ι : Type}
open CliffordAngular.BlockGraph CliffordAngular
open CliffordJacobi (rescale rescale_snd)
open Submission.Obl.Clifford__gaussianGeometryLimit (lift_rescale)
open CliffordJets (radius normalize radius_smooth normalize_smooth lift_embed)

namespace Patch
open Expanded CollarMax
variable {a : ι → Patch c M} {n : ℕ}

theorem bounded (a : ι → Patch c M) : ∃ R : ℝ, ∀ i, ‖(a i).p‖ ≤ R := by
  obtain ⟨R,hR⟩ := Collar.section_compact.exists_bound_of_continuousOn
    (f := id) continuousOn_id
  exact ⟨R,fun i => hR _ (a i).mem.1⟩

theorem slope (a : ι → Patch c M) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ |fderiv ℝ (a i).Z ((a i).w,(a i).s.G (a i).w) (0,1)| := by
  obtain ⟨B,hB⟩ := Sol.good M hc
  let R := max 1 (√B)
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨R⁻¹,by positivity,fun i => ?_⟩
  let t := a i
  have ht : mass t.p = 1 := t.mem.1.2
  have hb := (hB t.s).low t.p (by rw [ht]; norm_num) t.mem.1.1 t.mem.2
  have hg : |gx t.s.H t.p t.i| ≤ R := by
    exact Words.of_jets (n := 3) (t.s.H_sm t.positive)
      (fun j hj => (Real.le_sqrt_of_sq_le (hb.2 j hj)).trans (le_max_right ..))
      [some t.i] (by simp)
  have he := congrArg abs t.Z_diff
  rw [abs_mul,abs_neg,abs_one] at he
  rw [inv_le_iff_one_le_mul₀ hr,mul_comm]
  exact he.symm.le.trans (mul_le_mul_of_nonneg_right hg (abs_nonneg _))

theorem graph_bound (hu : JB n (fun i => (a i).p) (fun i => (a i).U)) :
    JB n (fun i => (a i).p) (fun i => Graph.graph (a i).i (a i).U) := by
  obtain ⟨C,hc⟩ := (finite_range (fun j : Fin 5 => ‖coord j‖)).bddAbove
  have hf := JB.const (v := fun i => coord (a i).i) n (fun i => (a i).p)
    ⟨C, fun i => hc (mem_range_self _)⟩
  exact ((hf.pair (JB.ident n (bounded a))).pair hu).post
    (u := fun z : ((Point →L[ℝ] ℝ) × Point) × ℝ => z.1.1 z.1.2 + z.2) (by fun_prop)

theorem Z_bound (hu : JB n (fun i => (a i).p) (fun i => (a i).U)) :
    JB n (fun i => ((a i).w,(a i).s.G (a i).w)) (fun i => (a i).Z) := by
  let z := fun i => ((a i).w,(a i).s.G (a i).w)
  obtain ⟨R,hR⟩ := bounded a
  have h : ∃ C : ℝ, ∀ i, ‖z i‖ ≤ C := by
    refine ⟨1,fun i => ?_⟩
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
    exact ⟨Sol.norm_phys (a i).phys,(a i).phys.2.trans
      ((sub_le_self _ (sq_nonneg _)).trans (a i).phys.1)⟩
  have hx := JB.const (v := fun i => (a i).x) n z
    ⟨R,fun i => (norm_fst_le (a i).p).trans (hR i)⟩
  have hi : JB n z (fun i => input (a i).x) :=
    (hx.pair (JB.ident n h)).post input_sm
  have he : (fun i => input (a i).x (z i)) = fun i => (a i).p :=
    funext fun i => (a i).center_eq
  apply hi.thenJ (u := fun i => Graph.graph (a i).i (a i).U)
  rw [he]
  exact graph_bound hu

theorem transfer (hc : 0 < c)
    (hu : JB (2*(2*n)) (fun i => (a i).p) (fun i => (a i).U ∘ Words.squares)) :
    JB n (fun i => (a i).w) (fun i => (a i).s.G) := by
  have hf := Words.recover (fun i => (a i).near) (fun i => (a i).spare) hu
  obtain ⟨d,hd,hd'⟩ := slope a hc
  refine JB.implicit (H := fun i => (a i).Z)
    ⟨1,fun i => Sol.norm_phys (a i).phys⟩ (fun i => (a i).s.sg.contDiffAt) ⟨1,fun i => ?_⟩
    (fun i => (a i).Z_sm) (fun i => Eventually.of_forall fun _ => (a i).s.sg.contDiffAt)
    (fun i => (a i).Z_zero) hd hd' (Z_bound hf)
  rw [Real.norm_eq_abs]
  exact (a i).phys.2.trans ((sub_le_self _ (sq_nonneg _)).trans (a i).phys.1)

end Patch

namespace Sol

def Large (N : ℕ) (s : Sol c M) := ∃ k : ℕ, N ≤ k ∧ s.l = scale k

theorem high (M : ℝ) (hc : 0 < c) (n : ℕ) :
    ∃ N : ℕ, ∀ {ι : Type} (s : ι → Sol c M) (w : ι → Plane), (∀ i, Large N (s i)) →
      (∀ i, Phys (s i).G (w i)) → JB n w (fun i => (s i).G) := by
  obtain ⟨B,hB⟩ := good M hc
  obtain ⟨η,he,hn⟩ := normal M hc
  obtain ⟨R,hR⟩ := Graph.uniform_graph B he (2*(2*n))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hR
  refine ⟨N,fun {ι} s w hk hw => ?_⟩
  choose j h₁ h₃ hj using fun i => hn (s i) (w i) (hw i)
  have hs (i) : Simple (Expanded.E (s i).G ∘ Graph.base (j i))
      (embed ((s i).mid (w i)),-(s i).mid (w i) (j i)) := by
    refine Expanded.simple (s i).sg (CliffordJets.pos_embed _) ((s i).spare (w i)) (h₁ i) (h₃ i)
      ((s i).mid_mem (hw i)).2 (abs_pos.mp (he.trans_le (hj i)))
  choose U hu _ using fun i => (hs i).local_root
  let a := fun i => (⟨s i,w i,hw i,j i,h₁ i,h₃ i,abs_pos.mp (he.trans_le (hj i)),U i,hu i⟩ :
    Patch c M)
  apply Patch.transfer (a := a) (n := n) hc
  refine JB.of_size (M := R) (fun i => (a i).pull_branch.sm) fun i => ?_
  obtain ⟨k,hk,he⟩ := hk i
  have hg := hB (s i)
  rw [he] at hg
  exact (hN k hk _ hg _ (a i).mem.1 (a i).mem.2 _ (hj i)).2 _ (a i).pull_branch
end Sol
end Submission.Obl.Clifford__stripUniformJets
