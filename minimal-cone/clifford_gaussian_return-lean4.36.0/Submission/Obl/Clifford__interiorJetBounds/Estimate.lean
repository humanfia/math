import Submission.Obl.Clifford__interiorJetBounds.Moving
import Submission.Obl.Clifford__interiorJetBounds.ChartEqn
import Submission.Obl.Clifford__interiorJetBounds.LocalBounds
import Submission.Lib.CliffordMean.Gaussian

/-! Interior estimates for both types of traces over a single chart. -/
open Filter Set
open scoped Topology ContDiff
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordInterior Submission.Lib.CliffordElliptic
set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__interiorJetBounds

variable {H : Profile} {δ b : ℝ}

theorem trace_family (C : Chart H δ b) {I : Type} {V : I → Profile}
    (hv : ∀ i, InBall H δ (V i)) :
    Eqn.Family C.U (fun i => V i ∘ C.q) := by
  refine ⟨fun K hk hs => ?_,fun i _ hx => trace_small (hv i) hx⟩
  have hq := UJ.fixed I 3 hk (p := C.q) (fun y hy => C.smooth_q y (hs hy))
  have ha : UJ (C.q '' K) 3 V := by
    constructor
    · rintro i _ ⟨y,hy,rfl⟩
      have hn : C.q y ≠ 0 := fun he => (C.pos y (hs hy)).ne' (congrArg Prod.snd he)
      exact (hv i).1.1.contDiffAt (isOpen_compl_singleton.mem_nhds hn)
    · intro j hj
      refine ⟨1,zero_le_one,?_⟩
      rintro i _ ⟨y,hy,rfl⟩
      simpa only [Pi.one_apply,mul_one] using (hv i).2.2.2 j hj _ (C.section_mem y (hs hy))
  exact hq.comp ha (fun _ _ hy => mem_image_of_mem C.q hy)

/-- The normalized solution and the parameters at which it solves the path equation. -/
structure PathData (H : Profile) (δ b : ℝ) where
  e : ℝ
  range : 0 < e ∧ e ≤ b / 2
  t : ℝ
  param : t ∈ Icc (0:ℝ) 1
  V : Profile
  ball : InBall H δ V
  path : OnPath H (e^2) t (H + e • V)

structure TestData (H : Profile) (δ b : ℝ) extends PathData H δ b where
  W : Profile
  dir : InBall H δ W
  kernel : ¬ Detected H (e^2) t (H + e • V) W

theorem trace_estimates (h : Admissible H) (hs : Solves 0 H)
    (hb : 0 < b) (C : Chart H δ b) {N : ℕ}
    (hN : ∀ k ≥ N, 0 < Real.sqrt (scale k) ∧ Real.sqrt (scale k) ≤ b/2) :
    Traces C (samples H δ N) := by
  obtain ⟨Q,hQ,hm⟩ := interiorChartEquation H h hs δ b hb C
  intro K hk hK j
  have hu := Eqn.solution (e := fun i : PathData H δ b => i.e) (t := fun i => i.t)
    C.isOpen hQ (trace_family C (V := fun i => i.V) (fun i => i.ball))
    (fun i => i.range) (fun i => i.param)
    (fun i => chart_path (C := C) (Q := Q) hm i.range i.ball i.path) j K hk hK
  have hw := Eqn.direction (e := fun i : TestData H δ b => i.e) (t := fun i => i.t)
    C.isOpen hQ (trace_family C (V := fun i => i.V) (fun i => i.ball))
    (fun i => i.range) (fun i => i.param)
    (fun i => chart_path (C := C) (Q := Q) hm i.range i.ball i.path)
    (trace_family C (V := fun i => i.W) (fun i => i.dir))
    (fun i => chart_direction (C := C) (Q := Q) hm i.range i.ball i.path i.dir i.kernel)
    j K hk hK
  obtain ⟨M,_,hM⟩ := UJ.bound hu j le_rfl
  obtain ⟨L,_,hL⟩ := UJ.bound hw j le_rfl
  refine ⟨max M L,?_⟩
  rintro V ⟨hv,k,hk,t,ht,hv'⟩ y hy
  rcases hv' with hp | ⟨_,U,hU,hp,hd⟩
  · exact (hM ⟨_,hN k hk,t,ht,V,hv,hp⟩ y hy).trans (le_max_left M L)
  · exact (hL ⟨⟨_,hN k hk,t,ht,U,hU,hp⟩,V,hv,hd⟩ y hy).trans (le_max_right M L)

theorem tail_bound (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ k ≥ N, 0 < Real.sqrt (scale k) ∧ Real.sqrt (scale k) ≤ b/2 := by
  have h : Tendsto (fun k => Real.sqrt (scale k)) atTop (𝓝 0) := by
    simpa using Submission.Lib.CliffordMean.scale_limit.sqrt
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (half_pos hb)))
  filter_upwards [eventually_ge_atTop (max n 2)] with N hN k hk
  exact ⟨Real.sqrt_pos.mpr (scale_pos ((le_max_right _ _).trans (hN.trans hk))),
    (hn k ((le_max_left _ _).trans (hN.trans hk))).le⟩

end Submission.Obl.Clifford__interiorJetBounds
