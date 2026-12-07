import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Straighten
import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Excision
import Submission.Lib.SliceHandle

namespace Submission.Obl.Piccirillo__sliceOfTraceEmbedding

open LeanEval.KnotTheory Submission.Lib.KnotTrace Set Function Metric Filter
open scoped Topology ContDiff

/-- Cut off a smooth disk parametrization beyond a neighborhood of its closed source disk. -/
private theorem extend_near_disk {f : Plane → FourSpace}
    (hf : ∀ p ∈ disk2, ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x) :
    ∃ F : Plane → FourSpace, ContDiff ℝ ∞ F ∧ ∀ p ∈ disk2, F =ᶠ[𝓝 p] f := by
  let U := interior {x | ContDiffAt ℝ ∞ f x}
  have hU : disk2 ⊆ U := fun p hp => mem_interior_iff_mem_nhds.mpr (hf p hp)
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between Submission.Lib.SliceHandle.disk2_compact
    isOpen_interior hU
  obtain ⟨M,hM,hLM,hMU⟩ := exists_compact_between hL isOpen_interior hLU
  obtain ⟨β,hβ,-,hb,hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hL.isClosed hLM
  refine ⟨β • f, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hβ.contDiffAt.smul (show ContDiffAt ℝ ∞ f x from interior_subset hx)
    · apply (contDiffAt_const (c := (0 : FourSpace))).congr_of_eventuallyEq
      filter_upwards [hM.isClosed.isOpen_compl.mem_nhds (show x ∉ M from fun h => hx (hMU h))]
        with y hy
      have hn : y ∉ support β := by rw [hb]; exact fun h => hy (interior_subset h)
      simp [notMem_support.mp hn]
  · intro p hp
    filter_upwards [isOpen_interior.mem_nhds (hKL hp)] with y hy
    simp [(hone y).mp (interior_subset hy)]

/-- Zero-handle coordinates with the excision pole translated to the origin. -/
def lowerChart : Set FourSpace := {q | q.2 < 3/2}

theorem slice_from_core (J : Knot) {b : FourSpace → FourSpace} {C : Plane → FourSpace}
    {k : Plane → R3} {V : Set Plane}
    (bi : InjOn b lowerChart) (br : ∀ x ∈ lowerChart, RegularAt b x)
    (hV : IsOpen V) (hDV : disk2 ⊆ V) (Ci : InjOn C V) (Cr : ∀ p ∈ V, RegularAt C p)
    (boundary : ∀ p ∈ circle1, C p = b (k p,1)) (hknot : k '' circle1 = range J.curve)
    (avoid : ∀ p ∈ disk2, ∀ q : FourSpace, q.2 ≤ 1 → b q = C p → p ∈ circle1) :
    J.SmoothlySlice := by
  have hbound := (show Periodic J.curve (2*Real.pi) from J.periodic).isBounded_of_continuous
    (by positivity) J.smooth.continuous
  obtain ⟨M,hM⟩ := hbound.exists_norm_le
  let R := 2 * (M^2+1)
  have hR : 2 ≤ R := by dsimp [R]; nlinarith [sq_nonneg M]
  have hnorm {p : Plane} (hp : p ∈ circle1) : ‖k p‖ ≤ M :=
    hM _ (hknot ▸ mem_image_of_mem k hp)
  have hface {p : Plane} (hp : p ∈ circle1) : 2*(‖k p‖^2+1) ≤ R := by
    dsimp [R]
    gcongr
    exact hnorm hp
  have hslab {p : Plane} (hp : p ∈ circle1) : (k p,1) ∈ slab R := by
    refine ⟨?_,by simp⟩
    rw [mem_closedBall,dist_zero_right]
    have := hface hp
    nlinarith [sq_nonneg (‖k p‖-1)]
  have ho : IsOpen lowerChart := isOpen_lt continuous_snd continuous_const
  have hKU : slab R ⊆ lowerChart := fun q hq => lt_of_le_of_lt hq.2.2 (by norm_num : (1:ℝ) < 3/2)
  have hK : IsCompact (slab R) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hP := (hK.image_of_continuousOn (f := b) (fun x hx =>
    (br x (hKU hx)).smooth.continuousAt.continuousWithinAt)).union
    (Submission.Lib.SliceHandle.disk2_compact.image_of_continuousOn (f := C) fun p hp =>
      (Cr p (hDV hp)).smooth.continuousAt.continuousWithinAt)
  have hc : (0 : FourSpace) ∈ slab R := ⟨mem_closedBall_self (by linarith), by simp⟩
  obtain ⟨F,O,hO,hPO,Fi,Fr,Fb⟩ := straighten_chart ho hK
    ((convex_closedBall _ _).prod (convex_Icc _ _)) hKU hc hP bi br
  have hCO {p : Plane} (hp : p ∈ disk2) : C p ∈ O := hPO (Or.inr (mem_image_of_mem _ hp))
  have hBO {q : FourSpace} (hq : q ∈ slab R) : b q ∈ O := hPO (Or.inl (mem_image_of_mem _ hq))
  let S := F ∘ C
  have Sface {p : Plane} (hp : p ∈ circle1) : S p = (k p,1) := by
    rw [show S p = F (C p) from rfl,boundary _ hp,Fb (hslab hp)]
  have Sout {p : Plane} (hp : p ∈ disk2) (hint : p ∉ circle1) : S p ∉ slab R := by
    intro hs
    have eq : F (b (S p)) = F (C p) := Fb hs
    exact hint (avoid p hp _ hs.2.2 (Fi (hBO hs) (hCO hp) eq))
  have Snz {p : Plane} (hp : p ∈ disk2) : S p ≠ 0 := by
    by_cases hcir : p ∈ circle1
    · simp [Sface hcir]
    · exact fun eq => Sout hp hcir (eq ▸ hc)
  have Sr {p : Plane} (hp : p ∈ V) (ho : C p ∈ O) : RegularAt S p :=
    (Fr _ ho).comp (Cr _ hp)
  let D := excise R ∘ S
  have Dr {p : Plane} (hp : p ∈ disk2) : RegularAt D p :=
    (excise_regular R (Snz hp)).comp (Sr (hDV hp) (hCO hp))
  obtain ⟨D',hd',heq⟩ := extend_near_disk (f := D) (by
    intro p hp
    have hcp := Cr p (hDV hp)
    have hs := Sr (hDV hp) (hCO hp)
    filter_upwards [hV.mem_nhds (hDV hp),hcp.smooth.continuousAt.preimage_mem_nhds (hO.mem_nhds (hCO hp)),
      hs.smooth.continuousAt.eventually_ne (Snz hp)] with z hz hzo hzn
    exact ((excise_regular R hzn).comp (Sr hz hzo)).smooth)
  have hDeq {p} (hp : p ∈ disk2) : D' p = D p := (heq p hp).self_of_nhds
  have hcd : circle1 ⊆ disk2 := fun p hp => (show p.1^2+p.2^2=1 from hp).le
  have dface {p : Plane} (hp : p ∈ circle1) : D' p = (k p,0) := by
    rw [hDeq (hcd hp),show D p = excise R (S p) from rfl,Sface hp,excise_face _ (hface hp)]
  have dpos {p : Plane} (hp : p ∈ disk2) (hn : p ∉ circle1) : 0 < (D' p).2 :=
    hDeq hp ▸ excise_above hR (Sout hp hn)
  refine ⟨D',hd',?_,?_,?_,fun x hx => ((Dr hx).congr (heq x hx)).inj,?_⟩
  · intro p hp q hq eq
    rw [hDeq hp,hDeq hq] at eq
    exact Ci (hDV hp) (hDV hq) (Fi (hCO hp) (hCO hq) (excise_injective R eq))
  · intro p hp
    by_cases h : p ∈ circle1
    · simp [dface h]
    · exact (dpos hp h).le
  · intro p hp
    exact ⟨fun hz => by_contra fun hn => (dpos hp hn).ne' hz, fun h => congrArg Prod.snd (dface h)⟩
  · exact (image_congr (fun p hp => congrArg Prod.fst (dface hp))).trans hknot

end Submission.Obl.Piccirillo__sliceOfTraceEmbedding
