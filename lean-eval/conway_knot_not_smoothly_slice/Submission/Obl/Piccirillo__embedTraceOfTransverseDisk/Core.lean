import Submission.Obl.Piccirillo__embedTraceOfTransverseDisk.Collar

namespace Submission.Obl.Piccirillo__embedTraceOfTransverseDisk

open Submission.Lib.KnotTrace LeanEval.KnotTheory Set Filter Function Topology

/-- A matched attaching germ is only needed along the compact zero section.
The inverse function theorem and compactness give a common admissible fiber width. -/
theorem exists_handle_of_core_germ {J : Knot} {tube : Plane × Plane → R3} (hz : IsZeroFraming J tube)
    {A : Plane × Plane → FourSpace} (hi : InjOn (fun p => A (p,0)) disk2)
    (hs : ∀ z : Plane × Plane, z.1 ∈ disk2 → ‖z.2‖ < 1 → ContDiffAt ℝ (⊤ : ℕ∞) A z)
    (hr : ∀ p ∈ disk2, Injective (fderiv ℝ A (p,0)))
    (hh : ∀ p ∈ disk2, p ∉ circle1 → 0 < (A (p,0)).2)
    (hb : ∀ p ∈ circle1, A =ᶠ[𝓝 (p,0)] attach tube) :
    ∃ H : Plane × Plane → FourSpace, ContDiffOn ℝ (⊤ : ℕ∞) H twoHandle ∧ InjOn H twoHandle ∧
      (∀ p ∈ twoHandle, Injective (fderiv ℝ H p)) ∧
      ∀ a ∈ zeroHandle, ∀ p ∈ twoHandle, a = H p ↔ p ∈ overlap ∧ a = attach tube p := by
  let K := disk2 ×ˢ ({0} : Set Plane)
  have hK : InjOn A K := by
    intro ⟨p,v⟩ ⟨hp,hv⟩ ⟨q,w⟩ ⟨hq,hw⟩ he
    obtain rfl : v = 0 := hv
    obtain rfl : w = 0 := hw
    exact Prod.ext (hi hp hq he) rfl
  have hs₀ (p : Plane) (hp : p ∈ disk2) := hs (p,0) hp (by simp)
  obtain ⟨U,hU,hKU,hinj⟩ := hK.exists_isOpen_superset
    (Lib.SliceHandle.disk2_compact.prod isCompact_singleton)
    (by rintro ⟨p,w⟩ ⟨hp,rfl⟩; exact (hs₀ _ hp).continuousAt)
    (by
      rintro ⟨p,w⟩ ⟨hp,rfl⟩
      obtain ⟨L,_,hL⟩ := Lib.TraceGluing.local_left_inverse (hs₀ p hp) (hr p hp)
      exact ⟨_, hL, fun x hx y hy he => hx.symm.trans ((congrArg L he).trans hy)⟩)
  let good (z : Plane × Plane) := z ∈ U ∧ ‖z.2‖ < 1 ∧ Injective (fderiv ℝ A z) ∧
    (z.1 ∈ disk2 → 0 ≤ (A z).2) ∧ (z.1 ∈ circle1 → A =ᶠ[𝓝 z] attach tube)
  have near (p : Plane) (hp : p ∈ disk2) : ∀ᶠ z in 𝓝 (p,(0 : Plane)), good z := by
    have hu := hU.mem_nhds (hKU (show (p,(0 : Plane)) ∈ K from ⟨hp,rfl⟩))
    have hn := (continuous_snd.norm.continuousAt (x := (p,(0 : Plane)))).eventually_lt_const
      (show ‖(0 : Plane)‖ < 1 by simp)
    have hd := (hs₀ p hp).continuousAt_fderiv (by decide) <|
      ContinuousLinearMap.isOpen_injective.mem_nhds (hr p hp)
    by_cases hbdy : p ∈ circle1
    · filter_upwards [hu,hn,hd,eventually_eventually_nhds.mpr (hb p hbdy)] with z hz hv hz' he
      refine ⟨hz,hv,hz',fun h => ?_,fun _ => he⟩
      rw [he.self_of_nhds]
      exact sub_nonneg.mpr (mem_disk2_radius.mp h)
    · have hc : IsClosed circle1 :=
        isClosed_eq (by fun_prop : Continuous (fun p : Plane => p.1^2 + p.2^2)) continuous_const
      have hm := ((hc.isOpen_compl.preimage continuous_fst).mem_nhds (x := (p,(0 : Plane))) hbdy)
      have hpos := ((hs₀ p hp).continuousAt.snd).eventually_const_lt (hh p hp hbdy)
      filter_upwards [hu,hn,hd,hm,hpos] with z hz hv hz' hb' hpos'
      exact ⟨hz,hv,hz',fun _ => hpos'.le,fun h => (hb' h).elim⟩
  have unif : ∀ᶠ w in 𝓝 (0 : Plane), ∀ p ∈ disk2, good (p,w) :=
    Lib.SliceHandle.disk2_compact.eventually_forall_of_forall_eventually (fun p hp =>
      (continuous_swap.continuousAt (x := ((0 : Plane),p))).eventually (near p hp))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp unif
  have ok (z : Plane × Plane) (hz : z ∈ disk2 ×ˢ Metric.ball 0 ε) : good z :=
    hball hz.2 z.1 hz.1
  exact exists_handle_of_thin_collar hz hε (hinj.mono (fun z h => (ok z h).1))
    (fun z h => ⟨⟨hs z h.1 (ok z h).2.1,(ok z h).2.2.1⟩, (ok z h).2.2.2.1 h.1⟩)
    (fun p hp w hw => (ok (p,w) ⟨(mem_disk2_radius.mpr ((mem_circle1_radius.mp hp).le)),hw⟩).2.2.2.2 hp)

end Submission.Obl.Piccirillo__embedTraceOfTransverseDisk
