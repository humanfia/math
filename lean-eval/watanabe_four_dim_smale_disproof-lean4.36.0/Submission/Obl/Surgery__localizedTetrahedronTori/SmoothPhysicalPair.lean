import Submission.Obl.Surgery__localizedTetrahedronTori.SwitchedMotions

/-! In a neighborhood of each physical endpoint the four-site map, with
any partner and both clocks free, is one smooth family of ambient
diffeomorphisms. The same parameters act on both points near collision. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PairChoice RawAssembly PhysicalSurgerySystem Set Filter Topology Function
open Submission.Lib.TetrahedronIntegral
open scoped Manifold ContDiff
noncomputable section

structure CommonFamily where
  control : Source → Parameters
  smooth_control : ContDiff ℝ ∞ control
  symmetric : ∀ q p, control (q,p.swap) = control (q,p)
  family : Parameters → E ≃ₘ[ℝ] E
  smooth_family : ContDiff ℝ ∞ (fun z : Parameters × E ↦ family z.1 z.2)

namespace CommonFamily

def eval (C : CommonFamily) (z : Source) := C.family (C.control z) z.2.1

theorem smooth_eval (C : CommonFamily) : ContDiff ℝ ∞ C.eval :=
  C.smooth_family.comp (C.smooth_control.prodMk (contDiff_fst.comp contDiff_snd))

def constant (e : E ≃ₘ[ℝ] E) : CommonFamily where
  control _ := 0
  smooth_control := contDiff_const
  symmetric _ _ := rfl
  family _ := e
  smooth_family := e.contDiff.comp contDiff_snd

theorem constant_eval (d : E ≃ₘ[ℝ] E) (z : Source) : (constant d).eval z = d z.2.1 := rfl

end CommonFamily
variable (S : PhysicalSurgerySystem.System)

theorem ordinary_at_room {a b : Bool} {i : Fin 4} (hi : ¬ Active a b i) {x : E} (hx : x ∈ S.disk.room i) :
    x ∉ (change S a b).body := by
  intro ha
  obtain ⟨j,hj,hxj⟩ := (active_body S a b x).mp ha
  have h : i ≠ j := fun e ↦ hi (e ▸ hj)
  exact disjoint_left.mp (S.disk.rooms_disjoint i j h) hx hxj

theorem ordinary_tendsto {a b : Bool} {x : E} (hx : x ∉ (change S a b).body) :
    Tendsto (input S a b) (𝓝 ((change S a b).perm x)) (𝓝 x) := by
  obtain ⟨d,hd⟩ := input_regular S hx
  have h : ContinuousAt (input S a b) ((change S a b).perm x) := d.continuous.continuousAt.congr_of_eventuallyEq hd
  simpa only [input,Equiv.symm_apply_apply] using h.tendsto

theorem isolated_near {a b : Bool} {i : Fin 4} {x : E} (hx : x ∈ S.disk.room i) :
    ∀ᶠ y in 𝓝 ((change S a b).perm x), ∀ j ≠ i, input S a b y ∉ S.disk.room j := by
  have h (u : E) (hu : u ∈ S.disk.room i) : ∀ᶠ v in 𝓝 u, ∀ j ≠ i, v ∉ S.disk.room j := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall (fun _ hn ↦ (hn hj).elim)
    · filter_upwards [(S.disk.compact_room j).isClosed.isOpen_compl.mem_nhds
        (disjoint_left.mp (S.disk.rooms_disjoint i j (Ne.symm hj)) hu)] with v hv _
      exact hv
  by_cases ha : Active a b i
  · exact input_near S ha h hx
  · exact ordinary_tendsto S (ordinary_at_room S ha hx) (h x hx)

namespace Selection
variable {S} (F : Selection S)

def familyAt {a b : Bool} {i : Fin 4} (use : 1 < i.val ∨ Active a b i) (d : E ≃ₘ[ℝ] E)
    (f : Parameters → E ≃ₘ[ℝ] E) (hs : ContDiff ℝ ∞ (fun z : Parameters × E ↦ f z.1 z.2)) : CommonFamily where
  control := F.param a b i
  smooth_control := F.smooth_param use
  symmetric := F.param_swap a b i
  family z := d.trans (f z)
  smooth_family := hs.comp (contDiff_fst.prodMk (d.contDiff.comp contDiff_snd))

theorem familyAt_eval {a b : Bool} {i : Fin 4} (use : 1 < i.val ∨ Active a b i) (d : E ≃ₘ[ℝ] E)
    (f : Parameters → E ≃ₘ[ℝ] E) (hs : ContDiff ℝ ∞ (fun z : Parameters × E ↦ f z.1 z.2)) (z : Source) :
    (F.familyAt use d f hs).eval z = f (F.param a b i z) (d z.2.1) := rfl

/-- One common ambient family on a neighborhood of the first endpoint,
uniform over the time parameters and the location of the second endpoint. -/
theorem common_at (a b : Bool) (z : E) : ∃ C : CommonFamily,
    ∀ᶠ u in 𝓝 z, ∀ q y, F.output a b (q,u,y) = C.eval (q,u,y) := by
  obtain ⟨x,rfl⟩ := (change S a b).perm.surjective z
  by_cases h : ∃ i, x ∈ S.disk.room i
  · obtain ⟨i,hx⟩ := h
    have iso := isolated_near S (a := a) (b := b) hx
    by_cases ha : Active a b i
    · obtain ⟨c,hc⟩ := own_seen S ha hx
      refine ⟨F.familyAt (Or.inr ha) (completion S i c) (staticAmbient S i) (smooth_staticAmbient S i),?_⟩
      filter_upwards [iso,hc] with u hu he
      intro q y
      rw [F.isolated_output hu,times,(switchOn_iff a b i).mpr ha,active_motion S (active_le ha)]
      rw [familyAt_eval,param]
      exact congrArg (staticAmbient S i _) he
    · obtain ⟨d,hd⟩ := input_regular S (ordinary_at_room S ha hx)
      by_cases hm : 1 < i.val
      · refine ⟨F.familyAt (Or.inl hm : 1 < i.val ∨ Active a b i) d (movingAmbient S i)
          (smooth_movingAmbient S i),?_⟩
        filter_upwards [iso,hd] with u hu he
        intro q y
        rw [F.isolated_output hu,times,moving_motion S hm]
        rw [familyAt_eval,param]
        exact congrArg (movingAmbient S i _) he
      · refine ⟨CommonFamily.constant d,?_⟩
        have off : switchOn a b i = false := Bool.eq_false_iff.mpr (fun he ↦ ha ((switchOn_iff a b i).mp he))
        filter_upwards [iso,hd] with u hu he
        intro q y
        rw [CommonFamily.constant_eval,F.isolated_output hu,times,off,inactive_motion S (le_of_not_gt hm)]
        exact he
  · have hx : x ∉ (change S a b).body := by
      intro he
      obtain ⟨i,_,hx⟩ := (active_body S a b x).mp he
      exact h ⟨_,hx⟩
    obtain ⟨d,hd⟩ := input_regular S hx
    have outside : ∀ᶠ u in 𝓝 ((change S a b).perm x), ∀ i, input S a b u ∉ S.disk.room i := by
      have hv : ∀ᶠ v in 𝓝 x, ∀ i, v ∉ S.disk.room i := eventually_all.mpr
        (fun i ↦ (S.disk.compact_room i).isClosed.isOpen_compl.mem_nhds (fun hi ↦ h ⟨i,hi⟩))
      exact ordinary_tendsto S hx hv
    refine ⟨CommonFamily.constant d,?_⟩
    filter_upwards [outside,hd] with u hu he
    intro q y
    rw [CommonFamily.constant_eval,output,F.rawSystem.no_room _ (fun i ↦ (F.room_eq i).symm ▸ hu i)]
    exact he

theorem smooth_output (a b : Bool) : ContDiff ℝ ∞ (F.output a b) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨C,h⟩ := F.common_at a b z.2.1
  apply C.smooth_eval.contDiffAt.congr_of_eventuallyEq
  have hv : ContinuousAt (fun w : Source ↦ w.2.1) z := continuous_fst.continuousAt.comp continuous_snd.continuousAt
  filter_upwards [hv h] with w hw
  exact hw w.1 w.2.2

private theorem smooth_exchange {f : Source → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : Source ↦ (f z,f (z.1,z.2.swap))) := by
  have hs : ContDiff ℝ ∞ (fun z : Source ↦ (z.1,z.2.swap)) := contDiff_fst.prodMk
    ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))
  exact hf.prodMk (hf.comp hs)

theorem smooth_physicalPair (a b : Bool) : ContDiff ℝ ∞ (F.physicalPair a b) :=
  smooth_exchange (f := F.output a b) (F.smooth_output a b)

end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
