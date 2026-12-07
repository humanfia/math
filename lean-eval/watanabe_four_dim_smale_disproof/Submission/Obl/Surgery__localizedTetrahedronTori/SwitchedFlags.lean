import Submission.Obl.Surgery__localizedTetrahedronTori.SurgeryCharts

/-! The saturated controls are smooth in the true switched coordinates.
At the other stationary cut they are constant on a neighborhood of its
whole bare room; at their own cut the reference completion is smooth. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PairChoice RawAssembly PhysicalSurgerySystem Set Filter Topology Function
open Submission.Lib.TetrahedronIntegral
open scoped Manifold ContDiff
noncomputable section

variable (S : PhysicalSurgerySystem.System)

def Active (a b : Bool) (i : Fin 4) : Prop := (i = 0 ∧ a = true) ∨ (i = 1 ∧ b = true)

theorem active_le {a b : Bool} {i : Fin 4} (h : Active a b i) : i.val ≤ 1 := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

theorem active_body (a b : Bool) (x : E) :
    x ∈ (change S a b).body ↔ ∃ i, Active a b i ∧ x ∈ S.disk.room i := by
  change x ∈ (first S a).body ∪ (second S b).body ↔ _
  rw [active_first,active_second]
  cases a <;> cases b <;> simp [Active,or_and_right,exists_or]

def input (a b : Bool) := (change S a b).perm.symm

theorem input_regular {a b : Bool} {x : E} (hx : x ∉ (change S a b).body) :
    ∃ e : E ≃ₘ[ℝ] E, input S a b =ᶠ[𝓝 ((change S a b).perm x)] e :=
  (change S a b).inverse_regular hx

private theorem cut_near (C : ResidualCharts.Cut E) {P : E → Prop}
    (h : ∀ z ∈ C.body, ∀ᶠ u in 𝓝 z, P u) {x : E} (hx : x ∈ C.body) :
    ∀ᶠ u in 𝓝 (C.perm x), P (C.perm.symm u) := by
  let U := interior {v | P v}
  have sub : C.body ⊆ U := fun z hz ↦ mem_interior_iff_mem_nhds.mpr (h z hz)
  filter_upwards [(C.open_image_near_body isOpen_interior sub).mem_nhds ⟨x,sub hx,rfl⟩] with z hz
  obtain ⟨v,hv,rfl⟩ := hz
  rw [Equiv.symm_apply_apply]
  exact interior_subset (s := {v | P v}) hv

theorem input_near {a b : Bool} {i : Fin 4} (ha : Active a b i) {P : E → Prop}
    (h : ∀ z ∈ S.disk.room i, ∀ᶠ u in 𝓝 z, P u) {x : E} (hx : x ∈ S.disk.room i) :
    ∀ᶠ u in 𝓝 ((change S a b).perm x), P (input S a b u) := by
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨eq,germ⟩ := first_site S (a := true) (b := b) (x := x) hx
    have H := cut_near (first S true) h hx
    rw [← eq] at H
    filter_upwards [germ,H] with z hz hp
    exact hz.symm ▸ hp
  · obtain ⟨eq,germ⟩ := second_site S (a := a) (b := true) (x := x) hx
    have H := cut_near (second S true) h hx
    rw [← eq] at H
    filter_upwards [germ,H] with z hz hp
    exact hz.symm ▸ hp

def seen (a b : Bool) (i : Fin 4) := (placed S i).read ∘ input S a b

theorem own_seen {a b : Bool} {i : Fin 4} (ha : Active a b i) {x : E} (hx : x ∈ S.disk.room i) :
    ∃ c, seen S a b i =ᶠ[𝓝 ((change S a b).perm x)] completion S i c := by
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨.peg,?_⟩
    filter_upwards [(first_site S (a := true) (b := b) (x := x) hx).2] with z hz
    change (placed S 0).read ((change S true b).perm.symm z) = _
    rw [hz,read_residual S 0 (by decide) .peg]
    exact congrArg (completion S 0 .peg) ((first S true).perm.apply_symm_apply z)
  · refine ⟨.mark,?_⟩
    filter_upwards [(second_site S (a := a) (b := true) (x := x) hx).2] with z hz
    change (placed S 1).read ((change S a true).perm.symm z) = _
    rw [hz,read_residual S 1 (by decide) .mark]
    exact congrArg (completion S 1 .mark) ((second S true).perm.apply_symm_apply z)

theorem moving_read {i : Fin 4} (hi : 1 < i.val) (x : E) : (placed S i).read x = x := by
  rw [read_placed]
  simp only [localKernel,not_le_of_gt hi,ite_false]
  exact (chart S.stationary S.moving S.disk i).apply_symm_apply x

theorem read_ordinary (i : Fin 4) {x : E} (hx : x ∉ S.disk.room i) : ContDiffAt ℝ ∞ (placed S i).read x := by
  obtain ⟨c,hc⟩ := not_forall.mp (mt (room_iff_fills S i x).mpr hx)
  exact smooth_read_off S hc

namespace Selection
variable {S} (F : Selection S)

def observed (a b : Bool) (i : Fin 4) := (F.flags i).val ∘ seen S a b i

theorem smooth_observed {a b : Bool} {i : Fin 4} (use : 1 < i.val ∨ Active a b i) :
    ContDiff ℝ ∞ (F.observed a b i) := by
  have sf : ContDiff ℝ ∞ (F.flags i).val := (F.flags i).smooth_mark.prodMk (F.flags i).smooth_peg
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨x,rfl⟩ := (change S a b).perm.surjective z
  by_cases h : x ∈ (change S a b).body
  · obtain ⟨j,hj,hx⟩ := (active_body S a b x).mp h
    by_cases e : i = j
    · subst j
      obtain ⟨c,hc⟩ := own_seen S hj hx
      exact (sf.comp (completion S i c).contDiff).contDiffAt.congr_of_eventuallyEq
        (hc.fun_comp (F.flags i).val)
    · obtain ⟨c,hc⟩ := neighbor_exists i j e
      have hh (y : E) (hy : y ∈ S.disk.room j) := F.neighbor_germ S i c (show y ∈ neighbor S i c by
        simpa only [neighbor,hc] using hy)
      exact (contDiffAt_const (c := c.bits)).congr_of_eventuallyEq (input_near S hj hh hx)
  · obtain ⟨d,hd⟩ := input_regular S h
    have din : ContDiffAt ℝ ∞ (input S a b) ((change S a b).perm x) :=
      d.contDiff.contDiffAt.congr_of_eventuallyEq hd
    have sr : ContDiffAt ℝ ∞ (placed S i).read x := by
      rcases use with hi | hi
      · exact contDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall (moving_read S hi))
      · exact read_ordinary S i (fun hx ↦ h ((active_body S a b x).mpr ⟨i,hi,hx⟩))
    have e : input S a b ((change S a b).perm x) = x := (change S a b).perm.symm_apply_apply x
    exact (sf.contDiffAt.comp _ ((e.symm ▸ sr).comp _ din))

end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
