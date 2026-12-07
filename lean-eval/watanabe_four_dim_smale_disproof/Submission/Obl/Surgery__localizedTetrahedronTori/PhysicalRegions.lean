-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/PhysicalRegions.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.RoomCompletion
import Submission.Obl.Surgery__localizedTetrahedronTori.SmoothPhysicalPair
import Submission.Lib.TetrahedronTorus

/-! The images of the four bare rooms in each of the true switch charts.
The cut permutation can jump on an active room. The complement of
each room still pulls back to an open set, including near the other wall. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PairChoice Set Filter Topology Function Metric
open Submission.Lib TetrahedronIntegral TetrahedronTorus
open scoped ContDiff Manifold
noncomputable section

variable (S : PhysicalSurgerySystem.System)

def roomAt (a b : Bool) (i : Fin 4) := (change S a b).perm '' S.disk.room i

theorem mem_roomAt (a b : Bool) (i : Fin 4) (x : E) :
    x ∈ roomAt S a b i ↔ input S a b x ∈ S.disk.room i := by
  obtain ⟨u,rfl⟩ := (change S a b).perm.surjective x
  simp only [roomAt,input,(change S a b).perm.injective.mem_set_image,Equiv.symm_apply_apply]

theorem input_misses {a b : Bool} {i : Fin 4} {x : E} (hx : input S a b x ∉ S.disk.room i) :
    ∀ᶠ y in 𝓝 x, input S a b y ∉ S.disk.room i := by
  obtain ⟨u,rfl⟩ := (change S a b).perm.surjective x
  rw [input,Equiv.symm_apply_apply] at hx
  have ho := (S.disk.compact_room i).isClosed.isOpen_compl
  by_cases ha : u ∈ (change S a b).body
  · obtain ⟨j,hj,h⟩ := (active_body S a b u).mp ha
    have hji : j ≠ i := fun e ↦ hx (e ▸ h)
    apply input_near S hj (P := fun v ↦ v ∉ S.disk.room i) _ h
    intro z hz
    exact ho.mem_nhds (disjoint_left.mp (S.disk.rooms_disjoint j i hji) hz)
  · exact ordinary_tendsto S ha (ho.mem_nhds hx)

theorem closed_roomAt (a b : Bool) (i : Fin 4) : IsClosed (roomAt S a b i) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  have h := input_misses S (fun h ↦ hx ((mem_roomAt S a b i x).mpr h))
  filter_upwards [h] with y hy
  exact fun h' ↦ hy ((mem_roomAt S a b i y).mp h')

def regions (a b : Bool) : Regions where
  piece i := univ ×ˢ roomAt S a b i
  measurable i := MeasurableSet.univ.prod (closed_roomAt S a b i).measurableSet
  disjoint i j hij := disjoint_left.mpr (fun z h k ↦
    disjoint_left.mp (S.disk.rooms_disjoint i j hij) ((mem_roomAt S a b i z.2).mp h.2)
      ((mem_roomAt S a b j z.2).mp k.2))

theorem mem_piece (a b : Bool) (i : Fin 4) (q : Base) (x : E) :
    (q,x) ∈ (regions S a b).piece i ↔ input S a b x ∈ S.disk.room i :=
  ⟨fun h ↦ (mem_roomAt S a b i x).mp h.2,fun h ↦ ⟨trivial,(mem_roomAt S a b i x).mpr h⟩⟩

theorem change_apply (a b : Bool) (x : E) :
    (change S a b).perm x = (first S a).perm ((second S b).perm x) := rfl

theorem undo_first (b : Bool) (x : E) :
    (first S true).perm.symm ((change S true b).perm x) = (change S false b).perm x := by
  rw [change_apply,Equiv.symm_apply_apply,change_apply]
  rfl

theorem undo_second (a : Bool) (x : E) :
    (second S true).perm.symm ((change S a true).perm x) = (change S a false).perm x := by
  apply (second S true).perm.symm_apply_eq.mpr
  exact (first S a).commute (second S true) (first_second S a true) x

theorem input_undo {a b a' b' : Bool} {e : Equiv.Perm E}
    (h : ∀ x, e ((change S a b).perm x) = (change S a' b').perm x) (y : E) :
    input S a' b' (e y) = input S a b y := by
  obtain ⟨x,rfl⟩ := (change S a b).perm.surjective y
  simp only [h,input,Equiv.symm_apply_apply]

open private protect_both from Submission.Obl.Surgery__localizedTetrahedronTori.RoomCompletion

/-- Each inverse cut on its complement is locally an actual compactly
supported, orientation-preserving diffeomorphism. -/
theorem inverse_cut_supported {i : Fin 4} (hi : i.val ≤ 1) (c : LeafColor) {x : E}
    (hx : (cut S i hi c).perm.symm x ∉ S.disk.room i) :
    ∃ e : E ≃ₘ[ℝ] E, (cut S i hi c).perm.symm =ᶠ[𝓝 x] e ∧ ∃ y : E, (e : E → E) =ᶠ[𝓝 y] id := by
  let C := cut S i hi c
  let u := C.perm.symm x
  obtain ⟨d,hd⟩ := not_forall.mp (mt (room_iff_fills S i u).mpr hx)
  obtain ⟨w,hc,hw⟩ := protect_both c d
  let D := adjusted S i c w
  have germ : C.perm =ᶠ[𝓝 u] D := by
    filter_upwards [(compact_enlarged S i d).isClosed.isOpen_compl.mem_nhds hd] with v hv
    exact (adjusted_eq S hi c d w hw hv).symm
  have inv := C.inverse_germ germ
  rw [show C.perm u = x from C.perm.apply_symm_apply x] at inv
  obtain ⟨y,hy⟩ := NormedSpace.exists_lt_norm ℝ E (1:ℝ)
  refine ⟨D.symm,inv,y,?_⟩
  have openFar : IsOpen {z : E | (1:ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [openFar.mem_nhds hy] with z hz
  have out : z ∉ (placed S i).enlarged c := fun h ↦ by
    have h' := enlarged_bounded S h
    change 1 < ‖z‖ at hz
    linarith
  apply D.symm_apply_eq.mpr
  exact ((adjusted_eq S hi c c w hc out).trans (residual_fixed S i c out)).symm

theorem first_germ (b : Bool) {x : E} (hx : x ∉ roomAt S true b 0) :
    ∃ e : E ≃ₘ[ℝ] E, (first S true).perm.symm =ᶠ[𝓝 x] e ∧ ∃ y : E, (e : E → E) =ᶠ[𝓝 y] id := by
  refine inverse_cut_supported S (i := 0) (by decide) .peg (x := x) ?_
  intro h
  let u := (first S true).perm.symm x
  have he := (first_site S (a := true) (b := b) (x := u) h).1
  exact hx ⟨u,h,he.trans ((first S true).perm.apply_symm_apply x)⟩

theorem second_germ (a : Bool) {x : E} (hx : x ∉ roomAt S a true 1) :
    ∃ e : E ≃ₘ[ℝ] E, (second S true).perm.symm =ᶠ[𝓝 x] e ∧ ∃ y : E, (e : E → E) =ᶠ[𝓝 y] id := by
  refine inverse_cut_supported S (i := 1) (by decide) .mark (x := x) ?_
  intro h
  let u := (second S true).perm.symm x
  have he := (second_site S (a := a) (b := true) (x := u) h).1
  exact hx ⟨u,h,he.trans ((second S true).perm.apply_symm_apply x)⟩

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
