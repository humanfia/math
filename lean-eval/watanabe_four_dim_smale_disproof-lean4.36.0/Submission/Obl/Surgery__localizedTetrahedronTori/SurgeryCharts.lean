import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalCutCharts
import Submission.Obl.Surgery__localizedTetrahedronTori.ResidualCharts

/-! The four switched coordinate charts of the tetrahedral surgery.
Each jump is confined to the corresponding bare physical room. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PairChoice RawAssembly PhysicalSurgerySystem Set Filter Topology
open Submission.Lib.TetrahedronIntegral
open scoped Manifold ContDiff
noncomputable section
variable (S : PhysicalSurgerySystem.System)

private theorem index_onto (i : Fin 4) (j : Fin 3) : ∃ c, index i c = j := by
  fin_cases i <;> fin_cases j <;> first | exact ⟨.mark,rfl⟩ | exact ⟨.peg,rfl⟩ | exact ⟨.tunnel,rfl⟩

theorem room_iff_fills (i : Fin 4) (x : E) :
    x ∈ S.disk.room i ↔ ∀ c, x ∈ (placed S i).enlarged c := by
  constructor
  · exact fun h c ↦ (placed S i).inside c ((body_eq S i).symm ▸ h)
  · intro h
    let z := (S.disk.chart i).symm x
    have ht (c : LeafColor) : z ∈ DrilledPages.piece i (PhysicalSurgerySystem.radius S.stationary S.moving i)
        (radii S.stationary S.moving i) (fun m ↦ decide (m ≠ incidence i c)) := by
      obtain ⟨y,hy,he⟩ := enlarged_eq S i c ▸ h c
      have hz : z = y := (S.disk.chart i).symm_apply_eq.mpr he.symm
      exact hz.symm ▸ hy
    refine ⟨z,⟨(ht .mark).1,(ht .mark).2.1,?_⟩,(S.disk.chart i).apply_symm_apply x⟩
    intro j _
    obtain ⟨c,hc⟩ := index_onto i j
    exact (ht c).2.2 j (by simp [incidence,hc])

theorem residual_regular (i : Fin 4) (hi : i.val ≤ 1) (c : LeafColor) {x : E} (hx : x ∉ S.disk.room i) :
    ∃ e : E ≃ₘ[ℝ] E, residual S i c =ᶠ[𝓝 x] e := by
  obtain ⟨d,hd⟩ := not_forall.mp (mt (room_iff_fills S i x).mpr hx)
  refine ⟨(completion S i d).trans (completion S i c).symm,?_⟩
  filter_upwards [(compact_enlarged S i d).isClosed.isOpen_compl.mem_nhds hd] with y hy
  have e : (placed S i).read y = completion S i d y := by
    rw [read_residual S i hi d,residual_fixed S i d hy]
  exact ((completion S i c).symm_apply_eq.mpr (e.symm.trans (read_residual S i hi c y))).symm

def cut (i : Fin 4) (hi : i.val ≤ 1) (c : LeafColor) : ResidualCharts.Cut E where
  perm := residual S i c
  body := S.disk.room i
  room := (placed S i).enlarged c
  compact_body := S.disk.compact_room i
  compact_room := compact_enlarged S i c
  inside := fun x hx ↦ (room_iff_fills S i x).mp hx c
  fixed := fun _ hx ↦ residual_fixed S i c hx
  regular := fun _ hx ↦ residual_regular S i hi c hx

def first (a : Bool) := (cut S 0 (by decide) .peg).toggle a
def second (b : Bool) := (cut S 1 (by decide) .mark).toggle b

theorem first_second (a b : Bool) : Disjoint (first S a).room (second S b).room := by
  simp only [first,second,ResidualCharts.Cut.toggle_room]
  exact (enlarged_disjoint S
    (by decide : opposite 0 .peg = 1) (by decide : opposite 1 .mark = 0))

def change (a b : Bool) := (first S a).join (second S b) (first_second S a b)

theorem active_first (a : Bool) : (first S a).body = if a then S.disk.room 0 else ∅ := by cases a <;> rfl
theorem active_second (b : Bool) : (second S b).body = if b then S.disk.room 1 else ∅ := by cases b <;> rfl

theorem first_site {a b : Bool} {x : E} (hx : x ∈ (first S a).body) :
    (change S a b).perm x = (first S a).perm x ∧
      (change S a b).perm.symm =ᶠ[𝓝 ((change S a b).perm x)] (first S a).perm.symm := by
  have h := (first S a).inside hx
  have e := (first S a).join_left (second S b) (first_second S a b) (disjoint_left.mp (first_second S a b) h)
  exact ⟨e,e.symm ▸ (first S a).inverse_join_left (second S b) (first_second S a b)
    (disjoint_left.mp (first_second S a b) ((first S a).preserves h))⟩

theorem second_site {a b : Bool} {x : E} (hx : x ∈ (second S b).body) :
    (change S a b).perm x = (second S b).perm x ∧
      (change S a b).perm.symm =ᶠ[𝓝 ((change S a b).perm x)] (second S b).perm.symm := by
  have h := (second S b).inside hx
  have e := (first S a).join_right (second S b) (first_second S a b) (disjoint_right.mp (first_second S a b) h)
  exact ⟨e,e.symm ▸ (first S a).inverse_join_right (second S b) (first_second S a b)
    (disjoint_right.mp (first_second S a b) ((second S b).preserves h))⟩

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
