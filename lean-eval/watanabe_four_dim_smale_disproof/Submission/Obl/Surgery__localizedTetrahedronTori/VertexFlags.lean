import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalColorGeometry
import Submission.Obl.Surgery__localizedTetrahedronTori.VertexSystem

/-! The physical cutoffs, pulled back through the four placement charts,
are admissible flags of the local stationary and moving moment integrals. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.VertexFlags

open PhysicalSurgerySystem PhysicalKernels Set Filter Topology
open Submission.Lib.SurgeryVertex
open scoped ContDiff Manifold
noncomputable section

def color : Leaf → PairChoice.LeafColor
  | .mark => .mark
  | .peg => .peg
  | .tunnel => .tunnel

theorem bits (l : Leaf) : (color l).bits = l.bits := by cases l <;> rfl

variable {S : PhysicalSurgerySystem.System} (F : Selection S)

private def make (i : Fin 4) (b : Bool) (r R : ℝ)
    (h : ∀ l (p : Page), p ∈ slab R → clearance b l p.2 ≤ radius r l →
      p ∈ (localKernel S i).demand (color l)) : Flags b r R := by
  let e := chart S.stationary S.moving S.disk i
  let f := F.flags i
  exact {
    mark := f.mark ∘ e
    peg := f.peg ∘ e
    smooth_mark := f.smooth_mark.comp e.contDiff
    smooth_peg := f.smooth_peg.comp e.contDiff
    compact_mark := f.compact_mark.comp_homeomorph e.toHomeomorph
    compact_peg := f.compact_peg.comp_homeomorph e.toHomeomorph
    separated := fun p ↦ f.separated (e p)
    germ := by
      intro l p hp hc
      have hd : e p ∈ (placed S i).demand (color l) := ⟨p,h l p hp hc,rfl⟩
      have he := (F.germ i (color l) (e p) (Or.inl hd)).comp_tendsto e.continuous.continuousAt
      filter_upwards [he] with y hy
      exact hy.trans (bits l) }

def stationary (i : Fin 4) (hi : i.val ≤ 1) : Flags false S.stationary.r S.stationary.R :=
  make F i false S.stationary.r S.stationary.R fun l p hp hc ↦ by
    simp only [localKernel,hi,ite_true]
    cases l <;> exact ⟨hp,hc⟩

def moving (i : Fin 4) (hi : 1 < i.val) : Flags true S.moving.r S.moving.R :=
  make F i true S.moving.r S.moving.R fun l p hp hc ↦ by
    simp only [localKernel,not_le.mpr hi,ite_false]
    cases l <;> exact ⟨hp,hc⟩

private def anchored (i : Fin 4) (p : Page) (l : Leaf) : ℝ × ℝ :=
  let x := chart S.stationary S.moving S.disk i p
  let f := F.flags i
  (1-(1-f.mark x)*(1-l.bits.1),1-(1-f.peg x)*(1-l.bits.2))

theorem stationary_controls (i : Fin 4) (hi : i.val ≤ 1) (p : Page) (l : Leaf) :
    (stationary F i hi).controls p l = anchored F i p l := rfl

theorem moving_controls (i : Fin 4) (hi : 1 < i.val) (p : Page) (l : Leaf) :
    (moving F i hi).controls p l = anchored F i p l := rfl

/-- The common ambient controls on the full opposite input room have
exactly the value prescribed by the public local moment. -/
theorem controls_neighbor (i : Fin 4) (p : Page) (l : Leaf) {y : Submission.Lib.TetrahedronIntegral.E}
    (hy : y ∈ neighbor S i (color l)) :
    (F.flags i).controls (chart S.stationary S.moving S.disk i p) ((placed S i).read y) = anchored F i p l := by
  have h := (F.saturated i (color l) y hy).trans (bits l)
  have hm := congrArg Prod.fst h
  have hp := congrArg Prod.snd h
  change (F.flags i).mark _ = l.bits.1 at hm
  change (F.flags i).peg _ = l.bits.2 at hp
  simp only [PairChoice.Flags.controls,PairChoice.eitherFlag,anchored,hm,hp]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.VertexFlags
