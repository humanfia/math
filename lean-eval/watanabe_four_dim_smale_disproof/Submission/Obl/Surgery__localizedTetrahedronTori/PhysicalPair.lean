import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalColorGeometry

/-! The two genuine return maps and the six physical chord domains of the
simultaneous four-surgery pair map. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PairChoice RawAssembly PhysicalSurgerySystem Set LinkedSpines SixSpatialEdges
open Submission.Lib.TetrahedronIntegral
open scoped Manifold ContDiff
noncomputable section

variable {S : PhysicalSurgerySystem.System}
namespace Selection
variable (F : Selection S)

def deck (S : PhysicalSurgerySystem.System) (i : Fin 4) : E ≃ₘ[ℝ] E :=
  let e := chart S.stationary S.moving S.disk i
  (e.symm.trans S.moving.monodromy).trans e

/-- Both moving clocks yield the true endpoint identifications of the complete pair map. -/
theorem moving_seam (q : Fin 4 → Time) (i : Fin 4) (hi : 1 < i.val) (b : Bool) (p : E × E) :
    F.rawSystem.pair (Function.update q i (b,1)) p =
      F.rawSystem.pair (Function.update q i (b,0)) (Prod.map (deck S i) (deck S i) p) := by
  apply F.rawSystem.seam q i (b,0) (b,1) (deck S i) (deck S i).injective
  · intro x y
    let e := chart S.stationary S.moving S.disk i
    let w := (F.flags i).controls ((placed S i).read x) ((placed S i).read y)
    change e ((localKernel S i).motion w (b,0) (e.symm x)) = x
    simp only [localKernel,not_le_of_gt hi,ite_false]
    change e (S.moving.path (w.1,w.2,0) (e.symm x)) = x
    rw [S.moving.path_start,e.apply_symm_apply]
  · intro x y
    let e := chart S.stationary S.moving S.disk i
    let w := (F.flags i).controls ((placed S i).read x) ((placed S i).read y)
    change e ((localKernel S i).motion w (b,1) (e.symm x)) = e (S.moving.monodromy (e.symm x))
    simp only [localKernel,not_le_of_gt hi,ite_false]
    exact congrArg e (S.moving.path_finish w.1 w.2 (e.symm x))

private theorem color_of (l : Leaf) : ∃ c, incidence (owner l) c = l := by
  rcases l with ⟨b,e⟩
  cases b <;> fin_cases e <;> first | exact ⟨.mark,rfl⟩ | exact ⟨.peg,rfl⟩ | exact ⟨.tunnel,rfl⟩

theorem placed_edge {l : Leaf} {x y : E} (q : Fin 4 → Time)
    (hx : x ∈ S.disk.room (owner l)) (hy : y ∈ S.disk.room (owner (other l))) :
    (S.disk.chart (owner l)).symm (F.rawSystem.point q x y) ∈
      enlarged l (PhysicalSurgerySystem.radius S.stationary S.moving) (radii S.stationary S.moving) := by
  obtain ⟨c,hc⟩ := color_of l
  have ha : x ∈ (placed S (owner l)).body := (body_eq S _).symm ▸ hx
  have hb : y ∈ neighbor S (owner l) c := by simpa only [neighbor,opposite,hc] using hy
  have h := (placed S (owner l)).across (F.flags (owner l)) (F.saturated (owner l) c) (q (owner l)) ha hb
  rw [enlarged_eq,hc] at h
  obtain ⟨z,hz,ez⟩ := h
  rw [F.rawSystem.one_room q (owner l) (show x ∈ F.rawSystem.room (owner l) from ha)]
  change (S.disk.chart (owner l)).symm ((placed S (owner l)).point (F.flags (owner l)) (q (owner l)) x y) ∈ _
  rw [← ez,Diffeomorph.symm_apply_apply]
  exact hz

/-- Every labelled input pair, for all four parameters, maps into the
open domain of its own physical chord-to-meridian primitive. -/
theorem pair_valid (e : Fin 6) (q : Fin 4 → Time) {x y : E}
    (hx : x ∈ S.disk.room (owner (true,e))) (hy : y ∈ S.disk.room (owner (false,e))) :
    F.rawSystem.pair q (x,y) ∈ S.disk.valid e :=
  S.disk.enlarged_valid (positive S.stationary S.moving) e
    (F.placed_edge (l := (true,e)) q hx hy) (F.placed_edge (l := (false,e)) q hy hx)

end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
