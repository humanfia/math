import Submission.Obl.Disk__framingKernelFromSixthHomotopy.Cube
import Submission.Obl.Disk__framingKernelFromSixthHomotopy.Lift

namespace Submission.Obl.Disk__framingKernelFromSixthHomotopy

open scoped unitInterval Topology
open Submission.Lib.FramedDisk

noncomputable section

local notation "K" => (Submission.Lib.FixedDisk.ball 4 : Type)
local notation "b" => basepoint 4
local notation "c" => forget 4 (basepoint 4)
local notation "G" => GenLoop FrameAxes (Frame 4) (standard 4)

variable (e : (FrameAxes → I) ≃ₜ I × K)
variable (he : ∀ u, u ∈ Cube.boundary FrameAxes ↔
    (e u).1 = 0 ∨ (e u).1 = 1 ∨ ‖(e u).2.val‖ = 1)

/-- A relative five-cube of frames defines a framing of the identity disk. -/
def verticalMap : C(G, Space 4) := by
  have face (z : I × K) (hz : z.1 = 0 ∨ z.1 = 1 ∨ ‖z.2.val‖ = 1) :
      e.symm z ∈ Cube.boundary FrameAxes := (he _).mpr (by simpa using hz)
  refine ⟨fun a ↦ ⟨(c, a.val.comp (ContinuousMap.ofClass e.symm)), ?_⟩, ?_⟩
  · refine ⟨fun x ↦ a.property _ (face (0, x) (.inl rfl)), fun x ↦ ?_,
      fun u x hx ↦ a.property _ (face (u, x) (.inr (.inr hx)))⟩
    change (a (e.symm (1, x))).val = _
    rw [GenLoop.boundary a _ (face (1, x) (.inr (.inl rfl)))]
    exact (basepoint 4).property.2.1 x
  · exact (continuous_const.prodMk ((ContinuousMap.ofClass e.symm).continuous_precomp.comp
      continuous_subtype_val)).subtype_mk _

/-- Every loop with constant projection comes from a loop of relative five-cubes. -/
theorem vertical_path (p : Path b b) (hp : ∀ t, forget 4 (p t) = c) :
    ∃ q : Path (GenLoop.const : G) GenLoop.const, q.map (verticalMap e he).continuous = p := by
  have last (t : I) (x : K) : (p t).val.2 (1, x) = standard 4 := by
    apply Subtype.ext
    refine ((p t).property.2.1 x).trans ?_
    change (derivativeFrame (forget 4 (p t)) x.val).val = _
    rw [hp, derivativeFrame_basepoint]
  let pull : C(I, G) := by
    refine ⟨fun t ↦ ⟨(p t).val.2.comp (ContinuousMap.ofClass e), ?_⟩, ?_⟩
    · intro u hu
      change (p t).val.2 (e u) = _
      rcases (he u).mp hu with h | h | h
      · rw [show e u = (_, (e u).2) from Prod.ext h rfl]
        apply (p t).property.1
      · rw [show e u = (_, (e u).2) from Prod.ext h rfl]
        apply last
      · exact (p t).property.2.2 _ _ h
    · exact ((ContinuousMap.ofClass e).continuous_precomp.comp
        p.continuous.subtype_val.snd).subtype_mk _
  have end_eq (t : I) (ht : p t = b) : pull t = GenLoop.const := by
    apply GenLoop.ext
    intro u
    change (p t).val.2 (e u) = standard 4
    rw [ht]
    rfl
  let q : Path (GenLoop.const : G) GenLoop.const :=
    ⟨pull, end_eq 0 p.source, end_eq 1 p.target⟩
  refine ⟨q, Path.ext (funext fun t ↦ Subtype.ext (Prod.ext (hp t).symm ?_))⟩
  ext1 z
  change (p t).val.2 (e (e.symm z)) = _
  rw [e.apply_symm_apply]
  rfl

end

end Submission.Obl.Disk__framingKernelFromSixthHomotopy
