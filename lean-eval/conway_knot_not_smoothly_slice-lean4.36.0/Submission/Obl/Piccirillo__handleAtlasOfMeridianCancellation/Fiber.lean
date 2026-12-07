import Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation.Comparison
import Submission.Lib.MeridianModels

namespace Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation

open Set Function LeanEval.KnotTheory
open Lib.KnotTrace Lib.MarkedHandles
open Lib.MeridianModels (outerTube fiberCarved Placement FiberCancellation)
open scoped ContDiff

theorem tubeImage_subset_outerTube (t : Tube) : tubeImage t ⊆ outerTube t := by
  apply image_mono
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  exact ⟨hu, (show radius v ≤ 3/2 from hv).trans (by norm_num)⟩

/-- Compose the change of drilled floor with the fill of the meridian fiber.
The resulting open cover uses both prescribed collars of the original carved floor. -/
noncomputable def chartsOfFiber {q : Bool → Tube} {u : Lib.KnotTrace.Plane}
    (P : Placement q u) (F : FiberCancellation (q false) u) : CancellationCharts q (q true) := by
  have matchDomains : P.coord.target = F.floorChart.source := P.target.trans F.floor_source.symm
  have forward : MapsTo P.coord P.coord.source F.floorChart.source :=
    fun x hx => matchDomains ▸ P.coord.map_source hx
  have backward : MapsTo F.floorChart.symm F.floorChart.target P.coord.target :=
    fun x hx => matchDomains.symm ▸ F.floorChart.map_target hx
  let e := P.coord.trans F.floorChart
  have src : e.source = P.coord.source := by
    rw [OpenPartialHomeomorph.trans_source, inter_eq_left]
    exact forward
  have tgt : e.target = F.floorChart.target := by
    rw [OpenPartialHomeomorph.trans_target, inter_eq_left]
    exact backward
  have maps : MapsTo P.coord carved (fiberCarved (q false) u) :=
    fun x hx => P.target ▸ P.coord.map_source (P.source ▸ hx)
  refine ⟨e, F.handleChart, src.trans P.source, F.handle_source, tgt ▸ F.cover, ⟨?_,?_⟩,
    ⟨F.handle_smooth,F.handle_smooth_inv⟩, ?_, ?_⟩
  · rw [src]
    exact F.floor_smooth.comp P.smooth forward
  · rw [tgt]
    exact P.smooth_inv.comp F.floor_smooth_inv backward
  · intro a ha p hp
    change F.floorChart (P.coord a) = F.handleChart p ↔ _
    rw [F.meet _ (maps ha) p hp]
    refine and_congr_right fun hpo => ?_
    have hc := attach_mem_carved (P.clear false) hpo
    calc
      P.coord a = attach (q false) p ↔ P.coord a = P.coord (attach (q false) p) := by
        rw [P.collar false p hpo]
      _ ↔ a = attach (q false) p :=
        P.coord.injOn.eq_iff (P.source ▸ ha) (P.source ▸ hc)
  · intro p hp
    have hc := maps (attach_mem_carved (P.clear true) hp)
    rw [P.collar true p hp] at hc
    change F.floorChart (P.coord (attach (q true) p)) = _
    rw [P.collar true p hp]
    exact F.outside _ hc (Set.disjoint_right.mp P.apart (attach_mem_image (q true) hp))

end Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation
