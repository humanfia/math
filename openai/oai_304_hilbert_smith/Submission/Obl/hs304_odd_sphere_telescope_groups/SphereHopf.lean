import Submission.Obl.hs304_odd_sphere_telescope_groups.SphereKilling
import Submission.Obl.hs304_odd_sphere_telescope_groups.SphereRepresentatives

/-!
# Hopf classification of free sphere self-maps by integral degree
-/

namespace Submission.Obl.hs304_odd_sphere_telescope_groups

open Submission.Lib.HS304LocalInterfaces
open Submission.Seed.HSPort.hs_newman
open Submission.Obl.hs304_sphere_telescope_lower_connectivity

theorem sphere_maps_homotopic_of_degree_eq {l : ℕ}
    (e : HomologyCoordinate (Sphere (l + 2)) (l + 2))
    (g h : C(Sphere (l + 2), Sphere (l + 2)))
    (hdeg : homologicalDegree e e g = homologicalDegree e e h) : g.Homotopic h := by
  let : PathConnectedSpace (Sphere (l + 2)) := spherePathConnectedSpace (l + 2) (by omega)
  obtain ⟨p, hp⟩ := exists_based_sphere_representative (by omega) g (cubeSpherePoint (l + 2))
  obtain ⟨q, hq⟩ := exists_based_sphere_representative (by omega) h (cubeSpherePoint (l + 2))
  have hpq : homologicalDegree e e (genLoopSphereMap (by omega) p) =
      homologicalDegree e e (genLoopSphereMap (by omega) q) :=
    (homologicalDegree_homotopic e e hp).symm.trans
      (hdeg.trans (homologicalDegree_homotopic e e hq))
  have hclass : loopClass p = loopClass q := loopDegree_injective e _ hpq
  exact hp.trans ((genLoopSphereMap_homotopic (by omega) (Quotient.exact hclass)).trans hq.symm)

theorem sphere_maps_homotopic_iff_degree_eq {l : ℕ}
    (e : HomologyCoordinate (Sphere (l + 2)) (l + 2))
    (g h : C(Sphere (l + 2), Sphere (l + 2))) :
    g.Homotopic h ↔ homologicalDegree e e g = homologicalDegree e e h :=
  ⟨homologicalDegree_homotopic e e, sphere_maps_homotopic_of_degree_eq e g h⟩

end Submission.Obl.hs304_odd_sphere_telescope_groups
