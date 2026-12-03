import Submission.Obl.hs304_sphere_telescope_lower_connectivity.SphereGroups

/-!
# Detecting contraction of sphere maps by their cubical classes
-/

namespace Submission.Obl.hs304_odd_sphere_telescope_groups

open scoped unitInterval Topology

open Submission.Lib.HS304LocalInterfaces
open Submission.Obl.hs304_sphere_telescope_lower_connectivity

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A based cubical representative of a map from the Euclidean sphere. -/
noncomputable def sphereMapGenLoop {m : ℕ} (h : C(Sphere m, X)) :
    GenLoop (Fin m) X (h (cubeSpherePoint m)) :=
  ⟨h.comp (cubeSphereQuotient m), fun z hz =>
    congrArg h (cubeSphereQuotient_boundary m z hz)⟩

theorem genLoopSphereMap_sphereMapGenLoop {n : ℕ} (hn : 0 < n)
    (h : C(Sphere n, X)) : genLoopSphereMap hn (sphereMapGenLoop h) = h := by
  ext z
  obtain ⟨w, rfl⟩ := cubeSphereQuotient_surjective hn z
  exact ContinuousMap.congr_fun (genLoopSphereMap_comp hn (sphereMapGenLoop h)) w

/-- A nullhomotopy relative to the cube boundary descends to a free sphere
nullhomotopy. This direction needs no condition on the target. -/
theorem sphereMap_nullhomotopic_of_genLoop_homotopic_const {m : ℕ}
    (hm : 0 < m) (h : C(Sphere m, X))
    (hp : GenLoop.Homotopic (sphereMapGenLoop h) GenLoop.const) : h.Nullhomotopic := by
  obtain ⟨H⟩ := hp
  let q : C(I × (Fin m → I), I × Sphere m) :=
    (ContinuousMap.id I).prodMap (cubeSphereQuotient m)
  have hqsurj : Function.Surjective q := by
    rintro ⟨t, z⟩
    obtain ⟨w, hw⟩ := cubeSphereQuotient_surjective hm z
    exact ⟨(t, w), Prod.ext rfl hw⟩
  have hq : Topology.IsQuotientMap q := .of_surjective_continuous hqsurj q.continuous
  have hfib : ∀ a b, q a = q b → H a = H b := by
    rintro ⟨s, z⟩ ⟨t, w⟩ hab
    have hst : s = t := congrArg Prod.fst hab
    subst t
    have hzw : cubeSphereQuotient m z = cubeSphereQuotient m w := congrArg Prod.snd hab
    rcases (cubeSphereQuotient_eq_iff m z w).mp hzw with rfl | ⟨hz, hw⟩
    · rfl
    · exact ((H.eq_fst s hz).trans ((sphereMapGenLoop h).property z hz)).trans
        ((H.eq_fst s hw).trans ((sphereMapGenLoop h).property w hw)).symm
  let G := hq.lift H.toHomotopy.toContinuousMap hfib
  have hG (t : I) (z : Fin m → I) : G (t, cubeSphereQuotient m z) = H (t, z) :=
    ContinuousMap.congr_fun (hq.lift_comp H.toHomotopy.toContinuousMap hfib) (t, z)
  refine ⟨h (cubeSpherePoint m), ⟨{
    toContinuousMap := G
    map_zero_left := ?_
    map_one_left := ?_
  }⟩⟩
  · intro z
    obtain ⟨w, rfl⟩ := cubeSphereQuotient_surjective hm z
    exact (hG 0 w).trans (H.apply_zero w)
  · intro z
    obtain ⟨w, rfl⟩ := cubeSphereQuotient_surjective hm z
    exact (hG 1 w).trans (H.apply_one w)

theorem sphereMap_nullhomotopic_iff_genLoop_homotopic_const {m : ℕ}
    (hm : 0 < m) (h : C(Sphere m, X)) :
    h.Nullhomotopic ↔ GenLoop.Homotopic (sphereMapGenLoop h) GenLoop.const := by
  constructor
  · intro hh
    obtain ⟨H⟩ := sphereMap_homotopicRel_const_of_nullhomotopic h (cubeSpherePoint m) hh
    refine ⟨{
      toContinuousMap := H.toHomotopy.toContinuousMap.comp
        ((ContinuousMap.id I).prodMap (cubeSphereQuotient m))
      map_zero_left := fun z => H.apply_zero _
      map_one_left := fun z => H.apply_one _
      prop' := ?_
    }⟩
    intro t z hz
    change H (t, cubeSphereQuotient m z) = h (cubeSphereQuotient m z)
    rw [cubeSphereQuotient_boundary m z hz]
    exact H.eq_fst t (Set.mem_singleton _)
  · exact sphereMap_nullhomotopic_of_genLoop_homotopic_const hm h

/-- Triviality of the associated literal Mathlib homotopy class detects a free
nullhomotopy of the original sphere map. -/
theorem sphereMap_nullhomotopic_of_class_eq_const {m : ℕ} (hm : 0 < m)
    (h : C(Sphere m, X))
    (hp : (⟦sphereMapGenLoop h⟧ : HomotopyGroup.Pi m X (h (cubeSpherePoint m))) =
      ⟦GenLoop.const⟧) : h.Nullhomotopic :=
  sphereMap_nullhomotopic_of_genLoop_homotopic_const hm h (Quotient.exact hp)

end Submission.Obl.hs304_odd_sphere_telescope_groups
