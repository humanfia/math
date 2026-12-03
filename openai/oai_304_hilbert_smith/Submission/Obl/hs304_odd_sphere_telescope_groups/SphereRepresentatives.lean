import Submission.Obl.hs304_odd_sphere_telescope_groups.CubeExtension
import Submission.Obl.hs304_odd_sphere_telescope_groups.SphereMapCriterion

/-!
# Based representatives of free sphere maps

The cube boundary has the homotopy extension property. Moving its constant
value along a path gives a based representative at any chosen base point.
-/

namespace Submission.Obl.hs304_odd_sphere_telescope_groups

open scoped unitInterval Topology
open Submission.Lib.HS304LocalInterfaces
open Submission.Obl.hs304_sphere_telescope_lower_connectivity

universe u
variable {X : Type u} [TopologicalSpace X]

noncomputable section

/-- A cube homotopy constant on each boundary slice descends to the sphere. -/
theorem sphere_homotopy_of_cube_homotopy {n : ℕ} (hn : 0 < n)
    {x y : X} (p : GenLoop (Fin n) X x) (q : GenLoop (Fin n) X y)
    (H : C(I × (Fin n → I), X))
    (h₀ : ∀ z, H (0, z) = p z) (h₁ : ∀ z, H (1, z) = q z)
    (hb : ∀ (t : I) (z w : Cube.boundary (Fin n)), H (t, z.val) = H (t, w.val)) :
    (genLoopSphereMap hn p).Homotopic (genLoopSphereMap hn q) := by
  let Q : C(I × (Fin n → I), I × Sphere n) :=
    (ContinuousMap.id I).prodMap (cubeSphereQuotient n)
  have hQsurj : Function.Surjective Q := by
    rintro ⟨t, z⟩
    obtain ⟨w, hw⟩ := cubeSphereQuotient_surjective hn z
    exact ⟨(t, w), Prod.ext rfl hw⟩
  have hQ : Topology.IsQuotientMap Q := .of_surjective_continuous hQsurj Q.continuous
  have hfib : ∀ a b, Q a = Q b → H a = H b := by
    rintro ⟨s, z⟩ ⟨t, w⟩ hab
    have hst : s = t := congrArg Prod.fst hab
    subst t
    have hzw := congrArg Prod.snd hab
    rcases (cubeSphereQuotient_eq_iff n z w).mp hzw with rfl | ⟨hz, hw⟩
    · rfl
    · exact hb s ⟨z, hz⟩ ⟨w, hw⟩
  let G := hQ.lift H hfib
  have hG (t : I) (z : Fin n → I) : G (t, cubeSphereQuotient n z) = H (t, z) :=
    ContinuousMap.congr_fun (hQ.lift_comp H hfib) (t, z)
  refine ⟨{ toContinuousMap := G, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro z
    obtain ⟨w, rfl⟩ := cubeSphereQuotient_surjective hn z
    exact (hG 0 w).trans ((h₀ w).trans
      (ContinuousMap.congr_fun (genLoopSphereMap_comp hn p) w).symm)
  · intro z
    obtain ⟨w, rfl⟩ := cubeSphereQuotient_surjective hn z
    exact (hG 1 w).trans ((h₁ w).trans
      (ContinuousMap.congr_fun (genLoopSphereMap_comp hn q) w).symm)

/-- Every free sphere map has a based representative at any point in a
path-connected target. -/
theorem exists_based_sphere_representative [PathConnectedSpace X]
    {n : ℕ} (hn : 0 < n) (h : C(Sphere n, X)) (x : X) :
    ∃ p : GenLoop (Fin n) X x, h.Homotopic (genLoopSphereMap hn p) := by
  let p := sphereMapGenLoop h
  let γ := PathConnectedSpace.somePath (h (cubeSpherePoint n)) x
  let B : C(I × Cube.boundary (Fin n), X) :=
    ⟨fun z => γ z.1, γ.continuous.comp continuous_fst⟩
  have hB₀ : ∀ z : Cube.boundary (Fin n), B (0, z) = p z.val := by
    intro z
    change γ 0 = p z.val
    exact γ.source.trans (p.property z.val z.property).symm
  obtain ⟨H, h₀, hside⟩ := cube_boundary_homotopy_extension n p.val B hB₀
  let q : GenLoop (Fin n) X x :=
    ⟨H.comp (ContinuousMap.prodMk (ContinuousMap.const _ 1) (ContinuousMap.id _)), by
      intro z hz
      change H (1, z) = x
      rw [hside 1 ⟨z, hz⟩]
      exact γ.target⟩
  refine ⟨q, ?_⟩
  rw [← genLoopSphereMap_sphereMapGenLoop hn h]
  apply sphere_homotopy_of_cube_homotopy hn p q H h₀ (fun _ => rfl)
  intro t z w
  rw [hside t z, hside t w]
  rfl

end

end Submission.Obl.hs304_odd_sphere_telescope_groups
