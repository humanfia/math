import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.HomotopyFiber
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.LoopAdjunction

/-!
Original work from o029, session x0165, commits 8e0acde and dc89936.
The allowed pinned-source adaptation in BasepointPath retains its own attribution.

# Homotopy-group consequences for connected covers

These results apply the proved homotopy-fiber exactness to adjacent degrees.
They are useful when the target is an Eilenberg--Mac Lane space; no such
space or its homology is assumed to have been constructed here.
-/

namespace Submission.Obl.hs304_postnikov_mapping_fiber_homotopy

open scoped Topology unitInterval
open Submission.Lib.HS304HomotopyMaps

universe u

namespace HomotopyFiber

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Naturality of the cubical loop adjunction with respect to a based map. -/
theorem piEquiv_loopMap (f : C(X, Y)) (x : X) (n : ℕ)
    (a : HomotopyGroup.Pi n (Path x x) (Path.refl x)) :
    LoopAdjunction.piEquiv n (HomotopyGroup.inducedMap n (Path.refl x) (loopMap f x) a) =
      HomotopyGroup.inducedMap (n + 1) x f (LoopAdjunction.piEquiv n a) := by
  induction a using Quotient.inductionOn with
  | h p => rfl

/-- Surjectivity in degree `n+1` is surjectivity in degree `n` on loop spaces. -/
theorem loopMap_pi_surjective (f : C(X, Y)) (x : X) (n : ℕ)
    (h : Function.Surjective (HomotopyGroup.inducedMap (n + 1) x f)) :
    Function.Surjective (HomotopyGroup.inducedMap n (Path.refl x) (loopMap f x)) := by
  intro c
  obtain ⟨a, ha⟩ := h (LoopAdjunction.piEquiv n c)
  refine ⟨(LoopAdjunction.piEquiv n).symm a, (LoopAdjunction.piEquiv n).injective ?_⟩
  rw [piEquiv_loopMap, Equiv.apply_symm_apply, ha]

/-- Vanishing of the target group makes the fiber projection surjective. -/
theorem projection_pi_surjective (f : C(X, Y)) (x : X) (n : ℕ)
    [Subsingleton (HomotopyGroup.Pi n Y (f x))] :
    Function.Surjective (HomotopyGroup.inducedMap n (basepoint f x) (projection f (f x))) := by
  intro a
  exact (image_projection_iff f x n a).mpr (Subsingleton.elim _ _)

/-- Vanishing in the next target degree makes the positive-degree fiber projection injective. -/
theorem projection_pi_injective (f : C(X, Y)) (x : X) (n : ℕ)
    [Subsingleton (HomotopyGroup.Pi (n + 2) Y (f x))] :
    Function.Injective (HomotopyGroup.inducedMap (n + 1) (basepoint f x)
      (projection f (f x))) := by
  let := LoopAdjunction.subsingleton_loop_pi (n + 1) (y := f x)
  apply (inducedMapHom n (basepoint f x) (projection f (f x))).ker_eq_bot_iff.mp
  rw [← range_inclusion]
  apply MonoidHom.range_eq_bot_iff.mpr
  ext c
  exact (congrArg (inducedMapHom n (Path.refl (f x)) (inclusion f x))
    (Subsingleton.elim c 1)).trans (map_one _)

/-- Two consecutive vanishing target groups make the fiber projection an isomorphism. -/
noncomputable def projectionPiMulEquiv (f : C(X, Y)) (x : X) (n : ℕ)
    [Subsingleton (HomotopyGroup.Pi (n + 1) Y (f x))]
    [Subsingleton (HomotopyGroup.Pi (n + 2) Y (f x))] :
    HomotopyGroup.Pi (n + 1) (Fiber f (f x)) (basepoint f x) ≃*
      HomotopyGroup.Pi (n + 1) X x :=
  MulEquiv.ofBijective (inducedMapHom n (basepoint f x) (projection f (f x)))
    ⟨projection_pi_injective f x n, projection_pi_surjective f x (n + 1)⟩

/-- An injective homotopy map has a vanishing fiber group when the next target group vanishes. -/
theorem subsingleton_pi_fiber_of_injective (f : C(X, Y)) (x : X) (n : ℕ)
    [Subsingleton (HomotopyGroup.Pi (n + 2) Y (f x))]
    (h : Function.Injective (HomotopyGroup.inducedMap (n + 1) x f)) :
    Subsingleton (HomotopyGroup.Pi (n + 1) (Fiber f (f x)) (basepoint f x)) := by
  let P := inducedMapHom n (basepoint f x) (projection f (f x))
  let F := inducedMapHom n x f
  have hP (b : HomotopyGroup.Pi (n + 1) (Fiber f (f x)) (basepoint f x)) : P b = 1 := by
    apply h
    exact ((image_projection_iff f x (n + 1) (P b)).mp ⟨b, rfl⟩).trans F.map_one.symm
  exact ⟨fun a b => projection_pi_injective f x n ((hP a).trans (hP b).symm)⟩

/-- Surjectivity in the next degree kills the fiber group over a vanishing domain group.
This also covers `π₀`, so it supplies path connectedness of connected covers. -/
theorem subsingleton_pi_fiber_of_surjective (f : C(X, Y)) (x : X) (n : ℕ)
    [Subsingleton (HomotopyGroup.Pi n X x)]
    (h : Function.Surjective (HomotopyGroup.inducedMap (n + 1) x f)) :
    Subsingleton (HomotopyGroup.Pi n (Fiber f (f x)) (basepoint f x)) := by
  have hloop := loopMap_pi_surjective f x n h
  have hb (b : HomotopyGroup.Pi n (Fiber f (f x)) (basepoint f x)) : b = default := by
    have hp : HomotopyGroup.inducedMap n (basepoint f x) (projection f (f x)) b = default :=
      @Subsingleton.elim (HomotopyGroup.Pi n X x) inferInstance _ _
    obtain ⟨c, hc⟩ := (image_inclusion_iff f x n b).mpr hp
    exact hc.symm.trans ((image_loopMap_iff f x n c).mp (hloop c))
  exact ⟨fun b c => (hb b).trans (hb c).symm⟩

/-- A homotopy fiber is path connected when the domain is path connected and the map
is surjective on the fundamental group at the chosen point. -/
theorem pathConnectedSpace_fiber (f : C(X, Y)) (x : X) [PathConnectedSpace X]
    (h : Function.Surjective (HomotopyGroup.inducedMap 1 x f)) :
    PathConnectedSpace (Fiber f (f x)) := by
  let : Nonempty (Fiber f (f x)) := ⟨basepoint f x⟩
  let : Subsingleton (HomotopyGroup.Pi 0 X x) :=
    (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)).injective.subsingleton
  let := subsingleton_pi_fiber_of_surjective f x 0 h
  apply pathConnectedSpace_iff_zerothHomotopy.mpr
  exact ⟨inferInstance, (HomotopyGroup.pi0EquivZerothHomotopy
    (X := Fiber f (f x)) (x := basepoint f x)).symm.injective.subsingleton⟩

/-- For a path-connected space it suffices to check `π₁` at a single basepoint. -/
theorem simplyConnectedSpace_of_pi1_subsingleton (Z : Type u) [TopologicalSpace Z]
    [PathConnectedSpace Z] (z : Z) [Subsingleton (HomotopyGroup.Pi 1 Z z)] :
    SimplyConnectedSpace Z := by
  let : Subsingleton (FundamentalGroup Z z) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := Z) (x := z)).symm.injective.subsingleton
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun a p => ?_⟩
  let : Subsingleton (FundamentalGroup Z a) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z a).symm.injective.subsingleton
  exact Quotient.exact (@Subsingleton.elim (FundamentalGroup Z a) inferInstance
    ⟦p⟧ ⟦Path.refl a⟧)

/-- A map between simply connected spaces which is surjective on `π₂` has a
simply connected homotopy fiber. -/
theorem simplyConnectedSpace_fiber (f : C(X, Y)) (x : X)
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (h : Function.Surjective (HomotopyGroup.inducedMap 2 x f)) :
    SimplyConnectedSpace (Fiber f (f x)) := by
  let : Subsingleton (HomotopyGroup.Pi 1 X x) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).injective.subsingleton
  let : Subsingleton (HomotopyGroup.Pi 1 Y (f x)) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := Y) (x := f x)).injective.subsingleton
  let := pathConnectedSpace_fiber f x (fun a => ⟨default, Subsingleton.elim _ _⟩)
  let := subsingleton_pi_fiber_of_surjective f x 1 h
  exact simplyConnectedSpace_of_pi1_subsingleton (Fiber f (f x)) (basepoint f x)

/-- Injectivity in one degree and surjectivity in the next kill that fiber group.
This form includes the degree-zero pointed-set case. -/
theorem subsingleton_pi_fiber_of_injective_surjective (f : C(X, Y)) (x : X) (n : ℕ)
    (hinj : Function.Injective (HomotopyGroup.inducedMap n x f))
    (hsurj : Function.Surjective (HomotopyGroup.inducedMap (n + 1) x f)) :
    Subsingleton (HomotopyGroup.Pi n (Fiber f (f x)) (basepoint f x)) := by
  have hloop := loopMap_pi_surjective f x n hsurj
  have hb (b : HomotopyGroup.Pi n (Fiber f (f x)) (basepoint f x)) : b = default := by
    have hp : HomotopyGroup.inducedMap n (basepoint f x) (projection f (f x)) b = default := by
      apply hinj
      exact ((image_projection_iff f x n _).mp ⟨b, rfl⟩).trans
        (HomotopyGroup.inducedMap'_default n (PointedTopCat.ofHom f x)).symm
    obtain ⟨c, hc⟩ := (image_inclusion_iff f x n b).mpr hp
    exact hc.symm.trans ((image_loopMap_iff f x n c).mp (hloop c))
  exact ⟨fun b c => (hb b).trans (hb c).symm⟩

/-- A map bijective on all homotopy groups has a weakly contractible homotopy fiber. -/
theorem subsingleton_pi_fiber_of_bijective (f : C(X, Y)) (x : X)
    (h : ∀ n : ℕ, Function.Bijective (HomotopyGroup.inducedMap n x f)) (n : ℕ) :
    Subsingleton (HomotopyGroup.Pi n (Fiber f (f x)) (basepoint f x)) :=
  subsingleton_pi_fiber_of_injective_surjective f x n (h n).injective (h (n + 1)).surjective

/-- Surjectivity in the next degree makes the fiber projection injective in positive degrees. -/
theorem projection_pi_injective_of_next_surjective (f : C(X, Y)) (x : X) (n : ℕ)
    (h : Function.Surjective (HomotopyGroup.inducedMap (n + 2) x f)) :
    Function.Injective (HomotopyGroup.inducedMap (n + 1) (basepoint f x)
      (projection f (f x))) := by
  apply (inducedMapHom n (basepoint f x) (projection f (f x))).ker_eq_bot_iff.mp
  rw [← range_inclusion]
  apply MonoidHom.range_eq_bot_iff.mpr
  ext c
  exact (image_loopMap_iff f x (n + 1) c).mp (loopMap_pi_surjective f x (n + 1) h c)

end HomotopyFiber

end Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
