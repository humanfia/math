import Mathlib.Topology.Homotopy.Lifting
import LeanPool.WhiteheadTheorem.HomotopyGroup.InducedMaps
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Algebra

/-!
# Homotopy groups of covering spaces

The proofs use the lifting theorem for arbitrary covering maps. No separation,
local connectedness, or CW hypothesis is required on either space. A cubical map
is lifted by lifting its contraction to the zero vertex. In dimension at least
two the boundary is path connected, so a lift is constant on the entire boundary.
-/

namespace Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison

open scoped unitInterval Topology

universe u

/-- A coordinate face of the unit cube is path connected. -/
theorem isPathConnected_cube_face {N : Type*} [DecidableEq N] (i : N) (c : I) :
    IsPathConnected {z : N → I | z i = c} := by
  let : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have h : Continuous (fun z : N → I => Function.update z i c) :=
    continuous_id.update i continuous_const
  have hr : Set.range (fun z : N → I => Function.update z i c) =
      {z : N → I | z i = c} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      simp
    · intro hz
      refine ⟨z, ?_⟩
      rw [← hz]
      exact Function.update_eq_self i z
  rw [← hr]
  exact isPathConnected_range h

/-- The boundary of a cube with at least two coordinates is path connected. -/
theorem isPathConnected_cube_boundary {N : Type*} [DecidableEq N] [Nontrivial N] :
    IsPathConnected (Cube.boundary N) := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty N)
  have hz : (0 : N → I) ∈ Cube.boundary N := ⟨i₀, Or.inl rfl⟩
  refine ⟨0, hz, fun {z} hz => ?_⟩
  obtain ⟨i, hi⟩ := hz
  have face_subset (j : N) (c : I) (hc : c = 0 ∨ c = 1) :
      {v : N → I | v j = c} ⊆ Cube.boundary N := by
    intro v hv
    exact ⟨j, hc.imp (hv.trans ·) (hv.trans ·)⟩
  rcases hi with hi | hi
  · exact ((isPathConnected_cube_face i 0).joinedIn 0 rfl z hi).mono
      (face_subset i 0 (Or.inl rfl))
  · obtain ⟨j, hji⟩ := exists_ne i
    let v : N → I := Function.update 0 i 1
    have hvj : v j = 0 := by simp [v, hji]
    have hvi : v i = 1 := by simp [v]
    exact (((isPathConnected_cube_face j 0).joinedIn 0 rfl v hvj).mono
      (face_subset j 0 (Or.inl rfl))).trans
      (((isPathConnected_cube_face i 1).joinedIn v hvi z hi).mono
        (face_subset i 1 (Or.inr rfl)))

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]

/-- A covering map is injective on every positive homotopy group. -/
theorem covering_pi_injective (p : C(E, X)) (hp : IsCoveringMap p) (n : ℕ) (e : E) :
    Function.Injective (HomotopyGroup.inducedMap (n + 1) e p) := by
  intro a b hab
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      apply Quotient.sound
      apply (hp.homotopicRel_iff_comp (S := Cube.boundary (Fin (n + 1))) ?_).mpr
      · exact Quotient.exact hab
      · refine ⟨0, ⟨0, Or.inl rfl⟩, ?_⟩
        exact (a.property _ ⟨0, Or.inl rfl⟩).trans
          (b.property _ ⟨0, Or.inl rfl⟩).symm

/-- Lift any map of a cube by contracting the cube to its zero vertex. -/
noncomputable def liftCube (p : C(E, X)) (hp : IsCoveringMap p) (n : ℕ)
    (a : C(Fin n → I, X)) (e : E) (he : p e = a 0) : C(Fin n → I, E) := by
  let H : C(I × (Fin n → I), X) :=
    ⟨fun z => a (fun i => z.1 * z.2 i), by fun_prop⟩
  have h₀ (z : Fin n → I) : H (0, z) = p e := by
    have h : (fun i : Fin n => (0 : I) * z i) = (0 : Fin n → I) := by
      ext i
      simp
    exact (congrArg a h).trans he.symm
  exact (hp.liftHomotopy H (ContinuousMap.const _ e) h₀).comp
    ⟨fun z => (1, z), by fun_prop⟩

/-- The cube lift projects to the original map. -/
theorem liftCube_lifts (p : C(E, X)) (hp : IsCoveringMap p) (n : ℕ)
    (a : C(Fin n → I, X)) (e : E) (he : p e = a 0) (z : Fin n → I) :
    p (liftCube p hp n a e he z) = a z := by
  unfold liftCube
  have h₀ (w : Fin n → I) : a (fun i => (0 : I) * w i) = p e := by
    have h : (fun i : Fin n => (0 : I) * w i) = (0 : Fin n → I) := by
      ext i
      simp
    exact (congrArg a h).trans he.symm
  have h := congrFun (hp.liftHomotopy_lifts
    (⟨fun w : I × (Fin n → I) => a (fun i => w.1 * w.2 i), by fun_prop⟩)
    (ContinuousMap.const _ e) h₀) (1, z)
  simpa only [Function.comp_apply, ContinuousMap.coe_comp, ContinuousMap.coe_mk, one_mul] using h

/-- The cube lift takes the zero vertex to the prescribed point. -/
theorem liftCube_zero (p : C(E, X)) (hp : IsCoveringMap p) (n : ℕ)
    (a : C(Fin n → I, X)) (e : E) (he : p e = a 0) :
    liftCube p hp n a e he 0 = e := by
  let H : C(I × (Fin n → I), X) :=
    ⟨fun z => a (fun i => z.1 * z.2 i), by fun_prop⟩
  have h₀ (z : Fin n → I) : H (0, z) = p e := by
    have h : (fun i : Fin n => (0 : I) * z i) = (0 : Fin n → I) := by
      ext i
      simp
    exact (congrArg a h).trans he.symm
  let L := hp.liftHomotopy H (ContinuousMap.const _ e) h₀
  have hc : Continuous (fun t : I => L (t, 0)) := by fun_prop
  have hconst : ∀ t s : I, p (L (t, 0)) = p (L (s, 0)) := by
    intro t s
    have ht := congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) h₀) (t, 0)
    have hs := congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) h₀) (s, 0)
    simpa [L, H, Function.comp_apply] using
      (show p (L (t, 0)) = a (fun _ => 0) from by simpa [L, H] using ht).trans
      (show p (L (s, 0)) = a (fun _ => 0) from by simpa [L, H] using hs).symm
  exact (hp.const_of_comp hc hconst 1 0).trans
    (hp.liftHomotopy_zero H (ContinuousMap.const _ e) h₀ 0)

/-- A covering map is surjective on homotopy groups in degrees at least two. -/
theorem covering_pi_surjective (p : C(E, X)) (hp : IsCoveringMap p) (n : ℕ) (e : E) :
    Function.Surjective (HomotopyGroup.inducedMap (n + 2) e p) := by
  intro a
  induction a using Quotient.inductionOn with
  | h a =>
    have hzero : (0 : Fin (n + 2) → I) ∈ Cube.boundary (Fin (n + 2)) :=
      ⟨0, Or.inl rfl⟩
    have he : p e = a.val 0 := (a.property 0 hzero).symm
    let L := liftCube p hp (n + 2) a.val e he
    have hboundary (z : Fin (n + 2) → I) (hz : z ∈ Cube.boundary (Fin (n + 2))) :
        L z = e := by
      have hconst : ∀ z ∈ Cube.boundary (Fin (n + 2)),
          ∀ w ∈ Cube.boundary (Fin (n + 2)), p (L z) = p (L w) := by
        intro z hz w hw
        exact ((liftCube_lifts p hp (n + 2) a.val e he z).trans (a.property z hz)).trans
          ((liftCube_lifts p hp (n + 2) a.val e he w).trans (a.property w hw)).symm
      exact (hp.constOn_of_comp (isPathConnected_cube_boundary (N := Fin (n + 2))).isConnected.isPreconnected
        L.continuous.continuousOn hconst hz hzero).trans
        (liftCube_zero p hp (n + 2) a.val e he)
    let b : GenLoop (Fin (n + 2)) E e := ⟨L, hboundary⟩
    refine ⟨⟦b⟧, ?_⟩
    have hab : GenLoop.inducedMap (n + 2) e p b = a := by
      ext z
      exact liftCube_lifts p hp (n + 2) a.val e he z
    exact congrArg Quotient.mk'' hab

end Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison
