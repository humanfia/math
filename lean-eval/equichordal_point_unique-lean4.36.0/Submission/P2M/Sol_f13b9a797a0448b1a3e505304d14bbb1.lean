import Submission.P2M.Context_b52f44449c664427bb9e9c0b01225a0a
import Submission.Definitions.Def_Geometry_Equichordal_Radial
                                                  

open LeanEval.Geometry.Equichordal Metric Set Topology
open Geometry.Equichordal

theorem _root_.P2M_Sol_f13b9a797a0448b1a3e505304d14bbb1.solution {K : Set Plane} {P : Plane} {L s : ℝ}
    (hP : HasChordLength K P L) (hs : 0 < s)
    (m : Plane) (rot : Plane ≃ₗᵢ[ℝ] Plane) :
    HasChordLength ((fun X => s • rot (X - m)) '' K)
      (s • rot (P - m)) (s * L) := by
  let T : Plane ≃ₜ Plane :=
    (Homeomorph.subRight m).trans
      (rot.toHomeomorph.trans (Homeomorph.smulOfNeZero s hs.ne'))
  let K' : Set Plane := T '' K
  change HasChordLength K' (T P) (s * L)
  have hTline : ∀ (X z : Plane) (t : ℝ),
      T (X + t • z) = T X + (s * t) • rot z := by
    intro X z t
    change s • rot (X + t • z - m) =
      s • rot (X - m) + (s * t) • rot z
    rw [show X + t • z - m = (X - m) + t • z by module,
      map_add, map_smul]
    exact (by module)
  have hTcombo : ∀ (X Y : Plane) (c e : ℝ), c + e = 1 →
      T (c • X + e • Y) = c • T X + e • T Y := by
    intro X Y c e hce
    change s • rot (c • X + e • Y - m) =
      c • (s • rot (X - m)) + e • (s • rot (Y - m))
    have harg : c • X + e • Y - m =
        c • (X - m) + e • (Y - m) := by
      calc
        c • X + e • Y - m =
            c • X + e • Y - (c + e) • m := by rw [hce, one_smul]
        _ = c • (X - m) + e • (Y - m) := by module
    calc
      s • rot (c • X + e • Y - m) =
          s • rot (c • (X - m) + e • (Y - m)) := by rw [harg]
      _ = s • (c • rot (X - m) + e • rot (Y - m)) := by
        rw [rot.map_add, rot.map_smul, rot.map_smul]
      _ = c • (s • rot (X - m)) + e • (s • rot (Y - m)) := by
        exact (by module)
  have hTdist : ∀ X Y : Plane, dist (T X) (T Y) = s * dist X Y := by
    intro X Y
    rw [dist_eq_norm, dist_eq_norm]
    change ‖s • rot (X - m) - s • rot (Y - m)‖ = s * ‖X - Y‖
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      ← map_sub, rot.norm_map]
    congr 2
    exact (by module)
  have hTinterior : ∀ {X : Plane}, X ∈ interior K → T X ∈ interior K' := by
    intro X hX
    rw [← T.image_interior K]
    exact mem_image_of_mem T hX
  have hTfrontier : T '' frontier K = frontier K' := by
    exact T.image_frontier K
  have transportChord : ∀ (X : Plane), HasChordLength K X L →
      HasChordLength K' (T X) (s * L) := by
    intro X hX
    refine ⟨hTinterior hX.1, mul_pos hs hX.2.1, ?_⟩
    intro w hw
    let z : Plane := rot.symm w
    have hz : z ∈ sphere (0 : Plane) 1 := by
      rw [mem_sphere_zero_iff_norm]
      dsimp [z]
      rw [rot.symm.norm_map]
      simpa only [mem_sphere_zero_iff_norm] using hw
    obtain ⟨A, B, hA, hB, hfrontA, hfrontB, hsegment, hlength⟩ :=
      hX.2.2 z hz
    have hrotZ : rot z = w := by
      exact rot.apply_symm_apply w
    have hmapA : T (X + A • z) = T X + (s * A) • w := by
      rw [hTline, hrotZ]
    have hmapB : T (X - B • z) = T X - (s * B) • w := by
      calc
        T (X - B • z) = T (X + (-B) • z) := by congr 1; module
        _ = T X + (s * (-B)) • rot z := hTline X z (-B)
        _ = T X - (s * B) • w := by rw [hrotZ]; module
    have hfrontA' : T X + (s * A) • w ∈ frontier K' := by
      rw [← hmapA, ← hTfrontier]
      exact mem_image_of_mem T hfrontA
    have hfrontB' : T X - (s * B) • w ∈ frontier K' := by
      rw [← hmapB, ← hTfrontier]
      exact mem_image_of_mem T hfrontB
    refine ⟨s * A, s * B, mul_pos hs hA, mul_pos hs hB,
      hfrontA', hfrontB', ?_, ?_⟩
    · rintro W ⟨c, e, hc, he, hce, rfl⟩
      let W₀ : Plane := c • (X - B • z) + e • (X + A • z)
      have hW₀segment : W₀ ∈
          openSegment ℝ (X - B • z) (X + A • z) := by
        exact ⟨c, e, hc, he, hce, rfl⟩
      have hW₀interior := hsegment hW₀segment
      rw [← T.image_interior K]
      refine ⟨W₀, hW₀interior, ?_⟩
      rw [hTcombo _ _ c e hce, hmapB, hmapA]
    · rw [← hmapA, ← hmapB, hTdist, hlength]
  exact transportChord P hP

