import Submission.Lib.KirbyMeridians.Meridian
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Geometry

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.KirbyMeridians

noncomputable section

theorem meridianRim_subset_hull (a b c : R3) :
    segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a ⊆ convexHull ℝ ({a,b,c} : Set R3) := by
  have mem (x : R3) (hx : x ∈ ({a,b,c} : Set R3)) := subset_convexHull ℝ _ hx
  have con := convex_convexHull ℝ ({a,b,c} : Set R3)
  exact union_subset (union_subset (con.segment_subset (mem _ (by simp)) (mem _ (by simp)))
    (con.segment_subset (mem _ (by simp)) (mem _ (by simp))))
    (con.segment_subset (mem _ (by simp)) (mem _ (by simp)))

private theorem positive_coordinates {a b c p : R3} (h : AffineIndependent ℝ ![a,b,c])
    (hp : p ∈ convexHull ℝ ({a,b,c} : Set R3))
    (off : p ∉ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t < 1 ∧
      p = a + s • (b-a) + t • (c-a) := by
  classical
  have ne (i j : Fin 3) (hij : i ≠ j) : ![a,b,c] i ≠ ![a,b,c] j :=
    fun eq => hij (h.injective eq)
  have hab : a ≠ b := ne 0 1 (by decide)
  have hac : a ≠ c := ne 0 2 (by decide)
  have hbc : b ≠ c := ne 1 2 (by decide)
  let S : Finset R3 := {a,b,c}
  obtain ⟨w,nn,hw,hp'⟩ := Finset.mem_convexHull'.mp (show p ∈ convexHull ℝ (S : Set R3) by
    simpa [S] using hp)
  have ha := nn a (by simp [S])
  have hb := nn b (by simp [S])
  have hc := nn c (by simp [S])
  simp [S,hab,hac,hbc] at hw hp'
  have apos : 0 < w a := ha.lt_of_ne (by
    intro he
    apply off
    exact Or.inl (Or.inr ⟨w b,w c,hb,hc,by linarith,by simpa [← he] using hp'⟩))
  have bpos : 0 < w b := hb.lt_of_ne (by
    intro he
    apply off
    exact Or.inr ⟨w c,w a,hc,ha,by linarith,by simpa [← he,add_comm] using hp'⟩)
  have cpos : 0 < w c := hc.lt_of_ne (by
    intro he
    apply off
    exact Or.inl (Or.inl ⟨w a,w b,ha,hb,by linarith,by simpa [← he] using hp'⟩))
  refine ⟨w b,w c,bpos,cpos,by linarith,?_⟩
  rw [← hp',show w a = 1 - w b - w c by linarith]
  module

/-- Affine coordinates centered at the piercing. The meridian triangle is the
standard coordinate triangle translated in the horizontal plane, and the crossing
edge is a vertical segment having the origin in its interior. -/
theorem meridian_affine_frame {r k g : Loop} (m : MeridianDisk r k g) :
    ∃ (F : (Fin 3 → ℝ) ≃ᵃ[ℝ] R3) (s t z : ℝ),
      0 < s ∧ 0 < t ∧ s+t < 1 ∧ z ∈ Ioo 0 1 ∧ F 0 = m.center ∧
      F ![-s,-t,0] = m.a ∧ F ![1-s,-t,0] = m.b ∧ F ![-s,1-t,0] = m.c ∧
      F ![0,0,-z] = m.u ∧ F ![0,0,1-z] = m.v := by
  let d₁ := m.b-m.a
  let d₂ := m.c-m.a
  let d₃ := m.v-m.u
  let G : (Fin 3 → ℝ) →ₗ[ℝ] R3 := (LinearMap.proj 0).smulRight d₁ +
    (LinearMap.proj 1).smulRight d₂ + (LinearMap.proj 2).smulRight d₃
  have formula (x : Fin 3 → ℝ) : G x = x 0 • d₁ + x 1 • d₂ + x 2 • d₃ := rfl
  obtain ⟨ha,hb,hc⟩ := Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.disk_vertices m.a m.b m.c
  have hb0 : m.height.linear d₁ = 0 := by
    change m.height.linear (m.b -ᵥ m.a) = 0
    rw [m.height.linear_apply_vsub,m.height_zero _ ha,m.height_zero _ hb]
    simp
  have hc0 : m.height.linear d₂ = 0 := by
    change m.height.linear (m.c -ᵥ m.a) = 0
    rw [m.height.linear_apply_vsub,m.height_zero _ ha,m.height_zero _ hc]
    simp
  have hv0 : m.height.linear d₃ ≠ 0 := by
    intro he
    change m.height.linear (m.v -ᵥ m.u) = 0 at he
    rw [m.height.linear_apply_vsub, vsub_eq_sub,sub_eq_zero] at he
    have hn := m.transverse
    rw [he] at hn
    nlinarith [sq_nonneg (m.height m.u)]
  have inj : Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    rw [formula] at hx
    have hz : x 2 = 0 := by
      have he := congrArg m.height.linear hx
      simpa [map_add,map_smul,hb0,hc0,hv0] using he
    rw [hz,zero_smul,add_zero] at hx
    let w : Fin 3 → ℝ := ![-(x 0+x 1), x 0, x 1]
    have lin : ∑ i : Fin 3, w i • ![m.a,m.b,m.c] i = 0 := by
      rw [Fin.sum_univ_three]
      change -(x 0+x 1) • m.a + x 0 • m.b + x 1 • m.c = 0
      rw [← hx]
      dsimp only [d₁,d₂]
      module
    have zeros := m.independent.eq_zero_of_sum_eq_zero (by simp [Fin.sum_univ_three,w]) lin
    have hx0 : x 0 = 0 := zeros 1 (Finset.mem_univ _)
    have hx1 : x 1 = 0 := zeros 2 (Finset.mem_univ _)
    ext i
    fin_cases i <;> assumption
  let B := LinearEquiv.ofInjectiveOfFinrankEq G inj (by
    simp [R3])
  let F := B.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ R3 m.center)
  have hF (x : Fin 3 → ℝ) : F x = m.center + (x 0 • d₁ + x 1 • d₂ + x 2 • d₃) := rfl
  have hcen : m.center ∈ convexHull ℝ ({m.a,m.b,m.c} : Set R3) :=
    ((m.disk_inter_killed ▸ mem_singleton m.center) : m.center ∈ convexHull ℝ ({m.a,m.b,m.c} : Set R3) ∩ Submission.Lib.MarkedHandles.loopImage k).1
  obtain ⟨s,t,hs,ht,hst,hxy⟩ := positive_coordinates m.independent hcen (m.red ▸ m.center_off_rim)
  have edge := m.center_in_edge
  rw [openSegment_eq_image_lineMap] at edge
  obtain ⟨z,hz,edge⟩ := edge
  have hsegment : z • d₃ + m.u = m.center := edge
  refine ⟨F,s,t,z,hs,ht,hst,hz,by simp [hF],?_,?_,?_,?_,?_⟩
  · rw [hF,hxy]; simp [d₁,d₂]; abel
  · rw [hF,hxy]; dsimp [d₁,d₂]; module
  · rw [hF,hxy]; dsimp [d₁,d₂]; module
  · rw [hF,← hsegment]; simp
  · rw [hF,← hsegment]; dsimp [d₃]; module

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
