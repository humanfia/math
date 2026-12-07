import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.InteriorStep

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery

open Function Set Topology

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ}

omit [T2Space Y] in
/-- A marked rim and the exact boundary level put every double curve in the
interior, including when the loop bounds a disk in that level. -/
theorem interior_component_of_simple_rim {d : C(Disk,Y)} (hd : GoodImmersion q ρ d)
    (rim : InjOn d {z : Disk | ‖(z : ℂ)‖ = 1}) (multi : ¬Injective d) :
    ∃ a : collisionPairs id d, ∀ v ∈ connectedComponent a, ‖(v.val.1 : ℂ)‖ < 1 := by
  obtain ⟨z,w,eq,ne⟩ : ∃ z w, d z = d w ∧ z ≠ w := by
    by_contra! h
    exact multi (fun {_ _} eq => h _ _ eq)
  refine ⟨⟨(z,w),ne,eq⟩,fun v _ => ?_⟩
  apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.val.1.property)
  intro onRim
  have pair : d v.val.1 = d v.val.2 := v.property.2
  have level := (hd.2.1 v.val.1).mpr onRim
  rw [pair] at level
  exact v.property.1 (rim onRim ((hd.2.1 v.val.2).mp level) pair)

/-- An immersed normal disk with simple boundary has a normal embedded
replacement agreeing with its original parametrization at every boundary point. -/
theorem embedded_of_simple_rim [PlaneGeometry.JordanTheorems]
    (hq : IsLocalHomeomorph q) (hρ : Continuous ρ) (d : C(Disk,Y))
    (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d)
    (rim : InjOn d {z : Disk | ‖(z : ℂ)‖ = 1}) :
    ∃ e : C(Disk,Y), Injective e ∧ GoodImmersion q ρ e ∧ NormalCrossings q ρ e ∧
      EqOn e d {z : Disk | ‖(z : ℂ)‖ = 1} := by
  classical
  generalize size : diagramComplexity d = n
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    by_cases one : Injective d
    · exact ⟨d,one,hd,hn,fun _ _ => rfl⟩
    · obtain ⟨f,good,normal,same,less⟩ :=
        interior_circle_reduction hq hρ hd hn (interior_component_of_simple_rim hd rim one)
      have simple : InjOn f {z : Disk | ‖(z : ℂ)‖ = 1} := fun _ hx _ hy eq =>
        rim hx hy ((same hx).symm.trans (eq.trans (same hy)))
      obtain ⟨e,inj,ge,ne,ef⟩ := ih _ (size ▸ less) f good normal simple rfl
      exact ⟨e,inj,ge,ne,ef.trans same⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
