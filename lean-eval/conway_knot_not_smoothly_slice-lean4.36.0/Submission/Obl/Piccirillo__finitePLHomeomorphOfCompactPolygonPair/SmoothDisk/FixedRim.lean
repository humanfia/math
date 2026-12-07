import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteSystem

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk

open Set Source.Obl.hs_neat_double_immersion_normal_position

private theorem perturb_fixed_at {Y A : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup A] [NormedSpace ℝ A] {q : Y → E} {ρ : E → ℝ} {d : C(Disk,Y)}
    (L : List (SupportedSheetFamily A q ρ d)) (a : A) (z : Disk)
    (away : ∀ m ∈ L, d z ∉ m.K) : SupportedSheetFamily.perturb L a z = d z := by
  classical
  induction L with
  | nil => rfl
  | cons m L ih =>
    rw [SupportedSheetFamily.perturb_cons, ih (fun n hn => away n (List.mem_cons_of_mem _ hn))]
    split_ifs
    · exact m.fixed a (d z) (away m (List.mem_cons_self ..))
    · rfl

/-- With an injective rim, the perturbations of a finite normal system fix
one open neighborhood of the entire physical zero level, for all parameters. -/
theorem normal_system_fixes_level_neighborhood {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → E} {ρ : E → ℝ} {d : C(Disk,Y)} (S : FiniteNormalSystem q ρ d)
    (level : ∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1)
    (rim : InjOn d {z : Disk | ‖(z : ℂ)‖ = 1}) :
    ∃ W : Set Y, IsOpen W ∧ {y | ρ (q y) = 0} ⊆ W ∧
      ∀ a : S.Parameter, EqOn (S.perturb a) d (d ⁻¹' W) := by
  classical
  let W := (⋃ i, (S.patch i).K)ᶜ
  refine ⟨W,(isClosed_iUnion_of_finite (fun i => (S.patch i).closed_K)).isOpen_compl,?_,?_⟩
  · intro y hy contrary
    obtain ⟨i,hi⟩ := mem_iUnion.mp contrary
    let P := S.patch i
    have inner : ‖((S.first i : Disk) : ℂ)‖ ≠ 1 := by
      intro hfirst
      have hlevel := (level _).mpr hfirst
      rw [P.collision] at hlevel
      have same := rim hfirst ((level _).mp hlevel) P.collision
      have hsecond : S.first i ∈ P.chart.second.U :=
        (congrArg (· ∈ P.chart.second.U) same).mpr P.chart.second.mem_U
      exact Set.disjoint_left.mp P.chart.disjoint P.chart.first.mem_U hsecond
    exact (P.level_chart.resolve_left inner) y (P.support_subset hi) hy
  · intro a z hz
    apply perturb_fixed_at S.motions a z
    intro m hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact fun hi => hz (mem_iUnion.mpr ⟨i,hi⟩)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk
