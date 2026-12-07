import Submission.Obl.hs304_simply_connected_cw_comparison.CWCellCompression

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Metric Set Topology
open Submission.Obl.hs304_finite_cw_no_edges_loops

namespace Submission.Obl.hs304_simply_connected_cw_comparison

/-- Relative cellular approximation for a disk mapping into a finite complex. -/
theorem finite_cellular_approximation {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (k : ℕ)
    (happrox : ∀ m : ℕ, k < m →
      ∀ f : C(closedBall (0 : Fin k → ℝ) 1, Fin m → ℝ),
        ∃ h : C(closedBall (0 : Fin k → ℝ) 1, Fin m → ℝ),
          (∀ x, dist (h x) (f x) < 1 / 8) ∧ ∀ x, h x ≠ 0)
    (C : Set Y) [CWComplex C] [CWComplex.Finite C]
    (g : C(closedBall (0 : Fin k → ℝ) 1, C)) :
    ∃ g' : C(closedBall (0 : Fin k → ℝ) 1, C),
      (∀ x, (g' x).val ∈ (CWComplex.skeletonLT C (k + 1) : Set Y)) ∧
      Nonempty (g.HomotopyRel g'
        {x | (g x).val ∈ (CWComplex.skeletonLT C (k + 1) : Set Y)}) := by
  classical
  let P (C : Set Y) [CWComplex C] : Prop :=
    ∀ g : C(closedBall (0 : Fin k → ℝ) 1, C),
      ∃ g' : C(closedBall (0 : Fin k → ℝ) 1, C),
        (∀ x, (g' x).val ∈ (CWComplex.skeletonLT C (k + 1) : Set Y)) ∧
        Nonempty (g.HomotopyRel g'
          {x | (g x).val ∈ (CWComplex.skeletonLT C (k + 1) : Set Y)})
  suffices ∀ (N : ℕ) (C : Set Y) [CWComplex C] [CWComplex.Finite C],
      Nat.card (Σ n, Topology.CWComplex.cell C n) = N → P C from this _ C rfl g
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro C instCW instFin hcard g
    haveI := CWComplex.finite_cells_of_finite (C := C)
    have hcover : (⋃ n, ⋃ j : Topology.CWComplex.cell C n,
        CWComplex.openCell (C := C) n j) = C :=
      Topology.CWComplex.iUnion_openCell_eq_complex (C := C)
    haveI : Nonempty (Σ n, Topology.CWComplex.cell C n) := by
      let z := g ⟨0, mem_closedBall_self zero_le_one⟩
      have hz := z.property
      have hz' : z.val ∈ ⋃ n, ⋃ j : Topology.CWComplex.cell C n,
          CWComplex.openCell (C := C) n j := by
        rw [hcover]
        exact hz
      obtain ⟨n, j, _⟩ := mem_iUnion₂.mp hz'
      exact ⟨⟨n, j⟩⟩
    obtain ⟨a, htop⟩ := Finite.exists_max (fun a : Σ n, Topology.CWComplex.cell C n ↦ a.1)
    by_cases ha : a.1 ≤ k
    · refine ⟨g, ?_, ⟨ContinuousMap.HomotopyRel.refl g _⟩⟩
      intro x
      have hx := (g x).property
      have hx' : (g x).val ∈ ⋃ n, ⋃ j : Topology.CWComplex.cell C n,
          CWComplex.openCell (C := C) n j := by
        rw [hcover]
        exact hx
      obtain ⟨n, j, hj⟩ := mem_iUnion₂.mp hx'
      apply CWComplex.mem_skeletonLT_iff.mpr
      exact ⟨n, ENat.coe_lt_coe.mpr (Nat.lt_succ_of_le ((htop ⟨n, j⟩).trans ha)), j, hj⟩
    · have hka : k < a.1 := Nat.lt_of_not_ge ha
      let E := deleteTopCell C a htop
      obtain ⟨g₁, hg₁, ⟨H₁⟩⟩ := topCell_compression k C a htop (happrox a.1 hka) g
      let gE : C(closedBall (0 : Fin k → ℝ) 1, (E : Set Y)) :=
        ⟨fun x ↦ ⟨(g₁ x).val, hg₁ x⟩,
          (continuous_subtype_val.comp g₁.continuous).subtype_mk _⟩
      obtain ⟨q, hq, ⟨HQ⟩⟩ :=
        ih (Nat.card (Σ n, Topology.CWComplex.cell (E : Set Y) n))
          (by simpa only [hcard] using deleteTopCell_card_lt C a htop)
          (E : Set Y) rfl gE
      let j : C((E : Set Y), C) :=
        ⟨fun x ↦ ⟨x.val, E.subset_complex x.property⟩, continuous_subtype_val.subtype_mk _⟩
      let g' := j.comp q
      have hlow : ∀ x : closedBall (0 : Fin k → ℝ) 1,
          (g x).val ∈ (CWComplex.skeletonLT C (k + 1) : Set Y) →
            (g x).val ∈ (E : Set Y) := by
        intro x hx
        refine ⟨(g x).property, ?_⟩
        exact (CWComplex.disjoint_skeletonLT_openCell (C := C)
          (n := ((k + 1 : ℕ) : ℕ∞)) (j := a.2)
          (ENat.coe_le_coe.mpr (Nat.succ_le_of_lt hka))).notMem_of_mem_left hx
      let H₁S : g.HomotopyRel g₁
          {x | (g x).val ∈ (CWComplex.skeletonLT C (k + 1) : Set Y)} :=
        { H₁.toHomotopy with prop' := fun t x hx ↦ H₁.eq_fst t (hlow x hx) }
      have hE (x : closedBall (0 : Fin k → ℝ) 1)
          (hx : (g x).val ∈ (CWComplex.skeletonLT C (k + 1) : Set Y)) :
          (gE x).val ∈ (CWComplex.skeletonLT (E : Set Y) (k + 1) : Set Y) := by
        apply (subcomplex_mem_skeletonLT_iff C E (k + 1) (gE x).property).mpr
        change (g₁ x).val ∈ (CWComplex.skeletonLT C (k + 1) : Set Y)
        rw [← H₁S.fst_eq_snd hx]
        exact hx
      let H₂S : g₁.HomotopyRel g'
          {x | (g x).val ∈ (CWComplex.skeletonLT C (k + 1) : Set Y)} :=
        { toFun := fun z ↦ j (HQ z)
          continuous_toFun := j.continuous.comp HQ.continuous
          map_zero_left := fun x ↦ congrArg j (HQ.apply_zero x)
          map_one_left := fun x ↦ congrArg j (HQ.apply_one x)
          prop' := fun t x hx ↦ congrArg j (HQ.eq_fst t (hE x hx)) }
      refine ⟨g', ?_, ⟨H₁S.trans H₂S⟩⟩
      intro x
      exact (subcomplex_mem_skeletonLT_iff C E (k + 1) (q x).property).mp (hq x)

end Submission.Obl.hs304_simply_connected_cw_comparison
