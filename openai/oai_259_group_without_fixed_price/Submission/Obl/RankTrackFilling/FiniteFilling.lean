import Submission.Obl.RankTrackFilling.CoefficientPresentation

set_option maxRecDepth 4096
set_option maxHeartbeats 200000

namespace Submission.Obl.RankTrackFilling

open Submission.Lib.FixedPriceRankInfrastructure

lemma exists_lift_conjugateList {ι G K : Type} [Group G] [Group K] (f : G →* K)
    (hf : Function.Surjective f) (T : List (K × (ι × Bool))) :
    ∃ U : List (G × (ι × Bool)), U.map (fun e => (f e.1, e.2)) = T := by
  induction T with
  | nil => exact ⟨[], rfl⟩
  | cons e T ih =>
    obtain ⟨a, ha⟩ := hf e.1
    obtain ⟨U, hU⟩ := ih
    exact ⟨(a, e.2) :: U, by simp only [List.map_cons, ha, hU]⟩

/-- Lift a quotient equality to a free-group equality using finitely many defining relations. -/
theorem finite_correction {ι α : Type} (C : Set (FreeGroup α)) (R : ι → FreeGroup α)
    (z : FreeGroup α) (T : List (PresentedGroup C × (ι × Bool)))
    (hT : conjugateProduct (fun i => PresentedGroup.mk C (R i)) T = PresentedGroup.mk C z) :
    ∃ U : List (FreeGroup α × (ι × Bool)),
      U.map (fun e => (PresentedGroup.mk C e.1, e.2)) = T ∧
      ∃ V : List (FreeGroup α × (FreeGroup α × Bool)),
        (∀ e ∈ V, e.2.1 ∈ C) ∧
        z = conjugateProduct R U * conjugateProduct (fun w => w) V := by
  obtain ⟨U, hU⟩ := exists_lift_conjugateList (PresentedGroup.mk C)
    (PresentedGroup.mk_surjective C) T
  have hUval : PresentedGroup.mk C (conjugateProduct R U) = PresentedGroup.mk C z := by
    rw [conjugateProduct_map, hU]
    exact hT
  have hmem : (conjugateProduct R U)⁻¹ * z ∈ Subgroup.normalClosure C := by
    apply PresentedGroup.mk_eq_one_iff.mp
    rw [map_mul, map_inv, hUval, inv_mul_cancel]
  have hs : {w : FreeGroup α | ∃ i, i ∈ C ∧ i = w} = C := by
    ext w
    simp only [Set.mem_ofPred_eq, exists_eq_right]
  rw [← hs] at hmem
  obtain ⟨V, hV, he⟩ := exists_conjugateProduct (fun w => w) (fun w => w ∈ C) _ hmem
  refine ⟨U, hU, V, hV, ?_⟩
  rw [he, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Coefficient-relator spellings can be chosen for every factor of a finite correction. -/
lemma spell_coefficient_factors {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n))
    (T : List (FreeGroup (Fin n) × (FreeGroup (Fin n) × Bool)))
    (hT : ∀ e ∈ T, e.2.1 ∈ coefficientRelations c A) :
    ∃ U : List (FreeGroup (Fin n) × (Word n × Bool)),
      (∀ e ∈ U, (∀ d ∈ e.2.1, d.1 ∈ A) ∧
        value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) e.2.1 = 1) ∧
      U.map (fun e => (e.1, FreeGroup.mk e.2.1, e.2.2)) = T := by
  induction T with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons e T ih =>
    obtain ⟨Z, hZA, hZv, hZ⟩ := hT e (List.mem_cons_self ..)
    obtain ⟨U, hU, hUT⟩ := ih (fun e he => hT e (List.mem_cons_of_mem _ he))
    refine ⟨(e.1, Z, e.2.2) :: U, ?_, ?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨hZA, hZv⟩
      · exact hU f hf
    · simp only [List.map_cons, hZ, hUT]

/-- A finite free-group filling whose row count is minimal in the coefficient presentation. -/
theorem finite_filling {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (W : Word n)
    (hW : value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) W = 1) :
    ∃ U : List (FreeGroup (Fin n) × (Fin n × Bool)),
      (∀ e ∈ U, ¬ rowColumns c e.2.1 ⊆ A) ∧
      (∀ T : List (coefficientPresentation c A × (Fin n × Bool)),
        conjugateProduct (fun t => value (coefficientOf c A) (rowWord c t)) T =
          value (coefficientOf c A) W → U.length ≤ T.length) ∧
      ∃ V : List (FreeGroup (Fin n) × (Word n × Bool)),
        (∀ e ∈ V, (∀ d ∈ e.2.1, d.1 ∈ A) ∧
          value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) e.2.1 = 1) ∧
        FreeGroup.mk W = conjugateProduct (rowRelator c) U *
          conjugateProduct (fun Z => FreeGroup.mk Z) V := by
  obtain ⟨T, hT, he, hmin⟩ := coefficient_minimum_expression c A W hW
  have hrow (t) : value (coefficientOf c A) (rowWord c t) =
      PresentedGroup.mk (coefficientRelations c A) (rowRelator c t) := by
    rw [presented_value]
    congr 1
  have he' : conjugateProduct (fun t => PresentedGroup.mk (coefficientRelations c A)
      (rowRelator c t)) T = PresentedGroup.mk (coefficientRelations c A) (FreeGroup.mk W) := by
    simpa only [hrow, presented_value] using he
  obtain ⟨U, hU, V, hV, hfill⟩ := finite_correction _ _ _ T he'
  obtain ⟨V', hV', hspell⟩ := spell_coefficient_factors c A V hV
  have hlen : U.length = T.length := by
    have hh := congrArg List.length hU
    simpa only [List.length_map] using hh
  refine ⟨U, ?_, ?_, V', hV', ?_⟩
  · rw [← hU] at hT
    simpa only [List.forall_mem_map] using hT
  · intro T' hT'
    rw [hlen]
    exact hmin T' hT'
  · rw [hfill, ← hspell]
    simp only [conjugateProduct, List.map_map, Function.comp_def, conjugateFactor]
    rfl

end Submission.Obl.RankTrackFilling
