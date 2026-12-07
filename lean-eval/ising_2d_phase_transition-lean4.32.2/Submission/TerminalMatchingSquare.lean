import Submission.TerminalCanonicalExterior

namespace Submission.TerminalMatchingSquare

open ExteriorAlgebra
open LeanEval.Analysis.IsingPhaseTransition
open Submission.ExteriorCenter Submission.ExteriorPfaffian
open Submission.ExteriorWord
open Submission.Helpers Submission.TerminalCanonicalExterior
open Submission.TerminalCentralPfaffian
open Submission.TerminalMatchingExterior Submission.TerminalMatrix

variable {L : ℕ} [NeZero L]

noncomputable def orderedSites (L : ℕ) [NeZero L] :
    List (IsingSite L) :=
  (Finset.univ : Finset (IsingSite L)).toList

def externalEdgeWord (e : IsingBond L) : List (Terminal L) :=
  [terminalBondStart e, terminalBondEnd e]

noncomputable def localMatchingWord
    (A : Finset (IsingBond L)) : List (Terminal L) :=
  (orderedSites L).flatMap (siteMatchingWord A)

noncomputable def externalMatchingWord
    (A : Finset (IsingBond L)) : List (Terminal L) :=
  A.toList.flatMap externalEdgeWord

noncomputable def matchingWord
    (A : Finset (IsingBond L)) : List (Terminal L) :=
  localMatchingWord A ++ externalMatchingWord A

@[simp]
theorem orderedSites_toFinset (L : ℕ) [NeZero L] :
    (orderedSites L).toFinset =
      (Finset.univ : Finset (IsingSite L)) := by
  simp [orderedSites]

theorem orderedSites_nodup (L : ℕ) [NeZero L] :
    (orderedSites L).Nodup :=
  Finset.nodup_toList _

theorem mem_siteMatchingWord_iff
    (A : Finset (IsingBond L)) (hA : IsEvenSubgraph A)
    (p q : IsingSite L) (d : Fin 4) :
    (q, d) ∈ siteMatchingWord A p ↔
      q = p ∧ directionSelected A q d = false := by
  by_cases hqp : q = p
  · subst q
    have heven := hA p
    rw [incidenceCount_eq_directionSelected] at heven
    generalize h0 : directionSelected A p 0 = b0 at heven ⊢
    generalize h1 : directionSelected A p 1 = b1 at heven ⊢
    generalize h2 : directionSelected A p 2 = b2 at heven ⊢
    generalize h3 : directionSelected A p 3 = b3 at heven ⊢
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      fin_cases d <;>
      simp [siteMatchingWord, h0, h1, h2, h3] at heven ⊢
    all_goals rcases heven with ⟨k, hk⟩
    all_goals omega
  · have hnotmem : (q, d) ∉ siteMatchingWord A p := by
      generalize h0 : directionSelected A p 0 = b0
      generalize h1 : directionSelected A p 1 = b1
      generalize h2 : directionSelected A p 2 = b2
      generalize h3 : directionSelected A p 3 = b3
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        fin_cases d <;>
        simp [siteMatchingWord, h0, h1, h2, h3, hqp]
    simp [hnotmem, hqp]

theorem siteMatchingWord_nodup
    (A : Finset (IsingBond L)) (hA : IsEvenSubgraph A)
    (p : IsingSite L) :
    (siteMatchingWord A p).Nodup := by
  have heven := hA p
  rw [incidenceCount_eq_directionSelected] at heven
  generalize h0 : directionSelected A p 0 = b0 at heven ⊢
  generalize h1 : directionSelected A p 1 = b1 at heven ⊢
  generalize h2 : directionSelected A p 2 = b2 at heven ⊢
  generalize h3 : directionSelected A p 3 = b3 at heven ⊢
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [siteMatchingWord, h0, h1, h2, h3] at heven ⊢
  all_goals rcases heven with ⟨k, hk⟩
  all_goals omega

@[simp]
theorem directionBond_terminalBondStart (e : IsingBond L) :
    directionBond (terminalBondStart e).1 (terminalBondStart e).2 = e := by
  cases e <;>
    simp [directionBond, terminalBondStart]

@[simp]
theorem directionBond_terminalBondEnd (e : IsingBond L) :
    directionBond (terminalBondEnd e).1 (terminalBondEnd e).2 = e := by
  cases e <;>
    simp [directionBond, terminalBondEnd, rightNeighbour, upNeighbour]

theorem externalEdgeWord_nodup (e : IsingBond L) :
    (externalEdgeWord e).Nodup := by
  simp [externalEdgeWord, terminalBondStart_ne_end]

theorem mem_externalEdgeWord_iff
    (e : IsingBond L) (x : Terminal L) :
    x ∈ externalEdgeWord e ↔ directionBond x.1 x.2 = e := by
  constructor
  · intro hx
    simp only [externalEdgeWord, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl <;> simp
  · intro hx
    simp only [externalEdgeWord, List.mem_cons, List.not_mem_nil,
      or_false]
    rcases directionBond_has_terminal x.1 x.2 with hs | he
    · exact Or.inl (by simpa [hx] using hs.symm)
    · exact Or.inr (by simpa [hx] using he.symm)

theorem mem_localMatchingWord_iff
    (A : Finset (IsingBond L)) (hA : IsEvenSubgraph A)
    (x : Terminal L) :
    x ∈ localMatchingWord A ↔
      directionSelected A x.1 x.2 = false := by
  rw [localMatchingWord, List.mem_flatMap]
  constructor
  · rintro ⟨p, _, hx⟩
    exact (mem_siteMatchingWord_iff A hA p x.1 x.2).mp hx |>.2
  · intro hx
    refine ⟨x.1, ?_, ?_⟩
    · simpa [orderedSites] using
        (Finset.mem_univ x.1)
    · exact (mem_siteMatchingWord_iff A hA x.1 x.1 x.2).mpr
        ⟨rfl, hx⟩

theorem mem_externalMatchingWord_iff
    (A : Finset (IsingBond L)) (x : Terminal L) :
    x ∈ externalMatchingWord A ↔ directionBond x.1 x.2 ∈ A := by
  rw [externalMatchingWord, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hx⟩
    rw [mem_externalEdgeWord_iff] at hx
    simpa [hx] using he
  · intro hx
    refine ⟨directionBond x.1 x.2, ?_, ?_⟩
    · simpa using hx
    · exact (mem_externalEdgeWord_iff _ _).mpr rfl

theorem localMatchingWord_nodup
    (A : Finset (IsingBond L)) (hA : IsEvenSubgraph A) :
    (localMatchingWord A).Nodup := by
  rw [localMatchingWord, List.nodup_flatMap]
  constructor
  · intro p _
    exact siteMatchingWord_nodup A hA p
  · refine (orderedSites_nodup L).imp ?_
    intro p q hpq
    change List.Disjoint (siteMatchingWord A p)
      (siteMatchingWord A q)
    rw [List.disjoint_left]
    intro x hxp hxq
    have hp :=
      (mem_siteMatchingWord_iff A hA p x.1 x.2).mp hxp |>.1
    have hq :=
      (mem_siteMatchingWord_iff A hA q x.1 x.2).mp hxq |>.1
    exact hpq (hp.symm.trans hq)

theorem externalMatchingWord_nodup
    (A : Finset (IsingBond L)) :
    (externalMatchingWord A).Nodup := by
  rw [externalMatchingWord, List.nodup_flatMap]
  constructor
  · intro e _
    exact externalEdgeWord_nodup e
  · refine A.nodup_toList.imp ?_
    intro e f hef
    change List.Disjoint (externalEdgeWord e) (externalEdgeWord f)
    rw [List.disjoint_left]
    intro x hxe hxf
    rw [mem_externalEdgeWord_iff] at hxe hxf
    exact hef (hxe.symm.trans hxf)

theorem matchingWord_nodup
    (A : Finset (IsingBond L)) (hA : IsEvenSubgraph A) :
    (matchingWord A).Nodup := by
  rw [matchingWord, List.nodup_append']
  refine ⟨localMatchingWord_nodup A hA,
    externalMatchingWord_nodup A, ?_⟩
  rw [List.disjoint_left]
  intro x hxLocal hxExternal
  have hlocal :=
    (mem_localMatchingWord_iff A hA x).mp hxLocal
  have hexternal :=
    (mem_externalMatchingWord_iff A x).mp hxExternal
  simp [directionSelected, hexternal] at hlocal

theorem mem_matchingWord
    (A : Finset (IsingBond L)) (hA : IsEvenSubgraph A)
    (x : Terminal L) :
    x ∈ matchingWord A := by
  rw [matchingWord, List.mem_append]
  by_cases hx : directionBond x.1 x.2 ∈ A
  · exact Or.inr ((mem_externalMatchingWord_iff A x).mpr hx)
  · exact Or.inl ((mem_localMatchingWord_iff A hA x).mpr
      (by simp [directionSelected, hx]))

theorem wedgeWord_localMatchingWord
    (A : Finset (IsingBond L)) :
    wedgeWord coordinateBasis (localMatchingWord A) =
      ((∏ p : IsingSite L, localComplementFactor A p :
          CentralExterior (Terminal L)) :
        ExteriorAlgebra ℝ (Coordinate (Terminal L))) := by
  have hcenter :
      ((orderedSites L).map (localComplementFactor A)).prod =
        ∏ p : IsingSite L, localComplementFactor A p := by
    calc
      ((orderedSites L).map (localComplementFactor A)).prod =
          ∏ p ∈ (orderedSites L).toFinset,
            localComplementFactor A p :=
        (List.prod_toFinset _ (orderedSites_nodup L)).symm
      _ = ∏ p : IsingSite L, localComplementFactor A p := by
        rw [orderedSites_toFinset]
  rw [localMatchingWord]
  change wedgeWord coordinateBasis
      ((orderedSites L).map (siteMatchingWord A)).flatten = _
  rw [wedgeWord_flatten]
  let valHom : CentralExterior (Terminal L) →ₐ[ℝ]
      ExteriorAlgebra ℝ (Coordinate (Terminal L)) :=
    (Subalgebra.center ℝ
      (ExteriorAlgebra ℝ (Coordinate (Terminal L)))).val
  calc
    (List.map (wedgeWord coordinateBasis)
        (List.map (siteMatchingWord A) (orderedSites L))).prod =
        (List.map (fun p =>
          (localComplementFactor A p :
            ExteriorAlgebra ℝ (Coordinate (Terminal L))))
          (orderedSites L)).prod := by
      apply congrArg List.prod
      rw [List.map_map]
      apply List.map_congr_left
      intro p _
      exact (coe_localComplementFactor A p).symm
    _ = (List.map valHom
          (List.map (localComplementFactor A) (orderedSites L))).prod := by
      apply congrArg List.prod
      rw [List.map_map]
      apply List.map_congr_left
      intro p _
      rfl
    _ = valHom
        ((List.map (localComplementFactor A) (orderedSites L)).prod) :=
      (map_list_prod valHom
        (List.map (localComplementFactor A) (orderedSites L))).symm
    _ = valHom (∏ p : IsingSite L, localComplementFactor A p) := by
      rw [hcenter]
    _ = _ := rfl

theorem wedgeWord_externalEdgeWord (e : IsingBond L) :
    wedgeWord coordinateBasis (externalEdgeWord e) =
      (centralEdgeWedge (terminalBondStart e) (terminalBondEnd e) :
        CentralExterior (Terminal L)) := by
  simp [externalEdgeWord, wedgeWord, edgeWedge]

theorem wedgeWord_externalMatchingWord
    (A : Finset (IsingBond L)) :
    wedgeWord coordinateBasis (externalMatchingWord A) =
      (externalMatchingFactor A :
        ExteriorAlgebra ℝ (Coordinate (Terminal L))) := by
  have hcenter :
      (A.toList.map fun e =>
          centralEdgeWedge (terminalBondStart e)
            (terminalBondEnd e)).prod =
        externalMatchingFactor A := by
    calc
      (A.toList.map fun e =>
          centralEdgeWedge (terminalBondStart e)
            (terminalBondEnd e)).prod =
          ∏ e ∈ A.toList.toFinset,
            centralEdgeWedge (terminalBondStart e)
              (terminalBondEnd e) :=
        (List.prod_toFinset _ A.nodup_toList).symm
      _ = externalMatchingFactor A := by
        simp [externalMatchingFactor]
  rw [externalMatchingWord]
  change wedgeWord coordinateBasis
      (A.toList.map externalEdgeWord).flatten = _
  rw [wedgeWord_flatten]
  let valHom : CentralExterior (Terminal L) →ₐ[ℝ]
      ExteriorAlgebra ℝ (Coordinate (Terminal L)) :=
    (Subalgebra.center ℝ
      (ExteriorAlgebra ℝ (Coordinate (Terminal L)))).val
  calc
    (List.map (wedgeWord coordinateBasis)
        (List.map externalEdgeWord A.toList)).prod =
        (List.map (fun e =>
          (centralEdgeWedge (terminalBondStart e)
              (terminalBondEnd e) :
            ExteriorAlgebra ℝ (Coordinate (Terminal L))))
          A.toList).prod := by
      apply congrArg List.prod
      rw [List.map_map]
      apply List.map_congr_left
      intro e _
      exact wedgeWord_externalEdgeWord e
    _ = (List.map valHom
        (List.map (fun e =>
          centralEdgeWedge (terminalBondStart e) (terminalBondEnd e))
          A.toList)).prod := by
      apply congrArg List.prod
      rw [List.map_map]
      apply List.map_congr_left
      intro e _
      rfl
    _ = valHom
        ((List.map (fun e =>
          centralEdgeWedge (terminalBondStart e) (terminalBondEnd e))
          A.toList).prod) := (map_list_prod valHom
        (List.map (fun e =>
          centralEdgeWedge (terminalBondStart e) (terminalBondEnd e))
          A.toList)).symm
    _ = valHom (externalMatchingFactor A) := by rw [hcenter]
    _ = _ := rfl

theorem coe_matchingExterior
    (A : Finset (IsingBond L)) :
    (matchingExterior A :
        ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
      wedgeWord coordinateBasis (matchingWord A) := by
  rw [matchingExterior, matchingWord, wedgeWord_append,
    wedgeWord_localMatchingWord, wedgeWord_externalMatchingWord]
  rfl

theorem matchingCoefficient_sq
    (A : Finset (IsingBond L)) (hA : IsEvenSubgraph A) :
    matchingCoefficient A ^ 2 = 1 := by
  let endpoints := matchingWord A
  have hnodup : endpoints.Nodup :=
    matchingWord_nodup A hA
  have hall : ∀ x : Terminal L, x ∈ endpoints :=
    mem_matchingWord A hA
  have htoFinset :
      endpoints.toFinset =
        (Finset.univ : Finset (Terminal L)) := by
    ext x
    simp [hall x]
  have hlength :
      endpoints.length = Fintype.card (Terminal L) := by
    rw [← List.toFinset_card_of_nodup hnodup, htoFinset]
    simp
  let endpointEquiv :
      Fin (Fintype.card (Terminal L)) ≃ Terminal L :=
    (finCongr hlength).symm.trans
      (hnodup.getEquivOfForallMemList endpoints hall)
  have hproduct :
      ((endpoints.map fun x =>
          ExteriorAlgebra.ι ℝ (coordinateBasis x)).prod) =
        ExteriorAlgebra.ιMulti ℝ (Fintype.card (Terminal L))
          (coordinateBasis ∘ endpointEquiv) := by
    rw [ExteriorAlgebra.ιMulti_apply]
    change
      (endpoints.map fun x =>
          ExteriorAlgebra.ι ℝ (coordinateBasis x)).prod =
        (List.ofFn fun i =>
          ExteriorAlgebra.ι ℝ
            (coordinateBasis (endpointEquiv i))).prod
    apply congrArg List.prod
    calc
      endpoints.map (fun x =>
          ExteriorAlgebra.ι ℝ (coordinateBasis x)) =
          List.map (fun x => ExteriorAlgebra.ι ℝ (coordinateBasis x))
            (List.ofFn endpoints.get) := by rw [List.ofFn_get]
      _ = List.ofFn
          ((fun x => ExteriorAlgebra.ι ℝ (coordinateBasis x)) ∘
            endpoints.get) := List.map_ofFn
      _ = List.ofFn (fun i : Fin (Fintype.card (Terminal L)) =>
          ((fun x => ExteriorAlgebra.ι ℝ (coordinateBasis x)) ∘
            endpoints.get) (Fin.cast hlength.symm i)) :=
        List.ofFn_congr hlength _
      _ = List.ofFn (fun i : Fin (Fintype.card (Terminal L)) =>
          ExteriorAlgebra.ι ℝ
            (coordinateBasis (endpointEquiv i))) := by
        apply List.ofFn_inj.mpr
        funext i
        simp [endpointEquiv, Function.comp_apply]
  rw [matchingCoefficient, centralTopCoefficient,
    coe_matchingExterior]
  change
    topCoefficient
      ((endpoints.map fun x =>
        ExteriorAlgebra.ι ℝ (coordinateBasis x)).prod) ^ 2 = 1
  rw [hproduct]
  exact topCoefficient_ιMulti_equiv_sq endpointEquiv

end Submission.TerminalMatchingSquare
