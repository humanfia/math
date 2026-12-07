import Submission.Lib.PermutationPotentials
import Submission.Lib.RibbonPermutation.Bypass
import Submission.Lib.RankWordMatching.CycleLists
import Submission.Obl.RankBigonMatching.Ports
import Submission.Obl.RankRibbonComponentFactorization.FactorLists

/-!
# From cycle-indexed factors to named port boundaries

Developed in this workspace for o030, session x0100. Port-list enumeration
and minimal-period facts are imported from accepted o026 and the accepted
RankWordMatching library.
-/

set_option autoImplicit false

namespace Submission.Obl.RankRibbonComponentFactorization

open Submission.Lib.PermutationPotentials
open Submission.Obl.RankBigonMatching

variable {D V H : Type*} [Group H]

/-- A cyclic port product at any chosen dart is conjugate to the product
at the prescribed beginning of the port list. -/
theorem portProduct_conjugate (ρ : Equiv.Perm D) (a : D → H)
    (s : List D) (h : PortCycle ρ s) (i : D) (hi : i ∈ s) :
    ∃ g : H, orbitProduct ρ a i (Function.minimalPeriod ρ i) =
      g * (s.map a).prod * g⁻¹ := by
  obtain ⟨P, Q, hs⟩ := List.append_of_mem hi
  have hrot : s.rotate P.length = i :: (Q ++ P) := by
    rw [hs]
    simp [List.rotate_eq_drop_append_take]
  have hhead : (s.rotate P.length).head? = some i := by rw [hrot]; rfl
  have hpow : (List.range (s.rotate P.length).length).map (fun j => (ρ ^ j) i) =
      s.rotate P.length := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp only [List.getElem_map, List.getElem_range]
      exact (Submission.Lib.RankWordMatching.getElem_eq_port_pow
        (s.rotate P.length) ρ (h.rotate P.length).rotate_one i hhead j hj').symm
  have horbit : orbitProduct ρ a i (Function.minimalPeriod ρ i) =
      ((s.rotate P.length).map a).prod := by
    rw [h.minimalPeriod_eq_length hi]
    unfold orbitProduct
    have hl : s.length = (s.rotate P.length).length := by simp
    rw [hl]
    have heq : (List.range (s.rotate P.length).length).map (fun j => a ((ρ ^ j) i)) =
        ((List.range (s.rotate P.length).length).map (fun j => (ρ ^ j) i)).map a := by
      simp only [List.map_map, Function.comp_def]
    rw [heq, hpow]
  refine ⟨(P.map a).prod⁻¹, ?_⟩
  rw [horbit, hrot, hs]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, inv_inv]
  group

/-- Port labels are precisely the cycles of the vertex permutation. -/
theorem portLabel_eq_iff_sameCycle [Finite D] (ρ : Equiv.Perm D)
    (q : D → V) (p : V → List D)
    (hp : ∀ v, PortCycle ρ (p v)) (hmem : ∀ v i, i ∈ p v ↔ q i = v)
    (i j : D) : q i = q j ↔ ρ.SameCycle i j := by
  constructor
  · intro hij
    have hi : i ∈ p (q i) := (hmem _ _).mpr rfl
    have hj : j ∈ p (q i) := (hmem _ _).mpr hij.symm
    obtain ⟨n, _, hn⟩ := (hp _).exists_pow_eq hi hj
    exact ⟨(n : ℤ), by simpa only [zpow_natCast] using hn⟩
  · intro hij
    obtain ⟨n, hn⟩ := hij.exists_nat_pow_eq
    have hj := (hp (q i)).pow_mem ((hmem _ _).mpr rfl) n
    rw [hn] at hj
    exact ((hmem _ _).mp hj).symm

/-- Change the index type of a factor list while changing its based boundary value. -/
theorem factorProduct_reindex {W : Type*} (A : V → H) (B : W → H)
    (f : V → W) (t : V → H) (T : List (H × V))
    (ht : ∀ v, A v = t v * B (f v) * (t v)⁻¹) :
    factorProduct B (T.map (fun e => (e.1 * t e.2, f e.2))) = factorProduct A T := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rcases e with ⟨g, v⟩
    simp only [List.map_cons, factorProduct_cons, ih, ht]
    group

/-- Remove the `none` alternative from an index list known to consist of inner boundaries. -/
theorem remove_none_factors (B : Option V → H) (T : List (H × Option V))
    (hn : (T.map Prod.snd).Nodup) (hno : ∀ e ∈ T, e.2 ≠ none) :
    ∃ U : List (H × V), (U.map Prod.snd).Nodup ∧
      (∀ e ∈ U, some e.2 ∈ T.map Prod.snd) ∧
      factorProduct (fun v => B (some v)) U = factorProduct B T := by
  revert hn hno
  induction T with
  | nil =>
    intro _ _
    exact ⟨[], by simp, by simp, rfl⟩
  | cons e T ih =>
    intro hn hno
    rcases e with ⟨g, v⟩
    cases v with
    | none => exact False.elim (hno (g, none) (List.mem_cons_self ..) rfl)
    | some v =>
      have hnt : (T.map Prod.snd).Nodup := (List.nodup_cons.mp hn).2
      have hn0 : some v ∉ T.map Prod.snd := (List.nodup_cons.mp hn).1
      obtain ⟨U, hnU, hmU, hpU⟩ := ih hnt (fun e he => hno e (List.mem_cons_of_mem _ he))
      refine ⟨(g, v) :: U, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnU⟩
        intro hv
        obtain ⟨e, he, hev⟩ := List.mem_map.mp hv
        exact hn0 (hev ▸ hmU e he)
      · intro e he
        rcases List.mem_cons.mp he with he | he
        · subst e
          exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hmU e he)
      · simp only [factorProduct_cons, hpU]

/-- Convert factors indexed by distinct vertex cycles into factors indexed
by the prescribed inner port labels. -/
theorem cycleFactors_to_ports [Finite D] (ρ α : Equiv.Perm D) (a : D → H)
    (q : D → Option V) (p : Option V → List D)
    (hp : ∀ v, PortCycle ρ (p v)) (hmem : ∀ v i, i ∈ p v ↔ q i = v)
    (o : D) (ho : q o = none) (T : List (H × D))
    (hn : (T.map (fun e => Quotient.mk (Equiv.Perm.SameCycle.setoid ρ) e.2)).Nodup)
    (hs : ∀ e ∈ T, ¬ ρ.SameCycle o e.2 ∧
      Relation.EqvGen (fun i j => j = α i ∨ j = ρ i) o e.2)
    (hT : factorProduct
      (fun i => orbitProduct ρ a i (Function.minimalPeriod ρ i)) T =
      orbitProduct ρ a o (Function.minimalPeriod ρ o)) :
    ∃ U : List (H × V), (U.map Prod.snd).Nodup ∧
      (∀ e ∈ U, ∀ i, q i = some e.2 →
        Relation.EqvGen (fun i j => j = α i ∨ j = ρ i) o i) ∧
      factorProduct (fun v => ((p (some v)).map a).prod) U =
        ((p none).map a).prod := by
  classical
  let B : Option V → H := fun v => ((p v).map a).prod
  let C : D → H := fun i => orbitProduct ρ a i (Function.minimalPeriod ρ i)
  have hbase : ∀ i, ∃ t : H, C i = t * B (q i) * t⁻¹ := by
    intro i
    exact portProduct_conjugate ρ a (p (q i)) (hp _) i ((hmem _ _).mpr rfl)
  choose t ht using hbase
  let W : List (H × Option V) := T.map (fun e => (e.1 * t e.2, q e.2))
  have hq : (T.map (fun e => q e.2)).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp hn).imp
    intro e f hne heq
    exact hne (Quotient.sound ((portLabel_eq_iff_sameCycle ρ q p hp hmem e.2 f.2).mp heq))
  have hnW : (W.map Prod.snd).Nodup := by
    simpa only [W, List.map_map, Function.comp_def] using hq
  have hnoW : ∀ e ∈ W, e.2 ≠ none := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    intro hnone
    apply (hs f hf).1
    exact (portLabel_eq_iff_sameCycle ρ q p hp hmem o f.2).mp (ho.trans hnone.symm)
  have hsW : ∀ e ∈ W, ∀ i, q i = e.2 →
      Relation.EqvGen (fun i j => j = α i ∨ j = ρ i) o i := by
    intro e he i hi
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    have hfi : ρ.SameCycle f.2 i :=
      (portLabel_eq_iff_sameCycle ρ q p hp hmem f.2 i).mp hi.symm
    exact Relation.EqvGen.trans _ _ _ (hs f hf).2
      (Submission.Lib.RibbonPermutation.sameCycle_right_component α ρ hfi)
  have hpW : factorProduct B W = C o := by
    rw [factorProduct_reindex C B q t T ht]
    exact hT
  let W' := conjugateFactors (t o)⁻¹ W
  have hnW' : (W'.map Prod.snd).Nodup := by
    simpa only [W', conjugateFactors_indices] using hnW
  have hnoW' : ∀ e ∈ W', e.2 ≠ none := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact hnoW f hf
  have hsW' : ∀ e ∈ W', ∀ i, q i = e.2 →
      Relation.EqvGen (fun i j => j = α i ∨ j = ρ i) o i := by
    intro e he i hi
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact hsW f hf i hi
  have hpW' : factorProduct B W' = B none := by
    rw [factorProduct_conjugateFactors, hpW, ht o, ho]
    group
  obtain ⟨U, hnU, hmU, hpU⟩ := remove_none_factors B W' hnW' hnoW'
  refine ⟨U, hnU, ?_, hpU.trans hpW'⟩
  intro e he i hi
  obtain ⟨f, hf, hfe⟩ := List.mem_map.mp (hmU e he)
  exact hsW' f hf i (hi.trans hfe.symm)

end Submission.Obl.RankRibbonComponentFactorization
