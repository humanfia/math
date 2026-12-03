import Submission.Obl.RankRibbonCyclicExtraction.Chunks
import Submission.Obl.RankRibbonCyclicExtraction.FilteredPorts

namespace Submission.Obl.RankRibbonCyclicExtraction

open Submission.Obl.RankBigonMatching

variable {D V : Type*} [DecidableEq D]

/-- Exact erasure on arbitrary vertex and dart types. Vertices without marked
darts are allowed; every other vertex keeps its filtered cyclic port list. -/
theorem exists_marked_erasure (P : D → Bool) (q : D → V) (p : V → List D)
    (ρ : Equiv.Perm D) (hc : ∀ v, PortCycle ρ (p v))
    (hm : ∀ v i, i ∈ p v ↔ q i = v) :
    ∃ (h : V → ℕ) (g : {a : D // P a = true} → List D)
      (r : Equiv.Perm {a : D // P a = true}),
      (∀ v, (p v).filter P ≠ [] →
        PortCycle r (markedPorts P (p v)) ∧
        (markedPorts P (p v)).flatMap (fun a => a.val :: g a) = (p v).rotate (h v)) ∧
      (∀ a : {a : D // P a = true},
        (∀ b ∈ g a, P b = false) ∧
        (ρ ^ ((g a).length + 1)) a.val = (r a).val ∧
        (g a).length < Function.minimalPeriod ρ a.val ∧
        g a = (List.range (g a).length).map (fun j => (ρ ^ (j + 1)) a.val)) := by
  classical
  have hex (v : V) : ∃ k : ℕ, ∃ f : D → List D,
      (∀ a ∈ (p v).filter P, ∀ b ∈ f a, P b = false) ∧
      ((p v).filter P ≠ [] →
        ((p v).filter P).flatMap (fun a => a :: f a) = (p v).rotate k) := by
    by_cases hv : (p v).filter P = []
    · exact ⟨0, fun _ => [], by simp [hv], fun hn => (hn hv).elim⟩
    · obtain ⟨k, f, hf, he⟩ := exists_cyclic_gaps P (p v) (hc v).nodup hv
      exact ⟨k, f, hf, fun _ => he⟩
  choose h f hf he using hex
  let T := {a : D // P a = true}
  let qT : T → V := fun a => q a.val
  let pT : V → List T := fun v => markedPorts P (p v)
  have hmT : ∀ v a, a ∈ pT v ↔ qT a = v := markedPorts_mem_iff P hm
  let r : Equiv.Perm T := listFiberPerm qT pT hmT
  let g : T → List D := fun a => f (q a.val) a.val
  have hg {v : V} {a : T} (ha : a ∈ pT v) : g a = f v a.val := by
    change f (qT a) a.val = f v a.val
    rw [(hmT v a).mp ha]
  refine ⟨h, g, r, ?_, ?_⟩
  · intro v hv
    have hpos : 0 < (pT v).length := by
      rw [show (pT v).length = ((p v).filter P).length from markedPorts_length P (p v)]
      exact List.length_pos_iff.mpr hv
    refine ⟨listFiberPerm_cycle hmT v (markedPorts_nodup P (hc v).nodup) hpos, ?_⟩
    calc
      (pT v).flatMap (fun a => a.val :: g a) =
          (pT v).flatMap (fun a => a.val :: f v a.val) := by
        change (List.map _ _).flatten = (List.map _ _).flatten
        congr 1
        exact List.map_congr_left (fun a ha => by rw [hg ha])
      _ = ((p v).filter P).flatMap (fun a => a :: f v a) := by
        rw [← markedPorts_val P (p v), List.flatMap_map]
      _ = (p v).rotate (h v) := he v hv
  · intro a
    have ha : a.val ∈ p (q a.val) := (hm _ _).mpr rfl
    have ham : a.val ∈ (p (q a.val)).filter P := List.mem_filter.mpr ⟨ha, a.property⟩
    have hne : (p (q a.val)).filter P ≠ [] := List.ne_nil_of_mem ham
    have hfull : PortCycle ρ
        (((p (q a.val)).filter P).flatMap (fun b => b :: f (q a.val) b)) := by
      rw [he _ hne]
      exact (hc _).rotate _
    obtain ⟨hr, hp, hgap⟩ := firstReturn_of_dartBlocks ρ _ _
      ((hc _).nodup.filter P) hfull ham
    refine ⟨hf (q a.val) a.val ham, ?_, hp, hgap⟩
    change (ρ ^ ((f (q a.val) a.val).length + 1)) a.val =
      ((markedPorts P (p (q a.val))).formPerm a).val
    rw [markedPorts_formPerm_val P _ (hc _).nodup ha]
    exact hr

end Submission.Obl.RankRibbonCyclicExtraction
