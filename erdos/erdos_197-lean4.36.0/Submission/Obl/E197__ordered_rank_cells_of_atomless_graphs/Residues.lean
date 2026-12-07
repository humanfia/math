import Submission.Lib.RankInheritance.Maximality
import Submission.Lib.OrdinaryResidueCells

namespace Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs

open Filter MeasureTheory Set
open scoped ENNReal Topology
open Submission.Lib.RankedDilation

noncomputable section

abbrev subHaar (m : Model) := m.haar.comap (Subtype.val : m.group → Phase)
abbrev ordinary (m : Model) (x : m.group) := project m.ordinaryCoordinate x.val
abbrev stageIndex (n : ℕ) := n.factorial - 1

structure ResidueProjection (m : Model) where
  label : ∀ k : ℕ, m.group →+ ZMod (k + 1)
  coordinate : ∀ k p, ZMod.toAddCircle (label k p) = p.val (m.ordinaryCoordinate k)
  reduce : ∀ d k (h : d + 1 ∣ k + 1) p,
    ZMod.castHom h (ZMod (d + 1)) (label k p) = label d p

theorem exists_projection {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e) :
    Nonempty (ResidueProjection m) := by
  obtain ⟨L, hcoord, _, hreduce⟩ := Lib.OrdinaryResidueCells.exists_ordinaryResidueProjections hm
  exact ⟨⟨L, hcoord, hreduce⟩⟩

theorem ordinary_preserving {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e) :
    MeasurePreserving (ordinary m) (subHaar m) m.ordinaryHaar :=
  ⟨(Lib.RankInheritance.measurable_project _).comp measurable_subtype_coe,
    Lib.OrdinaryResidueCells.map_ordinaryProjection_comap_haar hm⟩

theorem ResidueProjection.eventually_separates {m : Model} (L : ResidueProjection m)
    (p q : m.group) : ∀ᶠ n in atTop,
      L.label (stageIndex n) p = L.label (stageIndex n) q → ordinary m p = ordinary m q := by
  by_cases heq : ordinary m p = ordinary m q
  · exact Eventually.of_forall fun _ _ ↦ heq
  obtain ⟨d, hd⟩ := Function.ne_iff.mp heq
  filter_upwards [eventually_ge_atTop (d + 1)] with n hn h
  have hdiv : d + 1 ∣ stageIndex n + 1 := by
    rw [stageIndex, Nat.sub_add_cancel (Nat.factorial_pos n)]
    exact Nat.dvd_factorial (Nat.succ_pos _) hn
  have hlabel : L.label d p = L.label d q := by
    rw [← L.reduce d _ hdiv p, ← L.reduce d _ hdiv q, h]
  exact (hd (((L.coordinate d p).symm.trans (congrArg ZMod.toAddCircle hlabel)).trans
    (L.coordinate d q))).elim

end
end Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs
