-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/StageSelectors.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestColors
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSelectors
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.StageSeamCharts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReplaySemanticDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.JointEntries

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.StageSelectors

open DiskMatchingData DiskMatchingLedger PackedDiskMatching DiskWiring ColorBundle
open DiskReplay (PortKey)
open scoped Classical

variable (L : Ledger) (d : DiskReplay.Forest.Directory) (l : DiskReplay.Layout)

/-- The two independently stored tapes use the same layout and precisely
the same matching and forest words. -/
@[mk_iff aligns_iff] structure Aligns : Prop where
  before : d.before = L.before
  after : d.after = L.after
  moves : d.records = L.moves
  output : d.output = L.layout.output
  oldWidth : l.oldSize = L.layout.before
  outerWidth : l.outerPorts.length = L.layout.after
  size : l.size = Size L.layout

scoped instance : Decidable (Aligns L d l) := decidable_of_iff _ (aligns_iff ..).symm

variable {L d l} {neg : Bool} {k : PortKey} {S : DiskReplay.Joint.Side}

structure Row (L : Ledger) (neg : Bool) (k : PortKey) (S : DiskReplay.Joint.Side) where
  index : Fin L.before.size
  source : (L.transition index.val (k.bit == neg)).source = k.src
  target : (L.transition index.val (k.bit == neg)).target = S.matching
  selectors : DiskSelectors.Selects L.layout (L.transition index.val (k.bit == neg)) S.count S.selector

private theorem forest_row (h : Aligns L d l) (j : ℕ) (v : Bool) :
    DiskReplay.Forest.row d j v =
      ⟨(L.transition j v).target,(L.transition j v).root,(L.transition j v).closed⟩ := by
  simp only [DiskReplay.Forest.row,Ledger.transition,Ledger.record,h.moves,h.after]

theorem row_exists (h : Aligns L d l) (c : DiskReplay.Crossing) (ok : DiskReplay.Forest.OnRecord d c l k S) :
    Nonempty (Row L c.negative k S) := by
  obtain ⟨j,hj,src,target,count,slots⟩ := ok.index
  rw [h.before] at hj src
  simp only [forest_row h] at target count slots
  refine ⟨⟨⟨j,hj⟩,src,target.symm,count,?_⟩⟩
  intro i
  have hi : i.val < l.size := h.size.symm ▸ i.isLt
  have hg := slots i.val hi
  rw [h.outerWidth,h.output] at hg
  let p := S.selector.getD i.val 0
  by_cases small : p < L.layout.after
  · change (if p < L.layout.after then _ else _)
    rw [ite_eq_left small]
    simpa only [DiskReplay.Forest.selectorOK,← show p = S.selector.getD i.val 0 from rfl,small,ite_true,
      beq_iff_eq,DiskReplay.mate,rootAt,outputAt,digit] using hg
  · change (if p < L.layout.after then _ else _)
    rw [ite_eq_right small]
    have hr : p = L.layout.after ∧ S.count = 1 ∧
        rootAt (L.transition j (k.bit == c.negative)) i.val = (L.transition j (k.bit == c.negative)).closed := by
      simpa only [DiskReplay.Forest.selectorOK,← show p = S.selector.getD i.val 0 from rfl,small,ite_false,
        Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc,DiskReplay.mate,rootAt,digit] using hg
    exact ⟨by omega,hr.2.2⟩

variable {G : PackedDiskMatching.Layout} {m : Fin G.before → Fin G.before} {q : Fin 4 → Fin 4}

/-- A descriptor gives the actual matched outputs, number of new loops and
the input colors on every slot in the joint tensor block. -/
structure Describes (C : SeamChart (LedgerSeamChart.wiring G) m q) (S : DiskReplay.Joint.Side) : Prop where
  count : C.count = S.count
  mate : C.mate = SemanticDisk.packedMate S.matching
  slot : ∀ φ θ (i : Fin (Size G)), θ.val.val i =
    S.readColors φ (((C.colors φ θ).val) ∘ finCongr count.symm) i.val

theorem describes_row {T : Move} (F : ForestOK G T) (O : OutputOK G T)
    (dst : T.target = S.matching) (sel : DiskSelectors.Selects G T S.count S.selector) :
    Describes (LedgerSeamChart.recorded F O) S where
  count := sel.count_eq.symm
  mate := by rw [← dst]; exact (SemanticDisk.packedMate_eq O.newMatch).symm
  slot _ θ i := DiskSelectors.read sel F O θ i

variable {r : Bool} {i : Fin 31}

theorem describes_stage (H : (stage r i).Valid) (X : Row (stage r i) neg k S) :
    Describes (StageSeamCharts.charts r i H (SemanticDisk.packedMate k.src) (quadMate (k.bit == neg))) S := by
  let ix : MatchingDictionary.Index (stage r i) := (X.index,k.bit == neg)
  let checks := H ix.1 ix.2
  have old : SemanticDisk.packedMate k.src = (MatchingDictionary.input (stage r i) H ix).1 :=
    (congrArg SemanticDisk.packedMate X.source.symm).trans (SemanticDisk.packedMate_eq checks.2.2.oldMatch)
  erw [old]
  change Describes (StageSeamCharts.charts r i H (MatchingDictionary.input (stage r i) H ix).1
    (MatchingDictionary.input (stage r i) H ix).2) S
  rw [StageSeamCharts.on_record]
  exact describes_row checks.2.1 checks.2.2 X.target X.selectors

variable {F : Charts (LedgerSeamChart.wiring G)}

theorem extension_slot (D : Describes (F m q) S) {φ : Fin G.after → Bool} (h : Fits (F m q).mate φ)
    (u : Fin (F m q).count → Bool) (i : Fin (Size G)) :
    (F.extension m q h u).val i = S.readColors φ (u ∘ finCongr D.count.symm) i.val := by
  have e := D.slot φ (((F m q).colors φ).symm ⟨u,h⟩) i
  rwa [Equiv.apply_symm_apply] at e

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.StageSelectors
