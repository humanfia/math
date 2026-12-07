-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, FilteredMinmax.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.RankTransport

/-! Relative action levels with bounded fillings, using chains in the ambient
space. Keeping each chain in the ambient space lets the ceiling change without
changing the chain in the comparisons. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration

open Set
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open Submission.Lib.ModTwoCompactSupports (map_carried)
open Submission.Lib.ModTwoRectangleHomology.BoxShell (pairBounds pairCycles)
open MorseFiltration

structure ActionFiltration (X : Type*) where
  exit : Set X
  action : X → ℝ

namespace ActionFiltration

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (A : ActionFiltration X) (B : ActionFiltration Y)

def sublevel (r : ℝ) : Set X := {x | x ∉ A.exit → A.action x ≤ r}

omit [TopologicalSpace X] in
theorem sublevel_mono : Monotone A.sublevel :=
  fun _ _ h _ hx he => (hx he).trans h

omit [TopologicalSpace X] in
theorem exit_subset (r : ℝ) : A.exit ⊆ A.sublevel r :=
  fun _ hx he => (he hx).elim

abbrev cycles (r : ℝ) (k : ℕ) := pairCycles (A.sublevel r) A.exit k
abbrev bounds (r : ℝ) (k : ℕ) := pairBounds (A.sublevel r) A.exit k

theorem bounds_mono {u v : ℝ} (h : u ≤ v) (k : ℕ) : A.bounds u k ≤ A.bounds v k := by
  intro z hz
  obtain ⟨b,hb,hd⟩ := (bounds_iff _).mp hz
  exact (bounds_iff _).mpr ⟨b,carried_mono (A.sublevel_mono h) _ hb,hd⟩

variable {A B}

/-- Cost bound on the live part of a pointed map. -/
structure Gain (f : C(X,Y)) (c : ℝ) : Prop where
  exit : MapsTo f A.exit B.exit
  cost : ∀ x, x ∉ A.exit → f x ∉ B.exit → B.action (f x) ≤ A.action x + c

theorem Gain.level {f : C(X,Y)} {c : ℝ} (h : Gain (A := A) (B := B) f c) (u : ℝ) :
    MapsTo f (A.sublevel u) (B.sublevel (u+c)) := by
  intro x hx he
  have hin : x ∉ A.exit := fun e => he (h.exit e)
  exact (h.cost x hin he).trans (add_le_add_left (hx hin) c)

theorem Gain.cycles {f : C(X,Y)} {c u : ℝ} (h : Gain (A := A) (B := B) f c)
    {k : ℕ} {z : Chains X (k+1)} (hz : z ∈ A.cycles u (k+1)) :
    inducedChain f (k+1) z ∈ B.cycles (u+c) (k+1) :=
  map_pair_cycles f (h.level u) h.exit hz

theorem Gain.bounds {f : C(X,Y)} {c u : ℝ} (h : Gain (A := A) (B := B) f c)
    {k : ℕ} {z : Chains X k} (hz : z ∈ A.bounds u k) :
    inducedChain f k z ∈ B.bounds (u+c) k :=
  map_pair_bounds f (h.level u) h.exit hz

theorem Gain.weaken {f : C(X,Y)} {c d : ℝ} (h : Gain (A := A) (B := B) f c)
    (hc : c ≤ d) : Gain (A := A) (B := B) f d :=
  ⟨h.exit,fun x hx hy => (h.cost x hx hy).trans (add_le_add_right hc _)⟩

theorem Gain.comp {Z : Type*} [TopologicalSpace Z] {D : ActionFiltration Z}
    {f : C(X,Y)} {g : C(Y,Z)} {c d : ℝ} (hg : Gain (A := B) (B := D) g d)
    (hf : Gain (A := A) (B := B) f c) : Gain (A := A) (B := D) (g.comp f) (c+d) := by
  refine ⟨hg.exit.comp hf.exit,fun x hx hz => ?_⟩
  have hy : f x ∉ B.exit := fun h => hz (hg.exit h)
  change D.action (g (f x)) ≤ A.action x + (c+d)
  simpa only [add_assoc] using (hg.cost _ hy hz).trans (add_le_add_left (hf.cost _ hx hy) d)

variable (A)

/-- Levels of representatives of the class of z, with all filling chains
carried at the specified ceiling. -/
def levels {k : ℕ} (v : ℝ) (z : Chains X k) : Set ℝ :=
  {u | ∃ w, w ∈ carried (A.sublevel u) k ∧ w-z ∈ A.bounds v k}

def value {k : ℕ} (v : ℝ) (z : Chains X k) : ℝ := sInf (A.levels v z)

theorem mem_levels {k : ℕ} (v : ℝ) {u : ℝ} {z : Chains X k}
    (hz : z ∈ carried (A.sublevel u) k) : u ∈ A.levels v z :=
  ⟨z,hz,by simp⟩

theorem levels_mono {k : ℕ} {u v : ℝ} (h : u ≤ v) (z : Chains X k) :
    A.levels u z ⊆ A.levels v z :=
  fun _ ⟨w,hw,hr⟩ => ⟨w,hw,A.bounds_mono h _ hr⟩

theorem value_anti {k : ℕ} {u v : ℝ} (h : u ≤ v) {z : Chains X k}
    (hn : (A.levels u z).Nonempty) (hb : BddBelow (A.levels v z)) :
    A.value v z ≤ A.value u z :=
  csInf_le_csInf hb hn (A.levels_mono h z)

variable {A}

theorem Gain.map_level {k : ℕ} {f : C(X,Y)} {c u v r : ℝ}
    (h : Gain (A := A) (B := B) f c) (hc : u+c ≤ v)
    {z : Chains X k} {w : Chains Y k} (hw : inducedChain f k z - w ∈ B.bounds v k)
    (hr : r ∈ A.levels u z) : r+c ∈ B.levels v w := by
  obtain ⟨y,hy,hz⟩ := hr
  refine ⟨inducedChain f k y,map_carried f (h.level r) hy,?_⟩
  simpa only [map_sub,sub_add_sub_cancel] using
    (B.bounds v k).add_mem (B.bounds_mono hc k (h.bounds hz)) hw

theorem Gain.value_le {k : ℕ} {f : C(X,Y)} {c u v : ℝ}
    (h : Gain (A := A) (B := B) f c) (hc : u+c ≤ v)
    {z : Chains X k} {w : Chains Y k} (hw : inducedChain f k z - w ∈ B.bounds v k)
    (hn : (A.levels u z).Nonempty) (hb : BddBelow (B.levels v w)) :
    B.value v w ≤ A.value u z + c := by
  apply sub_le_iff_le_add.mp
  apply le_csInf hn
  intro r hr
  exact sub_le_iff_le_add.mpr (csInf_le hb (h.map_level hc hw hr))

variable (A)

theorem bd_of_bounds {k : ℕ} {v : ℝ} {z : Chains X (k+1)} (h : z ∈ A.bounds v (k+1)) :
    bd X k z ∈ carried A.exit k := by
  obtain ⟨b,_,hd⟩ := (bounds_iff _).mp h
  have hh := bd_carried (show z-bd X (k+1) b ∈ carried A.exit (k+1) from hd)
  simpa only [map_sub,bd_bd,sub_zero] using hh

/-- Every narrow band about an interior minimax level has relative homology
in the tested degree. The reserve is used only for the upper bound on fillings. -/
theorem band {k : ℕ} {z : Chains X (k+1)} {u v top : ℝ}
    (hz : bd X k z ∈ carried A.exit k) (hn : (A.levels top z).Nonempty)
    (hb : BddBelow (A.levels top z)) (hu : u < A.value top z)
    (hv : A.value top z < v) (ht : v ≤ top) :
    ¬ExactPair (A.sublevel v) (A.sublevel u) (k+1) := by
  obtain ⟨r,⟨w,hw,hrel⟩,hr⟩ := exists_lt_of_csInf_lt hn hv
  intro h
  have hbd : bd X k w ∈ carried A.exit k := by
    simpa only [map_sub,sub_add_cancel] using (carried A.exit k).add_mem (A.bd_of_bounds hrel) hz
  obtain ⟨b,hb',hsub⟩ := (bounds_iff _).mp <| h
    ⟨carried_mono (A.sublevel_mono hr.le) _ hw,carried_mono (A.exit_subset u) _ hbd⟩
  have hfill : bd X (k+1) b ∈ A.bounds top (k+1) :=
    le_sup_left (α := Submodule F (Chains X (k+1))) ⟨b,carried_mono (A.sublevel_mono ht) _ hb',rfl⟩
  apply hu.not_ge
  apply csInf_le hb
  refine ⟨w-bd X (k+1) b,hsub,?_⟩
  simpa only [sub_right_comm] using (A.bounds top (k+1)).sub_mem hrel hfill

/-- If the map carries the source class to the target within its reserve, it
has a live point crossing between any strict approximations to their values. -/
theorem crossing (B : ActionFiltration Y) {f : C(X,Y)} {k : ℕ} {c u v l r : ℝ}
    (h : Gain (A := A) (B := B) f c) (hc : u+c ≤ v)
    {z : Chains X k} {w : Chains Y k} (hw : inducedChain f k z - w ∈ B.bounds v k)
    (hn : (A.levels u z).Nonempty) (hb : BddBelow (B.levels v w))
    (hl : A.value u z < l) (hr : r < B.value v w) :
    ∃ x, x ∉ A.exit ∧ A.action x < l ∧ f x ∉ B.exit ∧ r < B.action (f x) := by
  obtain ⟨t,⟨y,hy,he⟩,ht⟩ := exists_lt_of_csInf_lt hn hl
  by_contra hno
  have hm : MapsTo f (A.sublevel t) (B.sublevel r) := by
    intro x hx hy'
    have hx' : x ∉ A.exit := fun e => hy' (h.exit e)
    exact le_of_not_gt fun e => hno ⟨x,hx',(hx hx').trans_lt ht,hy',e⟩
  apply hr.not_ge
  apply csInf_le hb
  refine ⟨inducedChain f k y,map_carried f hm hy,?_⟩
  simpa only [map_sub,sub_add_sub_cancel] using
    (B.bounds v k).add_mem (B.bounds_mono hc _ (h.bounds he)) hw

end ActionFiltration

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration
