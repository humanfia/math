import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.TightSections

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Submission.Lib.RectangularDiagrams

namespace WallGeometry.Indices

variable {V : Type*} {P : WallGeometry V}

private def cost [Fintype V] (a k : P.Indices) := ∑ v, Nat.dist (a.level v) (k.level v)

/-- One step toward a tight assignment contracts a cap or merely changes
the labels of a monotone pair of incident edges. -/
private theorem closer [Fintype V] [Nonempty V] (gen : P.Generic) (a k : P.Indices)
    (tight : k.Tight) (v : V) (ne : a.level v≠k.level v) {b : Bool} {G : Grid} (g : a.chart.reads b G) :
    ∃ (d : P.Indices) (H : Grid), cost d k<cost a k ∧ d.chart.reads b H ∧ Relation.EqvGen Move G H := by
  classical
  let j := if a.level v<k.level v then a.level v+1 else a.level v-1
  have height : P.height (j:ℤ)=P.altitude v := by
    have squeeze (x y : ℕ) (hx : P.height (x:ℤ)=P.altitude v) (hy : P.height (y:ℤ)=P.altitude v)
        (lo : x≤j) (hi : j≤y) : P.height (j:ℤ)=P.altitude v :=
      le_antisymm ((P.monotone (by exact_mod_cast hi : (j:ℤ)≤y)).trans_eq hy)
        (hx ▸ P.monotone (by exact_mod_cast lo : (x:ℤ)≤j))
    dsimp only [j]
    by_cases up : a.level v<k.level v
    · apply squeeze (a.level v) (k.level v) (a.represents v) (k.represents v) <;> simp [j,up]
    · apply squeeze (k.level v) (a.level v) (k.represents v) (a.represents v)
      · simp [j,up]
        omega
      · simp [j,up]
  let d := a.replace v j height
  have atV : d.level v=j := by simp [d,replace]
  have fixed (w : V) (e : w≠v) : d.level w=a.level w := by simp [d,replace,e]
  have decrease : cost d k<cost a k := by
    have diff : Nat.dist j (k.level v)<Nat.dist (a.level v) (k.level v) := by
      unfold j Nat.dist
      split <;> omega
    apply Finset.sum_lt_sum
    · intro w _
      by_cases eq : w=v
      · subst w
        exact atV ▸ diff.le
      · rw [fixed w eq]
    · exact ⟨v,Finset.mem_univ _,atV ▸ diff⟩
  refine ⟨d,?_⟩
  have cap (h : CapStretch d.cycle a.cycle v) :
      ∃ H, cost d k<cost a k ∧ d.chart.reads b H ∧ Relation.EqvGen Move G H := by
    let : Nonempty d.frame.chart.cycle.Columns := d.cycle.columns_nonempty
    obtain ⟨H,read,moves⟩ := (h.collapsed d.frame a.frame rfl rfl rfl).retract b (a.generic gen) g
    exact ⟨H,decrease,read,.symm _ _ moves⟩
  have forward (h : ThroughShift a.cycle d.cycle v) :
      ∃ H, cost d k<cost a k ∧ d.chart.reads b H ∧ Relation.EqvGen Move G H :=
    ⟨G,decrease,((h.chartEquiv a.frame d.frame rfl rfl rfl).reads_iff b G).mp g,.refl _⟩
  have backward (h : ThroughShift d.cycle a.cycle v) :
      ∃ H, cost d k<cost a k ∧ d.chart.reads b H ∧ Relation.EqvGen Move G H :=
    ⟨G,decrease,((h.chartEquiv d.frame a.frame rfl rfl rfl).reads_iff b G).mpr g,.refl _⟩
  have oa {w u : V} (lt : P.altitude w<P.altitude u) := (a.lt_iff lt.ne).mpr lt
  have od {w u : V} (lt : P.altitude w<P.altitude u) := (d.lt_iff lt.ne).mpr lt
  have leftNe : P.altitude (P.next.symm v)≠P.altitude v := by
    simpa only [P.next.apply_symm_apply] using (P.sloped (P.next.symm v)).symm
  have inc (up : a.level v<k.level v) : d.level v=a.level v+1 := by simp [atV,j,up]
  have dec (down : ¬a.level v<k.level v) : a.level v=d.level v+1 := by
    rw [atV,show j=a.level v-1 by simp [j,down]]
    omega
  rcases lt_or_gt_of_ne leftNe with low|high <;> rcases lt_or_gt_of_ne (P.sloped v) with lower|higher
  · have large := (tight v _ (a.represents v)).1 ⟨low,lower⟩
    exact cap ⟨rfl,fun w nw => (fixed w nw).symm,
      .inl ⟨od low,od lower,dec (by omega)⟩⟩
  · by_cases up : a.level v<k.level v
    · exact forward ⟨rfl,fixed,.inl ⟨oa low,oa higher,inc up⟩⟩
    · exact backward ⟨rfl,fun w nw => (fixed w nw).symm,.inl ⟨od low,od higher,dec up⟩⟩
  · by_cases up : a.level v<k.level v
    · exact backward ⟨rfl,fun w nw => (fixed w nw).symm,.inr ⟨od high,od lower,inc up⟩⟩
    · exact forward ⟨rfl,fixed,.inr ⟨oa high,oa lower,dec up⟩⟩
  · have small := (tight v _ (a.represents v)).2 ⟨high,higher⟩
    exact cap ⟨rfl,fun w nw => (fixed w nw).symm,.inr ⟨od high,od higher,inc (by omega)⟩⟩

private theorem tighten [Fintype V] [Nonempty V] (gen : P.Generic)
    (a k : P.Indices) (tight : k.Tight) {b : Bool} {G : Grid} (g : a.chart.reads b G) :
    ∃ H, k.chart.reads b H ∧ Relation.EqvGen Move G H := by
  suffices ∀ n (a : P.Indices) (G : Grid), cost a k=n → a.chart.reads b G →
      ∃ H, k.chart.reads b H ∧ Relation.EqvGen Move G H from this _ a G rfl g
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a G num read
    by_cases eq : ∀ v, a.level v=k.level v
    · exact ⟨G,ext eq ▸ read,.refl _⟩
    · obtain ⟨v,ne⟩ := not_forall.mp eq
      obtain ⟨d,H,lt,h,moves⟩ := closer gen a k tight v ne read
      obtain ⟨K,final,more⟩ := ih _ (num ▸ lt) d H rfl h
      exact ⟨K,final,.trans _ _ _ moves more⟩

/-- At a wall with transverse original edges, *every* allocation of
repeated height planes to polygon vertices gives equivalent grid readings. -/
theorem wall_moves [Fintype V] [Nonempty V] (gen : P.Generic) (a d : P.Indices)
    {b : Bool} {G H : Grid} (g : a.chart.reads b G) (h : d.chart.reads b H) :
    Relation.EqvGen Move G H := by
  obtain ⟨k,tight⟩ := a.exists_tight
  obtain ⟨U,read,first⟩ := tighten gen a k tight g
  obtain ⟨W,other,last⟩ := tighten gen d k tight h
  obtain rfl := k.chart.unique (k.generic gen) (k.tight_embedded tight) read other
  exact .trans _ _ _ first (.symm _ _ last)

end WallGeometry.Indices

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
