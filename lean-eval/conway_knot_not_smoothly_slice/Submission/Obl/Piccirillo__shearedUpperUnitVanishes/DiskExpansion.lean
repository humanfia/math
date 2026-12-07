-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskExpansion.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLocalEntry
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRows

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskExpansion.lean. -/

/-! Reindex the two terms of the tensor differential and the marked
projection on the actual live basis. A source contributes to an incoming row
only when its parent, smoothing and internal label all match. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Expansion

variable {F : Type*} [CommRing F]

def selected (j : ℕ) (w : ℕ → F) (ts : List Term) : F :=
  Rows.eval (fun i d => if i = j then w d else 0) ts

def measure (x : ℕ) (w : ℕ → F) (ts : List (ℕ × ℕ × ℤ)) : F :=
  (ts.map (fun p => if p.1 = x then (p.2.2 : F) * w p.2.1 else 0)).sum

theorem measure_output {n : ℕ} (φ : DiskValue.Color n) (A B : Joint.Side)
    (x : ℕ) (ts : List (ℕ × ℕ × ℤ)) :
    measure x (DiskValue.value φ A.matching B.matching) ts = Joint.output A B φ x ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    obtain ⟨i,d,z⟩ := p
    by_cases h : i = x <;> simp [measure,Joint.output,h] at ih ⊢ <;> rw [ih]

private theorem input_label_bound {s : Surface} {n f y : ℕ} {p : ℕ × ℕ × ℤ}
    (hp : p ∈ s.incoming n f y) : p.1 < 2^n := by
  obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp hp
  obtain ⟨i,_,he⟩ := List.mem_filterMap.mp hm
  dsimp only at he
  split at he
  · contradiction
  · cases he
    exact List.mem_range.mp hx

theorem geometry_bound (c : Crossing) (t : Table) (q : LiftKey) (p : ℕ × ℕ × ℤ)
    (hp : p ∈ (c.geometry t).incoming q) : p.1 < 2^((c.geometry t).ports ⟨q.src,q.low⟩).2 :=
  input_label_bound hp

theorem child_id_eq {c : Crossing} {t u : Table} {chart : IndexChart} {rows : Ops}
    (ex : Extension c t u chart.fromId chart.idOf rows) {parent : ℕ} (hp : parent < t.size)
    (hlive : t.live parent = true) (bit : Bool) {x : ℕ}
    (hx : x < 2^((c.geometry t).ports ⟨(t.vertex parent).matching,bit⟩).2) {j : ℕ} (hj : j < u.size) :
    chart.idOf ⟨parent,bit,x⟩ = j ↔ parent = (chart.fromId j).parent ∧
      bit = (chart.fromId j).bit ∧ x = (chart.fromId j).label := by
  have hm : (⟨parent,bit,x⟩ : Child) ∈ (c.geometry t).childrenOf t parent := by
    simp only [Ops.childrenOf,hlive,ite_true]
    apply List.mem_flatMap.mpr
    refine ⟨bit,by cases bit <;> simp,List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩⟩
  have inv := (ex.inRange parent hp _ hm).2
  constructor
  · intro e
    rw [e] at inv
    exact ⟨(congrArg Child.parent inv).symm,(congrArg Child.bit inv).symm,(congrArg Child.label inv).symm⟩
  · rintro ⟨ep,eb,ex'⟩
    rw [ep,eb,ex']
    exact ex.inverseOnChildren _ hj

private theorem selected_lifts (id : Child → ℕ) (a : Term) (bit : Bool) (z : Child) (j : ℕ)
    (w : ℕ → F) (scale : ℤ) (ts : List (ℕ × ℕ × ℤ))
    (key : ∀ p ∈ ts, id ⟨a.src,bit,p.1⟩ = j ↔ a.src = z.parent ∧ bit = z.bit ∧ p.1 = z.label) :
    selected j w (ts.map fun (x,d,f) => ⟨id ⟨a.src,bit,x⟩,d,scale*a.coeff*f⟩) =
      if a.src = z.parent ∧ bit = z.bit then (scale : F)*a.coeff*measure z.label w ts else 0 := by
  induction ts with
  | nil => simp [selected,Rows.eval,measure]
  | cons p ts ih =>
    rcases p with ⟨x,d,f⟩
    have ek := key _ List.mem_cons_self
    have tail := ih (fun p hp => key p (List.mem_cons_of_mem _ hp))
    simp only [selected,Rows.eval,List.map_cons,List.sum_cons,measure] at tail ⊢
    rw [tail]
    by_cases h : a.src = z.parent ∧ bit = z.bit
    · by_cases hx : x = z.label
      · have hey := ek.mpr ⟨h.1,h.2,hx⟩
        simp only [ite_eq_left h,ite_eq_left hx,ite_eq_left hey,Int.cast_mul]
        ring
      · have hey : id ⟨a.src,bit,x⟩ ≠ j := fun e => hx (ek.mp e).2.2
        simp only [ite_eq_left h,ite_eq_right hx,ite_eq_right hey,mul_zero,zero_add]
    · have hey : id ⟨a.src,bit,x⟩ ≠ j := fun e => h ⟨(ek.mp e).1,(ek.mp e).2.1⟩
      simp only [ite_eq_right h,ite_eq_right hey,mul_zero,zero_add]

theorem lift_selected_at {c : Crossing} {t u : Table} {chart : IndexChart} {rows : Ops}
    (ex : Extension c t u chart.fromId chart.idOf rows) (a : Term) (hvalid : Coverage.validTerm t a = true)
    (target : Matching) (low high : Bool) (y : ℕ) (scale : ℤ) {j : ℕ} (hj : j < u.size) (w : ℕ → F)
    (bound : ∀ p ∈ rows.incoming (Coverage.query t a target low high y),
      p.1 < 2^((c.geometry t).ports ⟨(t.vertex a.src).matching,low⟩).2) :
    let ops := rows
    let z := chart.fromId j
    selected j w (ops.lift t chart.idOf a target low high y scale) =
      if a.src = z.parent ∧ low = z.bit then
        (scale : F)*a.coeff*measure z.label w (ops.incoming (Coverage.query t a target low high y)) else 0 := by
  obtain ⟨hp,hl,_⟩ : a.src < t.size ∧ t.live a.src = true ∧ a.dots < 128 := by
    simpa [Coverage.validTerm,and_assoc] using hvalid
  let q := Coverage.query t a target low high y
  exact selected_lifts chart.idOf a low (chart.fromId j) j w scale (rows.incoming q)
    (fun p h => child_id_eq ex hp hl low (bound p h) hj)

theorem lift_selected {c : Crossing} {t u : Table} {chart : IndexChart}
    (ex : Extension c t u chart.fromId chart.idOf) (a : Term) (hvalid : Coverage.validTerm t a = true)
    (target : Matching) (low high : Bool) (y : ℕ) (scale : ℤ) {j : ℕ} (hj : j < u.size) (w : ℕ → F) :
    let ops := c.geometry t
    let z := chart.fromId j
    selected j w (ops.lift t chart.idOf a target low high y scale) =
      if a.src = z.parent ∧ low = z.bit then
        (scale : F)*a.coeff*measure z.label w (ops.incoming (Coverage.query t a target low high y)) else 0 :=
  lift_selected_at ex a hvalid target low high y scale hj w (geometry_bound c t _)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Expansion
