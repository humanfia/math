-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskVectors.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskParity

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskVectors.lean. -/

/-! Parallel evaluation on one bit per boundary coloring. A cell records
a value and the set of assignments that have it. Identical values share a
cell. Addition and multiplication are ordinary operations on those values. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Vectors

abbrev Cells (α : Type) := List (ℕ × α)

def Holds {α : Type} (xs : Cells α) (d : ℕ) (v : α) : Prop :=
  ∃ c ∈ xs, c.1.testBit d = true ∧ c.2 = v

def const (w : ℕ) {α : Type} (v : α) : Cells α := [(Parity.full w,v)]

theorem const_at {w d : ℕ} (hd : d < 2^w) {α : Type} (v : α) : Holds (const w v) d v :=
  ⟨_,List.mem_cons_self,by simp [Parity.full,hd],rfl⟩

def insert {α : Type} [DecidableEq α] (m : ℕ) (v : α) : Cells α → Cells α
  | [] => [(m,v)]
  | (k,u)::xs => if v = u then (m ||| k,u)::xs else (k,u)::insert m v xs

private theorem insert_new {α : Type} [DecidableEq α] {m d : ℕ} (hm : m.testBit d = true)
    (v : α) (xs : Cells α) : Holds (insert m v xs) d v := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self,hm,rfl⟩
  | cons p xs ih =>
    rcases p with ⟨k,u⟩
    by_cases h : v = u
    · subst u
      exact ⟨(m ||| k,v),by simp [insert],by simp [hm],rfl⟩
    · obtain ⟨p,hp,hb,hv⟩ := ih
      exact ⟨p,by simp [insert,h,hp],hb,hv⟩

private theorem insert_old {α : Type} [DecidableEq α] (m : ℕ) (v : α) {xs : Cells α}
    {d : ℕ} {z : α} (hz : Holds xs d z) : Holds (insert m v xs) d z := by
  induction xs with
  | nil => simp [Holds] at hz
  | cons p xs ih =>
    rcases p with ⟨k,u⟩
    obtain ⟨p,hp,hm,hv⟩ := hz
    rcases List.mem_cons.mp hp with rfl|ht
    · by_cases h : v = u
      · exact ⟨(m ||| k,u),by simp [insert,h],by simp [Nat.testBit_or,hm],hv⟩
      · exact ⟨(k,u),by simp [insert,h],hm,hv⟩
    · by_cases h : v = u
      · exact ⟨p,by simp [insert,h,ht],hm,hv⟩
      · obtain ⟨y,hy,hb,he⟩ := ih ⟨p,ht,hm,hv⟩
        exact ⟨y,by simp [insert,h,hy],hb,he⟩

def compress {α : Type} [DecidableEq α] (xs : Cells α) : Cells α :=
  xs.foldr (fun (m,v) ys => if m = 0 then ys else insert m v ys) []

theorem compress_at {α : Type} [DecidableEq α] {xs : Cells α} {d : ℕ} {v : α}
    (h : Holds xs d v) : Holds (compress xs) d v := by
  induction xs with
  | nil => simpa [compress] using h
  | cons p xs ih =>
    rcases p with ⟨m,z⟩
    obtain ⟨p,hp,hb,hv⟩ := h
    rcases List.mem_cons.mp hp with rfl|ht
    · have hn : m ≠ 0 := by rintro rfl; simp at hb
      change z = v at hv
      subst v
      simpa [compress,hn] using insert_new hb z (compress xs)
    · have old := ih ⟨p,ht,hb,hv⟩
      by_cases hn : m = 0
      · simpa [compress,hn] using old
      · simpa [compress,hn] using insert_old m z old

def map {α β : Type} (f : α → β) (xs : Cells α) : Cells β := xs.map (fun (m,v) => (m,f v))

theorem map_at {α β : Type} (f : α → β) {xs : Cells α} {d : ℕ} {v : α}
    (h : Holds xs d v) : Holds (map f xs) d (f v) := by
  obtain ⟨⟨m,u⟩,hm,hb,rfl⟩ := h
  exact ⟨_,List.mem_map.mpr ⟨_,hm,rfl⟩,hb,rfl⟩

def zip {α β γ : Type} [DecidableEq γ] (f : α → β → γ) (xs : Cells α) (ys : Cells β) : Cells γ :=
  compress (xs.flatMap fun x => ys.filterMap fun y =>
    let m := x.1 &&& y.1
    if m = 0 then none else some (m,f x.2 y.2))

theorem zip_at {α β γ : Type} [DecidableEq γ] (f : α → β → γ) {xs : Cells α} {ys : Cells β}
    {d : ℕ} {a : α} {b : β} (ha : Holds xs d a) (hb : Holds ys d b) : Holds (zip f xs ys) d (f a b) := by
  obtain ⟨⟨k,x⟩,hx,hk,rfl⟩ := ha
  obtain ⟨⟨l,y⟩,hy,hl,rfl⟩ := hb
  have hc : (k &&& l).testBit d = true := by simp [hk,hl]
  have hn : k &&& l ≠ 0 := by intro h; simp [h] at hc
  apply compress_at
  exact ⟨(k &&& l,f x y),List.mem_flatMap.mpr ⟨_,hx,List.mem_filterMap.mpr ⟨_,hy,by simp [hn]⟩⟩,hc,rfl⟩

def restrict {α : Type} (bits : ℕ) (xs : Cells α) : Cells α := xs.filterMap fun (k,v) =>
  let m := k &&& bits
  if m = 0 then none else some (m,v)

theorem restrict_at {α : Type} {xs : Cells α} {bits d : ℕ} {v : α} (h : Holds xs d v)
    (hb : bits.testBit d = true) : Holds (restrict bits xs) d v := by
  obtain ⟨⟨k,u⟩,hu,hk,rfl⟩ := h
  have hc : (k &&& bits).testBit d = true := by simp [hk,hb]
  have hn : k &&& bits ≠ 0 := by intro hz; simp [hz] at hc
  exact ⟨(k &&& bits,u),List.mem_filterMap.mpr ⟨_,hu,by simp [hn]⟩,hc,rfl⟩

def branch {α : Type} (w bits : ℕ) (t e : Cells α) : Cells α :=
  restrict bits t ++ restrict (Parity.full w ^^^ bits) e

theorem branch_at {α : Type} {w d bits : ℕ} (hd : d < 2^w) {t e : Cells α} {x y : α}
    (ht : Holds t d x) (he : Holds e d y) : Holds (branch w bits t e) d (if bits.testBit d then x else y) := by
  cases h : bits.testBit d
  · obtain ⟨p,hm,hb,hv⟩ := restrict_at he (bits := Parity.full w ^^^ bits) (by simp [Parity.full,hd,h])
    exact ⟨p,List.mem_append_right _ hm,hb,hv⟩
  · obtain ⟨p,hm,hb,hv⟩ := restrict_at ht h
    exact ⟨p,List.mem_append_left _ hm,hb,hv⟩

def agrees {α : Type} [DecidableEq α] (xs ys : Cells α) : Bool :=
  xs.all fun x => ys.all fun y => x.1 &&& y.1 == 0 || decide (x.2 = y.2)

theorem agrees_at {α : Type} [DecidableEq α] {d : ℕ} {xs ys : Cells α} {x y : α}
    (h : agrees xs ys = true) (hx : Holds xs d x) (hy : Holds ys d y) : x = y := by
  obtain ⟨a,ha,hb,rfl⟩ := hx
  obtain ⟨b,hc,he,rfl⟩ := hy
  obtain heq|heq := Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hc)
  · have hm : (a.1 &&& b.1).testBit d = true := by simp [hb,he]
    rw [beq_iff_eq.mp heq] at hm
    simp at hm
  · exact of_decide_eq_true heq

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Vectors
