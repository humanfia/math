-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskParity.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskTable

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskParity.lean. -/

/-! Evaluate a disk's parity equations on all boundary-dot assignments at
once. Bit d of a mask refers to the assignment with boundary dots d. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

namespace Parity

def full (w : ℕ) := 2^(2^w) - 1

/-- Alternating blocks of 2^i zero bits and 2^i one bits. -/
def column (w i : ℕ) : ℕ :=
  let length := 2^(2^i)
  (full w / (length + 1)) * length

-- The disk frontiers use at most eight dot slots. This small universal
-- table check is independent of the knot and the two reduction traces.
private theorem column_bits : ∀ w i : Fin 9, ∀ d : Fin (2^w.val), i.val < w.val →
    (column w i).testBit d = d.val.testBit i := by decide +kernel

private theorem full_at {w d : ℕ} (hd : d < 2^w) : (full w).testBit d = true := by
  simp [full,hd]

/-- Bit columns with an out-of-range index evaluate to false on every
assignment. This form can be used directly with packed selector data. -/
def variableMask (w i : ℕ) := if i < w then column w i else 0

theorem variableMask_at {w d : ℕ} (hw : w ≤ 8) (hd : d < 2^w) (i : ℕ) :
    (variableMask w i).testBit d = d.testBit i := by
  by_cases hi : i < w
  · rw [variableMask,ite_eq_left hi]
    exact column_bits ⟨w,by omega⟩ ⟨i,by omega⟩ ⟨d,hd⟩ hi
  · simp [variableMask,hi,Nat.testBit_lt_two_pow (hd.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ i)))]

/-- Mask giving the unit labels in a slot of the combined boundary and
internal output. The internal label y is fixed across the mask. -/
def units (w y i : ℕ) : ℕ :=
  if i < w then full w ^^^ column w i
  else if y.testBit (i-w) then 0 else full w

private theorem units_at {w d : ℕ} (hw : w ≤ 8) (hd : d < 2^w) (y i : ℕ) :
    (units w y i).testBit d = !(((y <<< w) ||| d).testBit i) := by
  by_cases h : i < w
  · have hc := column_bits ⟨w,by omega⟩ ⟨i,by omega⟩ ⟨d,hd⟩ h
    simp [units,h,Nat.testBit_xor,full_at hd,show (column w i).testBit d = d.testBit i from hc,
      Nat.testBit_shiftLeft,show ¬ i ≥ w by omega]
  · have hi := Nat.testBit_lt_two_pow (hd.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ i)))
    simp [units,h,Nat.testBit_shiftLeft,show i ≥ w by omega,hi]
    cases hy : y.testBit (i-w) <;> simp [full_at hd]

def foldMask (p : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i::is => p i ^^^ foldMask p is

private theorem foldMask_at (p : ℕ → ℕ) (is : List ℕ) (d : ℕ) :
    (foldMask p is).testBit d = decide (is.countP (fun i => (p i).testBit d) % 2 = 1) := by
  induction is with
  | nil => simp [foldMask]
  | cons i is ih =>
    rw [foldMask,Nat.testBit_xor,ih,List.countP_cons]
    by_cases h : (p i).testBit d = true
    · by_cases hn : is.countP (fun i => (p i).testBit d) % 2 = 1
      · have hx : (is.countP (fun i => (p i).testBit d) + 1) % 2 ≠ 1 := by omega
        simp [h,hn,hx]
      · have hx : (is.countP (fun i => (p i).testBit d) + 1) % 2 = 1 := by omega
        simp [h,hn,hx]
    · simp [Bool.eq_false_iff.mpr h]

def groupMask (w f h x y : ℕ) (g : Group) : ℕ :=
  let v := foldMask (units w y) g.outputs
  let t := g.genus + g.first.countP f.testBit + g.second.countP h.testBit + g.inputs.countP x.testBit
  if t % 2 = 1 then full w ^^^ v else v

private theorem group_at {w d : ℕ} (hw : w ≤ 8) (hd : d < 2^w) (f h x y : ℕ) (g : Group) :
    (if (groupMask w f h x y g).testBit d then (2:ℤ)^g.genus else 0) =
      g.value f h x ((y <<< w) ||| d) := by
  have eqf : (fun i => (units w y i).testBit d) = (fun i => !(((y <<< w) ||| d).testBit i)) :=
    funext (units_at hw hd y)
  let t := g.genus + g.first.countP f.testBit + g.second.countP h.testBit + g.inputs.countP x.testBit
  let k := g.outputs.countP (fun i => !((y <<< w ||| d).testBit i))
  simp only [Group.value,beq_iff_eq]
  change (if (groupMask w f h x y g).testBit d then _ else _) =
    (if (t+k)%2 = 1 then _ else _)
  have hf : (foldMask (units w y) g.outputs).testBit d = decide (k%2 = 1) := by
    rw [foldMask_at,eqf]
  unfold groupMask
  change (if (if t%2 = 1 then full w ^^^ foldMask (units w y) g.outputs
      else foldMask (units w y) g.outputs).testBit d then _ else _) = _
  by_cases ht : t%2 = 1 <;> by_cases hk : k%2 = 1
  all_goals first
    | have hp : (t+k)%2 = 1 := by omega
      simp [ht,hk,hp,Nat.testBit_xor,full_at hd,hf]
    | have hp : (t+k)%2 ≠ 1 := by omega
      simp [ht,hk,hp,Nat.testBit_xor,full_at hd,hf]

def system (w f h x y : ℕ) : List Group → ℕ × ℤ
  | [] => (full w,1)
  | g::gs =>
    let (v,c) := system w f h x y gs
    (v &&& groupMask w f h x y g, (2:ℤ)^g.genus * c)

private theorem system_at {w d : ℕ} (hw : w ≤ 8) (hd : d < 2^w) (f h x y : ℕ) (gs : List Group) :
    (if (system w f h x y gs).1.testBit d then (system w f h x y gs).2 else 0) =
      (gs.map (fun g => g.value f h x ((y <<< w) ||| d))).prod := by
  induction gs with
  | nil => simp [system,full_at hd]
  | cons g gs ih =>
    rw [List.map_cons,List.prod_cons,← ih,← group_at hw hd f h x y g]
    simp only [system, Nat.testBit_and]
    cases (system w f h x y gs).1.testBit d <;> cases (groupMask w f h x y g).testBit d <;> simp

def incoming (s : Surface) (n f y : ℕ) : List (ℕ × ℕ × ℤ) :=
  if s.boundaryCount ≤ 8 then
    (List.range (2^n)).flatMap fun x =>
      let (v,c) := system s.boundaryCount f 0 x y s.groups
      (List.range (2^s.boundaryCount)).filterMap fun d =>
        if v.testBit d && c != 0 then some (x,d,c) else none
  else s.incoming n f y

theorem incoming_eq (s : Surface) (n f y : ℕ) : incoming s n f y = s.incoming n f y := by
  unfold incoming
  split <;> rename_i hw
  · apply List.flatMap_congr
    intro x _
    apply List.filterMap_congr
    intro d hd
    have he := system_at hw (List.mem_range.mp hd) f 0 x y s.groups
    change (if _ then _ else _) = s.value f 0 x ((y <<< s.boundaryCount) ||| d) at he
    simp only
    rw [← he]
    cases (system s.boundaryCount f 0 x y s.groups).1.testBit d <;> simp
  · rfl

/-- The outgoing dot coefficients of a vertical composite have no internal
circle labels, and are indexed in increasing dot-mask order. -/
def coefficients (s : Surface) (f h : ℕ) : List (ℕ × ℤ) :=
  (List.range (2^s.boundaryCount)).filterMap fun d =>
    let c := s.value f h 0 d
    if c == 0 then none else some (d,c)

def product (s : Surface) (f h : ℕ) : List (ℕ × ℤ) :=
  if s.boundaryCount ≤ 8 then
    let (v,c) := system s.boundaryCount f h 0 0 s.groups
    (List.range (2^s.boundaryCount)).filterMap fun d =>
      if v.testBit d && c != 0 then some (d,c) else none
  else coefficients s f h

theorem product_eq (s : Surface) (f h : ℕ) : product s f h = coefficients s f h := by
  unfold product
  split <;> rename_i hw
  · apply List.filterMap_congr
    intro d hd
    have he := system_at hw (List.mem_range.mp hd) f h 0 0 s.groups
    simp only [Nat.zero_shiftLeft,Nat.zero_or] at he
    change (if _ then _ else _) = s.value f h 0 d at he
    dsimp only
    rw [← he]
    cases (system s.boundaryCount f h 0 0 s.groups).1.testBit d <;> simp
  · rfl

theorem coefficients_eq_apply (s : Surface) (f h : ℕ) (closed : s.outputCount = 0) :
    coefficients s f h = (s.apply f h 0).map Prod.snd := by
  unfold coefficients Surface.apply
  rw [closed,Nat.add_zero,List.map_filterMap]
  apply List.filterMap_congr
  intro d hd
  simp only [Nat.mod_eq_of_lt (List.mem_range.mp hd)]
  split <;> rfl

end Parity
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
