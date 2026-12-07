-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ProductUnit.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShape

/- Adapted from this LOT tree, o103/x0220 at d94d3b95,
Assembly/Companion/Rank/ProductUnit.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ProductPhase

open DiskValue Vectors

private theorem agrees_one (w m : ℕ) :
    agrees (zip (·+·) (signed w m (1:ℤ)) (const w 0))
      (branch w (Parity.full w) (signed w m 1) (const w 0)) = true := by
  let F := Parity.full w
  let P := F &&& m
  let N := F &&& (F ^^^ m)
  have pf : P &&& F = P := by
    apply Nat.eq_of_testBit_eq
    intro d
    cases e : F.testBit d <;> simp [P,Nat.testBit_and,e]
  have nf : N &&& F = N := by
    apply Nat.eq_of_testBit_eq
    intro d
    cases e : F.testBit d <;> simp [N,Nat.testBit_and,e]
  have pn : P &&& N = 0 := by
    apply Nat.eq_of_testBit_eq
    intro d
    cases e : F.testBit d <;> cases r : m.testBit d <;>
      simp [P,N,Nat.testBit_and,Nat.testBit_xor,e,r]
  have np := (Nat.and_comm N P).trans pn
  have splitSigned : signed w m (1:ℤ) =
      (if P = 0 then [] else [(P,-1)]) ++ (if N = 0 then [] else [(N,1)]) := by
    by_cases hp : P = 0 <;> by_cases hn : N = 0 <;>
      simp [signed,branch,restrict,const,← show F = Parity.full w from rfl,← show P = F &&& m from rfl,
        ← show N = F &&& (F ^^^ m) from rfl,hp,hn]
  rw [splitSigned]
  by_cases hp : P = 0 <;> by_cases hn : N = 0 <;>
    simp [zip,const,branch,restrict,compress,Vectors.insert,agrees,← show F = Parity.full w from rfl,
      hp,hn,pf,nf,pn,np]

/-- A single unit coefficient has support on every exterior coloring. The
component indices also determine when the middle matching allows every color. -/
def middleOK (n a b c : ℕ) (outer : ColorShape) : Bool :=
  b == a || b == c || (List.finRange n).all fun i => outer.slot (partner b i) == outer.slot i

private theorem middle_full {n a b c : ℕ} {O : ColorShape} (o : O.Correct n a c)
    (ok : middleOK n a b c O = true) : fitsMask O.count (@O.column n) b = Parity.full O.count := by
  have same (i : Fin n) : O.slot (partner b i) = O.slot i := by
    simp only [middleOK,Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at ok
    rcases ok with (rfl|rfl)|h
    · exact (o.ports i).2.1
    · exact (o.ports i).2.2
    · exact h i (List.mem_finRange i)
  have fold (xs : List (Fin n)) :
      meet O.count (fun i : Fin n => eqMask O.count (O.column (partner b i)) (O.column i)) xs =
        Parity.full O.count := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      change eqMask O.count (O.column (partner b i)) (O.column i) &&& _ = _
      change eqMask O.count (O.column (partner b i)) (O.column i) &&& meet _ _ xs = _
      rw [ih]
      simp [eqMask,ColorShape.column,same]
  exact fold _

def dotMask {n : ℕ} (cols : PortBits n) (d : ℕ) (fs : List ColorShape.FacePower) :=
  if d = 0 then 0 else ColorShape.negative cols d fs

private theorem dot_eq {n : ℕ} (cols : PortBits n) (d : ℕ) (fs : List ColorShape.FacePower) :
    dotMask cols d fs = ColorShape.negative cols d fs := by
  by_cases h : d = 0
  · subst d
    simp only [dotMask,ite_true]
    induction fs with
    | nil => rfl
    | cons x xs ih => rcases x with ⟨⟨r,k⟩,i⟩; simpa [ColorShape.negative] using ih
  · simp [dotMask,h]

def unitMasks (n a b c f g d : ℕ) (O U V : ColorShape) : Bool :=
  let cols := @O.column n
  let input := (ColorShape.weights cols U.faces).add (ColorShape.weights cols V.faces)
  let out := ColorShape.weights cols O.faces
  let sign := ((dotMask cols f U.faces ^^^ dotMask cols g V.faces) ^^^ input.black.2) ^^^ out.black.2
  middleOK n a b c O && decide (input.total = out.total ∧ input.black.1 = out.black.1 ∧
    sign = dotMask cols d O.faces)

theorem unitMasks_sound {n a b c f g d : ℕ} {O U V : ColorShape} (o : O.Correct n a c)
    (ok : unitMasks n a b c f g d O U V = true) : cachedCompare n b f g O U V [(d,1)] = true := by
  obtain ⟨mid,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨total,black,dots⟩ := of_decide_eq_true rest
  simp only [dot_eq] at dots
  unfold cachedCompare
  dsimp only
  rw [middle_full o mid,total,black,dots]
  simp only [Nat.sub_self,Nat.zero_div,Nat.mul_zero,Nat.add_zero,show (2:ℤ)^0 = 1 by decide,Nat.xor_self,Nat.and_zero,
    beq_self_eq_true,decide_true,Bool.true_and,ColorShape.polynomial]
  exact agrees_one _ _

/-- Use the direct character test for a single unit term. The general
polynomial comparison handles every other product. -/
def checkedCompare (n a b c f g : ℕ) (O U V : ColorShape) (terms : List (ℕ × ℤ)) : Bool :=
  match terms with
  | [(d,1)] => unitMasks n a b c f g d O U V || cachedCompare n b f g O U V terms
  | _ => cachedCompare n b f g O U V terms

theorem checkedCompare_sound {n a b c f g : ℕ} {O U V : ColorShape} {ts : List (ℕ × ℤ)}
    (o : O.Correct n a c) (ok : checkedCompare n a b c f g O U V ts = true) :
    cachedCompare n b f g O U V ts = true := by
  unfold checkedCompare at ok
  split at ok
  · exact (Bool.or_eq_true_iff.mp ok).elim (unitMasks_sound o) id
  · exact ok

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ProductPhase
