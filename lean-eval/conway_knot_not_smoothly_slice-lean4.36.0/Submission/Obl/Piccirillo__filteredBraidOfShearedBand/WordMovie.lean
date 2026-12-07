import Submission.Obl.Piccirillo__filteredBraidOfShearedBand.GridBraid

namespace Submission.Obl.Piccirillo__filteredBraidOfShearedBand

open Submission.Lib Submission.Lib.RibbonPresentation

def reducedWord : List ℤ :=
  [-6,-7,-8,5,4,3,-2,-3,-4,3,2,-1,-2,-3,2,1,2,7,6,5,4,7,6,5,4,-3,-4,-5,-6,
   -7,6,5,4,3,-2,-3,-4,-5,-6,5,4,-1,8,7,-6,-7,-8,7,6,-2,3,-4,-5,-6,-7,
   -4,-5,-6,-3,-4,-5,-5]

private abbrev diagram (w : List ℤ) : Diagram := ⟨9, w⟩

private structure Rule where
  before : List ℤ
  after : List ℤ
  move : ∀ (p q : List ℤ),
    Move (diagram (p ++ before ++ q)) (diagram (p ++ after ++ q)) 0 ∨
    Move (diagram (p ++ after ++ q)) (diagram (p ++ before ++ q)) 0

private def Rule.reverse (r : Rule) : Rule := ⟨r.after, r.before, fun p q => (r.move p q).symm⟩

private def erasePair (g : ℤ) : Rule :=
  ⟨[g,-g], [], fun p q => Or.inl (by simpa using Move.cancel 9 p q g)⟩

private def exchange (g h : ℤ) (far : g.natAbs + 1 < h.natAbs) : Rule :=
  ⟨[g,h], [h,g], fun p q => Or.inl (Move.commute 9 p q g h far)⟩

private def triple (i : ℕ) : Rule :=
  ⟨[(i : ℤ),i+1,i], [(i : ℤ)+1,i,i+1], fun p q => Or.inl (Move.braid 9 p q i)⟩

/-- The current word together with the whole movie from the grid reading. -/
private abbrev Frame := {w : List ℤ // Movie (diagram gridWord) (diagram w) 0}

private def atCut (f : Frame) (i : ℕ) (r : Rule) : Option Frame :=
  let p := f.val.take i
  let q := f.val.drop (i + r.before.length)
  let next := p ++ r.after ++ q
  if h : f.val = p ++ r.before ++ q then
    if legal : ∀ g ∈ next, 0 < g.natAbs ∧ g.natAbs < 9 then
      some ⟨next, f.property.snoc (h ▸ r.move p q) ⟨Nat.succ_pos 8, legal⟩⟩
    else none
  else none

private inductive Edit
  | rotate (i : ℕ)
  | swap (i : ℕ)
  | cancel (i : ℕ)
  | insert (i : ℕ) (g : ℤ)
  | braid (i : ℕ)

private def advance (f : Frame) : Edit → Option Frame
  | .rotate i =>
    let p := f.val.take i
    let q := f.val.drop i
    have h : p ++ q = f.val := List.take_append_drop i _
    if legal : ∀ g ∈ q ++ p, 0 < g.natAbs ∧ g.natAbs < 9 then
      some ⟨q ++ p, f.property.snoc (Or.inl (h ▸ Move.cyclic 9 p q))
        ⟨Nat.succ_pos 8, legal⟩⟩
    else none
  | .cancel i => atCut f i (erasePair (f.val.getD i 0))
  | .insert i g => atCut f i (erasePair g).reverse
  | .swap i =>
    let g := f.val.getD i 0
    let h := f.val.getD (i+1) 0
    if far : g.natAbs + 1 < h.natAbs then atCut f i (exchange g h far)
    else if far : h.natAbs + 1 < g.natAbs then atCut f i (exchange h g far).reverse
    else none
  | .braid i =>
    let a := (f.val.getD i 0).toNat
    let b := (f.val.getD (i+1) 0).toNat
    atCut f i (if a < b then triple a else (triple b).reverse)

/-- Commute two adjacent blocks of lengths n and m. Each individual crossing
of letters still passes the distant-generator test in advance. -/
private def swapBlocks (i n m : ℕ) : List Edit :=
  (List.range m).flatMap fun j =>
    (List.range n).reverse.map (fun k => .swap (i+j+k))

private def reduction : List Edit :=
  -- Cycle to the fifth cut and bring a 1 next to its inverse.
  [.rotate 5] ++ swapBlocks 53 1 17 ++ [.cancel 70] ++
  -- Collect the low-index letters. Twice use g h (-g) (-h) = (-h) g.
  swapBlocks 7 3 7 ++ swapBlocks 19 9 2 ++
  [.swap 18, .insert 15 (-1), .braid 16, .cancel 18, .cancel 17,
   .swap 14, .insert 15 (-2), .braid 16, .cancel 18, .cancel 17] ++
  swapBlocks 7 7 1 ++ swapBlocks 24 2 4 ++
  -- Clean the remaining conjugate on strands 6 to 9. The inserted pairs
  -- implement the inverse braid relations with two positive triples.
  [.swap 29, .insert 33 7, .insert 34 8, .insert 35 7, .braid 33,
   .cancel 32, .cancel 31, .cancel 30, .cancel 32,
   .insert 31 6, .insert 32 7, .insert 33 6, .braid 31,
   .cancel 30, .cancel 29, .cancel 28, .swap 31, .cancel 30, .rotate 28]

private def finalFrame : Option Frame :=
  reduction.foldlM advance ⟨gridWord, .refl _ ⟨by decide, gridBraid.valid⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem gridWord_movie : Movie (diagram gridWord) (diagram reducedWord) 0 := by
  have h : finalFrame.map Subtype.val = some reducedWord := by decide
  obtain ⟨f, _, hf⟩ := Option.map_eq_some_iff.mp h
  exact hf ▸ f.property

end Submission.Obl.Piccirillo__filteredBraidOfShearedBand
