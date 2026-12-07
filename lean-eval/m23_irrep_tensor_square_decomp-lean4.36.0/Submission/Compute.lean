import Mathlib

namespace Submission.Compute

abbrev RawPerm := Array Nat

abbrev degree : Nat := 23

abbrev ident : RawPerm := Array.range degree

abbrev compose (p q : RawPerm) : RawPerm :=
  (Array.range degree).map fun i => p[q[i]!]!

abbrev inverse (p : RawPerm) : RawPerm := Id.run do
  let mut q := Array.replicate degree 0
  for i in [:degree] do
    q := q.set! p[i]! i
  return q

def pow (p : RawPerm) : Nat → RawPerm
  | 0 => ident
  | n + 1 => compose p (pow p n)

abbrev cycle (xs : List Nat) : RawPerm := Id.run do
  let mut p := ident
  for i in [:xs.length] do
    p := p.set! xs[i]! xs[(i + 1) % xs.length]!
  return p

abbrev cycle23 : RawPerm := cycle (List.range degree)

abbrev fiveCycles : RawPerm :=
  [cycle [2, 16, 9, 6, 8], cycle [3, 12, 13, 18, 4],
    cycle [7, 17, 10, 11, 22], cycle [14, 19, 21, 20, 15]].foldl compose ident

def dedup (ps : List RawPerm) : List RawPerm := ps.foldl (fun acc p =>
  if p = ident ∨ p ∈ acc then acc else p :: acc) []

def symmetricGenerators (ps : List RawPerm) : List RawPerm :=
  dedup (ps ++ ps.map inverse)

structure OrbitData where
  reps : Array (Option RawPerm)
  orbit : List Nat

def orbitData (b : Nat) (gens : List RawPerm) : OrbitData := Id.run do
  let mut reps := Array.replicate degree none
  reps := reps.set! b (some ident)
  let mut orbit := [b]
  let mut queue := #[b]
  let mut cursor := 0
  while cursor < queue.size do
    let x := queue[cursor]!
    cursor := cursor + 1
    let some tx := reps[x]! | unreachable!
    for s in gens do
      let y := s[x]!
      if reps[y]!.isNone then
        reps := reps.set! y (some (compose s tx))
        orbit := y :: orbit
        queue := queue.push y
  return ⟨reps, orbit⟩

def schreierGenerators (b : Nat) (gens : List RawPerm) : List RawPerm :=
  let od := orbitData b gens
  dedup <| od.orbit.flatMap fun x =>
    let tx := od.reps[x]!.get!
    gens.map fun s =>
      let y := s[x]!
      let ty := od.reps[y]!.get!
      compose (inverse ty) (compose s tx)

structure LevelData where
  base : Nat
  orbitSize : Nat
  generatorCount : Nat
  generators : List RawPerm
deriving Inhabited

def stabilizerChain (gens : List RawPerm) : Nat → List LevelData
  | 0 => []
  | fuel + 1 =>
      let b := degree - (fuel + 1)
      let gens := symmetricGenerators gens
      let od := orbitData b gens
      let next := schreierGenerators b gens
      ⟨b, od.orbit.length, gens.length, gens⟩ :: stabilizerChain next fuel

def chain : List LevelData := stabilizerChain [cycle23, fiveCycles] degree

def showLevel (l : LevelData) : String :=
  s!"base={l.base}, orbit={l.orbitSize}, generators={l.generatorCount}"

def generatedElements (gens : List RawPerm) : Array RawPerm := Id.run do
  let gens := symmetricGenerators gens
  let mut seen : Std.HashSet RawPerm := {}
  seen := seen.insert ident
  let mut queue := #[ident]
  let mut cursor := 0
  while cursor < queue.size do
    let x := queue[cursor]!
    cursor := cursor + 1
    for s in gens do
      let y := compose s x
      if !seen.contains y then
        seen := seen.insert y
        queue := queue.push y
  return queue

def reduceGenerators (candidates : List RawPerm) : List RawPerm := Id.run do
  let mut chosen : List RawPerm := []
  let mut generated : Std.HashSet RawPerm := {ident}
  for candidate in candidates do
    if !generated.contains candidate then
      chosen := candidate :: chosen
      generated := (generatedElements chosen).foldl (fun s p => s.insert p) {}
  return chosen

def h2Candidates : List RawPerm := chain[2]!.generators

def orderAux (p x : RawPerm) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if x = ident then 1 else (orderAux p (compose p x) fuel) + 1

def order (p : RawPerm) : Nat := orderAux p p 1000

def h2ReducedExplicit : List RawPerm :=
  [[0, 1, 17, 21, 3, 20, 13, 19, 11, 6, 9, 22, 10, 5, 16, 4, 2, 8, 7, 15, 12, 18, 14].toArray,
   [0, 1, 6, 11, 12, 16, 3, 10, 19, 22, 20, 2, 21, 4, 14, 5, 17, 15, 7, 8, 18, 13, 9].toArray]

def conjugate (g x : RawPerm) : RawPerm :=
  compose (compose g x) (inverse g)

def conjugacyClass (gens : List RawPerm) (x : RawPerm) : Array RawPerm := Id.run do
  let gens := symmetricGenerators gens
  let mut seen : Std.HashSet RawPerm := {x}
  let mut queue := #[x]
  let mut cursor := 0
  while cursor < queue.size do
    let y := queue[cursor]!
    cursor := cursor + 1
    for s in gens do
      let z := conjugate s y
      if !seen.contains z then
        seen := seen.insert z
        queue := queue.push z
  return queue

def normalClosureElements (groupGens : List RawPerm) (x : RawPerm) : Array RawPerm := Id.run do
  let groupGens := symmetricGenerators groupGens
  let mut normalGens := [x]
  let mut elems := generatedElements normalGens
  let mut elemSet := elems.foldl (fun s p => s.insert p) ({} : Std.HashSet RawPerm)
  let mut changed := true
  while changed do
    changed := false
    let mut witness := ident
    for y in elems do
      for s in groupGens do
        let z := conjugate s y
        if !elemSet.contains z then
          if !changed then witness := z
          changed := true
    if changed then
      normalGens := witness :: normalGens
      elems := generatedElements normalGens
      elemSet := elems.foldl (fun s p => s.insert p) {}
  return elems

def conjugacySummary (gens : List RawPerm) : Array (RawPerm × Nat × Nat) := Id.run do
  let elems := generatedElements gens
  let mut classified : Std.HashSet RawPerm := {}
  let mut out := #[]
  for x in elems do
    if !classified.contains x then
      let cls := conjugacyClass gens x
      classified := cls.foldl (fun s p => s.insert p) classified
      out := out.push (x, cls.size, (normalClosureElements gens x).size)
  return out

abbrev Word := List Int

structure WordPerm where
  perm : RawPerm
  word : Word
deriving Inhabited

def wordIdent : WordPerm := ⟨ident, []⟩

def wordCompose (p q : WordPerm) : WordPerm :=
  ⟨compose p.perm q.perm, p.word ++ q.word⟩

def wordInverse (p : WordPerm) : WordPerm :=
  ⟨inverse p.perm, p.word.reverse.map (-·)⟩

def wordDedup (ps : List WordPerm) : List WordPerm := ps.foldl (fun acc p =>
  if p.perm = ident ∨ acc.any (·.perm = p.perm) then acc else p :: acc) []

def wordSymmetricGenerators (ps : List WordPerm) : List WordPerm :=
  wordDedup (ps ++ ps.map wordInverse)

structure WordOrbitData where
  reps : Array (Option WordPerm)
  orbit : List Nat

def wordOrbitData (b : Nat) (gens : List WordPerm) : WordOrbitData := Id.run do
  let mut reps := Array.replicate degree none
  reps := reps.set! b (some wordIdent)
  let mut orbit := [b]
  let mut queue := #[b]
  let mut cursor := 0
  while cursor < queue.size do
    let x := queue[cursor]!
    cursor := cursor + 1
    let some tx := reps[x]! | unreachable!
    for s in gens do
      let y := s.perm[x]!
      if reps[y]!.isNone then
        reps := reps.set! y (some (wordCompose s tx))
        orbit := y :: orbit
        queue := queue.push y
  return ⟨reps, orbit⟩

def wordSchreierGenerators (b : Nat) (gens : List WordPerm) : List WordPerm :=
  let od := wordOrbitData b gens
  wordDedup <| od.orbit.flatMap fun x =>
    let tx := od.reps[x]!.get!
    gens.map fun s =>
      let y := s.perm[x]!
      let ty := od.reps[y]!.get!
      wordCompose (wordInverse ty) (wordCompose s tx)

def wordStabilizerChain (gens : List WordPerm) : Nat → List (List WordPerm)
  | 0 => []
  | fuel + 1 =>
      let b := degree - (fuel + 1)
      let gens := wordSymmetricGenerators gens
      gens :: wordStabilizerChain (wordSchreierGenerators b gens) fuel

def wordChain : List (List WordPerm) :=
  wordStabilizerChain [⟨cycle23, [1]⟩, ⟨fiveCycles, [2]⟩] degree

def reduceWordGenerators (candidates : List WordPerm) : List WordPerm := Id.run do
  let mut chosen : List WordPerm := []
  let mut generated : Std.HashSet RawPerm := {ident}
  for candidate in candidates do
    if !generated.contains candidate.perm then
      chosen := candidate :: chosen
      generated := (generatedElements (chosen.map (·.perm))).foldl (fun s p => s.insert p) {}
  return chosen

def h2WordGenerators : List WordPerm :=
  reduceWordGenerators (wordChain[2]!)

def generationDepth (gens : List RawPerm) : Nat := Id.run do
  let gens := symmetricGenerators gens
  let mut seen : Std.HashSet RawPerm := {ident}
  let mut frontier : Array RawPerm := #[ident]
  let mut depth := 0
  while !frontier.isEmpty do
    let mut next : Array RawPerm := #[]
    for x in frontier do
      for s in gens do
        let y := compose x s
        if !seen.contains y then
          seen := seen.insert y
          next := next.push y
    if !next.isEmpty then
      depth := depth + 1
    frontier := next
  return depth

abbrev mapSubset (p : RawPerm) (s : List Nat) : List Nat :=
  (s.map fun i => p[i]!).mergeSort

abbrev subsetOrbitUpTo (limit : Nat) (seed : List Nat) : Array (List Nat) := Id.run do
  let gens := [cycle23, inverse cycle23, fiveCycles, inverse fiveCycles]
  let mut seen : Std.HashSet (List Nat) := {seed}
  let mut queue := #[seed]
  let mut cursor := 0
  while cursor < queue.size && queue.size ≤ limit do
    let x := queue[cursor]!
    cursor := cursor + 1
    for s in gens do
      let y := mapSubset s x
      if !seen.contains y then
        seen := seen.insert y
        queue := queue.push y
  return queue

def choose (n k : Nat) : List (List Nat) :=
  if k = 0 then [[]]
  else if n = 0 then []
  else (choose (n - 1) k) ++ (choose (n - 1) (k - 1)).map (fun s => (n - 1) :: s)

def seedCandidates : List (List Nat) :=
  (choose 19 3).map fun s => ([0, 1, 2, 3] ++ s.map (· + 4)).mergeSort

def blockSeed? : Option (List Nat) :=
  seedCandidates.find? fun s => (subsetOrbitUpTo 253 s).size = 253

abbrev blockSeed : List Nat := [0, 1, 2, 3, 5, 14, 17]

abbrev blocks : Array (List Nat) := subsetOrbitUpTo 253 blockSeed

def containsAll (b q : List Nat) : Bool := q.all (· ∈ b)

def fixedQueries : List (List Nat) := choose 6 4

def fixedBlocks : List (List Nat) :=
  fixedQueries.map fun q => blocks.toList.find? (containsAll · q) |>.getD []

def pointSignature (x : Nat) : List Nat :=
  (fixedBlocks.zipIdx.filter fun (b, _) => x ∈ b).map (·.2)

def signatureSummary : String :=
  String.intercalate "\n" ((List.range degree).map fun x => s!"{x}: {pointSignature x}")

def separatesFourteenSeventeen (q : List Nat) : Bool :=
  match blocks.toList.find? (containsAll · q) with
  | none => false
  | some b => (14 ∈ b) != (17 ∈ b)

def separatingQuery? : Option (List Nat × List Nat) := do
  let q ← (choose degree 4).find? fun q => 14 ∉ q && 17 ∉ q
    && pointSignature q[0]! != pointSignature q[1]!
    && pointSignature q[0]! != pointSignature q[2]!
    && pointSignature q[0]! != pointSignature q[3]!
    && separatesFourteenSeventeen q
  let b ← blocks.toList.find? (containsAll · q)
  some (q, b)

def wordLengthSummary (level : Nat) : String :=
  let ws := wordChain[level]!
  let lengths := ws.map (·.word.length)
  s!"level={level}, count={ws.length}, total={lengths.sum}, max={lengths.foldl max 0}"

def transversalWordSummary (level : Nat) : String :=
  let od := wordOrbitData level (wordChain[level]!)
  let ws := od.reps.toList.filterMap id
  let lengths := ws.map (·.word.length)
  s!"transversal={level}, orbit={od.orbit.mergeSort}, total={lengths.sum}, max={lengths.foldl max 0}"

end Submission.Compute
