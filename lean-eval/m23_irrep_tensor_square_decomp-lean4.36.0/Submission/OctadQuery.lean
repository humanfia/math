import Submission.Compute

namespace Submission.OctadQuery

open Compute

abbrev octad : List Nat := [0, 4, 5, 6, 14, 15, 17, 18]

structure SubsetWordOrbit where
  entries : Array (List Nat × WordPerm)
  index : Std.HashMap (List Nat) Nat

def subsetWordOrbit (seed : List Nat) (gens : List WordPerm) : SubsetWordOrbit := Id.run do
  let seed := seed.mergeSort
  let mut entries := #[(seed, wordIdent)]
  let mut index : Std.HashMap (List Nat) Nat := {}
  index := index.insert seed 0
  let mut cursor := 0
  while cursor < entries.size do
    let current := entries[cursor]!
    cursor := cursor + 1
    for s in gens do
      let next := mapSubset s.perm current.1
      if !index.contains next then
        index := index.insert next entries.size
        entries := entries.push (next, wordCompose s current.2)
  return ⟨entries, index⟩

def ambientGenerators : List WordPerm :=
  wordSymmetricGenerators [⟨cycle23, [1]⟩, ⟨fiveCycles, [2]⟩]

def octadOrbit : SubsetWordOrbit := subsetWordOrbit octad ambientGenerators

def octadSchreierGenerators : List WordPerm :=
  wordDedup <| octadOrbit.entries.toList.flatMap fun current =>
    ambientGenerators.map fun s =>
      let next := mapSubset s.perm current.1
      let nextIndex := (octadOrbit.index[next]?).getD 0
      let nextRep := octadOrbit.entries[nextIndex]!.2
      wordCompose (wordInverse nextRep) (wordCompose s current.2)

def restrictOctad (p : RawPerm) : RawPerm :=
  octad.toArray.map fun x => octad.idxOf p[x]!

def composeEight (p q : RawPerm) : RawPerm :=
  (Array.range 8).map fun i => p[q[i]!]!

def inverseEight (p : RawPerm) : RawPerm := Id.run do
  let mut q := Array.replicate 8 0
  for i in [:8] do
    q := q.set! p[i]! i
  return q

def restrictedClosure (gens : List RawPerm) : Std.HashSet RawPerm := Id.run do
  let gens := gens ++ gens.map inverseEight
  let identity := Array.range 8
  let mut seen : Std.HashSet RawPerm := {identity}
  let mut queue := #[identity]
  let mut cursor := 0
  while cursor < queue.size do
    let current := queue[cursor]!
    cursor := cursor + 1
    for s in gens do
      let next := composeEight s current
      if !seen.contains next then
        seen := seen.insert next
        queue := queue.push next
  return seen

def reducedOctadGenerators : List WordPerm := Id.run do
  let mut chosen : List WordPerm := []
  let mut generated : Std.HashSet RawPerm := {Array.range 8}
  for candidate in octadSchreierGenerators do
    let restricted := restrictOctad candidate.perm
    if !generated.contains restricted then
      chosen := candidate :: chosen
      generated := restrictedClosure (chosen.map fun g => restrictOctad g.perm)
  return chosen

structure RestrictedEntry where
  restricted : RawPerm
  ambient : WordPerm
deriving Inhabited

def restrictedEnumeration : Array RestrictedEntry := Id.run do
  let gens := wordSymmetricGenerators reducedOctadGenerators
  let start : RestrictedEntry := ⟨Array.range 8, wordIdent⟩
  let mut entries := #[start]
  let mut seen : Std.HashSet RawPerm := {start.restricted}
  let mut cursor := 0
  while cursor < entries.size do
    let current := entries[cursor]!
    cursor := cursor + 1
    for s in gens do
      let restricted := composeEight (restrictOctad s.perm) current.restricted
      if !seen.contains restricted then
        seen := seen.insert restricted
        entries := entries.push ⟨restricted, wordCompose s current.ambient⟩
  return entries

def threeCycle : RawPerm := #[1, 2, 0, 3, 4, 5, 6, 7]
def sevenCycle : RawPerm := #[0, 2, 3, 4, 5, 6, 7, 1]

def wordFor (target : RawPerm) : List Int :=
  (restrictedEnumeration.find? fun entry => entry.restricted = target).map
    (fun entry => entry.ambient.word) |>.getD []

def generatedWordElements (gens : List WordPerm) : Array WordPerm := Id.run do
  let gens := wordSymmetricGenerators gens
  let mut entries := #[wordIdent]
  let mut seen : Std.HashSet RawPerm := {ident}
  let mut cursor := 0
  while cursor < entries.size do
    let current := entries[cursor]!
    cursor := cursor + 1
    for s in gens do
      let next := wordCompose s current
      if !seen.contains next.perm then
        seen := seen.insert next.perm
        entries := entries.push next
  return entries

def heptadOrbit : SubsetWordOrbit := subsetWordOrbit blockSeed ambientGenerators

def heptadSchreierGenerators : List WordPerm :=
  wordDedup <| heptadOrbit.entries.toList.flatMap fun current =>
    ambientGenerators.map fun s =>
      let next := mapSubset s.perm current.1
      let nextIndex := (heptadOrbit.index[next]?).getD 0
      let nextRep := heptadOrbit.entries[nextIndex]!.2
      wordCompose (wordInverse nextRep) (wordCompose s current.2)

def reducedHeptadGenerators : List WordPerm :=
  reduceWordGenerators heptadSchreierGenerators

def heptadStabilizer : Array WordPerm :=
  generatedWordElements reducedHeptadGenerators

def fixesHeptad (p : RawPerm) : Bool :=
  blockSeed.all fun x => p[x]! = x

def heptadKernel : Array WordPerm :=
  heptadStabilizer.filter fun p => fixesHeptad p.perm

def kernelWords : List (List Int) :=
  heptadKernel.toList.map fun p => p.word

def shortHeptadGenerators : List WordPerm :=
  (reducedHeptadGenerators.zipIdx.map fun p =>
    ⟨p.1.perm, [Int.ofNat (p.2 + 1)]⟩)

def shortHeptadStabilizer : Array WordPerm :=
  generatedWordElements shortHeptadGenerators

def shortHeptadKernel : Array WordPerm :=
  shortHeptadStabilizer.filter fun p => fixesHeptad p.perm

def shortKernelWords : List (List Int) :=
  shortHeptadKernel.toList.map fun p => p.word

def reducedKernelGenerators : List WordPerm :=
  reduceWordGenerators shortHeptadKernel.toList

structure ConjugateEntry where
  perm : RawPerm
  conjugator : WordPerm
deriving Inhabited

def conjugacyWordClass (x : RawPerm) : Array ConjugateEntry := Id.run do
  let mut entries := #[⟨x, wordIdent⟩]
  let mut seen : Std.HashSet RawPerm := {x}
  let mut cursor := 0
  while cursor < entries.size do
    let current := entries[cursor]!
    cursor := cursor + 1
    for s in ambientGenerators do
      let next := conjugate s.perm current.perm
      if !seen.contains next then
        seen := seen.insert next
        entries := entries.push ⟨next, wordCompose s current.conjugator⟩
  return entries

def kernelInvolution : RawPerm := shortHeptadKernel[1]!.perm
def kernelClass : Array ConjugateEntry := conjugacyWordClass kernelInvolution

def twoConjugatesFor (target : RawPerm) : Option (Word × Word) := Id.run do
  let mut index : Std.HashMap RawPerm Nat := {}
  for i in [:kernelClass.size] do
    index := index.insert kernelClass[i]!.perm i
  for a in kernelClass do
    let needed := compose (inverse a.perm) target
    if let some i := index[needed]? then
      return some (a.conjugator.word, kernelClass[i]!.conjugator.word)
  return none

def threeConjugatesFor (target : RawPerm) : Option (Word × Word × Word) := Id.run do
  let mut index : Std.HashMap RawPerm Nat := {}
  for i in [:kernelClass.size] do
    index := index.insert kernelClass[i]!.perm i
  for a in kernelClass do
    for b in kernelClass do
      let ab := compose a.perm b.perm
      let needed := compose (inverse ab) target
      if let some i := index[needed]? then
        return some (a.conjugator.word, b.conjugator.word,
          kernelClass[i]!.conjugator.word)
  return none

def heptadAction (s : WordPerm) (i : Nat) : Nat :=
  let next := mapSubset s.perm heptadOrbit.entries[i]!.1
  (heptadOrbit.index[next]?).getD 0

def primitiveClosure (seed : Nat) : Std.HashSet Nat := Id.run do
  let mut current : Std.HashSet Nat := {0, seed}
  let mut changed := true
  while changed do
    changed := false
    let snapshot := current.toArray
    for s in ambientGenerators do
      if current.contains (heptadAction s 0) then
        for i in snapshot do
          let j := heptadAction s i
          if !current.contains j then
            current := current.insert j
            changed := true
  return current

def primitiveClosureSizes : List Nat :=
  (List.range heptadOrbit.entries.size).map fun i => (primitiveClosure i).size

#eval IO.println s!"octad orbit={octadOrbit.entries.size}"
#eval IO.println s!"octad schreier generators={octadSchreierGenerators.length}"
#eval IO.println s!"reduced generators={reducedOctadGenerators.length}"
#eval IO.println s!"restricted subgroup={restrictedEnumeration.size}"
#eval IO.println s!"three-cycle word={wordFor threeCycle}"
#eval IO.println s!"seven-cycle word={wordFor sevenCycle}"
#eval IO.println s!"heptad orbit={heptadOrbit.entries.size}"
#eval IO.println s!"heptad stabilizer generators={reducedHeptadGenerators.length}"
#eval IO.println s!"heptad generator words={reducedHeptadGenerators.map fun p => p.word}"
#eval IO.println s!"heptad stabilizer size={heptadStabilizer.size}"
#eval IO.println s!"heptad kernel size={heptadKernel.size}"
#eval IO.println s!"heptad kernel words={kernelWords}"
#eval IO.println s!"short kernel words={shortKernelWords}"
#eval IO.println s!"reduced kernel labels={reducedKernelGenerators.map fun p => p.word}"
#eval IO.println s!"kernel conjugacy class size={kernelClass.size}"
#eval IO.println s!"A as two conjugates={twoConjugatesFor cycle23}"
#eval IO.println s!"B as two conjugates={twoConjugatesFor fiveCycles}"
#eval IO.println s!"A as three conjugates={threeConjugatesFor cycle23}"
#eval IO.println s!"B as three conjugates={threeConjugatesFor fiveCycles}"
#eval IO.println s!"primitive closure sizes={primitiveClosureSizes.mergeSort.dedup}"
#eval IO.println s!"orders: A={order cycle23}, B={order fiveCycles}, AB={order (compose cycle23 fiveCycles)}"

end Submission.OctadQuery
