import Submission.Compute

namespace Submission.Query

open Compute

def conjugateA : RawPerm := conjugate fiveCycles cycle23

def normalPairChain : List LevelData :=
  stabilizerChain [cycle23, conjugateA] degree

def normalWordChain : List (List WordPerm) :=
  wordStabilizerChain [⟨cycle23, [1]⟩, ⟨conjugateA, [2]⟩] degree

def siftNormalWord (target : RawPerm) : WordPerm := Id.run do
  let mut residual := target
  let mut result := wordIdent
  for b in [:degree] do
    let od := wordOrbitData b normalWordChain[b]!
    let some tx := od.reps[residual[b]!]! | return ⟨residual, []⟩
    result := wordCompose result tx
    residual := compose (inverse tx.perm) residual
  return ⟨residual, result.word⟩

structure WordBall where
  entries : Array WordPerm
  words : Std.HashMap RawPerm Word

def normalLetters : List WordPerm :=
  wordSymmetricGenerators [⟨cycle23, [1]⟩, ⟨conjugateA, [2]⟩]

def wordBall (radius : Nat) : WordBall := Id.run do
  let mut entries := #[wordIdent]
  let mut words : Std.HashMap RawPerm Word := {}
  words := words.insert ident []
  let mut frontier := #[wordIdent]
  for _ in [:radius] do
    let mut next := #[]
    for current in frontier do
      for s in normalLetters do
        let candidate := wordCompose current s
        if !words.contains candidate.perm then
          words := words.insert candidate.perm candidate.word
          entries := entries.push candidate
          next := next.push candidate
    frontier := next
  return ⟨entries, words⟩

def shortNormalWord (ball : WordBall) (target : RawPerm) : Option Word := Id.run do
  for a in ball.entries do
    let needed := compose (inverse a.perm) target
    if let some b := ball.words[needed]? then
      return some (a.word ++ b)
  return none

#eval do
  let ball := wordBall 8
  IO.println s!"ball={ball.entries.size}"
  IO.println s!"short B word={shortNormalWord ball fiveCycles}"

end Submission.Query
