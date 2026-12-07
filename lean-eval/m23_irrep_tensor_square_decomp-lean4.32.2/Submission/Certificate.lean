import Submission.M23

namespace Submission.M23

abbrev RawPerm := Array Nat

def rawDegree : Nat := 23

def rawIdentity : RawPerm := Array.range rawDegree

def rawCompose (p q : RawPerm) : RawPerm :=
  (Array.range rawDegree).map fun i => p[q[i]!]!

def rawInverse (p : RawPerm) : RawPerm := Id.run do
  let mut q := Array.replicate rawDegree 0
  for i in [:rawDegree] do
    q := q.set! p[i]! i
  return q

def rawStabilizerGenerator1 : RawPerm :=
  [0, 1, 17, 21, 3, 20, 13, 19, 11, 6, 9, 22, 10, 5, 16, 4, 2, 8, 7, 15, 12, 18, 14].toArray

def rawStabilizerGenerator2 : RawPerm :=
  [0, 1, 6, 11, 12, 16, 3, 10, 19, 22, 20, 2, 21, 4, 14, 5, 17, 15, 7, 8, 18, 13, 9].toArray

def rawLetter : Nat → RawPerm
  | 0 => rawStabilizerGenerator1
  | 1 => rawStabilizerGenerator2
  | 2 => rawInverse rawStabilizerGenerator1
  | 3 => rawInverse rawStabilizerGenerator2
  | _ => rawIdentity

def stabilizerLetter : Nat → Equiv.Perm Point
  | 0 => stabilizerGenerator1
  | 1 => stabilizerGenerator2
  | 2 => stabilizerGenerator1⁻¹
  | 3 => stabilizerGenerator2⁻¹
  | _ => 1

structure WordEntry where
  perm : RawPerm
  word : List Nat
deriving Inhabited

structure Enumeration where
  entries : Array WordEntry
  index : Std.HashMap RawPerm Nat

/-- A breadth-first list of words in the two generators and their inverses. -/
def stabilizerEnumeration : Enumeration := Id.run do
  let mut entries : Array WordEntry := #[⟨rawIdentity, []⟩]
  let mut index : Std.HashMap RawPerm Nat := {}
  index := index.insert rawIdentity 0
  let mut cursor := 0
  while cursor < entries.size do
    let x := entries[cursor]!
    cursor := cursor + 1
    for k in [:4] do
      let y := rawCompose x.perm (rawLetter k)
      if !index.contains y then
        index := index.insert y entries.size
        entries := entries.push ⟨y, x.word ++ [k]⟩
  return ⟨entries, index⟩

def stabilizerEntry (i : Fin 20160) : WordEntry :=
  stabilizerEnumeration.entries[i.1]!

def stabilizerIndex (p : RawPerm) : Nat :=
  (stabilizerEnumeration.index[p]?).getD 0

def rawEvaluateWord : List Nat → RawPerm
  | [] => rawIdentity
  | k :: w => rawCompose (rawLetter k) (rawEvaluateWord w)

def decodeStabilizerWord (w : List Nat) : Equiv.Perm Point :=
  (w.map stabilizerLetter).prod

def decodeStabilizer (i : Fin 20160) : Equiv.Perm Point :=
  decodeStabilizerWord (stabilizerEntry i).word

def rawOfPerm (p : Equiv.Perm Point) : RawPerm :=
  Array.ofFn fun i => (p i).1

abbrev Enumeration.Valid (e : Enumeration) : Prop :=
  e.entries.size = 20160 ∧
  (e.entries[0]!).word = [] ∧
  ∀ i : Fin 20160,
    (e.index[(e.entries[i.1]!).perm]?).getD 0 = i.1 ∧
    rawEvaluateWord (e.entries[i.1]!).word = (e.entries[i.1]!).perm ∧
    ∀ k : Fin 4,
      let target := rawCompose (e.entries[i.1]!).perm (rawLetter k.1)
      let j := (e.index[target]?).getD 0
      j < 20160 ∧ (e.entries[j]!).perm = target

def stabilizerCertificate : Bool :=
  let e := stabilizerEnumeration
  decide e.Valid

theorem stabilizerCertificate_true : stabilizerCertificate = true := by
  set_option maxHeartbeats 0 in
    native_decide

theorem stabilizerEnumeration_valid : stabilizerEnumeration.Valid := by
  exact of_decide_eq_true stabilizerCertificate_true

theorem stabilizerEnumeration_size : stabilizerEnumeration.entries.size = 20160 :=
  stabilizerEnumeration_valid.1

theorem stabilizerIndex_entry (i : Fin 20160) :
    stabilizerIndex (stabilizerEntry i).perm = i.1 :=
  stabilizerEnumeration_valid.2.2 i |>.1

theorem rawOfPerm_injective : Function.Injective rawOfPerm := by
  intro p q hpq
  apply Equiv.ext
  intro i
  apply Fin.ext
  have h := congr_arg (fun a : RawPerm => a[i.1]!) hpq
  simpa [rawOfPerm] using h

set_option maxHeartbeats 0 in
theorem rawOfPerm_mul (p q : Equiv.Perm Point) :
    rawOfPerm (p * q) = rawCompose (rawOfPerm p) (rawOfPerm q) := by
  apply Array.ext
  · simp [rawOfPerm, rawCompose, rawDegree]
  · intro i hi₁ hi₂
    have hi : i < 23 := by
      simpa [rawOfPerm] using hi₁
    have hqi : (rawOfPerm q)[i]! < 23 := by
      rw [getElem!_pos _ _ (by simpa [rawOfPerm] using hi)]
      rw [Array.getElem_ofFn]
      exact (q ⟨i, hi⟩).isLt
    simp only [rawOfPerm, rawCompose]
    rw [Array.getElem_ofFn]
    rw [Array.getElem_map]
    rw [Array.getElem_range]
    rw [getElem!_pos _ _ (by simpa [rawOfPerm] using hqi)]
    rw [Array.getElem_ofFn]
    rw [getElem!_pos _ _ (by simpa [rawOfPerm] using hi)]
    rw [Array.getElem_ofFn]
    simp only [Equiv.Perm.mul_apply]

theorem rawOfPerm_one : rawOfPerm (1 : Equiv.Perm Point) = rawIdentity := by
  native_decide

theorem rawOfPerm_stabilizerLetter (k : Nat) :
    rawOfPerm (stabilizerLetter k) = rawLetter k := by
  rcases k with _ | k
  · native_decide
  rcases k with _ | k
  · native_decide
  rcases k with _ | k
  · native_decide
  rcases k with _ | k
  · native_decide
  simpa [stabilizerLetter, rawLetter] using rawOfPerm_one

theorem rawOfPerm_decodeStabilizerWord (w : List Nat) :
    rawOfPerm (decodeStabilizerWord w) = rawEvaluateWord w := by
  induction w with
  | nil => native_decide
  | cons k w ih =>
      simp only [decodeStabilizerWord, List.map_cons, List.prod_cons]
      rw [rawOfPerm_mul, rawOfPerm_stabilizerLetter]
      change rawCompose (rawLetter k) (rawOfPerm (decodeStabilizerWord w)) =
        rawCompose (rawLetter k) (rawEvaluateWord w)
      rw [ih]

theorem rawOfPerm_decodeStabilizer (i : Fin 20160) :
    rawOfPerm (decodeStabilizer i) = (stabilizerEntry i).perm := by
  rw [decodeStabilizer, rawOfPerm_decodeStabilizerWord]
  exact stabilizerEnumeration_valid.2.2 i |>.2.1

theorem decodeStabilizer_injective : Function.Injective decodeStabilizer := by
  intro i j hij
  apply Fin.ext
  have hraw := congr_arg rawOfPerm hij
  rw [rawOfPerm_decodeStabilizer, rawOfPerm_decodeStabilizer] at hraw
  have hindex := congr_arg stabilizerIndex hraw
  simpa only [stabilizerIndex_entry] using hindex

def stabilizerNextIndex (i : Fin 20160) (k : Fin 4) : Fin 20160 :=
  ⟨stabilizerIndex (rawCompose (stabilizerEntry i).perm (rawLetter k.1)) % 20160,
    Nat.mod_lt _ (by decide)⟩

theorem decodeStabilizer_next (i : Fin 20160) (k : Fin 4) :
    decodeStabilizer (stabilizerNextIndex i k) =
      decodeStabilizer i * stabilizerLetter k.1 := by
  apply rawOfPerm_injective
  rw [rawOfPerm_decodeStabilizer, rawOfPerm_mul,
    rawOfPerm_decodeStabilizer, rawOfPerm_stabilizerLetter]
  let target := rawCompose (stabilizerEntry i).perm (rawLetter k.1)
  let j := stabilizerIndex target
  have hj := stabilizerEnumeration_valid.2.2 i |>.2.2 k
  change (stabilizerEntry (stabilizerNextIndex i k)).perm = target
  have hjlt : stabilizerIndex target < 20160 := by
    simpa [target, stabilizerIndex, stabilizerEntry] using hj.1
  have hmod : j % 20160 = j := Nat.mod_eq_of_lt (by simpa [j] using hjlt)
  change stabilizerEnumeration.entries[(stabilizerNextIndex i k).1]!.perm = target
  rw [show (stabilizerNextIndex i k).1 = j by
    exact hmod]
  exact hj.2

theorem decodeStabilizerWord_mem (w : List Nat) :
    decodeStabilizerWord w ∈ stabilizerGroup := by
  induction w with
  | nil => exact stabilizerGroup.one_mem
  | cons k w ih =>
      apply stabilizerGroup.mul_mem
      · rcases k with _ | _ | _ | _ | k <;>
          simp only [stabilizerLetter]
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.subset_closure (by simp)
        · exact stabilizerGroup.inv_mem (Subgroup.subset_closure (by simp))
        · exact stabilizerGroup.inv_mem (Subgroup.subset_closure (by simp))
        · exact stabilizerGroup.one_mem
      · exact ih

theorem decodeStabilizer_mem (i : Fin 20160) :
    decodeStabilizer i ∈ stabilizerGroup :=
  decodeStabilizerWord_mem _

theorem decodeStabilizer_zero : decodeStabilizer 0 = 1 := by
  change decodeStabilizerWord (stabilizerEnumeration.entries[0]!).word = 1
  rw [stabilizerEnumeration_valid.2.1]
  rfl

theorem decodeStabilizer_surjective (g : Equiv.Perm Point)
    (hg : g ∈ stabilizerGroup) : ∃ i, decodeStabilizer i = g := by
  rw [stabilizerGroup] at hg
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨0, decodeStabilizer_zero⟩
  | mul_right x _ y hy ih =>
      obtain ⟨i, rfl⟩ := ih
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨stabilizerNextIndex i 0, decodeStabilizer_next i 0⟩
      · exact ⟨stabilizerNextIndex i 1, decodeStabilizer_next i 1⟩
  | mul_inv_cancel x _ y hy ih =>
      obtain ⟨i, rfl⟩ := ih
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨stabilizerNextIndex i 2, decodeStabilizer_next i 2⟩
      · exact ⟨stabilizerNextIndex i 3, decodeStabilizer_next i 3⟩

def decodedStabilizer (i : Fin 20160) : stabilizerGroup :=
  ⟨decodeStabilizer i, decodeStabilizer_mem i⟩

theorem decodedStabilizer_bijective : Function.Bijective decodedStabilizer := by
  constructor
  · intro i j hij
    exact decodeStabilizer_injective (congr_arg Subtype.val hij)
  · intro g
    obtain ⟨i, hi⟩ := decodeStabilizer_surjective g g.property
    exact ⟨i, Subtype.ext hi⟩

noncomputable def finEquivStabilizerGroup : Fin 20160 ≃ stabilizerGroup :=
  Equiv.ofBijective decodedStabilizer decodedStabilizer_bijective

noncomputable instance : Fintype stabilizerGroup :=
  Fintype.ofEquiv (Fin 20160) finEquivStabilizerGroup

theorem card_stabilizerGroup : Fintype.card stabilizerGroup = 20160 := by
  rw [← Fintype.card_fin 20160]
  exact Fintype.card_congr finEquivStabilizerGroup.symm

end Submission.M23
