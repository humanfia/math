import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Moves

namespace Submission.Obl.Piccirillo__shearedDoubleZeroExact
open Submission.Lib.BraidLee Submission.Lib.LeeSaddles
variable {b : KnotBraid}

def bitCount (s : Resolution b) := (Finset.univ.filter (fun j => s j = true)).card

theorem ones_bitCount (s : Resolution b) : ones s = bitCount s := by
  rw [ones,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

theorem ones_mono {s t : Resolution b} (ht : ∀ j, s j = true → t j = true) :
    ones s ≤ ones t := by
  rw [ones_bitCount,ones_bitCount]
  exact Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht _ (Finset.mem_filter.mp hj).2⟩)

/-- The all-unit quantum weight can only increase when a bit increases. -/
theorem weight_mono {s t : Resolution b} (ht : ∀ j, s j = true → t j = true) :
    Nat.card (Circle s) + ones s ≤ Nat.card (Circle t) + ones t := by
  let joinBits (A : Finset (Crossing b)) : Resolution b := fun j => if j ∈ A then true else s j
  have inc (A : Finset (Crossing b)) : Nat.card (Circle s) + ones s ≤
      Nat.card (Circle (joinBits A)) + ones (joinBits A) := by
    induction A using Finset.induction_on with
    | empty => simp [joinBits]
    | insert i A hi ih =>
      by_cases hs : s i = true
      · have eq : joinBits (insert i A) = joinBits A := by
          funext k; by_cases hk : k = i <;> simp_all [joinBits]
        rwa [eq]
      · have he : cubeEdge i (joinBits A) (joinBits (insert i A)) :=
          ⟨by simp [joinBits,hi, Bool.eq_false_iff.mpr hs],by simp [joinBits],fun k hk => by simp [joinBits,hk]⟩
        have := ones_edge he
        rcases card_circle_edge he with h | h <;> omega
  let A := Finset.univ.filter (fun j => t j = true)
  have eq : joinBits A = t := by
    funext j
    by_cases h : t j = true
    · simp [joinBits,A,h]
    · simp [joinBits,A,h,Bool.eq_false_iff.mpr (mt (ht j) h)]
  exact eq ▸ inc A

def numberBits {α : Type} (key : α → ℕ) : List α → ℕ
  | [] => 0
  | u :: us => 2 ^ key u ||| numberBits key us

theorem mem_numberBits {α : Type} (key : α → ℕ) (us : List α) (n : ℕ) :
    (numberBits key us).testBit n = true ↔ ∃ u ∈ us, key u = n := by
  induction us with
  | nil => simp [numberBits]
  | cons u us ih => simp [numberBits,Nat.testBit_or,Nat.testBit_two_pow,ih]

namespace Face
def mask (F : Face b) (v : Bool) :=
  numberBits (fun p => p.1.val) (F.bits.filter (fun p => p.2 == v))

theorem mask_bit (F : Face b) (v : Bool) (j : Crossing b) :
    (F.mask v).testBit j.val = true ↔ (j,v) ∈ F.bits := by
  rw [mask,mem_numberBits]
  simp only [List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨k,w⟩,⟨hp,rfl⟩,eq⟩
    exact (Fin.ext eq : k = j) ▸ hp
  · exact fun hp => ⟨(j,v),⟨hp,rfl⟩,rfl⟩

def upper (F : Face b) : Resolution b := fun j => !(F.mask false).testBit j.val
def lower (F : Face b) : Resolution b := fun j => (F.mask true).testBit j.val

theorem le_upper {F : Face b} {s : Resolution b} (h : F.Fits s) (j) (hj : s j = true) :
    F.upper j = true := by
  have hn : (j,false) ∉ F.bits := fun hp => by simpa [hj] using h _ hp
  simp [upper, Bool.eq_false_iff.mpr (mt (F.mask_bit ..).mp hn)]

theorem lower_le {F : Face b} {s : Resolution b} (h : F.Fits s) (j) (hj : F.lower j = true) :
    s j = true := h _ ((F.mask_bit ..).mp hj)

theorem count_pins (F : Face b) (hc : F.Clean) {a : Enhancement b} (h : F.Mem a) :
    F.pins.countP Prod.snd ≤ xCount a := by
  classical
  let ps := F.pins.filter Prod.snd
  let f := fun p : Node b × Bool => circleOf a.1 p.1
  have nd : (ps.map f).Nodup := (hc.distinct _ h.1).sublist ((List.filter_sublist ..).map f)
  let : Fintype (Circle a.1) := Fintype.ofFinite _
  rw [xCount,Nat.card_eq_fintype_card,Fintype.card_subtype,List.countP_eq_length_filter]
  change ps.length ≤ _
  rw [← List.length_map (f := f), ← List.toFinset_card_of_nodup nd]
  apply Finset.card_le_card
  intro c hp
  obtain ⟨p,hps,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  obtain ⟨hm,ht⟩ := List.mem_filter.mp hps
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h.2 _ hm).trans ht⟩

theorem fewOnes (F : Face b) (chk : bitCount F.upper < b.word.countP (· < 0)) : F.Good := by
  intro _
  apply (cube b).empty
  rintro a ⟨hm,hh,_⟩
  have le := ones_mono (F.le_upper hm.1)
  rw [ones_bitCount F.upper] at le
  change (ones a.1 : ℤ) - _ = 0 at hh
  omega

theorem manyOnes (F : Face b) (chk : b.word.countP (· < 0) < bitCount F.lower) : F.Good := by
  intro _
  apply (cube b).empty
  rintro a ⟨hm,hh,_⟩
  have le := ones_mono (F.lower_le hm.1)
  rw [ones_bitCount F.lower] at le
  change (ones a.1 : ℤ) - _ = 0 at hh
  omega

theorem lowQuantum (F : Face b) (n : ℕ) (circles : Nat.card (Circle F.upper) ≤ n)
    (chk : n + bitCount F.upper + b.word.countP (· > 0) <
      1 + 2 * F.pins.countP Prod.snd + 2 * b.word.countP (· < 0)) : F.Good := by
  intro hc
  apply (cube b).empty
  rintro a ⟨hm,_,hq⟩
  have le := weight_mono (F.le_upper hm.1)
  rw [ones_bitCount F.upper] at le
  have count := F.count_pins hc hm
  change quantumDegree a = 1 at hq
  unfold quantumDegree at hq
  omega
end Face
end Submission.Obl.Piccirillo__shearedDoubleZeroExact
