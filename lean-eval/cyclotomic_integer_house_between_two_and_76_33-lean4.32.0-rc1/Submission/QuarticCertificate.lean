import Mathlib

namespace Submission.QuarticCases

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def aVal (i : Fin 11) : ℤ := (i : ℕ) - 5
def p2Val (i : Fin 16) : ℤ := (i : ℕ) + 6
def p3Val (i : Fin 97) : ℤ := (i : ℕ) - 48
def p4Val (i : Fin 95) : ℤ := (i : ℕ) + 18
def rVal (i : Fin 21) : ℤ := (i : ℕ) - 10

def p2 (A B : ℤ) : ℤ := A ^ 2 - 2 * B
def p3 (A B C : ℤ) : ℤ := A ^ 3 - 3 * A * B + 3 * C
def p4 (A B C D : ℤ) : ℤ :=
  A ^ 4 - 4 * A ^ 2 * B + 2 * B ^ 2 + 4 * A * C - 4 * D
def p5 (A B C D : ℤ) : ℤ :=
  A * p4 A B C D - B * p3 A B C + C * p2 A B - D * A
def p6 (A B C D : ℤ) : ℤ :=
  A * p5 A B C D - B * p4 A B C D + C * p3 A B C - D * p2 A B
def p7 (A B C D : ℤ) : ℤ :=
  A * p6 A B C D - B * p5 A B C D + C * p4 A B C D - D * p3 A B C
def p8 (A B C D : ℤ) : ℤ :=
  A * p7 A B C D - B * p6 A B C D + C * p5 A B C D - D * p4 A B C D

def bOf (A P2 : ℤ) : ℤ := (A ^ 2 - P2) / 2
def cOf (A P2 P3 : ℤ) : ℤ :=
  let B := bOf A P2
  (P3 - A ^ 3 + 3 * A * B) / 3
def dOf (A P2 P3 P4 : ℤ) : ℤ :=
  let B := bOf A P2
  let C := cOf A P2 P3
  (A ^ 4 - 4 * A ^ 2 * B + 2 * B ^ 2 + 4 * A * C - P4) / 4

def resolvent (A B C D R : ℤ) : ℤ :=
  R ^ 3 - B * R ^ 2 + (A * C - 4 * D) * R + 4 * B * D - A ^ 2 * D - C ^ 2

def disc (A B C D : ℤ) : ℤ :=
  256 * D ^ 3 - 192 * A * C * D ^ 2 - 128 * B ^ 2 * D ^ 2 +
    144 * B * C ^ 2 * D - 27 * C ^ 4 + 144 * A ^ 2 * B * D ^ 2 -
    6 * A ^ 2 * C ^ 2 * D - 80 * A * B ^ 2 * C * D + 18 * A * B * C ^ 3 +
    16 * B ^ 4 * D - 4 * B ^ 3 * C ^ 2 - 27 * A ^ 4 * D ^ 2 +
    18 * A ^ 3 * B * C * D - 4 * A ^ 3 * C ^ 3 - 4 * A ^ 2 * B ^ 3 * D +
    A ^ 2 * B ^ 2 * C ^ 2

def squareInt (x : ℤ) : Bool :=
  if 0 ≤ x then decide ((Int.sqrt x) ^ 2 = x) else false

lemma squareInt_sq (z : ℤ) : squareInt (z ^ 2) = true := by
  have hz : 0 ≤ z * z := mul_self_nonneg z
  simp [squareInt, pow_two, Int.sqrt_eq, hz]

def galoisCondition (A B C D R : ℤ) : Bool :=
  let Δ := disc A B C D
  let S := A ^ 2 - 4 * B + 4 * R
  let V := R ^ 2 - 4 * D
  let T := B ^ 2 + 2 * B * R - 3 * R ^ 2 - 4 * A * C + 16 * D
  let cyclic := decide (0 ≤ S ∧ 0 ≤ V ∧ 0 < T ∧ (S ≠ 0 ∨ V ≠ 0)) &&
    squareInt (T * Δ) &&
    (decide (S = 0) || squareInt (S * T)) &&
    (decide (V = 0) || squareInt (V * T))
  decide (0 < Δ) && (squareInt Δ || cyclic)

def bern (l u s A B C D : ℤ) : Fin 5 → ℤ
  | 0 => 12 * (l ^ 4 - A * l ^ 3 * s + B * l ^ 2 * s ^ 2 -
      C * l * s ^ 3 + D * s ^ 4)
  | 1 => 12 * u * l ^ 3 - 3 * A * s * (l ^ 3 + 3 * u * l ^ 2) +
      6 * B * s ^ 2 * (l ^ 2 + u * l) - 3 * C * s ^ 3 * (u + 3 * l) +
      12 * D * s ^ 4
  | 2 => 12 * u ^ 2 * l ^ 2 - 6 * A * s * (u * l ^ 2 + u ^ 2 * l) +
      2 * B * s ^ 2 * (u ^ 2 + 4 * u * l + l ^ 2) -
      6 * C * s ^ 3 * (u + l) + 12 * D * s ^ 4
  | 3 => 12 * u ^ 3 * l - 3 * A * s * (3 * u ^ 2 * l + u ^ 3) +
      6 * B * s ^ 2 * (u ^ 2 + u * l) - 3 * C * s ^ 3 * (3 * u + l) +
      12 * D * s ^ 4
  | 4 => 12 * (u ^ 4 - A * u ^ 3 * s + B * u ^ 2 * s ^ 2 -
      C * u * s ^ 3 + D * s ^ 4)

def sameWeakSign (q : Fin 5 → ℤ) : Prop :=
  ((∀ i, 0 ≤ q i) ∧ ∃ i, 0 < q i) ∨ ((∀ i, q i ≤ 0) ∧ ∃ i, q i < 0)

instance (q : Fin 5 → ℤ) : Decidable (sameWeakSign q) := by
  unfold sameWeakSign
  infer_instance

def exceptional (A B C D : ℤ) : Prop :=
  (A, B, C, D) = (0, -5, 0, 1) ∨
  (A, B, C, D) = (0, -6, 0, 4) ∨
  (A, B, C, D) = (-1, -6, 5, 5) ∨
  (A, B, C, D) = (0, -7, 0, 9) ∨
  (A, B, C, D) = (1, -6, -5, 5)

instance (A B C D : ℤ) : Decidable (exceptional A B C D) := by
  unfold exceptional
  infer_instance

example (A B C D : ℤ) : Decidable
    (exceptional A B C D ∨ sameWeakSign (bern 66 76 33 A B C D) ∨
      sameWeakSign (bern (-76) (-33) 33 A B C D)) := inferInstance

def squareModSmall (x : ℤ) : Bool :=
  decide (∃ q : ZMod 3, q ^ 2 = x) &&
    decide (∃ q : ZMod 5, q ^ 2 = x) &&
    decide (∃ q : ZMod 7, q ^ 2 = x) &&
    decide (∃ q : ZMod 11, q ^ 2 = x) &&
    decide (∃ q : ZMod 29, q ^ 2 = x)

lemma squareModSmall_sq (z : ℤ) : squareModSmall (z ^ 2) = true := by
  simp [squareModSmall]

lemma squareModSmall_of_squareInt {x : ℤ} (h : squareInt x = true) :
    squareModSmall x = true := by
  by_cases hx : 0 ≤ x
  · simp only [squareInt, if_pos hx, decide_eq_true_eq] at h
    rw [← h]
    exact squareModSmall_sq (Int.sqrt x)
  · simp [squareInt, hx] at h

def galoisConditionSmall (A B C D R : ℤ) : Bool :=
  let Δ := disc A B C D
  let S := A ^ 2 - 4 * B + 4 * R
  let V := R ^ 2 - 4 * D
  let T := B ^ 2 + 2 * B * R - 3 * R ^ 2 - 4 * A * C + 16 * D
  let cyclic := decide (0 ≤ S ∧ 0 ≤ V ∧ 0 < T ∧ (S ≠ 0 ∨ V ≠ 0)) &&
    squareModSmall (T * Δ) &&
    (decide (S = 0) || squareModSmall (S * T)) &&
    (decide (V = 0) || squareModSmall (V * T))
  decide (0 < Δ) && (squareModSmall Δ || cyclic)

lemma galoisConditionSmall_of_galoisCondition {A B C D R : ℤ}
    (h : galoisCondition A B C D R = true) :
    galoisConditionSmall A B C D R = true := by
  simp only [galoisCondition, galoisConditionSmall, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h ⊢
  rcases h with ⟨hdisc, hsq | hcyclic⟩
  · exact ⟨hdisc, Or.inl (squareModSmall_of_squareInt hsq)⟩
  · rcases hcyclic with ⟨⟨⟨hbase, htd⟩, hs⟩, hv⟩
    refine ⟨hdisc, Or.inr ⟨⟨⟨hbase, squareModSmall_of_squareInt htd⟩, ?_⟩, ?_⟩⟩
    · exact hs.imp_right squareModSmall_of_squareInt
    · exact hv.imp_right squareModSmall_of_squareInt

def zrange (lo hi : ℤ) : List ℤ :=
  (List.range (Int.toNat (hi - lo + 1))).map fun i => lo + i

lemma mem_zrange_neg11_9 {x : ℤ} (hlo : -11 ≤ x) (hhi : x ≤ 9) :
    x ∈ zrange (-11) 9 := by
  interval_cases x <;> decide

lemma mem_zrange_neg48_48 {x : ℤ} (hlo : -48 ≤ x) (hhi : x ≤ 48) :
    x ∈ zrange (-48) 48 := by
  interval_cases x <;> decide

lemma mem_zrange_neg28_28 {x : ℤ} (hlo : -28 ≤ x) (hhi : x ≤ 28) :
    x ∈ zrange (-28) 28 := by
  interval_cases x <;> decide

lemma mem_zrange_neg10_10 {x : ℤ} (hlo : -10 ≤ x) (hhi : x ≤ 10) :
    x ∈ zrange (-10) 10 := by
  interval_cases x <;> decide

def arithmeticCandidatesFor (A : ℤ) : List (ℤ × ℤ × ℤ × ℤ × ℤ) := do
  let B ← zrange (-11) 9
  guard (6 ≤ p2 A B && p2 A B ≤ 21)
  let C ← zrange (-48) 48
  guard (-48 ≤ p3 A B C && p3 A B C ≤ 48)
  let D ← zrange (-28) 28
  guard (18 ≤ p4 A B C D && p4 A B C D ≤ 112)
  guard (0 ≤ p6 A B C D && p6 A B C D ≤ 596)
  guard (0 ≤ p8 A B C D && p8 A B C D ≤ 3165)
  let R ← zrange (-10) 10
  guard (resolvent A B C D R = 0)
  pure (A, B, C, D, R)

lemma mem_arithmeticCandidatesFor
    (A B C D R : ℤ)
    (hBlo : -11 ≤ B) (hBhi : B ≤ 9)
    (hp2lo : 6 ≤ p2 A B) (hp2hi : p2 A B ≤ 21)
    (hp3lo : -48 ≤ p3 A B C) (hp3hi : p3 A B C ≤ 48)
    (hClo : -48 ≤ C) (hChi : C ≤ 48)
    (hp4lo : 18 ≤ p4 A B C D) (hp4hi : p4 A B C D ≤ 112)
    (hDlo : -28 ≤ D) (hDhi : D ≤ 28)
    (hp6lo : 0 ≤ p6 A B C D) (hp6hi : p6 A B C D ≤ 596)
    (hp8lo : 0 ≤ p8 A B C D) (hp8hi : p8 A B C D ≤ 3165)
    (hRlo : -10 ≤ R) (hRhi : R ≤ 10)
    (hres : resolvent A B C D R = 0) :
    (A, B, C, D, R) ∈ arithmeticCandidatesFor A := by
  have hBmem := mem_zrange_neg11_9 hBlo hBhi
  have hCmem := mem_zrange_neg48_48 hClo hChi
  have hDmem := mem_zrange_neg28_28 hDlo hDhi
  have hRmem := mem_zrange_neg10_10 hRlo hRhi
  simp [arithmeticCandidatesFor, hBmem, hCmem, hDmem, hRmem,
    hp2lo, hp2hi, hp3lo, hp3hi, hp4lo, hp4hi, hp6lo, hp6hi,
    hp8lo, hp8hi, hres]

def candidateGood (x : ℤ × ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (A, B, C, D, R) := x
  decide (galoisConditionSmall A B C D R = true →
    (exceptional A B C D ∨
        sameWeakSign (bern 66 76 33 A B C D) ∨
        sameWeakSign (bern (-76) (-33) 33 A B C D)) ∧
      (exceptional A B C D ∨
        sameWeakSign (bern 66 76 33 (-A) B (-C) D) ∨
        sameWeakSign (bern (-76) (-33) 33 (-A) B (-C) D)))

end Submission.QuarticCases
