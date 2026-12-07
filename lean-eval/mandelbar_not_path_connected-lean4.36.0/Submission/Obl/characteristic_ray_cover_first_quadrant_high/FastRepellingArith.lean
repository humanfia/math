import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepellingLists
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs

/-! # Arithmetic soundness of the fast repelling checker

Each Boolean cell check of `FastRepelling` implies the corresponding `Valid` predicate of
`IntegerCertificateData` for the decoded data: `cellB_sound` (`IntegerSumCheck.Valid`),
`sphereCellB_sound` (`IntegerSphereCheck.Valid`) and `insideCell_sound` (one cell of
`IntegerCompactInside`). The natural-number quantities decode as follows: `ad a b = |a - b|`,
`nsq` is `normSq`, `dsq` is `distSq`, and `imgsq` is `imageDistSq`. The sign of the imaginary part
of the image is fixed by `sameSign` (`sameSign_spec`). -/

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepelling

open IntegerCertificateData

lemma ad_cast (a b : ℕ) : ((ad a b : ℕ) : ℤ) = |(a : ℤ) - b| := by
  have e : ad a b = a - b + (b - a) := rfl
  rw [e]
  rcases le_total a b with h | h
  · have h' : (a : ℤ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]
    ring
  · have h' : (b : ℤ) ≤ a := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

lemma sq_cast (a : ℕ) : ((sq a : ℕ) : ℤ) = (a : ℤ) ^ 2 := by
  have e : sq a = a * a := rfl
  rw [e]
  push_cast
  ring

lemma sq_ad_cast (a b : ℕ) : ((sq (ad a b) : ℕ) : ℤ) = ((a : ℤ) - b) ^ 2 := by
  rw [sq_cast, ad_cast, sq_abs]

lemma S_cast : ((S : ℕ) : ℤ) = integerRayScale := by
  simp [S, integerRayScale]

lemma S2_cast : ((S2 : ℕ) : ℤ) = integerRayScale ^ 2 := by
  simp [S2, integerRayScale]

lemma nsq_cast (D : NDisk) : ((nsq D : ℕ) : ℤ) = D.toInt.normSq := by
  have e : nsq D = sq (ad D.x OFF) + sq (ad D.y OFF) := rfl
  rw [e, Nat.cast_add, sq_ad_cast, sq_ad_cast]
  rfl

lemma dsq_cast (D E : NDisk) : ((dsq D E : ℕ) : ℤ) = D.toInt.distSq E.toInt := by
  have e : dsq D E = sq (ad D.x E.x) + sq (ad D.y E.y) := rfl
  rw [e, Nat.cast_add, sq_ad_cast, sq_ad_cast]
  simp only [IntegerRayDisk.distSq, NDisk.toInt]
  ring

/-- The sign recorded by `sameSign`. -/
lemma sameSign_spec (D : NDisk) :
    (sameSign D = true → 0 ≤ ((D.x : ℤ) - OFF) * ((D.y : ℤ) - OFF)) ∧
      (sameSign D = false → ((D.x : ℤ) - OFF) * ((D.y : ℤ) - OFF) ≤ 0) := by
  unfold sameSign
  by_cases hx : OFF ≤ D.x
  · have hx' : (0 : ℤ) ≤ (D.x : ℤ) - OFF := by
      have : (OFF : ℤ) ≤ D.x := by exact_mod_cast hx
      linarith
    have hb : Nat.ble OFF D.x = true := Nat.ble_eq.mpr hx
    rw [hb, Bool.cond_true]
    constructor
    · intro hy
      have hy' : (OFF : ℤ) ≤ D.y := by exact_mod_cast Nat.ble_eq.mp hy
      exact mul_nonneg hx' (by linarith)
    · intro hy
      have hy' : D.y < OFF := by
        by_contra hc
        push Not at hc
        rw [Nat.ble_eq.mpr hc] at hy
        exact absurd hy (by decide)
      have hy'' : (D.y : ℤ) < OFF := by exact_mod_cast hy'
      exact mul_nonpos_of_nonneg_of_nonpos hx' (by linarith)
  · have hx' : (D.x : ℤ) - OFF < 0 := by
      have : (D.x : ℤ) < OFF := by exact_mod_cast (not_le.mp hx)
      linarith
    have hb : Nat.ble OFF D.x = false := by
      cases h : Nat.ble OFF D.x
      · rfl
      · exact absurd (Nat.ble_eq.mp h) hx
    rw [hb, Bool.cond_false]
    constructor
    · intro hy
      have hy' : (D.y : ℤ) ≤ OFF := by exact_mod_cast Nat.ble_eq.mp hy
      exact mul_nonneg_of_nonpos_of_nonpos hx'.le (by linarith)
    · intro hy
      have hy' : OFF < D.y := by
        by_contra hc
        push Not at hc
        rw [Nat.ble_eq.mpr hc] at hy
        exact absurd hy (by decide)
      have hy'' : (OFF : ℤ) < D.y := by exact_mod_cast hy'
      exact mul_nonpos_of_nonpos_of_nonneg hx'.le (by linarith)

lemma imgsq_cast (P D E : NDisk) :
    ((imgsq P D E : ℕ) : ℤ) = IntegerRayDisk.imageDistSq P.toInt D.toInt E.toInt := by
  set x : ℤ := (D.x : ℤ) - OFF with hx
  set y : ℤ := (D.y : ℤ) - OFF with hy
  have hax : ((ad D.x OFF : ℕ) : ℤ) = |x| := ad_cast _ _
  have hay : ((ad D.y OFF : ℕ) : ℤ) = |y| := ad_cast _ _
  have hS := S_cast
  -- the real part
  have hA : ((sq (imgA P E (ad D.x OFF) (ad D.y OFF)) : ℕ) : ℤ) =
      (x ^ 2 - y ^ 2 + (((P.x : ℤ) - OFF) - ((E.x : ℤ) - OFF)) * integerRayScale) ^ 2 := by
    have e : imgA P E (ad D.x OFF) (ad D.y OFF) =
        ad (sq (ad D.x OFF) + P.x * S) (sq (ad D.y OFF) + E.x * S) := rfl
    rw [e, sq_ad_cast]
    push_cast
    rw [sq_cast, sq_cast, hax, hay, sq_abs, sq_abs, hS]
    ring
  -- the imaginary part
  have hm : ((2 * (ad D.x OFF * ad D.y OFF) : ℕ) : ℤ) = 2 * |x * y| := by
    push_cast
    rw [hax, hay, abs_mul]
  have hB : ((sq (imgB P D E (2 * (ad D.x OFF * ad D.y OFF))) : ℕ) : ℤ) =
      (-2 * x * y + (((P.y : ℤ) - OFF) - ((E.y : ℤ) - OFF)) * integerRayScale) ^ 2 := by
    obtain ⟨hpos, hneg⟩ := sameSign_spec D
    cases hs : sameSign D
    · have hle := hneg hs
      have e0 : imgB P D E (2 * (ad D.x OFF * ad D.y OFF)) =
          cond (sameSign D) (ad (P.y * S) (E.y * S + 2 * (ad D.x OFF * ad D.y OFF)))
            (ad (P.y * S + 2 * (ad D.x OFF * ad D.y OFF)) (E.y * S)) := rfl
      rw [e0, hs, Bool.cond_false, sq_ad_cast]
      push_cast
      have hm' : ((ad D.x OFF : ℕ) : ℤ) * ((ad D.y OFF : ℕ) : ℤ) = -(x * y) := by
        rw [hax, hay, ← abs_mul, abs_of_nonpos hle]
      rw [hm', hS]
      ring
    · have hge := hpos hs
      have e0 : imgB P D E (2 * (ad D.x OFF * ad D.y OFF)) =
          cond (sameSign D) (ad (P.y * S) (E.y * S + 2 * (ad D.x OFF * ad D.y OFF)))
            (ad (P.y * S + 2 * (ad D.x OFF * ad D.y OFF)) (E.y * S)) := rfl
      rw [e0, hs, Bool.cond_true, sq_ad_cast]
      push_cast
      have hm' : ((ad D.x OFF : ℕ) : ℤ) * ((ad D.y OFF : ℕ) : ℤ) = x * y := by
        rw [hax, hay, ← abs_mul, abs_of_nonneg hge]
      rw [hm', hS]
      ring
  have e : imgsq P D E = sq (imgA P E (ad D.x OFF) (ad D.y OFF)) +
      sq (imgB P D E (2 * (ad D.x OFF * ad D.y OFF))) := rfl
  rw [e, Nat.cast_add, hA, hB, hx, hy]
  simp only [IntegerRayDisk.imageDistSq, NDisk.toInt]

/-- **Soundness of one compact-step cell.** -/
theorem cellB_valid {P : NDisk} {q : NSum} {prev prevEnd top cur curEnd : NDisk}
    (h : cellB P q prev prevEnd top cur curEnd = true) :
    IntegerSumCheck.Valid P.toInt q.toInt prev.toInt prevEnd.toInt top.toInt cur.toInt
      curEnd.toInt := by
  simp only [cellB, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨Int.natCast_nonneg _, ?_, Int.natCast_nonneg _, ?_, Int.natCast_nonneg _, ?_, ?_, ?_,
    Int.natCast_nonneg _, ?_, Int.natCast_nonneg _, ?_, ?_, ?_⟩
  · have c : ((sq q.lower : ℕ) : ℤ) ≤ (nsq cur : ℕ) := by exact_mod_cast h1
    rw [sq_cast, nsq_cast] at c
    exact c
  · have c : ((imgsq P cur prev : ℕ) : ℤ) ≤ ((sq q.error * S2 : ℕ) : ℤ) := by exact_mod_cast h2
    rw [imgsq_cast, Nat.cast_mul, sq_cast, S2_cast] at c
    exact c
  · have c : ((dsq top cur : ℕ) : ℤ) ≤ (sq q.topDist : ℕ) := by exact_mod_cast h3
    rw [dsq_cast, sq_cast] at c
    exact c
  · have c : ((top.r : ℕ) : ℤ) + (q.topDist : ℕ) < (cur.r : ℕ) := by exact_mod_cast h4
    exact c
  · have c : ((((prev.r + q.error + P.r) * S : ℕ)) : ℤ) <
        ((cur.r * (2 * q.lower - cur.r) : ℕ) : ℤ) := by exact_mod_cast h6
    have h5' : cur.r ≤ 2 * q.lower := h5
    push_cast [Nat.cast_sub h5'] at c
    rw [S_cast] at c
    exact c
  · have c : ((sq q.sumLower : ℕ) : ℤ) ≤
        ((sq (ad (cur.x + curEnd.x) (2 * OFF)) + sq (ad (cur.y + curEnd.y) (2 * OFF)) : ℕ) : ℤ) := by
      exact_mod_cast h7
    rw [Nat.cast_add, sq_ad_cast, sq_ad_cast, sq_cast] at c
    push_cast at c
    exact c.trans_eq (by simp only [NDisk.toInt]; ring)
  · have c : ((imgsq P curEnd prevEnd : ℕ) : ℤ) ≤ ((sq q.endError * S2 : ℕ) : ℤ) := by
      exact_mod_cast h8
    rw [imgsq_cast, Nat.cast_mul, sq_cast, S2_cast] at c
    exact c
  · have c : ((cur.r : ℕ) : ℤ) < (q.sumLower : ℕ) := by exact_mod_cast h9
    exact sub_pos.mpr c
  · have c : ((((prevEnd.r + q.endError + P.r) * S : ℕ)) : ℤ) ≤
        ((curEnd.r * (q.sumLower - cur.r) : ℕ) : ℤ) := by exact_mod_cast h10
    push_cast [Nat.cast_sub h9.le] at c
    rw [S_cast] at c
    exact c

/-- **Soundness of one sphere cell.** -/
theorem sphereCellB_valid {P : NDisk} {q : NSphere} {D E : NDisk}
    (h : sphereCellB P q D E = true) :
    IntegerSphereCheck.Valid P.toInt D.toInt E.toInt q.toInt := by
  have e : sphereCellB P q D E = (Nat.ble (sq q.lower) (nsq D) &&
      Nat.ble (imgsq P D E) (Nat.mul (sq q.error) S2) &&
      cond q.critical
        (Nat.beq D.x OFF && Nat.beq D.y OFF &&
          Nat.blt (Nat.mul (Nat.add (Nat.add E.r q.error) P.r) S) (sq D.r))
        (Nat.ble D.r (Nat.mul 2 q.lower) &&
          Nat.blt (Nat.mul (Nat.add (Nat.add E.r q.error) P.r) S)
            (Nat.mul D.r (Nat.sub (Nat.mul 2 q.lower) D.r)))) := rfl
  rw [e] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have c1 : ((sq q.lower : ℕ) : ℤ) ≤ (nsq D : ℕ) := by exact_mod_cast h1
  have c2 : ((imgsq P D E : ℕ) : ℤ) ≤ ((sq q.error * S2 : ℕ) : ℤ) := by exact_mod_cast h2
  rw [sq_cast, nsq_cast] at c1
  rw [imgsq_cast, Nat.cast_mul, sq_cast, S2_cast] at c2
  refine ⟨Int.natCast_nonneg _, c1, Int.natCast_nonneg _, c2, ?_⟩
  cases hc : q.critical
  · rw [hc, Bool.cond_false] at h3
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h3
    obtain ⟨h4, h5⟩ := h3
    have c5 : (((E.r + q.error + P.r) * S : ℕ) : ℤ) < ((D.r * (2 * q.lower - D.r) : ℕ) : ℤ) := by
      exact_mod_cast h5
    have h4' : D.r ≤ 2 * q.lower := h4
    push_cast [Nat.cast_sub h4'] at c5
    rw [S_cast] at c5
    simp only [NSphere.toInt, NDisk.toInt, hc]
    exact c5
  · rw [hc, Bool.cond_true] at h3
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h3
    obtain ⟨⟨h4, h5⟩, h6⟩ := h3
    have c6 : (((E.r + q.error + P.r) * S : ℕ) : ℤ) < ((sq D.r : ℕ) : ℤ) := by exact_mod_cast h6
    rw [Nat.cast_mul, sq_cast, S_cast] at c6
    push_cast at c6
    simp only [NSphere.toInt, NDisk.toInt, hc, h4, h5, sub_self, ite_true]
    exact ⟨trivial, trivial, c6⟩

/-- **Soundness of one inside cell.** -/
theorem insideCell_valid {a c : NDisk}
    (h : (Nat.blt a.r c.r && Nat.blt (dsq a c) (sq (Nat.sub c.r a.r))) = true) :
    0 < c.toInt.radius - a.toInt.radius ∧
      a.toInt.distSq c.toInt < (c.toInt.radius - a.toInt.radius) ^ 2 := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2⟩ := h
  have c1 : ((a.r : ℕ) : ℤ) < (c.r : ℕ) := by exact_mod_cast h1
  have c2 : ((dsq a c : ℕ) : ℤ) < ((sq (c.r - a.r) : ℕ) : ℤ) := by exact_mod_cast h2
  rw [dsq_cast, sq_cast, Nat.cast_sub h1.le] at c2
  exact ⟨sub_pos.mpr c1, c2⟩

/-- The cell soundness in the form required by `FastRepellingLists`. -/
theorem cellB_sound : CellSound := fun _ _ _ _ _ _ _ h => cellB_valid h

/-- The sphere soundness in the form required by `FastRepellingLists`. -/
theorem sphereCellB_sound : SphereSound := fun _ _ _ _ h => sphereCellB_valid h

/-- The inside soundness in the form required by `FastRepellingLists`. -/
theorem insideCell_sound : InsideSound := fun _ _ h => insideCell_valid h

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepelling
