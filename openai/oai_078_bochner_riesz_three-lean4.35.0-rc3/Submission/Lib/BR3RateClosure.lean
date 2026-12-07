/-
Adapted from: here:o054

Classical rate closure and smooth characteristic-plane slice estimates,
written by session x0200 from the supplied paper Sections 6 and 8 and Mathlib.
No construction of a characteristic-plane or curve trace is asserted.
-/

import Mathlib

namespace Submission.Lib.BR3RateClosure

/-- The distinct-clock polynomial in the contact identity of Section 8. -/
def separateScore (m p x y w z : ℝ) : ℝ :=
  2 * p - m - p * x + (1 - p) * y + (m - p) * w + (1 + m - p) * z

/-- The horizontal rate surplus for distinct clocks. -/
def separateSurplus (x y w z : ℝ) : ℝ := x + y + w + z - 2

/-- The portion of the distinct-clock transfer rules needed by the finite
sign calculation. The cross-clock rules are weakened to monotonicity. -/
structure SeparateRates (s x y w z : ℝ) : Prop where
  x_nonneg : 0 ≤ x
  x_le_one : x ≤ 1
  y_nonneg : 0 ≤ y
  y_le_one : y ≤ 1
  w_nonneg : 0 ≤ w
  w_le_one : w ≤ 1
  z_nonneg : 0 ≤ z
  z_le_one : z ≤ 1
  xy : 0 < x → min 1 (x + s) ≤ y
  wz : 0 < w → min 1 (w + s) ≤ z
  xw : 0 < x → x ≤ w
  yz : 0 < y → y ≤ z

/-- Below saturation, the four transfer chains give an ordinary box of
linear inequalities. -/
theorem SeparateRates.chain_box {s x y w z : ℝ}
    (r : SeparateRates s x y w z) (hs : 0 < s) (hx : 0 < x) (hz : z < 1) :
    x ≤ w ∧ x + s ≤ y ∧ y ≤ z ∧ w + s ≤ z ∧ w ≤ 1 - s := by
  have hxw := r.xw hx
  have hw : 0 < w := hx.trans_le hxw
  have hxy := r.xy hx
  have hy : 0 < y := (lt_min (by norm_num) (add_pos hx hs)).trans_le hxy
  have hyz := r.yz hy
  have hy1 : y < 1 := hyz.trans_lt hz
  have hxy' : x + s ≤ y := by
    rcases min_le_iff.mp hxy with h | h
    · exact False.elim (not_le_of_gt hy1 h)
    · exact h
  have hwz : w + s ≤ z := by
    rcases min_le_iff.mp (r.wz hw) with h | h
    · exact False.elim (not_le_of_gt hz h)
    · exact h
  exact ⟨hxw, hxy', hyz, hwz, by linarith⟩

/-- The midpoint bound, valid on either side of the order of the middle clocks. -/
theorem SeparateRates.midpoint {s m x y w z : ℝ}
    (r : SeparateRates s x y w z) (hs : 0 < s) (hm : 0 < m)
    (hx : 0 < x) (hz : z < 1) :
    1 + s ≤ separateScore m ((1 + m) / 2) x y w z := by
  obtain ⟨hxw, hxy, hyz, hwz, _⟩ := r.chain_box hs hx hz
  have h₁ := mul_nonneg hm.le (sub_nonneg.mpr hxw)
  have h₂ := mul_nonneg hm.le (sub_nonneg.mpr hyz)
  dsimp [separateScore]
  nlinarith

/-- The left endpoint bound when the last coordinate has saturated. -/
theorem SeparateRates.left_endpoint {s m x y w z : ℝ}
    (r : SeparateRates s x y w z) (_hs : 0 < s) (hs1 : s ≤ 1)
    (hm : 0 < m) (hx : 0 < x) (hz : z = 1) :
    1 + s ≤ separateScore m 0 x y w z := by
  have hsy : s ≤ y := (le_min hs1 (by linarith)).trans (r.xy hx)
  have hw := mul_nonneg hm.le r.w_nonneg
  dsimp [separateScore]
  rw [hz]
  nlinarith

/-- The right endpoint bound when the first coordinate vanishes. -/
theorem SeparateRates.right_endpoint {s m x y w z : ℝ}
    (r : SeparateRates s x y w z) (_hs : 0 < s) (hs1 : s ≤ 1)
    (hm : 0 < m) (hx : x = 0) (hz : z < 1) :
    1 + s ≤ separateScore m (1 + m) x y w z := by
  have hw : w ≤ 1 - s := by
    rcases r.w_nonneg.eq_or_lt with hw | hw
    · linarith
    · rcases min_le_iff.mp (r.wz hw) with h | h
      · exact False.elim (not_le_of_gt hz h)
      · linarith
  have hy := mul_nonneg hm.le (sub_nonneg.mpr r.y_le_one)
  dsimp [separateScore]
  rw [hx]
  nlinarith

/-- Raising the last rate to one gives the required lower bound throughout
the left half of the clock interval, including the range m < p < 1. -/
theorem SeparateRates.capped_bound {s m p x y w z : ℝ}
    (r : SeparateRates s x y w z) (hs : 0 < s) (hm : 0 < m)
    (hx : 0 < x) (hz : z < 1) (hp : 0 ≤ p) (hp' : p ≤ (1 + m) / 2) :
    1 + s ≤ separateScore m p x y w 1 := by
  obtain ⟨hxw, hxy, hyz, hwz, hw⟩ := r.chain_box hs hx hz
  have hmp : 0 ≤ 1 + m - 2 * p := by linarith
  by_cases hp1 : p ≤ 1
  · have h₁ := mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hxy)
    have h₂ := mul_nonneg hmp r.x_nonneg
    have h₃ := mul_nonneg hm.le (sub_nonneg.mpr hxw)
    have h₄ := mul_nonneg hp (by linarith : 0 ≤ 1 - s - w)
    dsimp [separateScore]
    nlinarith
  · have hp1' : 0 ≤ p - 1 := by linarith
    have hmp' : 0 ≤ m - p := by linarith
    have h₁ := mul_nonneg hp1' (sub_nonneg.mpr r.y_le_one)
    have h₂ := mul_nonneg hmp' (sub_nonneg.mpr hxw)
    have h₃ := mul_nonneg hmp r.x_nonneg
    have h₄ : 0 ≤ 1 - s - x := by linarith
    dsimp [separateScore]
    nlinarith

/-- Score increments are minus the horizontal surplus times the clock increment. -/
theorem separateScore_sub (m p q x y w z : ℝ) :
    separateScore m p x y w z - separateScore m q x y w z =
      -(p - q) * separateSurplus x y w z := by
  dsimp [separateScore, separateSurplus]
  ring

/-- Tied clocks use one joint middle rate. -/
def tiedScore (p x q z : ℝ) : ℝ :=
  2 * p - 1 - p * x + (1 - p) * q + (2 - p) * z

def tiedSurplus (x q z : ℝ) : ℝ := x + q + z - 2

structure TiedRates (s x q z : ℝ) : Prop where
  x_nonneg : 0 ≤ x
  x_le_one : x ≤ 1
  q_nonneg : 0 ≤ q
  q_le_two : q ≤ 2
  z_nonneg : 0 ≤ z
  z_le_one : z ≤ 1
  xq : 0 < x → s ≤ q
  xz : 0 < x → z < 1 → x + s ≤ z
  zq : z < 1 → q ≤ 2 - s

theorem TiedRates.midpoint {s x q z : ℝ}
    (r : TiedRates s x q z) (hx : 0 < x) (hz : z < 1) :
    1 + s ≤ tiedScore 1 x q z := by
  have h := r.xz hx hz
  dsimp [tiedScore]
  linarith

theorem TiedRates.left_endpoint {s x q z : ℝ}
    (r : TiedRates s x q z) (hx : 0 < x) (hz : z = 1) :
    1 + s ≤ tiedScore 0 x q z := by
  have h := r.xq hx
  dsimp [tiedScore]
  rw [hz]
  linarith

theorem TiedRates.right_endpoint {s x q z : ℝ}
    (r : TiedRates s x q z) (hx : x = 0) (hz : z < 1) :
    1 + s ≤ tiedScore 2 x q z := by
  have h := r.zq hz
  dsimp [tiedScore]
  rw [hx]
  linarith

theorem TiedRates.capped_bound {s p x q z : ℝ}
    (r : TiedRates s x q z) (hx : 0 < x) (hz : z < 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    1 + s ≤ tiedScore p x q 1 := by
  have h₁ := mul_nonneg hp (by linarith [r.xz hx hz] : 0 ≤ 1 - s - x)
  have h₂ := mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr (r.xq hx))
  dsimp [tiedScore]
  nlinarith

theorem tiedScore_sub (p u x q z : ℝ) :
    tiedScore p x q z - tiedScore u x q z = -(p - u) * tiedSurplus x q z := by
  dsimp [tiedScore, tiedSurplus]
  ring

/-- The contact contradiction uses only the affine score and the endpoint
bounds, allowing the tied and distinct clock cases to share one proof. -/
structure ContactTuple where
  x : ℝ
  z : ℝ
  deficit : ℝ
  surplus : ℝ
  intercept : ℝ

def ContactTuple.value (t : ContactTuple) (p : ℝ) : ℝ := t.intercept - p * t.surplus

structure ContactTuple.Admissible (L s : ℝ) (t : ContactTuple) : Prop where
  x_nonneg : 0 ≤ t.x
  z_le_one : t.z ≤ 1
  deficit_nonneg : 0 ≤ t.deficit
  midpoint : 0 < t.x → t.z < 1 → 1 + s ≤ t.value (L / 2)
  left_endpoint : 0 < t.x → t.z = 1 → 1 + s ≤ t.value 0
  right_endpoint : t.x = 0 → t.z < 1 → 1 + s ≤ t.value L
  capped_bound : 0 < t.x → t.z < 1 → ∀ p : ℝ, 0 ≤ p → p ≤ L / 2 →
    1 + s ≤ t.value p + (L - p) * (1 - t.z)

theorem ContactTuple.value_mono {t : ContactTuple} {p q : ℝ}
    (h : t.surplus ≤ 0) (hpq : p ≤ q) : t.value p ≤ t.value q := by
  have hn := mul_nonneg (sub_nonneg.mpr hpq) (neg_nonneg.mpr h)
  dsimp [ContactTuple.value]
  nlinarith

theorem ContactTuple.value_anti {t : ContactTuple} {p q : ℝ}
    (h : 0 ≤ t.surplus) (hpq : p ≤ q) : t.value q ≤ t.value p := by
  have hn := mul_nonneg (sub_nonneg.mpr hpq) h
  dsimp [ContactTuple.value]
  nlinarith

/-- The last contradiction of Section 8. Only inward contact identities are
required, and the lower boundary uses its own positive-X plus tuple. -/
theorem contact_tuple_contradiction {L s K p : ℝ} {tM tP tZ : ContactTuple}
    (hL : 0 < L) (hp : 0 ≤ p) (hpL : p ≤ L) (hK : K < 1 + s)
    (hM : 0 < p → tM.Admissible L s ∧ tM.surplus ≤ 0 ∧
      0 < tM.x ∧ tM.value p + tM.deficit = K)
    (hP : p < L → tP.Admissible L s ∧ 0 ≤ tP.surplus ∧
      tP.value p + tP.deficit = K)
    (hZ : p = 0 → tZ.Admissible L s ∧ 0 < tZ.x ∧ tZ.z = tP.z ∧
      tZ.value p + tZ.deficit = K)
    (hjump : 0 < p → p < L →
      (L - p) * (tP.z - tM.z) ≤ tM.deficit - tP.deficit) : False := by
  by_cases hhalf : L / 2 ≤ p
  · have hp' : 0 < p := by linarith
    obtain ⟨hA, hB, hx, hid⟩ := hM hp'
    have hlow : 1 + s ≤ tM.value p := by
      rcases hA.z_le_one.eq_or_lt with hz | hz
      · exact (hA.left_endpoint hx hz).trans (tM.value_mono hB hp)
      · exact (hA.midpoint hx hz).trans (tM.value_mono hB hhalf)
    linarith [hA.deficit_nonneg]
  · have hhalf' : p < L / 2 := lt_of_not_ge hhalf
    have hp' : p < L := by linarith
    obtain ⟨hA, hB, hid⟩ := hP hp'
    have hzP : tP.z = 1 := by
      by_contra hn
      have hz : tP.z < 1 := lt_of_le_of_ne hA.z_le_one hn
      have hlow : 1 + s ≤ tP.value p := by
        rcases hA.x_nonneg.eq_or_lt with hx | hx
        · exact (hA.right_endpoint hx.symm hz).trans (tP.value_anti hB hpL)
        · exact (hA.midpoint hx hz).trans (tP.value_anti hB hhalf'.le)
      linarith [hA.deficit_nonneg]
    by_cases hp0 : p = 0
    · obtain ⟨hAZ, hxZ, hzZ, hidZ⟩ := hZ hp0
      have hzZ' : tZ.z = 1 := hzZ.trans hzP
      have hlow := hAZ.left_endpoint hxZ hzZ'
      rw [← hp0] at hlow
      linarith [hAZ.deficit_nonneg]
    · have hp0' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      obtain ⟨hAM, hBM, hxM, hidM⟩ := hM hp0'
      have hzM : tM.z < 1 := by
        by_contra hn
        have hzM' : tM.z = 1 := le_antisymm hAM.z_le_one (le_of_not_gt hn)
        have hlow := (hAM.left_endpoint hxM hzM').trans (tM.value_mono hBM hp)
        linarith [hAM.deficit_nonneg]
      have hj := hjump hp0' hp'
      rw [hzP] at hj
      have hlow := hAM.capped_bound hxM hzM p hp hhalf'.le
      linarith [hA.deficit_nonneg]

def separateTuple (m x y w z D : ℝ) : ContactTuple where
  x := x
  z := z
  deficit := D
  surplus := separateSurplus x y w z
  intercept := separateScore m 0 x y w z

theorem separateTuple_value (m p x y w z D : ℝ) :
    (separateTuple m x y w z D).value p = separateScore m p x y w z := by
  dsimp [separateTuple, ContactTuple.value, separateScore, separateSurplus]
  ring

theorem SeparateRates.admissible {m s x y w z D : ℝ}
    (r : SeparateRates s x y w z) (hm : 0 < m) (hs : 0 < s) (hs1 : s ≤ 1)
    (hD : 0 ≤ D) : (separateTuple m x y w z D).Admissible (1 + m) s := by
  refine ⟨r.x_nonneg, r.z_le_one, hD, ?_, ?_, ?_, ?_⟩
  · intro hx hz
    rw [separateTuple_value]
    exact r.midpoint hs hm hx hz
  · intro hx hz
    rw [separateTuple_value]
    exact r.left_endpoint hs hs1 hm hx hz
  · intro hx hz
    rw [separateTuple_value]
    exact r.right_endpoint hs hs1 hm hx hz
  · intro hx hz p hp hp'
    rw [separateTuple_value]
    have h := r.capped_bound hs hm hx hz hp hp'
    convert h using 1
    dsimp [separateTuple, separateScore]
    ring

def tiedTuple (x q z D : ℝ) : ContactTuple where
  x := x
  z := z
  deficit := D
  surplus := tiedSurplus x q z
  intercept := tiedScore 0 x q z

theorem tiedTuple_value (p x q z D : ℝ) :
    (tiedTuple x q z D).value p = tiedScore p x q z := by
  dsimp [tiedTuple, ContactTuple.value, tiedScore, tiedSurplus]
  ring

theorem TiedRates.admissible {s x q z D : ℝ}
    (r : TiedRates s x q z) (hD : 0 ≤ D) :
    (tiedTuple x q z D).Admissible 2 s := by
  refine ⟨r.x_nonneg, r.z_le_one, hD, ?_, ?_, ?_, ?_⟩
  · intro hx hz
    rw [tiedTuple_value]
    simpa using r.midpoint hx hz
  · intro hx hz
    rw [tiedTuple_value]
    exact r.left_endpoint hx hz
  · intro hx hz
    rw [tiedTuple_value]
    exact r.right_endpoint hx hz
  · intro hx hz p hp hp'
    rw [tiedTuple_value]
    have h := r.capped_bound hx hz hp (by norm_num at hp'; exact hp')
    convert h using 1
    dsimp [tiedTuple, tiedScore]
    ring

/-- A version of the finite closure using only elementary real functions.
Indices 0, 1, 2 denote the minus, plus, and positive-X boundary tuples. -/
theorem finite_contact_closure
    (L s K p : ℝ) (x z D B f : Fin 3 → ℝ)
    (hL : 0 < L) (hp : 0 ≤ p) (hpL : p ≤ L) (hK : K < 1 + s)
    (hr : ∀ j : Fin 3, 0 ≤ x j ∧ z j ≤ 1 ∧ 0 ≤ D j ∧
      (0 < x j → z j < 1 → 1 + s ≤ f j - L / 2 * B j) ∧
      (0 < x j → z j = 1 → 1 + s ≤ f j) ∧
      (x j = 0 → z j < 1 → 1 + s ≤ f j - L * B j) ∧
      (0 < x j → z j < 1 → ∀ v : ℝ, 0 ≤ v → v ≤ L / 2 →
        1 + s ≤ f j - v * B j + (L - v) * (1 - z j)))
    (hM : 0 < p → B 0 ≤ 0 ∧ 0 < x 0 ∧ f 0 - p * B 0 + D 0 = K)
    (hP : p < L → 0 ≤ B 1 ∧ f 1 - p * B 1 + D 1 = K)
    (hZ : p = 0 → 0 < x 2 ∧ z 2 = z 1 ∧ f 2 - p * B 2 + D 2 = K)
    (hjump : 0 < p → p < L → (L - p) * (z 1 - z 0) ≤ D 0 - D 1) : False := by
  let t (j : Fin 3) : ContactTuple := ⟨x j, z j, D j, B j, f j⟩
  have hadm (j : Fin 3) : (t j).Admissible L s := by
    obtain ⟨hx, hz, hD, hmid, hleft, hright, hcap⟩ := hr j
    refine ⟨hx, hz, hD, hmid, ?_, hright, hcap⟩
    simpa only [ContactTuple.value, zero_mul, sub_zero] using hleft
  apply contact_tuple_contradiction (tM := t 0) (tP := t 1) (tZ := t 2)
    hL hp hpL hK
  · intro hp'
    obtain ⟨hB, hx, hid⟩ := hM hp'
    exact ⟨hadm 0, hB, hx, hid⟩
  · intro hp'
    obtain ⟨hB, hid⟩ := hP hp'
    exact ⟨hadm 1, hB, hid⟩
  · intro hp'
    obtain ⟨hx, hz, hid⟩ := hZ hp'
    exact ⟨hadm 2, hx, hz, hid⟩
  · exact hjump

/-- The distinct-clock contact data force the universal rate below gamma.
No identity or sign is imposed on an inactive side of the aperture boundary. -/
theorem separate_contact_closure
    {m s γ β p : ℝ} (x y w z D : Fin 3 → ℝ)
    (hm : 0 < m) (hs : 0 < s) (hs1 : s ≤ 1)
    (hγ : 0 < γ) (hβ : γ < β) (hp : 0 ≤ p) (hpL : p ≤ 1 + m)
    (hr : ∀ j, SeparateRates s (x j) (y j) (w j) (z j))
    (hD : ∀ j, 0 ≤ D j)
    (hM : 0 < p → x 0 + y 0 + w 0 + z 0 ≤ 2 ∧ γ ≤ x 0 ∧
      separateScore m p (x 0) (y 0) (w 0) (z 0) + D 0 = 2 * s - β - γ * m)
    (hP : p < 1 + m → 2 ≤ x 1 + y 1 + w 1 + z 1 ∧
      separateScore m p (x 1) (y 1) (w 1) (z 1) + D 1 = 2 * s - β - γ * m)
    (hZ : p = 0 → γ ≤ x 2 ∧ z 2 = z 1 ∧
      separateScore m p (x 2) (y 2) (w 2) (z 2) + D 2 = 2 * s - β - γ * m)
    (hjump : 0 < p → p < 1 + m →
      (1 + m - p) * (z 1 - z 0) ≤ D 0 - D 1) : False := by
  let t (j : Fin 3) := separateTuple m (x j) (y j) (w j) (z j) (D j)
  have hL : 0 < 1 + m := by linarith
  have hK : 2 * s - β - γ * m < 1 + s := by nlinarith [mul_pos hγ hm]
  apply contact_tuple_contradiction (tM := t 0) (tP := t 1) (tZ := t 2) hL hp hpL hK
  · intro hp'
    obtain ⟨hB, hx, hid⟩ := hM hp'
    refine ⟨(hr 0).admissible hm hs hs1 (hD 0), ?_, hγ.trans_le hx, ?_⟩
    · change x 0 + y 0 + w 0 + z 0 - 2 ≤ 0
      linarith
    · change (separateTuple m (x 0) (y 0) (w 0) (z 0) (D 0)).value p + D 0 = _
      rw [separateTuple_value]
      exact hid
  · intro hp'
    obtain ⟨hB, hid⟩ := hP hp'
    refine ⟨(hr 1).admissible hm hs hs1 (hD 1), ?_, ?_⟩
    · change 0 ≤ x 1 + y 1 + w 1 + z 1 - 2
      linarith
    · change (separateTuple m (x 1) (y 1) (w 1) (z 1) (D 1)).value p + D 1 = _
      rw [separateTuple_value]
      exact hid
  · intro hp'
    obtain ⟨hx, hz, hid⟩ := hZ hp'
    refine ⟨(hr 2).admissible hm hs hs1 (hD 2), hγ.trans_le hx, hz, ?_⟩
    change (separateTuple m (x 2) (y 2) (w 2) (z 2) (D 2)).value p + D 2 = _
    rw [separateTuple_value]
    exact hid
  · exact hjump

/-- The same contact calculation when the middle clocks are tied. -/
theorem tied_contact_closure
    {s γ β p : ℝ} (x q z D : Fin 3 → ℝ)
    (hs1 : s ≤ 1) (hγ : 0 < γ) (hβ : γ < β) (hp : 0 ≤ p) (hpL : p ≤ 2)
    (hr : ∀ j, TiedRates s (x j) (q j) (z j)) (hD : ∀ j, 0 ≤ D j)
    (hM : 0 < p → x 0 + q 0 + z 0 ≤ 2 ∧ γ ≤ x 0 ∧
      tiedScore p (x 0) (q 0) (z 0) + D 0 = 2 * s - β - γ)
    (hP : p < 2 → 2 ≤ x 1 + q 1 + z 1 ∧
      tiedScore p (x 1) (q 1) (z 1) + D 1 = 2 * s - β - γ)
    (hZ : p = 0 → γ ≤ x 2 ∧ z 2 = z 1 ∧
      tiedScore p (x 2) (q 2) (z 2) + D 2 = 2 * s - β - γ)
    (hjump : 0 < p → p < 2 → (2 - p) * (z 1 - z 0) ≤ D 0 - D 1) : False := by
  let t (j : Fin 3) := tiedTuple (x j) (q j) (z j) (D j)
  have hK : 2 * s - β - γ < 1 + s := by linarith
  apply contact_tuple_contradiction (tM := t 0) (tP := t 1) (tZ := t 2)
    (by norm_num) hp hpL hK
  · intro hp'
    obtain ⟨hB, hx, hid⟩ := hM hp'
    refine ⟨(hr 0).admissible (hD 0), ?_, hγ.trans_le hx, ?_⟩
    · change x 0 + q 0 + z 0 - 2 ≤ 0
      linarith
    · change (tiedTuple (x 0) (q 0) (z 0) (D 0)).value p + D 0 = _
      rw [tiedTuple_value]
      exact hid
  · intro hp'
    obtain ⟨hB, hid⟩ := hP hp'
    refine ⟨(hr 1).admissible (hD 1), ?_, ?_⟩
    · change 0 ≤ x 1 + q 1 + z 1 - 2
      linarith
    · change (tiedTuple (x 1) (q 1) (z 1) (D 1)).value p + D 1 = _
      rw [tiedTuple_value]
      exact hid
  · intro hp'
    obtain ⟨hx, hz, hid⟩ := hZ hp'
    refine ⟨(hr 2).admissible (hD 2), hγ.trans_le hx, hz, ?_⟩
    change (tiedTuple (x 2) (q 2) (z 2) (D 2)).value p + D 2 = _
    rw [tiedTuple_value]
    exact hid
  · exact hjump

end Submission.Lib.BR3RateClosure

namespace Submission.Lib.BR3RateClosure

open Finset

/-- The finite Hessian identity behind the characteristic-plane flux estimate.
Only symmetry is needed; the diagonal entries cancel. -/
theorem characteristic_flux_identity {I : Type*} [Fintype I]
    (c : I → ℝ) (C : ℝ) (H : I → I → ℝ) (hsym : ∀ i j, H i j = H j i) :
    (∑ i, (1 + C - c i) * ∑ j, (c j - c i) * H i j) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, (c j - c i) ^ 2 * H i j := by
  classical
  have hswap :
      (∑ i, ∑ j, (1 + C - c j) * (c i - c j) * H i j) =
      ∑ i, ∑ j, (1 + C - c i) * (c j - c i) * H i j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hsym j i]
  have hterm (i j : I) : (c j - c i) ^ 2 * H i j =
      (1 + C - c i) * (c j - c i) * H i j +
      (1 + C - c j) * (c i - c j) * H i j := by ring
  simp_rw [hterm, sum_add_distrib]
  rw [hswap]
  simp_rw [mul_sum, ← mul_assoc]
  ring

/-- Including the label coordinate gives the full smooth flux identity. -/
theorem characteristic_full_flux_identity {I : Type*} [Fintype I]
    (c b : I → ℝ) (C : ℝ) (H : I → I → ℝ) (hsym : ∀ i j, H i j = H j i) :
    (∑ i, (1 + C - c i) * (b i + ∑ j, (c j - c i) * H i j)) =
      (∑ i, (1 + C - c i) * b i) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, (c j - c i) ^ 2 * H i j := by
  simp_rw [mul_add, sum_add_distrib]
  rw [characteristic_flux_identity c C H hsym]

/-- Nonpositive mixed derivatives give a nonpositive flux. -/
theorem characteristic_full_flux_nonpos {I : Type*} [Fintype I]
    (c b : I → ℝ) (C : ℝ) (H : I → I → ℝ)
    (hsym : ∀ i j, H i j = H j i) (hc : ∀ i, c i ≤ C)
    (hb : ∀ i, b i ≤ 0) (hH : ∀ i j, i ≠ j → H i j ≤ 0) :
    (∑ i, (1 + C - c i) * (b i + ∑ j, (c j - c i) * H i j)) ≤ 0 := by
  rw [characteristic_full_flux_identity c b C H hsym]
  apply add_nonpos
  · apply sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hc i]) (hb i)
  · apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    apply sum_nonpos
    intro i _
    apply sum_nonpos
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hH i j hij)

/-- Clock separation makes the flux coercive in every off-diagonal mixed
term and in the label terms. This is the pointwise part of the trace mass bound. -/
theorem characteristic_flux_coercive {I : Type*} [Fintype I] [DecidableEq I]
    (c b : I → ℝ) (C δ : ℝ) (H : I → I → ℝ)
    (hsym : ∀ i j, H i j = H j i) (hc : ∀ i, c i ≤ C)
    (hδ : 0 ≤ δ) (hsep : ∀ i j, i ≠ j → δ ≤ |c j - c i|)
    (hb : ∀ i, b i ≤ 0) (hH : ∀ i j, i ≠ j → H i j ≤ 0) :
    (∑ i, -b i) + (δ ^ 2 / 2) *
      (∑ i, ∑ j, if i = j then 0 else -H i j) ≤
      -(∑ i, (1 + C - c i) * (b i + ∑ j, (c j - c i) * H i j)) := by
  have hlabel : (∑ i, -b i) ≤ ∑ i, (1 + C - c i) * (-b i) := by
    apply sum_le_sum
    intro i _
    have hq : 1 ≤ 1 + C - c i := by linarith [hc i]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (neg_nonneg.mpr (hb i))
  have hmixed :
      δ ^ 2 * (∑ i, ∑ j, if i = j then 0 else -H i j) ≤
        ∑ i, ∑ j, (c j - c i) ^ 2 * (-H i j) := by
    simp_rw [mul_sum]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false]
      have hsq : δ ^ 2 ≤ (c j - c i) ^ 2 := by
        have h := (sq_le_sq₀ hδ (abs_nonneg (c j - c i))).mpr (hsep i j hij)
        simpa only [sq_abs] using h
      exact mul_le_mul_of_nonneg_right hsq (neg_nonneg.mpr (hH i j hij))
  have hsum := add_le_add hlabel (mul_le_mul_of_nonneg_left hmixed
    (by norm_num : (0 : ℝ) ≤ 1 / 2))
  calc
    _ = (∑ i, -b i) + (1 / 2 : ℝ) *
        (δ ^ 2 * ∑ i, ∑ j, if i = j then 0 else -H i j) := by ring
    _ ≤ (∑ i, (1 + C - c i) * (-b i)) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, (c j - c i) ^ 2 * (-H i j) := hsum
    _ = _ := by
      rw [characteristic_full_flux_identity c b C H hsym]
      simp_rw [mul_neg, sum_neg_distrib]
      ring

end Submission.Lib.BR3RateClosure

namespace Submission.Lib.BR3RateClosure

open MeasureTheory

/-- A compact test function controls a directional derivative by the bound
on the undifferentiated field. This is the integration by parts estimate
used for smooth characteristic-plane slices. -/
theorem compact_directional_integral_bound
    {χ g : ℝ × ℝ → ℝ} {M : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hg : ContDiff ℝ 1 g)
    (hcompact : HasCompactSupport χ) (_hM : 0 ≤ M)
    (hbound : ∀ x ∈ tsupport χ, |g x| ≤ M) (v : ℝ × ℝ) :
    |∫ x, χ x * fderiv ℝ g x v| ≤ M * ∫ x, |fderiv ℝ χ x v| := by
  have hχv : Continuous (fun x => fderiv ℝ χ x v) :=
    (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgv : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hχvc : HasCompactSupport (fun x => fderiv ℝ χ x v) :=
    hcompact.fderiv_apply ℝ v
  have hχg : Integrable (fun x => χ x * g x) :=
    (hχ.continuous.mul hg.continuous).integrable_of_hasCompactSupport hcompact.mul_right
  have hχvg : Integrable (fun x => fderiv ℝ χ x v * g x) :=
    (hχv.mul hg.continuous).integrable_of_hasCompactSupport hχvc.mul_right
  have hχgv : Integrable (fun x => χ x * fderiv ℝ g x v) :=
    (hχ.continuous.mul hgv).integrable_of_hasCompactSupport hcompact.mul_right
  have hχvi : Integrable (fun x => fderiv ℝ χ x v) :=
    hχv.integrable_of_hasCompactSupport hχvc
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hχvg hχgv hχg
    (fun x _ => (hχ.differentiable (by norm_num)) x)
    (fun x _ => (hg.differentiable (by norm_num)) x)
  have hnorm : Integrable (fun x => |fderiv ℝ χ x v * g x|) := by
    simpa only [Real.norm_eq_abs] using hχvg.norm
  have hnorm' : Integrable (fun x => M * |fderiv ℝ χ x v|) := by
    simpa only [Real.norm_eq_abs] using hχvi.norm.const_mul M
  rw [hparts, abs_neg]
  calc
    _ ≤ ∫ x, |fderiv ℝ χ x v * g x| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => fderiv ℝ χ x v * g x)
    _ ≤ ∫ x, M * |fderiv ℝ χ x v| := by
      apply integral_mono hnorm hnorm'
      intro x
      change |fderiv ℝ χ x v * g x| ≤ M * |fderiv ℝ χ x v|
      by_cases hx : x ∈ tsupport χ
      · rw [abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hbound x hx) (abs_nonneg _)
      · rw [fderiv_of_notMem_tsupport ℝ hx]
        simp
    _ = _ := integral_const_mul _ _

/-- A nonnegative weighted directional flux bounds any continuous energy
below it, uniformly over the smooth fields on the support of the cutoff. -/
theorem compact_flux_integral_bound {I : Type*} [Fintype I]
    {χ energy : ℝ × ℝ → ℝ} {M : ℝ}
    (g : I → ℝ × ℝ → ℝ) (q : I → ℝ) (v : I → ℝ × ℝ)
    (hχ : ContDiff ℝ 1 χ) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hcompact : HasCompactSupport χ) (hM : 0 ≤ M)
    (hχpos : ∀ x, 0 ≤ χ x) (hq : ∀ i, 0 ≤ q i)
    (hbound : ∀ i x, x ∈ tsupport χ → |g i x| ≤ M)
    (henergy : Continuous energy)
    (hflux : ∀ x, energy x ≤ -(∑ i, q i * fderiv ℝ (g i) x (v i))) :
    (∫ x, χ x * energy x) ≤ M * ∑ i, q i * ∫ x, |fderiv ℝ χ x (v i)| := by
  classical
  have hprod (i : I) : Integrable (fun x => χ x * fderiv ℝ (g i) x (v i)) := by
    have hd : Continuous (fun x => fderiv ℝ (g i) x (v i)) :=
      ((hg i).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hχ.continuous.mul hd).integrable_of_hasCompactSupport hcompact.mul_right
  have hE : Integrable (fun x => χ x * energy x) :=
    (hχ.continuous.mul henergy).integrable_of_hasCompactSupport hcompact.mul_right
  have hsum : Integrable (fun x => ∑ i, (-q i) *
      (χ x * fderiv ℝ (g i) x (v i))) := by
    exact integrable_finsetSum _ (fun i _ => (hprod i).const_mul _)
  have hpoint (x : ℝ × ℝ) : χ x * energy x ≤
      ∑ i, (-q i) * (χ x * fderiv ℝ (g i) x (v i)) := by
    calc
      _ ≤ χ x * (-(∑ i, q i * fderiv ℝ (g i) x (v i))) :=
        mul_le_mul_of_nonneg_left (hflux x) (hχpos x)
      _ = _ := by
        rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
  calc
    _ ≤ ∫ x, ∑ i, (-q i) * (χ x * fderiv ℝ (g i) x (v i)) :=
      integral_mono hE hsum hpoint
    _ = ∑ i, (-q i) * ∫ x, χ x * fderiv ℝ (g i) x (v i) := by
      rw [integral_finsetSum _ (fun i _ => (hprod i).const_mul _)]
      simp_rw [integral_const_mul]
    _ ≤ ∑ i, q i * (M * ∫ x, |fderiv ℝ χ x (v i)|) := by
      apply Finset.sum_le_sum
      intro i _
      have hb := compact_directional_integral_bound hχ (hg i) hcompact hM
        (hbound i) (v i)
      have hn := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb) (hq i)
      simpa only [mul_neg, neg_mul] using hn
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- The smooth characteristic-plane mass estimate: the cutoff controls the
sum of all mixed masses through the bounded first-derivative fields. -/
theorem characteristic_slice_mass_bound {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ℝ) (C δ M : ℝ)
    (χ : ℝ × ℝ → ℝ) (g b : I → ℝ × ℝ → ℝ)
    (H : I → I → ℝ × ℝ → ℝ)
    (hc : ∀ i, c i ≤ C) (hδ : 0 ≤ δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ |c j - c i|)
    (hχ : ContDiff ℝ 1 χ) (hcompact : HasCompactSupport χ)
    (hχpos : ∀ x, 0 ≤ χ x) (hM : 0 ≤ M)
    (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hbound : ∀ i x, x ∈ tsupport χ → |g i x| ≤ M)
    (hbcont : ∀ i, Continuous (b i)) (hHcont : ∀ i j, Continuous (H i j))
    (hb : ∀ i x, b i x ≤ 0)
    (hH : ∀ i j x, i ≠ j → H i j x ≤ 0)
    (hsym : ∀ i j x, H i j x = H j i x)
    (hder : ∀ i x, fderiv ℝ (g i) x (-c i, 1) =
      b i x + ∑ j, (c j - c i) * H i j x) :
    (∫ x, χ x * ((∑ i, -b i x) + (δ ^ 2 / 2) *
      (∑ i, ∑ j, if i = j then 0 else -H i j x))) ≤
    M * ∑ i, (1 + C - c i) * ∫ x, |fderiv ℝ χ x (-c i, 1)| := by
  apply compact_flux_integral_bound g (fun i => 1 + C - c i)
    (fun i => (-c i, 1)) hχ hg hcompact hM hχpos
    (fun i => by linarith [hc i]) hbound
  · apply Continuous.add
    · exact continuous_finsetSum _ (fun i _ => (hbcont i).neg)
    · apply Continuous.const_mul
      apply continuous_finsetSum
      intro i _
      apply continuous_finsetSum
      intro j _
      by_cases hij : i = j
      · simpa only [hij, ite_true] using (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℝ)))
      · simp only [hij, ite_false]
        fun_prop
  · intro x
    simp_rw [hder]
    exact characteristic_flux_coercive c (fun i => b i x) C δ
      (fun i j => H i j x) (fun i j => hsym i j x) hc hδ hsep
      (fun i => hb i x) (fun i j hij => hH i j x hij)

end Submission.Lib.BR3RateClosure


namespace Submission.Lib.BR3RateClosure

open Filter Topology

/-- A Lipschitz family taking values in a complete metric space has a unique
strong trace at every closure point of its parameter set. It applies to
local L1 slice families once the flux estimate gives their Lipschitz bound. -/
theorem lipschitz_trace_at_closure {E F : Type*}
    [PseudoMetricSpace E] [MetricSpace F] [CompleteSpace F]
    {S : Set E} {a : E} {g : E → F} {K : NNReal}
    (ha : a ∈ closure S) (hg : LipschitzOnWith K g S) :
    ∃ A : F, Tendsto g (𝓝[S] a) (𝓝 A) ∧
      (∀ z ∈ S, dist (g z) A ≤ (K : ℝ) * dist z a) ∧
      (∀ B : F, Tendsto g (𝓝[S] a) (𝓝 B) → B = A) := by
  have : NeBot (𝓝[S] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  have hC : Cauchy (𝓝[S] a) := cauchy_nhds.mono nhdsWithin_le_nhds
  have hCg : Cauchy (map g (𝓝[S] a)) :=
    hC.map_of_le hg.uniformContinuousOn (by exact inf_le_right)
  obtain ⟨A, hA⟩ := cauchy_map_iff_exists_tendsto.mp hCg
  refine ⟨A, hA, ?_, ?_⟩
  · intro z hz
    have hleft : Tendsto (fun y => dist (g z) (g y)) (𝓝[S] a) (𝓝 (dist (g z) A)) :=
      tendsto_const_nhds.dist hA
    have hright : Tendsto (fun y => (K : ℝ) * dist z y) (𝓝[S] a)
        (𝓝 ((K : ℝ) * dist z a)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.dist nhdsWithin_le_nhds)
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hg.dist_le_mul z hz y hy
  · intro B hB
    exact tendsto_nhds_unique hB hA

end Submission.Lib.BR3RateClosure


namespace Submission.Lib.BR3RateClosure

open Finset Classical

/-- In a bounded-degree relation, the conditional collision mass is at most
the degree bound times the largest atom. -/
theorem related_collision_le_mode {A : Type*} [Fintype A]
    (q : A → ℝ) (R : A → A → Prop) (C : ℝ) (a₀ : A)
    (hq : ∀ a, 0 ≤ q a) (hmax : ∀ a, q a ≤ q a₀)
    (hdegree : ∀ a, ((univ.filter (R a)).card : ℝ) ≤ C) :
    (∑ a, ∑ b ∈ univ.filter (R a), q a * q b / (∑ c, q c)) ≤ C * q a₀ := by
  by_cases htotal : ∑ a, q a = 0
  · have hzero (a : A) : q a = 0 := by
      have hb := single_le_sum (fun a _ => hq a) (mem_univ a)
      rw [htotal] at hb
      exact le_antisymm hb (hq a)
    simp [hzero]
  have htotalpos : 0 < ∑ a, q a := lt_of_le_of_ne (sum_nonneg (fun a _ => hq a))
    (Ne.symm htotal)
  have hneighborhood (a : A) : ∑ b ∈ univ.filter (R a), q b ≤ C * q a₀ := by
    calc
      _ ≤ ∑ _b ∈ univ.filter (R a), q a₀ := sum_le_sum (fun b _ => hmax b)
      _ = ((univ.filter (R a)).card : ℝ) * q a₀ := by simp
      _ ≤ C * q a₀ := mul_le_mul_of_nonneg_right (hdegree a) (hq a₀)
  calc
    _ = ∑ a, (q a / (∑ c, q c)) * (∑ b ∈ univ.filter (R a), q b) := by
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      ring
    _ ≤ ∑ a, (q a / (∑ c, q c)) * (C * q a₀) := by
      apply sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (hneighborhood a) (div_nonneg (hq a) htotalpos.le)
    _ = C * q a₀ := by
      rw [← sum_mul, ← sum_div, div_self htotalpos.ne', one_mul]

/-- A deterministic predictor succeeds with at least the conditional
near-collision probability divided by the bounded ambiguity degree. -/
theorem exists_predictor_of_related_collision {I A : Type*}
    [Fintype I] [Fintype A] [Nonempty A]
    (p : I → A → ℝ) (R : A → A → Prop) (C : ℝ)
    (hp : ∀ i a, 0 ≤ p i a)
    (hdegree : ∀ a, ((univ.filter (R a)).card : ℝ) ≤ C) :
    ∃ d : I → A,
      (∀ i a, p i a ≤ p i (d i)) ∧
      (∑ i, ∑ a, ∑ b ∈ univ.filter (R a),
        p i a * p i b / (∑ c, p i c)) ≤ C * ∑ i, p i (d i) := by
  have hex (i : I) : ∃ a₀ : A, ∀ a, p i a ≤ p i a₀ := by
    obtain ⟨a₀, _, hmax⟩ := exists_max_image univ (p i) univ_nonempty
    exact ⟨a₀, fun a => hmax a (mem_univ a)⟩
  choose d hd using hex
  refine ⟨d, hd, ?_⟩
  calc
    _ ≤ ∑ i, C * p i (d i) := sum_le_sum (fun i _ =>
      related_collision_le_mode (p i) R C (d i) (hp i) (hd i) hdegree)
    _ = _ := (mul_sum _ _ _).symm

end Submission.Lib.BR3RateClosure
