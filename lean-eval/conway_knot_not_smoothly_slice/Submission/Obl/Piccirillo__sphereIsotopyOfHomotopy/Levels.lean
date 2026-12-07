import Mathlib

/-! Coordinates on the real line associated to a sequence of nested strips. -/

open Set Function

noncomputable section
namespace Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy

/-- Extend an increasing, doubly unbounded sequence by linear interpolation. -/
private theorem interpolate_levels (r : ℤ → ℝ) (hr : StrictMono r)
    (hlo : ∀ y, ∃ i, r i ≤ y) (hhi : ∀ y, ∃ i, y < r i) :
    ∃ e : ℝ ≃o ℝ, ∀ i : ℤ, e i = r i := by
  let f (x : ℝ) := r ⌊x⌋ + (x - ⌊x⌋) * (r (⌊x⌋ + 1) - r ⌊x⌋)
  have bounds (x : ℝ) : r ⌊x⌋ ≤ f x ∧ f x < r (⌊x⌋ + 1) := by
    have hd : 0 < r (⌊x⌋ + 1) - r ⌊x⌋ := sub_pos.mpr (hr (lt_add_one _))
    have hl := Int.floor_le x
    have hu := Int.lt_floor_add_one x
    dsimp only [f]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hl) hd.le]
    · nlinarith [mul_pos (sub_pos.mpr hu) hd]
  have strict : StrictMono f := by
    intro x y hxy
    rcases eq_or_lt_of_le (Int.floor_mono hxy.le) with h | h
    · dsimp only [f]
      rw [h]
      nlinarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (hr (lt_add_one ⌊y⌋)))]
    · exact (bounds x).2.trans_le ((hr.monotone (by omega)).trans (bounds y).1)
  have onto : Surjective f := by
    intro y
    obtain ⟨k,hk⟩ := hhi y
    obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => r i ≤ y)
      ⟨k, fun j hj => (hr.lt_iff_lt.mp (hj.trans_lt hk)).le⟩ (hlo y)
    have hu : y < r (i + 1) := by
      by_contra! h
      have := hmax _ h
      omega
    let u := (y - r i) / (r (i+1) - r i)
    have hd : 0 < r (i+1) - r i := sub_pos.mpr (hr (lt_add_one i))
    have h0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hi) hd.le
    have h1 : u < 1 := (div_lt_one hd).mpr (sub_lt_sub_right hu _)
    have hm : ⌊(i : ℝ) + u⌋ = i := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    refine ⟨(i : ℝ) + u, ?_⟩
    simp only [f, hm, add_sub_cancel_left]
    dsimp [u]
    field_simp
    ring
  exact ⟨strict.orderIsoOfSurjective f onto, fun i => by change f i = _; simp [f]⟩

/-- If a relation preserves both ends in both directions, there are real
coordinates in which its displacement is at most two. -/
theorem compress_ends {X : Type*} (a b : X → ℝ)
    (right : ∀ r : ℝ, ∃ s, ∀ z, (s ≤ a z → r ≤ b z) ∧ (s ≤ b z → r ≤ a z))
    (left : ∀ r : ℝ, ∃ s, ∀ z, (a z ≤ s → b z ≤ r) ∧ (b z ≤ s → a z ≤ r)) :
    ∃ e : ℝ ≃o ℝ, ∀ z, |e (b z) - e (a z)| ≤ 2 := by
  choose R hR using right
  choose L hL using left
  let pos : ℕ → ℝ := fun n => (fun x => max (x+1) (R x))^[n] 0
  let neg : ℕ → ℝ := fun n => (fun x => min (x-1) (L (x-1)))^[n] 0
  have ps (n : ℕ) : pos (n+1) = max (pos n+1) (R (pos n)) :=
    iterate_succ_apply' _ _ _
  have ns (n : ℕ) : neg (n+1) = min (neg n-1) (L (neg n-1)) :=
    iterate_succ_apply' _ _ _
  have pg (n : ℕ) : pos n+1 ≤ pos (n+1) := ps n ▸ le_max_left _ _
  have ng (n : ℕ) : neg (n+1) ≤ neg n-1 := ns n ▸ min_le_left _ _
  let r : ℤ → ℝ
    | .ofNat n => pos n
    | .negSucc n => neg (n+1)
  have rp (n : ℕ) : r n = pos n := rfl
  have rn (n : ℕ) : r (Int.negSucc n) = neg (n+1) := rfl
  have rn' (n : ℕ) : r (Int.negSucc n + 1) = neg n := by cases n <;> rfl
  have dr (i : ℤ) : r i + 1 ≤ r (i+1) := by
    cases i with
    | ofNat n => exact pg n
    | negSucc n => rw [rn, rn']; linarith [ng n]
  have hr : StrictMono r := strictMono_int_of_lt_succ (fun i => by linarith [dr i])
  have hi (n : ℕ) : (n : ℝ) ≤ pos n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => push_cast; linarith [pg n]
  have lo (n : ℕ) : neg n ≤ -(n : ℝ) := by
    induction n with
    | zero => exact le_of_eq (neg_zero.symm)
    | succ n ih => push_cast; linarith [ng n]
  obtain ⟨p, hp⟩ := interpolate_levels r hr (fun y => by
    obtain ⟨n,hn⟩ := exists_nat_gt (-y)
    refine ⟨Int.negSucc n, ?_⟩
    rw [rn]
    have h := lo (n+1)
    push_cast at h
    linarith) (fun y => by
    obtain ⟨n,hn⟩ := exists_nat_gt y
    exact ⟨n, hn.trans_le (hi n)⟩)
  have step (i : ℤ) (z : X) :
      (a z < r i → b z < r (i+1)) ∧ (b z < r i → a z < r (i+1)) := by
    cases i with
    | ofNat n =>
      change (a z < pos n → b z < pos (n+1)) ∧ (b z < pos n → a z < pos (n+1))
      have hb : R (pos n) ≤ pos (n+1) := ps n ▸ le_max_right _ _
      exact ⟨fun h => lt_of_not_ge fun hy => h.not_ge ((hR _ z).2 (hb.trans hy)),
        fun h => lt_of_not_ge fun hx => h.not_ge ((hR _ z).1 (hb.trans hx))⟩
    | negSucc n =>
      rw [rn, rn']
      have hb : neg (n+1) ≤ L (neg n-1) := ns n ▸ min_le_right _ _
      constructor
      · intro h
        linarith [(hL _ z).1 (h.le.trans hb)]
      · intro h
        linarith [(hL _ z).2 (h.le.trans hb)]
  have bound {x y : ℝ} (h : ∀ i : ℤ, x < r i → y < r (i+1)) :
      p.symm y - p.symm x ≤ 2 := by
    let i := ⌊p.symm x⌋
    have hx : x < r (i+1) := by
      rw [← hp, ← p.symm.lt_iff_lt, p.symm_apply_apply]
      push_cast
      exact Int.lt_floor_add_one _
    have hy := h _ hx
    rw [← hp, ← p.symm.lt_iff_lt, p.symm_apply_apply] at hy
    push_cast at hy
    linarith [show (i : ℝ) ≤ p.symm x from Int.floor_le _]
  refine ⟨p.symm, fun z => abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact bound (fun i => (step i z).1)
  · exact bound (fun i => (step i z).2)

end Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy
