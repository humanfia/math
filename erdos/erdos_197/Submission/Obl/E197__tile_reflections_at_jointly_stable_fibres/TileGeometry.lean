import Mathlib

namespace Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres

open Set MeasureTheory Filter

noncomputable section

/-- The tiles of a single colour recur every two widths. -/
def tileStart (origin width : ℝ) (k : ℤ) : ℝ := origin + k * (2 * width)

def tile (origin width : ℝ) (k : ℤ) : Set ℝ :=
  Ioo (tileStart origin width k) (tileStart origin width k + width)

theorem tileStart_add_one (o w : ℝ) (k : ℤ) :
    tileStart o w (k + 1) = tileStart o w k + 2 * w := by
  simp only [tileStart, Int.cast_add, Int.cast_one]
  ring

/-- Any open target tile that meets the reflected interval is hit by a positive-measure
set of pairs in the two source tiles. Thus an almost-everywhere rule there determines
the rank of the entire target tile. -/
theorem tile_rank_of_overlap {Rank : Type*} {a b u v o w : ℝ} {k : ℤ} {R S : Rank}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h₁ : 2*b - (a+u) < tileStart o w k + w)
    (h₂ : tileStart o w k < 2*(b+v) - a)
    (hpair : ∀ᵐ z ∂(volume : Measure ℝ).prod volume,
      z.1 ∈ Ioo a (a+u) → z.2 ∈ Ioo b (b+v) → 2*z.2-z.1 ∈ tile o w k → R = S) :
    R = S := by
  let l := tileStart o w k
  have hh : max (2*b - (a+u)) l < min (2*(b+v) - a) (l+w) := by
    exact max_lt (lt_min (by linarith) h₁) (lt_min h₂ (by linarith))
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hh
  obtain ⟨hra, hrl⟩ := max_lt_iff.mp hr₁
  obtain ⟨hrb, hru⟩ := lt_min_iff.mp hr₂
  have hh' : max a (2*b-r) < min (a+u) (2*(b+v)-r) := by
    exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨x, hx₁, hx₂⟩ := exists_between hh'
  obtain ⟨hxa, hxb⟩ := max_lt_iff.mp hx₁
  obtain ⟨hxu, hxv⟩ := lt_min_iff.mp hx₂
  let D := (Ioo a (a+u) ×ˢ Ioo b (b+v)) ∩
    (fun z : ℝ × ℝ ↦ 2*z.2-z.1) ⁻¹' tile o w k
  have hopen : IsOpen D := (isOpen_Ioo.prod isOpen_Ioo).inter
    (isOpen_Ioo.preimage (by fun_prop))
  have hD : D.Nonempty := by
    refine ⟨(x,(x+r)/2), ⟨⟨hxa, hxu⟩, by constructor <;> dsimp <;> linarith⟩, ?_⟩
    change l < 2*((x+r)/2)-x ∧ 2*((x+r)/2)-x < l+w
    constructor <;> linarith
  obtain ⟨p, hmem, hp⟩ := (Measure.dense_of_ae hpair).exists_mem_open hopen hD
  exact hmem hp.1.1 hp.1.2 hp.2

/-- Two consecutive equal ranks would propagate to every tile by successively
reflecting through the right and left neighbours. -/
theorem adjacent_tile_ranks_ne {Rank : Type*} {rank : ℤ → Rank}
    (hstep : ∀ i j, rank i = rank j → rank (2*j-i) = rank i)
    (hvaries : ¬ ∃ R, ∀ k, rank k = R) (k : ℤ) : rank k ≠ rank (k+1) := by
  intro h
  apply hvaries
  refine ⟨rank k, ?_⟩
  suffices ∀ n : ℤ, rank (k+n) = rank k ∧ rank (k+n+1) = rank k by
    intro j
    simpa using (this (j-k)).1
  intro n
  induction n using Int.induction_on
  · simpa using h.symm
  · rename_i n hn
    obtain ⟨h₁, h₂⟩ := hn
    have h₃ := hstep (k + (n : ℤ)) (k + n + 1) (h₁.trans h₂.symm)
    rw [show 2*(k+n+1)-(k+n) = k+n+1+1 by ring] at h₃
    simpa only [Int.natCast_succ, ← add_assoc] using And.intro h₂ (h₃.trans h₁)
  · rename_i n hn
    obtain ⟨h₁, h₂⟩ := hn
    have h₀ := hstep (k - (n : ℤ) + 1) (k - n) (by
      simpa [sub_eq_add_neg] using h₂.trans h₁.symm)
    rw [show 2*(k-n)-(k-n+1) = k-n-1 by ring] at h₀
    constructor
    · convert h₀.trans (show rank (k-n+1) = rank k by simpa [sub_eq_add_neg] using h₂) using 2
      ring
    · convert h₁ using 2
      ring

/-- An almost-everywhere tied-rank rule on open tiles gives the discrete
reflection rule for their labels. -/
theorem tile_rank_reflection {Rank : Type*} {o w : ℝ} (hw : 0 < w) {rank : ℤ → Rank}
    (hline : ∀ i j k, ∀ᵐ z ∂(volume : Measure ℝ).prod volume,
      z.1 ∈ tile o w i → z.2 ∈ tile o w j → 2*z.2-z.1 ∈ tile o w k →
        rank i = rank j → rank k = rank i) :
    ∀ i j, rank i = rank j → rank (2*j-i) = rank i := by
  intro i j h
  have hstart : tileStart o w (2*j-i) = 2*tileStart o w j - tileStart o w i := by
    simp only [tileStart, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  apply tile_rank_of_overlap hw hw hw _ _ ((hline i j (2*j-i)).mono
    (fun z hz hx hy hr ↦ hz hx hy hr h))
  all_goals rw [hstart]; linarith

/-- If the reflected tiles only hit target tiles of the selected rank, there is a
single three-width interval containing their image. -/
theorem bounds_of_tile_reflection {Rank : Type*} {a b u v o w : ℝ}
    {rank : ℤ → Rank} {R : Rank} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hadj : ∀ k, rank k ≠ rank (k+1))
    (hpair : ∀ k, ∀ᵐ z ∂(volume : Measure ℝ).prod volume,
      z.1 ∈ Ioo a (a+u) → z.2 ∈ Ioo b (b+v) →
        2*z.2-z.1 ∈ tile o w k → rank k = R) :
    ∃ k, tileStart o w k - w ≤ 2*b-(a+u) ∧ 2*(b+v)-a ≤ tileStart o w k + 2*w := by
  let left := 2*b - (a+u)
  let k := ⌊(left-o+w)/(2*w)⌋
  have hlow : tileStart o w k - w ≤ left := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*w)).mp (Int.floor_le ((left-o+w)/(2*w)))
    change o + (k : ℝ) * (2*w) - w ≤ left
    linarith only [h]
  have hhigh : left < tileStart o w k + w := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2*w)).mp
      (Int.lt_floor_add_one ((left-o+w)/(2*w)))
    change left < o + (k : ℝ)*(2*w) + w
    dsimp only [k]
    linarith only [h]
  refine ⟨k, hlow, ?_⟩
  by_contra! hlarge
  have hfirst := tile_rank_of_overlap hu hv hw hhigh
    (show tileStart o w k < 2*(b+v)-a by linarith) (hpair k)
  have hnext : rank (k+1) = R := by
    apply tile_rank_of_overlap hu hv hw _ _ (hpair (k+1))
    · rw [tileStart_add_one]
      change left < _
      linarith
    · rwa [tileStart_add_one]
  exact hadj k (hfirst.trans hnext.symm)

/-- At equal widths, the target start in the normalized period circle is the
reflection of the two source starts. A common phase origin and colour offset
cancel in this identity. -/
theorem widths_and_cuts_of_tile_reflection {Rank : Type*} {a b u v o w : ℝ}
    {rank : ℤ → Rank} {R : Rank} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hadj : ∀ k, rank k ≠ rank (k+1))
    (hpair : ∀ k, ∀ᵐ z ∂(volume : Measure ℝ).prod volume,
      z.1 ∈ Ioo a (a+u) → z.2 ∈ Ioo b (b+v) →
        2*z.2-z.1 ∈ tile o w k → rank k = R) :
    2*v+u ≤ 3*w ∧ (u = v → v = w → ∀ offset : AddCircle (1 : ℝ),
      offset + ↑(o/(2*w)) =
        (offset + ↑(b/(2*v))) + (offset + ↑(b/(2*v))) - (offset + ↑(a/(2*u)))) := by
  obtain ⟨k, hlo, hhi⟩ := bounds_of_tile_reflection hu hv hw hadj hpair
  refine ⟨by linarith, ?_⟩
  rintro rfl rfl offset
  have h : tileStart o u k = 2*b-a := by linarith
  change o + (k : ℝ) * (2*u) = 2*b-a at h
  have he : o/(2*u) = b/(2*u) + b/(2*u) - a/(2*u) - (k : ℝ) := by
    field_simp
    linarith
  have hk : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨k, by simp⟩
  rw [he, AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_add, hk]
  abel

end
end Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres
