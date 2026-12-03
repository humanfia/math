import Mathlib

namespace Submission.Lib.AngularTileGeometry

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

/-- A supported rank which varies on the union of tiles and is essentially constant
on each tile has different values on consecutive tiles under the adjacent-tie rule. -/
theorem distinct_labels_of_tile_constancy {o w : ℝ} (hw : 0 < w) (f : ℝ → ℝ)
    (hconst : ∀ k, ∃ L : ℝ, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tile o w k → f t = L)
    (hvaries : ¬ ∃ L : ℝ, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ ⋃ k, tile o w k → f t = L)
    (hstep : ∀ᵐ z ∂(volume : Measure ℝ).prod volume,
      z.1 ∈ ⋃ k, tile o w k → z.2 ∈ ⋃ k, tile o w k → 2*z.2-z.1 ∈ ⋃ k, tile o w k →
      f z.1 = f z.2 → f (2*z.2-z.1) = f z.1) :
    ∃ L : ℤ → ℝ, (∀ k, L k ≠ L (k+1)) ∧
      ∀ k, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tile o w k → f t = L k := by
  choose L hL using hconst
  refine ⟨L, adjacent_tile_ranks_ne (tile_rank_reflection (o := o) hw ?_) ?_, hL⟩
  · intro i j k
    have href : QuasiMeasurePreserving (fun z : ℝ × ℝ ↦ 2*z.2-z.1)
        ((volume : Measure ℝ).prod volume) volume := QuasiMeasurePreserving.prod_of_left
      (by fun_prop) (Eventually.of_forall (fun y ↦ (volume.measurePreserving_sub_left (2*y)).quasiMeasurePreserving))
    filter_upwards [hstep,Measure.quasiMeasurePreserving_fst.ae (hL i),
      Measure.quasiMeasurePreserving_snd.ae (hL j),href.ae (hL k)] with z hz hx hy hr h₁ h₂ h₃ he
    rw [← hx h₁, ← hy h₂] at he
    exact ((hr h₃).symm.trans (hz (mem_iUnion.mpr ⟨i,h₁⟩) (mem_iUnion.mpr ⟨j,h₂⟩)
      (mem_iUnion.mpr ⟨k,h₃⟩) he)).trans (hx h₁)
  · rintro ⟨v,hv⟩
    apply hvaries
    refine ⟨v, ?_⟩
    filter_upwards [ae_all_iff.mpr hL] with t ht h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact (ht k hk).trans (hv k)

end
end Submission.Lib.AngularTileGeometry
