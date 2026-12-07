import Submission.PolyRectangle

open MeasureTheory Set
open scoped Interval Real

namespace Submission.Wiener

noncomputable section

/-- The closed cell with lower-left grid index `p`. -/
def gridCell (s : ℝ) (p : GridPoint) : Set ℂ :=
  [[gridCoord s p.1, gridCoord s (p.1 + 1)]] ×ℂ
    [[gridCoord s p.2, gridCoord s (p.2 + 1)]]

/-- An open square centered at a grid vertex.  It is the interior of the
union of the four cells adjacent to that vertex. -/
def gridOpenSquare (s : ℝ) (p : GridPoint) : Set ℂ :=
  Ioo (gridCoord s (p.1 - 1)) (gridCoord s (p.1 + 1)) ×ℂ
    Ioo (gridCoord s (p.2 - 1)) (gridCoord s (p.2 + 1))

/-- The four cells adjacent to a grid vertex. -/
def surroundingCells (p : GridPoint) : Finset GridPoint :=
  (Finset.Icc (p.1 - 1) p.1).product (Finset.Icc (p.2 - 1) p.2)

@[simp]
theorem mem_surroundingCells_iff (p q : GridPoint) :
    q ∈ surroundingCells p ↔
      p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 ∧ p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 := by
  simp [surroundingCells, and_assoc]

theorem isOpen_gridOpenSquare (s : ℝ) (p : GridPoint) :
    IsOpen (gridOpenSquare s p) :=
  isOpen_Ioo.reProdIm isOpen_Ioo

theorem mem_gridOpenSquare_floor (z : ℂ) (s : ℝ) (hs : 0 < s) :
    z ∈ gridOpenSquare s
      (⌊z.re / s⌋, ⌊z.im / s⌋) := by
  have hrel : ((⌊z.re / s⌋ : ℤ) : ℝ) * s ≤ z.re :=
    (le_div_iff₀ hs).mp (Int.floor_le (z.re / s))
  have hreu : z.re < (((⌊z.re / s⌋ : ℤ) : ℝ) + 1) * s :=
    (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (z.re / s))
  have himl : ((⌊z.im / s⌋ : ℤ) : ℝ) * s ≤ z.im :=
    (le_div_iff₀ hs).mp (Int.floor_le (z.im / s))
  have himu : z.im < (((⌊z.im / s⌋ : ℤ) : ℝ) + 1) * s :=
    (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (z.im / s))
  rw [gridOpenSquare, Complex.mem_reProdIm]
  constructor
  · constructor <;> simp only [gridCoord]
    · push_cast
      nlinarith
    · push_cast
      simpa only [Int.cast_add, Int.cast_one] using hreu
  · constructor <;> simp only [gridCoord]
    · push_cast
      nlinarith
    · push_cast
      simpa only [Int.cast_add, Int.cast_one] using himu

theorem gridCoord_lt_gridCoord_iff (s : ℝ) (hs : 0 < s) (i j : ℤ) :
    gridCoord s i < gridCoord s j ↔ i < j := by
  constructor
  · intro h
    have hij : (i : ℝ) < (j : ℝ) := by
      simp only [gridCoord] at h
      nlinarith
    exact_mod_cast hij
  · intro hij
    have hij' : (i : ℝ) < (j : ℝ) := by
      exact_mod_cast hij
    simp only [gridCoord]
    nlinarith

theorem gridCoord_le_gridCoord_iff (s : ℝ) (hs : 0 < s) (i j : ℤ) :
    gridCoord s i ≤ gridCoord s j ↔ i ≤ j := by
  constructor
  · intro h
    have hij : (i : ℝ) ≤ (j : ℝ) := by
      simp only [gridCoord] at h
      nlinarith
    exact_mod_cast hij
  · intro hij
    have hij' : (i : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast hij
    simp only [gridCoord]
    nlinarith

/-- A compact set admits a finite cover by grid-centered open squares, and
the selected squares may all be required to meet the compact set. -/
theorem exists_finite_gridOpenSquare_cover (K : Set ℂ) (hK : IsCompact K)
    (s : ℝ) (hs : 0 < s) :
    ∃ P : Finset GridPoint,
      K ⊆ ⋃ p ∈ P, gridOpenSquare s p ∧
        ∀ p ∈ P, (K ∩ gridOpenSquare s p).Nonempty := by
  classical
  have hcover : K ⊆ ⋃ p : GridPoint, gridOpenSquare s p := by
    intro z hz
    exact mem_iUnion.2
      ⟨(⌊z.re / s⌋, ⌊z.im / s⌋), mem_gridOpenSquare_floor z s hs⟩
  obtain ⟨P, hP⟩ := hK.elim_finite_subcover
    (fun p : GridPoint ↦ gridOpenSquare s p)
    (fun p ↦ isOpen_gridOpenSquare s p) hcover
  let P' := P.filter fun p ↦ (K ∩ gridOpenSquare s p).Nonempty
  refine ⟨P', ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hpP, hzp⟩ := mem_iUnion₂.mp (hP hz)
    apply mem_iUnion₂.2
    refine ⟨p, Finset.mem_filter.2 ⟨hpP, ?_⟩, hzp⟩
    exact ⟨z, hz, hzp⟩
  · intro p hp
    exact (Finset.mem_filter.1 hp).2

/-- The finite family of all four cells surrounding the selected grid
vertices. -/
def cellsAround (P : Finset GridPoint) : Finset GridPoint :=
  P.biUnion surroundingCells

@[simp]
theorem mem_cellsAround_iff (P : Finset GridPoint) (q : GridPoint) :
    q ∈ cellsAround P ↔ ∃ p ∈ P, q ∈ surroundingCells p := by
  simp [cellsAround]

private theorem horizontal_indices_of_mem_square (s : ℝ) (hs : 0 < s)
    (p q : GridPoint) (k : ℤ) (x : ℝ)
    (hx : x ∈ [[gridCoord s p.1, gridCoord s (p.1 + 1)]])
    (hz : x + gridCoord s k * Complex.I ∈ gridOpenSquare s q) :
    q.1 - 1 ≤ p.1 ∧ p.1 ≤ q.1 ∧ k = q.2 := by
  rw [uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))] at hx
  have hz' :
      (gridCoord s (q.1 - 1) < x ∧ x < gridCoord s (q.1 + 1)) ∧
        (gridCoord s (q.2 - 1) < gridCoord s k ∧
          gridCoord s k < gridCoord s (q.2 + 1)) := by
    simpa [gridOpenSquare, Complex.mem_reProdIm] using hz
  have hpl : q.1 - 1 ≤ p.1 := by
    have h := (gridCoord_lt_gridCoord_iff s hs _ _).1
      (hz'.1.1.trans_le hx.2)
    omega
  have hpu : p.1 ≤ q.1 := by
    have h := (gridCoord_lt_gridCoord_iff s hs _ _).1
      (hx.1.trans_lt hz'.1.2)
    omega
  have hkl := (gridCoord_lt_gridCoord_iff s hs _ _).1 hz'.2.1
  have hku := (gridCoord_lt_gridCoord_iff s hs _ _).1 hz'.2.2
  exact ⟨hpl, hpu, by omega⟩

private theorem vertical_indices_of_mem_square (s : ℝ) (hs : 0 < s)
    (p q : GridPoint) (k : ℤ) (y : ℝ)
    (hy : y ∈ [[gridCoord s p.2, gridCoord s (p.2 + 1)]])
    (hz : gridCoord s k + y * Complex.I ∈ gridOpenSquare s q) :
    k = q.1 ∧ q.2 - 1 ≤ p.2 ∧ p.2 ≤ q.2 := by
  rw [uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))] at hy
  have hz' :
      (gridCoord s (q.1 - 1) < gridCoord s k ∧
        gridCoord s k < gridCoord s (q.1 + 1)) ∧
        (gridCoord s (q.2 - 1) < y ∧ y < gridCoord s (q.2 + 1)) := by
    simpa [gridOpenSquare, Complex.mem_reProdIm] using hz
  have hkl := (gridCoord_lt_gridCoord_iff s hs _ _).1 hz'.1.1
  have hku := (gridCoord_lt_gridCoord_iff s hs _ _).1 hz'.1.2
  have hpl : q.2 - 1 ≤ p.2 := by
    have h := (gridCoord_lt_gridCoord_iff s hs _ _).1
      (hz'.2.1.trans_le hy.2)
    omega
  have hpu : p.2 ≤ q.2 := by
    have h := (gridCoord_lt_gridCoord_iff s hs _ _).1
      (hy.1.trans_lt hz'.2.2)
    omega
  exact ⟨by omega, hpl, hpu⟩

/-- Every exposed edge of `S` avoids `K`, in exactly the four
parameterizations used by `polyRectIntegral`. -/
def ExposedEdgesAvoid (K : Set ℂ) (S : Finset GridPoint) (s : ℝ) : Prop :=
  (∀ p ∈ S, gridDown p ∉ S →
      ∀ x ∈ [[gridCoord s p.1, gridCoord s (p.1 + 1)]],
        x + gridCoord s p.2 * Complex.I ∉ K) ∧
    (∀ p ∈ S, gridUp p ∉ S →
      ∀ x ∈ [[gridCoord s p.1, gridCoord s (p.1 + 1)]],
        x + gridCoord s (p.2 + 1) * Complex.I ∉ K) ∧
    (∀ p ∈ S, gridRight p ∉ S →
      ∀ y ∈ [[gridCoord s p.2, gridCoord s (p.2 + 1)]],
        gridCoord s (p.1 + 1) + y * Complex.I ∉ K) ∧
    (∀ p ∈ S, gridLeft p ∉ S →
      ∀ y ∈ [[gridCoord s p.2, gridCoord s (p.2 + 1)]],
        gridCoord s p.1 + y * Complex.I ∉ K)

theorem cellsAround_exposedEdgesAvoid (K : Set ℂ) (P : Finset GridPoint)
    (s : ℝ) (hs : 0 < s)
    (hcover : K ⊆ ⋃ q ∈ P, gridOpenSquare s q) :
    ExposedEdgesAvoid K (cellsAround P) s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hmissing x hx hzK
    obtain ⟨q, hqP, hzq⟩ := mem_iUnion₂.mp (hcover hzK)
    obtain ⟨hpl, hpu, hk⟩ :=
      horizontal_indices_of_mem_square s hs p q p.2 x hx hzq
    apply hmissing
    rw [mem_cellsAround_iff]
    refine ⟨q, hqP, ?_⟩
    rw [mem_surroundingCells_iff]
    simp only [gridDown]
    omega
  · intro p hp hmissing x hx hzK
    obtain ⟨q, hqP, hzq⟩ := mem_iUnion₂.mp (hcover hzK)
    obtain ⟨hpl, hpu, hk⟩ :=
      horizontal_indices_of_mem_square s hs p q (p.2 + 1) x hx hzq
    apply hmissing
    rw [mem_cellsAround_iff]
    refine ⟨q, hqP, ?_⟩
    rw [mem_surroundingCells_iff]
    simp only [gridUp]
    omega
  · intro p hp hmissing y hy hzK
    obtain ⟨q, hqP, hzq⟩ := mem_iUnion₂.mp (hcover hzK)
    obtain ⟨hk, hpl, hpu⟩ :=
      vertical_indices_of_mem_square s hs p q (p.1 + 1) y hy hzq
    apply hmissing
    rw [mem_cellsAround_iff]
    refine ⟨q, hqP, ?_⟩
    rw [mem_surroundingCells_iff]
    simp only [gridRight]
    omega
  · intro p hp hmissing y hy hzK
    obtain ⟨q, hqP, hzq⟩ := mem_iUnion₂.mp (hcover hzK)
    obtain ⟨hk, hpl, hpu⟩ :=
      vertical_indices_of_mem_square s hs p q p.1 y hy hzq
    apply hmissing
    rw [mem_cellsAround_iff]
    refine ⟨q, hqP, ?_⟩
    rw [mem_surroundingCells_iff]
    simp only [gridLeft]
    omega

theorem cellsAround_cell_subset_cthickening (K : Set ℂ)
    (P : Finset GridPoint) (s δ : ℝ) (hs : 0 < s) (h4s : 4 * s ≤ δ)
    (hmeet : ∀ q ∈ P, (K ∩ gridOpenSquare s q).Nonempty) :
    ∀ p ∈ cellsAround P, gridCell s p ⊆ Metric.cthickening δ K := by
  intro p hp z hzcell
  obtain ⟨q, hqP, hpq⟩ := (mem_cellsAround_iff P p).1 hp
  obtain ⟨k, hkK, hkq⟩ := hmeet q hqP
  rw [mem_surroundingCells_iff] at hpq
  rw [gridCell, Complex.mem_reProdIm,
    uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega)),
    uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))] at hzcell
  rw [gridOpenSquare, Complex.mem_reProdIm] at hkq
  have hzre_lower : gridCoord s (q.1 - 1) ≤ z.re :=
    ((gridCoord_le_gridCoord_iff s hs _ _).2 hpq.1).trans hzcell.1.1
  have hzre_upper : z.re ≤ gridCoord s (q.1 + 1) :=
    hzcell.1.2.trans
      ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))
  have hzim_lower : gridCoord s (q.2 - 1) ≤ z.im :=
    ((gridCoord_le_gridCoord_iff s hs _ _).2 hpq.2.2.1).trans hzcell.2.1
  have hzim_upper : z.im ≤ gridCoord s (q.2 + 1) :=
    hzcell.2.2.trans
      ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))
  have hre : |z.re - k.re| ≤ 2 * s := by
    rw [abs_le]
    constructor <;> simp only [gridCoord] at *
    · push_cast at *
      nlinarith [hkq.1.2]
    · push_cast at *
      nlinarith [hkq.1.1]
  have him : |z.im - k.im| ≤ 2 * s := by
    rw [abs_le]
    constructor <;> simp only [gridCoord] at *
    · push_cast at *
      nlinarith [hkq.2.2]
    · push_cast at *
      nlinarith [hkq.2.1]
  apply Metric.mem_cthickening_of_dist_le z k δ K hkK
  calc
    dist z k = ‖z - k‖ := dist_eq_norm z k
    _ ≤ |(z - k).re| + |(z - k).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 4 * s := by
      change |z.re - k.re| + |z.im - k.im| ≤ 4 * s
      linarith
    _ ≤ δ := h4s

theorem mem_surroundingCells_of_mem_square_mem_cell (z : ℂ)
    (s : ℝ) (hs : 0 < s) (p q : GridPoint)
    (hzq : z ∈ gridOpenSquare s q) (hzp : z ∈ gridCell s p) :
    p ∈ surroundingCells q := by
  rw [gridOpenSquare, Complex.mem_reProdIm] at hzq
  rw [gridCell, Complex.mem_reProdIm,
    uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega)),
    uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))] at hzp
  rw [mem_surroundingCells_iff]
  constructor
  · have h := (gridCoord_lt_gridCoord_iff s hs _ _).1
      (hzq.1.1.trans_le hzp.1.2)
    omega
  constructor
  · have h := (gridCoord_lt_gridCoord_iff s hs _ _).1
      (hzp.1.1.trans_lt hzq.1.2)
    omega
  constructor
  · have h := (gridCoord_lt_gridCoord_iff s hs _ _).1
      (hzq.2.1.trans_le hzp.2.2)
    omega
  · have h := (gridCoord_lt_gridCoord_iff s hs _ _).1
      (hzp.2.1.trans_lt hzq.2.2)
    omega

theorem surroundingCells_eq_four (q : GridPoint) :
    surroundingCells q =
      {(q.1 - 1, q.2 - 1), (q.1 - 1, q.2), (q.1, q.2 - 1), q} := by
  ext p
  rw [mem_surroundingCells_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    rcases show p.1 = q.1 - 1 ∨ p.1 = q.1 by omega with hp1 | hp1 <;>
      rcases show p.2 = q.2 - 1 ∨ p.2 = q.2 by omega with hp2 | hp2
    · exact Or.inl (Prod.ext hp1 hp2)
    · exact Or.inr (Or.inl (Prod.ext hp1 hp2))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext hp1 hp2)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext hp1 hp2)))
  · intro hp
    rcases hp with hp | hp | hp | hp <;> subst p <;> simp

theorem bigGridSquare_subset_cells (s : ℝ) (hs : 0 < s)
    (q : GridPoint) :
    ([[gridCoord s (q.1 - 1), gridCoord s (q.1 + 1)]] ×ℂ
        [[gridCoord s (q.2 - 1), gridCoord s (q.2 + 1)]]) ⊆
      ⋃ p ∈ surroundingCells q, gridCell s p := by
  intro z hz
  rw [Complex.mem_reProdIm,
    uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega)),
    uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))] at hz
  let i : ℤ := if z.re ≤ gridCoord s q.1 then q.1 - 1 else q.1
  let j : ℤ := if z.im ≤ gridCoord s q.2 then q.2 - 1 else q.2
  have hi : q.1 - 1 ≤ i ∧ i ≤ q.1 := by
    dsimp [i]
    split_ifs <;> omega
  have hj : q.2 - 1 ≤ j ∧ j ≤ q.2 := by
    dsimp [j]
    split_ifs <;> omega
  apply mem_iUnion₂.2
  refine ⟨(i, j), (mem_surroundingCells_iff q (i, j)).2
    ⟨hi.1, hi.2, hj.1, hj.2⟩, ?_⟩
  rw [gridCell, Complex.mem_reProdIm,
    uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega)),
    uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))]
  constructor
  · dsimp [i]
    split_ifs with h
    · constructor
      · exact hz.1.1
      · simpa using h
    · constructor
      · exact le_of_not_ge h
      · exact hz.1.2
  · dsimp [j]
    split_ifs with h
    · constructor
      · exact hz.2.1
      · simpa using h
    · constructor
      · exact le_of_not_ge h
      · exact hz.2.2

end

end Submission.Wiener
