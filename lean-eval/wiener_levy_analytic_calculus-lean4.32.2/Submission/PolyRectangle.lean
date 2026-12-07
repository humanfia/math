import Submission.RectIntegral

open MeasureTheory Set
open scoped Interval Real

namespace Submission.Wiener

noncomputable section

abbrev GridPoint := ℤ × ℤ

def gridUp (p : GridPoint) : GridPoint := (p.1, p.2 + 1)
def gridDown (p : GridPoint) : GridPoint := (p.1, p.2 - 1)
def gridRight (p : GridPoint) : GridPoint := (p.1 + 1, p.2)
def gridLeft (p : GridPoint) : GridPoint := (p.1 - 1, p.2)

@[simp] theorem gridDown_up (p : GridPoint) : gridDown (gridUp p) = p := by
  ext <;> simp [gridDown, gridUp]

@[simp] theorem gridUp_down (p : GridPoint) : gridUp (gridDown p) = p := by
  ext <;> simp [gridDown, gridUp]

@[simp] theorem gridLeft_right (p : GridPoint) : gridLeft (gridRight p) = p := by
  ext <;> simp [gridLeft, gridRight]

@[simp] theorem gridRight_left (p : GridPoint) : gridRight (gridLeft p) = p := by
  ext <;> simp [gridLeft, gridRight]

def gridUpEquiv : GridPoint ≃ GridPoint where
  toFun := gridUp
  invFun := gridDown
  left_inv := gridDown_up
  right_inv := gridUp_down

def gridRightEquiv : GridPoint ≃ GridPoint where
  toFun := gridRight
  invFun := gridLeft
  left_inv := gridLeft_right
  right_inv := gridRight_left

def gridCoord (s : ℝ) (i : ℤ) : ℝ := (i : ℝ) * s

def horizontalEdgeIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (s : ℝ) (p : GridPoint) : E :=
  ∫ x : ℝ in gridCoord s p.1..gridCoord s (p.1 + 1),
    F (x + gridCoord s p.2 * Complex.I)

def verticalEdgeIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (s : ℝ) (p : GridPoint) : E :=
  Complex.I •
    ∫ y : ℝ in gridCoord s p.2..gridCoord s (p.2 + 1),
      F (gridCoord s p.1 + y * Complex.I)

/-- The integral over the exposed grid edges of a finite union of cells. -/
def polyRectIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Finset GridPoint) (F : ℂ → E) (s : ℝ) : E :=
  ((∑ p ∈ S.filter fun p ↦ gridDown p ∉ S, horizontalEdgeIntegral F s p) -
      ∑ p ∈ S.filter fun p ↦ gridUp p ∉ S,
        horizontalEdgeIntegral F s (gridUp p)) +
    ((∑ p ∈ S.filter fun p ↦ gridRight p ∉ S,
        verticalEdgeIntegral F s (gridRight p)) -
      ∑ p ∈ S.filter fun p ↦ gridLeft p ∉ S, verticalEdgeIntegral F s p)

private theorem horizontal_internal_cancel
    {E : Type*} [AddCommGroup E] (S : Finset GridPoint) (H : GridPoint → E) :
    (∑ p ∈ S.filter fun p ↦ gridUp p ∈ S, H (gridUp p)) =
      ∑ p ∈ S.filter fun p ↦ gridDown p ∈ S, H p := by
  classical
  apply Finset.sum_equiv gridUpEquiv
  · intro p
    simp [gridUpEquiv, and_comm]
  · intro p hp
    rfl

private theorem vertical_internal_cancel
    {E : Type*} [AddCommGroup E] (S : Finset GridPoint) (V : GridPoint → E) :
    (∑ p ∈ S.filter fun p ↦ gridRight p ∈ S, V (gridRight p)) =
      ∑ p ∈ S.filter fun p ↦ gridLeft p ∈ S, V p := by
  classical
  apply Finset.sum_equiv gridRightEquiv
  · intro p
    simp [gridRightEquiv, and_comm]
  · intro p hp
    rfl

private theorem horizontal_telescope
    {E : Type*} [AddCommGroup E] (S : Finset GridPoint) (H : GridPoint → E) :
    (∑ p ∈ S, H p) - (∑ p ∈ S, H (gridUp p)) =
      (∑ p ∈ S.filter fun p ↦ gridDown p ∉ S, H p) -
        ∑ p ∈ S.filter fun p ↦ gridUp p ∉ S, H (gridUp p) := by
  classical
  have hcancel := horizontal_internal_cancel S H
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ gridDown p ∈ S)]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ gridUp p ∈ S)]
  rw [hcancel]
  abel

private theorem vertical_telescope
    {E : Type*} [AddCommGroup E] (S : Finset GridPoint) (V : GridPoint → E) :
    (∑ p ∈ S, V (gridRight p)) - (∑ p ∈ S, V p) =
      (∑ p ∈ S.filter fun p ↦ gridRight p ∉ S, V (gridRight p)) -
        ∑ p ∈ S.filter fun p ↦ gridLeft p ∉ S, V p := by
  classical
  have hcancel := vertical_internal_cancel S V
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ gridRight p ∈ S)]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ gridLeft p ∈ S)]
  rw [hcancel]
  abel

/-- Summing the four boundaries of all cells cancels every internal edge. -/
theorem polyRectIntegral_eq_sum_rectIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Finset GridPoint) (F : ℂ → E) (s : ℝ) :
    polyRectIntegral S F s =
      ∑ p ∈ S, rectIntegral F
        (gridCoord s p.1) (gridCoord s (p.1 + 1))
        (gridCoord s p.2) (gridCoord s (p.2 + 1)) := by
  classical
  let H := horizontalEdgeIntegral F s
  let V := verticalEdgeIntegral F s
  have hh := horizontal_telescope S H
  have hv := vertical_telescope S V
  simp only [polyRectIntegral, rectIntegral, horizontalEdgeIntegral,
    verticalEdgeIntegral, gridUp, gridRight, H, V] at hh hv ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hh]
  conv_rhs =>
    rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
  rw [hv]

def PolyRectIntervalIntegrable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Finset GridPoint) (F : ℂ → E) (s : ℝ) : Prop :=
  (∀ p ∈ S, gridDown p ∉ S →
      IntervalIntegrable
        (fun x : ℝ ↦ F (x + gridCoord s p.2 * Complex.I))
        volume (gridCoord s p.1) (gridCoord s (p.1 + 1))) ∧
    (∀ p ∈ S, gridUp p ∉ S →
      IntervalIntegrable
        (fun x : ℝ ↦ F (x + gridCoord s (p.2 + 1) * Complex.I))
        volume (gridCoord s p.1) (gridCoord s (p.1 + 1))) ∧
    (∀ p ∈ S, gridRight p ∉ S →
      IntervalIntegrable
        (fun y : ℝ ↦ F (gridCoord s (p.1 + 1) + y * Complex.I))
        volume (gridCoord s p.2) (gridCoord s (p.2 + 1))) ∧
    (∀ p ∈ S, gridLeft p ∉ S →
      IntervalIntegrable
        (fun y : ℝ ↦ F (gridCoord s p.1 + y * Complex.I))
        volume (gridCoord s p.2) (gridCoord s (p.2 + 1)))

/-- A continuous linear map commutes with the finite exposed-boundary
integral whenever the four families of exposed edges are integrable. -/
theorem polyRectIntegral_map
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) (S : Finset GridPoint) (G : ℂ → E) (s : ℝ)
    (hG : PolyRectIntervalIntegrable S G s) :
    polyRectIntegral S (fun z ↦ L (G z)) s =
      L (polyRectIntegral S G s) := by
  classical
  have hbottom :
      (∑ p ∈ S.filter fun p ↦ gridDown p ∉ S,
          horizontalEdgeIntegral (fun z ↦ L (G z)) s p) =
        L (∑ p ∈ S.filter fun p ↦ gridDown p ∉ S,
          horizontalEdgeIntegral G s p) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [horizontalEdgeIntegral]
    exact L.intervalIntegral_comp_comm
      (hG.1 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2)
  have htop :
      (∑ p ∈ S.filter fun p ↦ gridUp p ∉ S,
          horizontalEdgeIntegral (fun z ↦ L (G z)) s (gridUp p)) =
        L (∑ p ∈ S.filter fun p ↦ gridUp p ∉ S,
          horizontalEdgeIntegral G s (gridUp p)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [horizontalEdgeIntegral]
    change (∫ x : ℝ in gridCoord s p.1..gridCoord s (p.1 + 1),
      L (G (x + gridCoord s (p.2 + 1) * Complex.I))) =
        L (∫ x : ℝ in gridCoord s p.1..gridCoord s (p.1 + 1),
          G (x + gridCoord s (p.2 + 1) * Complex.I))
    exact L.intervalIntegral_comp_comm
      (hG.2.1 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2)
  have hright :
      (∑ p ∈ S.filter fun p ↦ gridRight p ∉ S,
          verticalEdgeIntegral (fun z ↦ L (G z)) s (gridRight p)) =
        L (∑ p ∈ S.filter fun p ↦ gridRight p ∉ S,
          verticalEdgeIntegral G s (gridRight p)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [verticalEdgeIntegral, gridRight]
    rw [map_smul]
    congr 1
    change (∫ y : ℝ in gridCoord s p.2..gridCoord s (p.2 + 1),
      L (G (gridCoord s (p.1 + 1) + y * Complex.I))) =
        L (∫ y : ℝ in gridCoord s p.2..gridCoord s (p.2 + 1),
          G (gridCoord s (p.1 + 1) + y * Complex.I))
    exact L.intervalIntegral_comp_comm
      (hG.2.2.1 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2)
  have hleft :
      (∑ p ∈ S.filter fun p ↦ gridLeft p ∉ S,
          verticalEdgeIntegral (fun z ↦ L (G z)) s p) =
        L (∑ p ∈ S.filter fun p ↦ gridLeft p ∉ S,
          verticalEdgeIntegral G s p) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [verticalEdgeIntegral]
    rw [map_smul]
    congr 1
    exact L.intervalIntegral_comp_comm
      (hG.2.2.2 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2)
  simp only [polyRectIntegral]
  rw [hbottom, htop, hright, hleft]
  simp only [map_sub, map_add]

def PolyRectEqOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Finset GridPoint) (F G : ℂ → E) (s : ℝ) : Prop :=
  (∀ p ∈ S, gridDown p ∉ S →
      Set.EqOn
        (fun x : ℝ ↦ F (x + gridCoord s p.2 * Complex.I))
        (fun x ↦ G (x + gridCoord s p.2 * Complex.I))
        [[gridCoord s p.1, gridCoord s (p.1 + 1)]]) ∧
    (∀ p ∈ S, gridUp p ∉ S →
      Set.EqOn
        (fun x : ℝ ↦ F (x + gridCoord s (p.2 + 1) * Complex.I))
        (fun x ↦ G (x + gridCoord s (p.2 + 1) * Complex.I))
        [[gridCoord s p.1, gridCoord s (p.1 + 1)]]) ∧
    (∀ p ∈ S, gridRight p ∉ S →
      Set.EqOn
        (fun y : ℝ ↦ F (gridCoord s (p.1 + 1) + y * Complex.I))
        (fun y ↦ G (gridCoord s (p.1 + 1) + y * Complex.I))
        [[gridCoord s p.2, gridCoord s (p.2 + 1)]]) ∧
    (∀ p ∈ S, gridLeft p ∉ S →
      Set.EqOn
        (fun y : ℝ ↦ F (gridCoord s p.1 + y * Complex.I))
        (fun y ↦ G (gridCoord s p.1 + y * Complex.I))
        [[gridCoord s p.2, gridCoord s (p.2 + 1)]])

theorem polyRectIntegral_congr
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Finset GridPoint) (F G : ℂ → E) (s : ℝ)
    (h : PolyRectEqOn S F G s) :
    polyRectIntegral S F s = polyRectIntegral S G s := by
  classical
  have hbottom :
      (∑ p ∈ S.filter fun p ↦ gridDown p ∉ S,
          horizontalEdgeIntegral F s p) =
        ∑ p ∈ S.filter fun p ↦ gridDown p ∉ S,
          horizontalEdgeIntegral G s p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [horizontalEdgeIntegral]
    exact intervalIntegral.integral_congr
      (h.1 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2)
  have htop :
      (∑ p ∈ S.filter fun p ↦ gridUp p ∉ S,
          horizontalEdgeIntegral F s (gridUp p)) =
        ∑ p ∈ S.filter fun p ↦ gridUp p ∉ S,
          horizontalEdgeIntegral G s (gridUp p) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [horizontalEdgeIntegral]
    exact intervalIntegral.integral_congr
      (h.2.1 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2)
  have hright :
      (∑ p ∈ S.filter fun p ↦ gridRight p ∉ S,
          verticalEdgeIntegral F s (gridRight p)) =
        ∑ p ∈ S.filter fun p ↦ gridRight p ∉ S,
          verticalEdgeIntegral G s (gridRight p) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [verticalEdgeIntegral]
    congr 1
    exact intervalIntegral.integral_congr
      (h.2.2.1 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2)
  have hleft :
      (∑ p ∈ S.filter fun p ↦ gridLeft p ∉ S,
          verticalEdgeIntegral F s p) =
        ∑ p ∈ S.filter fun p ↦ gridLeft p ∉ S,
          verticalEdgeIntegral G s p := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [verticalEdgeIntegral]
    congr 1
    exact intervalIntegral.integral_congr
      (h.2.2.2 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2)
  simp only [polyRectIntegral]
  rw [hbottom, htop, hright, hleft]

end

end Submission.Wiener
