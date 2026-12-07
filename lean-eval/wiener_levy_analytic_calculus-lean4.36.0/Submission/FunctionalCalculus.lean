import Submission.GridCover
import Submission.Spectrum

open MeasureTheory Set
open scoped Interval Real

namespace Submission.Wiener

noncomputable section

private theorem sum_rectIntegral_surroundingCells
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (s : ℝ) (q : GridPoint) (hs : 0 < s)
    (hbottom : IntervalIntegrable
      (fun x : ℝ ↦ F (x + gridCoord s (q.2 - 1) * Complex.I))
      volume (gridCoord s (q.1 - 1)) (gridCoord s (q.1 + 1)))
    (htop : IntervalIntegrable
      (fun x : ℝ ↦ F (x + gridCoord s (q.2 + 1) * Complex.I))
      volume (gridCoord s (q.1 - 1)) (gridCoord s (q.1 + 1)))
    (hright : IntervalIntegrable
      (fun y : ℝ ↦ F (gridCoord s (q.1 + 1) + y * Complex.I))
      volume (gridCoord s (q.2 - 1)) (gridCoord s (q.2 + 1)))
    (hleft : IntervalIntegrable
      (fun y : ℝ ↦ F (gridCoord s (q.1 - 1) + y * Complex.I))
      volume (gridCoord s (q.2 - 1)) (gridCoord s (q.2 + 1))) :
    (∑ p ∈ surroundingCells q, rectIntegral F
        (gridCoord s p.1) (gridCoord s (p.1 + 1))
        (gridCoord s p.2) (gridCoord s (p.2 + 1))) =
      rectIntegral F
        (gridCoord s (q.1 - 1)) (gridCoord s (q.1 + 1))
        (gridCoord s (q.2 - 1)) (gridCoord s (q.2 + 1)) := by
  classical
  have hxm :
      [[gridCoord s (q.1 - 1), gridCoord s q.1]] ⊆
        [[gridCoord s (q.1 - 1), gridCoord s (q.1 + 1)]] := by
    rw [uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega)),
      uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))]
    intro x hx
    exact ⟨hx.1, hx.2.trans
      ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))⟩
  have hmx :
      [[gridCoord s q.1, gridCoord s (q.1 + 1)]] ⊆
        [[gridCoord s (q.1 - 1), gridCoord s (q.1 + 1)]] := by
    rw [uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega)),
      uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))]
    intro x hx
    exact ⟨((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega)).trans hx.1,
      hx.2⟩
  have hym :
      [[gridCoord s (q.2 - 1), gridCoord s q.2]] ⊆
        [[gridCoord s (q.2 - 1), gridCoord s (q.2 + 1)]] := by
    rw [uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega)),
      uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))]
    intro y hy
    exact ⟨hy.1, hy.2.trans
      ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))⟩
  have hmy :
      [[gridCoord s q.2, gridCoord s (q.2 + 1)]] ⊆
        [[gridCoord s (q.2 - 1), gridCoord s (q.2 + 1)]] := by
    rw [uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega)),
      uIcc_of_le ((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega))]
    intro y hy
    exact ⟨((gridCoord_le_gridCoord_iff s hs _ _).2 (by omega)).trans hy.1,
      hy.2⟩
  have hbottom' := intervalIntegral.integral_add_adjacent_intervals
    (hbottom.mono_set hxm) (hbottom.mono_set hmx)
  have htop' := intervalIntegral.integral_add_adjacent_intervals
    (htop.mono_set hxm) (htop.mono_set hmx)
  have hright' := intervalIntegral.integral_add_adjacent_intervals
    (hright.mono_set hym) (hright.mono_set hmy)
  have hleft' := intervalIntegral.integral_add_adjacent_intervals
    (hleft.mono_set hym) (hleft.mono_set hmy)
  have ha : (q.1 - 1, q.2 - 1) ∉
      ({(q.1 - 1, q.2), (q.1, q.2 - 1), q} : Finset GridPoint) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    intro h
    rcases h with h | h | h
    · have h' := congrArg (fun r : GridPoint ↦ r.2) h
      change q.2 - 1 = q.2 at h'
      omega
    · have h' := congrArg (fun r : GridPoint ↦ r.1) h
      change q.1 - 1 = q.1 at h'
      omega
    · have h' := congrArg (fun r : GridPoint ↦ r.1) h
      change q.1 - 1 = q.1 at h'
      omega
  have hb : (q.1 - 1, q.2) ∉
      ({(q.1, q.2 - 1), q} : Finset GridPoint) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    intro h
    rcases h with h | h
    · have h' := congrArg (fun r : GridPoint ↦ r.1) h
      change q.1 - 1 = q.1 at h'
      omega
    · have h' := congrArg (fun r : GridPoint ↦ r.1) h
      change q.1 - 1 = q.1 at h'
      omega
  have hc : (q.1, q.2 - 1) ∉ ({q} : Finset GridPoint) := by
    simp only [Finset.mem_singleton]
    intro h
    have h' := congrArg (fun r : GridPoint ↦ r.2) h
    change q.2 - 1 = q.2 at h'
    omega
  rw [surroundingCells_eq_four]
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc,
    Finset.sum_singleton]
  simp only [sub_add_cancel, rectIntegral]
  rw [← hbottom', ← htop', ← hright', ← hleft']
  have hcomm (x y : ℝ) :
      (y : ℂ) * Complex.I + (x : ℂ) =
        (x : ℂ) + (y : ℂ) * Complex.I := by
    rw [add_comm]
  abel_nf
  simp_rw [hcomm]
  simp only [smul_add]
  abel

/-- The scalar Cauchy formula for the grid neighborhood, including points
on internal grid edges and vertices.  The four cells around one covering
grid vertex are regrouped before Cauchy's formula is applied. -/
theorem polyRectIntegral_cauchy
    (K U : Set ℂ) (P : Finset GridPoint) (s : ℝ) (hs : 0 < s)
    (hcover : K ⊆ ⋃ q ∈ P, gridOpenSquare s q)
    (hcells : ∀ p ∈ cellsAround P, gridCell s p ⊆ U)
    (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ U)
    (w : ℂ) (hwK : w ∈ K) :
    polyRectIntegral (cellsAround P)
        (fun z : ℂ ↦ φ z * (z - w)⁻¹) s =
      (2 * Real.pi * Complex.I) * φ w := by
  let F : ℂ → ℂ := fun z ↦ φ z * (z - w)⁻¹
  obtain ⟨q, hqP, hwq⟩ := mem_iUnion₂.mp (hcover hwK)
  have hqsub : surroundingCells q ⊆ cellsAround P := by
    intro p hp
    exact (mem_cellsAround_iff P p).2 ⟨q, hqP, hp⟩
  have hbigU :
      ([[gridCoord s (q.1 - 1), gridCoord s (q.1 + 1)]] ×ℂ
          [[gridCoord s (q.2 - 1), gridCoord s (q.2 + 1)]]) ⊆ U := by
    intro z hz
    obtain ⟨p, hpq, hzp⟩ :=
      mem_iUnion₂.mp (bigGridSquare_subset_cells s hs q hz)
    exact hcells p (hqsub hpq) hzp
  have hhorizontal (t : ℝ)
      (ht : t ∈ [[gridCoord s (q.2 - 1), gridCoord s (q.2 + 1)]])
      (htw : t ≠ w.im) :
      IntervalIntegrable (fun x : ℝ ↦ F (x + t * Complex.I))
        volume (gridCoord s (q.1 - 1)) (gridCoord s (q.1 + 1)) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul
    · apply hφ.continuousOn.comp (by fun_prop)
      intro x hx
      apply hbigU
      rw [Complex.mem_reProdIm]
      simpa using And.intro hx ht
    · apply ContinuousOn.inv₀ (by fun_prop)
      intro x hx hzero
      apply htw
      have him := congrArg Complex.im hzero
      simp at him
      linarith
  have hvertical (t : ℝ)
      (ht : t ∈ [[gridCoord s (q.1 - 1), gridCoord s (q.1 + 1)]])
      (htw : t ≠ w.re) :
      IntervalIntegrable (fun y : ℝ ↦ F (t + y * Complex.I))
        volume (gridCoord s (q.2 - 1)) (gridCoord s (q.2 + 1)) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul
    · apply hφ.continuousOn.comp (by fun_prop)
      intro y hy
      apply hbigU
      rw [Complex.mem_reProdIm]
      simpa using And.intro ht hy
    · apply ContinuousOn.inv₀ (by fun_prop)
      intro y hy hzero
      apply htw
      have hre := congrArg Complex.re hzero
      simp at hre
      linarith
  have hbottom := hhorizontal (gridCoord s (q.2 - 1))
    left_mem_uIcc (ne_of_lt hwq.2.1)
  have htop := hhorizontal (gridCoord s (q.2 + 1))
    right_mem_uIcc (ne_of_gt hwq.2.2)
  have hright := hvertical (gridCoord s (q.1 + 1))
    right_mem_uIcc (ne_of_gt hwq.1.2)
  have hleft := hvertical (gridCoord s (q.1 - 1))
    left_mem_uIcc (ne_of_lt hwq.1.1)
  rw [polyRectIntegral_eq_sum_rectIntegral]
  calc
    (∑ p ∈ cellsAround P, rectIntegral F
        (gridCoord s p.1) (gridCoord s (p.1 + 1))
        (gridCoord s p.2) (gridCoord s (p.2 + 1))) =
        ∑ p ∈ surroundingCells q, rectIntegral F
          (gridCoord s p.1) (gridCoord s (p.1 + 1))
          (gridCoord s p.2) (gridCoord s (p.2 + 1)) := by
      symm
      apply Finset.sum_subset hqsub
      intro p hpS hpq
      apply rectIntegral_eq_zero_of_differentiableOn
      have hwp : w ∉ gridCell s p := by
        intro hwp
        exact hpq (mem_surroundingCells_of_mem_square_mem_cell
          w s hs p q hwq hwp)
      have hφp : DifferentiableOn ℂ φ (gridCell s p) :=
        hφ.mono (hcells p hpS)
      exact hφp.mul fun z hz ↦
        ((differentiableAt_id.sub_const w).inv
          (sub_ne_zero.mpr fun hzw ↦ hwp (hzw ▸ hz))).differentiableWithinAt
    _ = rectIntegral F
        (gridCoord s (q.1 - 1)) (gridCoord s (q.1 + 1))
        (gridCoord s (q.2 - 1)) (gridCoord s (q.2 + 1)) :=
      sum_rectIntegral_surroundingCells F s q hs hbottom htop hright hleft
    _ = (2 * Real.pi * Complex.I) * φ w := by
      apply rectIntegral_cauchy φ w
      · exact hwq.1.1
      · exact hwq.1.2
      · exact hwq.2.1
      · exact hwq.2.2
      · apply hφ.mono
        exact hbigU

section BanachAlgebra

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
  [CompleteSpace A]

def functionalIntegrand (a : A) (φ : ℂ → ℂ) (z : ℂ) : A :=
  φ z • resolvent a z

theorem functionalIntegrand_continuousOn (a : A) (φ : ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) :
    ContinuousOn (functionalIntegrand a φ) (U \ spectrum ℂ a) := by
  intro z hz
  have hφz : ContinuousAt φ z :=
    (hφ.differentiableAt (hU.mem_nhds hz.1)).continuousAt
  have hrho : z ∈ resolventSet ℂ a := by
    exact spectrum.notMem_iff.mp hz.2
  exact (hφz.smul
    (spectrum.hasDerivAt_resolvent_const_left hrho).continuousAt).continuousWithinAt

theorem functionalIntegrand_polyRectIntervalIntegrable
    (a : A) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (S : Finset GridPoint) (s : ℝ) (_hs : 0 < s)
    (hcells : ∀ p ∈ S, gridCell s p ⊆ U)
    (havoid : ExposedEdgesAvoid (spectrum ℂ a) S s) :
    PolyRectIntervalIntegrable S (functionalIntegrand a φ) s := by
  have hcont :=
    functionalIntegrand_continuousOn a φ U hU hφ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hdown
    apply ContinuousOn.intervalIntegrable
    apply hcont.comp (by fun_prop)
    intro x hx
    refine ⟨hcells p hp ?_, havoid.1 p hp hdown x hx⟩
    rw [gridCell, Complex.mem_reProdIm]
    simpa using And.intro hx
      (left_mem_uIcc : gridCoord s p.2 ∈
        [[gridCoord s p.2, gridCoord s (p.2 + 1)]])
  · intro p hp hup
    apply ContinuousOn.intervalIntegrable
    apply hcont.comp (by fun_prop)
    intro x hx
    refine ⟨hcells p hp ?_, havoid.2.1 p hp hup x hx⟩
    rw [gridCell, Complex.mem_reProdIm]
    simpa using And.intro hx
      (right_mem_uIcc : gridCoord s (p.2 + 1) ∈
        [[gridCoord s p.2, gridCoord s (p.2 + 1)]])
  · intro p hp hright
    apply ContinuousOn.intervalIntegrable
    apply hcont.comp (by fun_prop)
    intro y hy
    refine ⟨hcells p hp ?_, havoid.2.2.1 p hp hright y hy⟩
    rw [gridCell, Complex.mem_reProdIm]
    simpa using And.intro
      (right_mem_uIcc : gridCoord s (p.1 + 1) ∈
        [[gridCoord s p.1, gridCoord s (p.1 + 1)]]) hy
  · intro p hp hleft
    apply ContinuousOn.intervalIntegrable
    apply hcont.comp (by fun_prop)
    intro y hy
    refine ⟨hcells p hp ?_, havoid.2.2.2 p hp hleft y hy⟩
    rw [gridCell, Complex.mem_reProdIm]
    simpa using And.intro
      (left_mem_uIcc : gridCoord s p.1 ∈
        [[gridCoord s p.1, gridCoord s (p.1 + 1)]]) hy

end BanachAlgebra

section WienerEvaluation

variable {T : ℝ} [Fact (0 < T)]

theorem evalCharacter_resolvent (x : AddCircle T) (a : WienerSeq) (z : ℂ)
    (hz : z ∉ spectrum ℂ a) :
    evalCharacter x (resolvent a z) = (z - synth a x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have hrho : z ∈ resolventSet ℂ a := by
    exact spectrum.notMem_iff.mp hz
  have hcomm :
      evalCharacter x (algebraMap ℂ WienerSeq z) = z := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    simp
  calc
    (z - synth a x) * evalCharacter x (resolvent a z) =
        evalCharacter x
          ((algebraMap ℂ WienerSeq z - a) * resolvent a z) := by
      rw [map_mul, map_sub, hcomm, evalCharacter_apply x a]
    _ = 1 := by
      rw [show (algebraMap ℂ WienerSeq z - a) * resolvent a z = 1 by
        exact Ring.mul_inverse_cancel _ hrho, map_one]

theorem evalCharacter_functionalIntegrand (x : AddCircle T)
    (a : WienerSeq) (φ : ℂ → ℂ) (z : ℂ)
    (hz : z ∉ spectrum ℂ a) :
    evalCharacter x (functionalIntegrand a φ z) =
      φ z * (z - synth a x)⁻¹ := by
  rw [functionalIntegrand, map_smul, evalCharacter_resolvent x a z hz]
  rfl

theorem eval_polyRectIntegral_functionalIntegrand
    (x : AddCircle T) (a : WienerSeq) (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (S : Finset GridPoint) (s : ℝ) (hs : 0 < s)
    (hcells : ∀ p ∈ S, gridCell s p ⊆ U)
    (havoid : ExposedEdgesAvoid (spectrum ℂ a) S s) :
    evalCharacter x (polyRectIntegral S (functionalIntegrand a φ) s) =
      polyRectIntegral S
        (fun z : ℂ ↦ φ z * (z - synth a x)⁻¹) s := by
  let L : WienerSeq →L[ℂ] ℂ :=
    WeakDual.CharacterSpace.toCLM (evalCharacter x)
  have hInt := functionalIntegrand_polyRectIntervalIntegrable
    a φ U hU hφ S s hs hcells havoid
  calc
    evalCharacter x (polyRectIntegral S (functionalIntegrand a φ) s) =
        polyRectIntegral S (fun z ↦ L (functionalIntegrand a φ z)) s := by
      exact (polyRectIntegral_map L S (functionalIntegrand a φ) s hInt).symm
    _ = polyRectIntegral S
        (fun z : ℂ ↦ φ z * (z - synth a x)⁻¹) s := by
      apply polyRectIntegral_congr
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp hdown y hy
        change evalCharacter x
            (functionalIntegrand a φ
              (y + gridCoord s p.2 * Complex.I)) =
          φ (y + gridCoord s p.2 * Complex.I) *
            (y + gridCoord s p.2 * Complex.I - synth a x)⁻¹
        exact evalCharacter_functionalIntegrand x a φ _
          (havoid.1 p hp hdown y hy)
      · intro p hp hup y hy
        change evalCharacter x
            (functionalIntegrand a φ
              (y + gridCoord s (p.2 + 1) * Complex.I)) =
          φ (y + gridCoord s (p.2 + 1) * Complex.I) *
            (y + gridCoord s (p.2 + 1) * Complex.I - synth a x)⁻¹
        exact evalCharacter_functionalIntegrand x a φ _
          (havoid.2.1 p hp hup y hy)
      · intro p hp hright y hy
        change evalCharacter x
            (functionalIntegrand a φ
              (gridCoord s (p.1 + 1) + y * Complex.I)) =
          φ (gridCoord s (p.1 + 1) + y * Complex.I) *
            (gridCoord s (p.1 + 1) + y * Complex.I - synth a x)⁻¹
        exact evalCharacter_functionalIntegrand x a φ _
          (havoid.2.2.1 p hp hright y hy)
      · intro p hp hleft y hy
        change evalCharacter x
            (functionalIntegrand a φ
              (gridCoord s p.1 + y * Complex.I)) =
          φ (gridCoord s p.1 + y * Complex.I) *
            (gridCoord s p.1 + y * Complex.I - synth a x)⁻¹
        exact evalCharacter_functionalIntegrand x a φ _
          (havoid.2.2.2 p hp hleft y hy)

/-- Holomorphic functional calculus for the concrete convolution algebra,
proved using a finite grid neighborhood of the spectrum. -/
theorem exists_wienerSeq_analytic_calculus (a : WienerSeq)
    (φ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hspec : spectrum ℂ a ⊆ U)
    (hφ : AnalyticOnNhd ℂ φ U) :
    ∃ b : WienerSeq, ∀ x : AddCircle T, synth b x = φ (synth a x) := by
  obtain ⟨δ, hδ, hδU⟩ :=
    (spectrum.isCompact a).exists_cthickening_subset_open hU hspec
  let s : ℝ := δ / 5
  have hs : 0 < s := by
    dsimp [s]
    positivity
  have h4s : 4 * s ≤ δ := by
    dsimp [s]
    linarith
  obtain ⟨P, hcover, hmeet⟩ :=
    exists_finite_gridOpenSquare_cover (spectrum ℂ a)
      (spectrum.isCompact a) s hs
  let S : Finset GridPoint := cellsAround P
  have hcells : ∀ p ∈ S, gridCell s p ⊆ U := by
    intro p hp z hz
    apply hδU
    exact cellsAround_cell_subset_cthickening
      (spectrum ℂ a) P s δ hs h4s hmeet p hp hz
  have havoid : ExposedEdgesAvoid (spectrum ℂ a) S s := by
    exact cellsAround_exposedEdgesAvoid
      (spectrum ℂ a) P s hs hcover
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let b : WienerSeq :=
    c⁻¹ • polyRectIntegral S (functionalIntegrand a φ) s
  refine ⟨b, ?_⟩
  intro x
  change evalCharacter x b = φ (synth a x)
  dsimp [b]
  rw [map_smul]
  change c⁻¹ * evalCharacter x
      (polyRectIntegral S (functionalIntegrand a φ) s) =
    φ (synth a x)
  rw [eval_polyRectIntegral_functionalIntegrand
    x a φ U hU hφ.differentiableOn S s hs hcells havoid]
  rw [polyRectIntegral_cauchy
    (spectrum ℂ a) U P s hs hcover
    (by simpa only [S] using hcells)
    φ hφ.differentiableOn (synth a x)]
  · change c⁻¹ * (c * φ (synth a x)) = φ (synth a x)
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · rw [spectrum_eq_range_synth (T := T)]
    exact ⟨x, rfl⟩

end WienerEvaluation

end

end Submission.Wiener
