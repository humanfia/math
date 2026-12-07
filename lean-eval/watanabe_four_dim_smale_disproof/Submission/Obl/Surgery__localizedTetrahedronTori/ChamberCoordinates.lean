import Submission.Obl.Surgery__localizedTetrahedronTori.AuxiliaryTorus

/-! Coordinate three-forms on six ordered pairs of distinct vertex regions. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori

open Submission.Lib TetrahedronIntegral TetrahedronTorus NormedSpace Metric Filter Set
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff Topology

noncomputable section

private def phaseBump : ContDiffBump (0 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

/-- A periodic smooth real function agreeing with the coordinate on a small interval. -/
def phase (t : ℝ) : ℝ :=
  let u := Real.sin (2 * Real.pi * t)
  Real.arcsin (phaseBump u * u) / (2 * Real.pi)

theorem smooth_phase : ContDiff ℝ ∞ phase := by
  have h (u : ℝ) : |phaseBump u * u| < 1 := by
    by_cases hu : |u| < 1/2
    · rw [abs_mul, abs_of_nonneg phaseBump.nonneg]
      exact ((mul_le_mul_of_nonneg_right phaseBump.le_one (abs_nonneg u)).trans_lt
        (by simpa using hu : 1 * |u| < 1/2)).trans (by norm_num)
    · rw [phaseBump.zero_of_le_dist (by simpa [phaseBump, Real.dist_eq] using le_of_not_gt hu),
        zero_mul, abs_zero]
      norm_num
  rw [contDiff_iff_contDiffAt]
  intro t
  let f (x : ℝ) := Real.sin (2 * Real.pi * x)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hg : ContDiff ℝ ∞ (fun x ↦ phaseBump (f x) * f x) := (phaseBump.contDiff.comp hf).mul hf
  have hu := abs_lt.mp (h (f t))
  change ContDiffAt ℝ ∞ (fun x ↦ Real.arcsin (phaseBump (f x) * f x) / (2 * Real.pi)) t
  exact ((Real.contDiffAt_arcsin hu.1.ne' hu.2.ne).comp (f := fun x ↦ phaseBump (f x) * f x) t hg.contDiffAt).div_const _

theorem periodic_phase : Function.Periodic phase 1 := by
  intro t
  simp only [phase, mul_add, mul_one, Real.sin_add_two_pi]

def window : Set ℝ := Ioo 0 (1/64)

theorem phase_on_window {t : ℝ} (ht : t ∈ window) : phase t = t := by
  rcases ht with ⟨hl, hr⟩
  have h₀ : 0 < 2 * Real.pi * t := by positivity
  have h₁ := mul_lt_mul_of_pos_left hr (show 0 < 2 * Real.pi by positivity)
  have h₂ : |Real.sin (2 * Real.pi * t)| ≤ 1/4 := Real.abs_sin_le_abs.trans (by
    rw [abs_of_pos h₀]
    linarith [Real.pi_lt_four])
  rw [phase, phaseBump.one_of_mem_closedBall (by simpa [phaseBump, Real.dist_eq] using h₂),
    one_mul, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  field_simp

def labelPosition (i : Fin 4) : ℝ := 10 * (i.val : ℝ)

def room (i : Fin 4) : Set E := {x | |x 0 - labelPosition i| < 1 ∧ ‖x‖ < 100}

theorem isOpen_room (i : Fin 4) : IsOpen (room i) := by
  change IsOpen ({x : E | |x 0 - labelPosition i| < 1} ∩ {x : E | ‖x‖ < 100})
  apply IsOpen.inter
  · exact isOpen_lt ((PiLp.continuous_apply 2 _ _).sub continuous_const).abs continuous_const
  · exact isOpen_lt continuous_norm continuous_const

private theorem room_gap {i j : Fin 4} (hij : i ≠ j) {x y : ℝ}
    (hx : |x - labelPosition i| < 1) (hy : |y - labelPosition j| < 1) :
    8 < |x-y| := by
  have hx' := abs_lt.mp hx
  have hy' := abs_lt.mp hy
  unfold labelPosition at hx' hy'
  rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun h ↦ hij (Fin.ext h)) with hij' | hij'
  · have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij'
    exact lt_abs.mpr (Or.inr (by linarith))
  · have h : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hij'
    exact lt_abs.mpr (Or.inl (by linarith))

theorem room_disjoint {i j : Fin 4} (hij : i ≠ j) : Disjoint (room i) (room j) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ by have h := room_gap hij hx.1 hy.1; norm_num at h

def chamberRegions : Regions where
  piece i := (window ×ˢ window) ×ˢ room i
  measurable i := ((measurableSet_Ioo.prod measurableSet_Ioo).prod (isOpen_room i).measurableSet)
  disjoint _ _ hij := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Set.disjoint_left.mp (room_disjoint hij) h₁.2 h₂.2

theorem pairMask_rooms {i j : Fin 4} (hij : i ≠ j) {z : PairChart} (hx : z.2.1 ∈ room i)
    (hy : z.2.2 ∈ room j) : pairMask z = 1 := by
  have h : 8 < |z.2.2 0 - z.2.1 0| := room_gap hij.symm hy.1 hx.1
  have hb {x : E} (hx : ‖x‖ < 100) : outerBump x = 1 :=
    outerBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx.le)
  rw [pairMask, hb hx.2, hb hy.2, Real.smoothTransition.one_of_one_le (by
    nlinarith [sq_abs (z.2.2 0 - z.2.1 0), sq_nonneg (|z.2.2 0 - z.2.1 0| - 4)])]
  norm_num

private def selector (i : Fin 4) : ContDiffBump (labelPosition i) := ⟨1,2,by norm_num,by norm_num⟩

private theorem selector_room (i j : Fin 4) {x : E} (h : x ∈ room j) :
    selector i (x 0) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst j
    exact (selector i).one_of_mem_closedBall (by simpa [selector, Real.dist_eq] using h.1.le)
  · have hg := room_gap (Ne.symm hij) h.1 (show |labelPosition i - labelPosition i| < 1 by simp)
    apply (selector i).zero_of_le_dist
    change 2 ≤ dist (x 0) (labelPosition i)
    rw [Real.dist_eq]
    linarith

def startVertex : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def endVertex : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

theorem endpoints_distinct (e : Fin 6) : startVertex e ≠ endVertex e :=
  (by decide : ∀ i, startVertex i ≠ endVertex i) e

private theorem endpoints_unique (k e : Fin 6) :
    startVertex k = startVertex e → endVertex k = endVertex e → k = e :=
  (by decide : ∀ k e, startVertex k = startVertex e → endVertex k = endVertex e → k = e) k e

private theorem endpoints_order (k e : Fin 6) :
    startVertex k = endVertex e → endVertex k ≠ startVertex e :=
  (by decide : ∀ k e, startVertex k = endVertex e → endVertex k ≠ startVertex e) k e

/-- In the chamber these six triples use each of the eighteen coordinates exactly once. -/
def localTriple (c : ℝ) (z : PairChart) : Fin 6 → Triple :=
  let x := z.2.1
  let y := z.2.2
  ![![y 0,c * x 0,y 1], ![x 1,phase z.1.1,y 0], ![phase z.1.2,x 2,x 3],
    ![x 2,y 1,y 2], ![x 3,y 0,y 1], ![x 3,y 2,y 3]]

theorem smooth_localTriple (c : ℝ) (e : Fin 6) : ContDiff ℝ ∞ (fun z ↦ localTriple c z e) := by
  apply contDiff_pi.mpr
  intro j
  have hp := smooth_phase
  fin_cases e <;> fin_cases j <;> simp [localTriple, Matrix.cons_val] <;> fun_prop

private def forward (c : ℝ) (z : PairChart) : Triple :=
  ∑ e, (selector (startVertex e) (z.2.1 0) * selector (endVertex e) (z.2.2 0)) • localTriple c z e

private theorem smooth_forward (c : ℝ) : ContDiff ℝ ∞ (forward c) := by
  apply ContDiff.sum
  intro e _
  have hs (i : Fin 4) : ContDiff ℝ ∞ (selector i) := (selector i).contDiff
  have h := smooth_localTriple c e
  fun_prop

private theorem forward_on_rooms (c : ℝ) (e : Fin 6) {z : PairChart}
    (hx : z.2.1 ∈ room (startVertex e)) (hy : z.2.2 ∈ room (endVertex e)) :
    forward c z = localTriple c z e := by
  unfold forward
  rw [Finset.sum_eq_single e]
  · simp [selector_room _ _ hx, selector_room _ _ hy]
  · intro k _ hke
    by_cases h : startVertex k = startVertex e
    · have hh : endVertex k ≠ endVertex e := fun he ↦ hke (endpoints_unique k e h he)
      simp [selector_room _ _ hy, hh]
    · simp [selector_room _ _ hx, h]
  · simp

private theorem forward_reverse (c : ℝ) (e : Fin 6) {z : PairChart}
    (hx : z.2.1 ∈ room (endVertex e)) (hy : z.2.2 ∈ room (startVertex e)) :
    forward c z = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : startVertex k = endVertex e
  · simp [selector_room _ _ hy, endpoints_order k e h]
  · simp [selector_room _ _ hx, h]

def localCoordinates (c : ℝ) : PairCoordinates where
  toFun z := pairMask z • (forward c z + forward c (exchange z))
  smooth := smooth_pairMask.smul ((smooth_forward c).add ((smooth_forward c).comp smooth_exchange))
  exchange_eq := funext fun z ↦ by simp only [Function.comp_apply, pairMask_swap]; rw [add_comm]; rfl
  first_period s t x y := by
    simp [pairMask, exchange, forward, localTriple, periodic_phase s]
  second_period s t x y := by
    simp [pairMask, exchange, forward, localTriple, periodic_phase t]
  diagonal q x := by simp [pairMask_zero_of_first (z := (q,x,x)) rfl]
  far z hz := by simp [pairMask_zero_far hz]

theorem localCoordinates_rooms (c : ℝ) (e : Fin 6) {z : PairChart}
    (hx : z.2.1 ∈ room (startVertex e)) (hy : z.2.2 ∈ room (endVertex e)) :
    (localCoordinates c).toFun z = localTriple c z e := by
  change pairMask z • (forward c z + forward c (exchange z)) = _
  rw [pairMask_rooms (endpoints_distinct e) hx hy, forward_on_rooms c e hx hy,
    forward_reverse c e (z := exchange z) hy hx, add_zero, one_smul]

end

end Submission.Obl.Surgery__localizedTetrahedronTori
