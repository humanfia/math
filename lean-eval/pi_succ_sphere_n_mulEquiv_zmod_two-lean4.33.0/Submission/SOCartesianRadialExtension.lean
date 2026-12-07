import Mathlib
import Submission.SOCircleHomotopyDescent
import Submission.SOCartesianRelativeSmoothing
import Submission.NormalizeMoves

/-!
# Radial Cartesian extension of a closed `SO(m)` loop homotopy

A closed homotopy on the interval descends to `I × AddCircle 1`.  This file
turns that descended family into a continuous map on real time and the whole
Cartesian plane.  The homotopy parameter is multiplied by a collar-flat radial
switch.  Hence the angular singularity at the origin disappears on an open
neighborhood, while the endpoint on the unit circle is unchanged.

If the endpoint loop has a smooth Cartesian representative, the resulting
family is already smooth near the relative set used by
`SOCartesianRelativeSmoothing`.  Relative smoothing then supplies exactly the
jointly smooth family required by `SOLocalExtension`.
-/

noncomputable section

namespace Submission

open Set Function Filter Topology
open scoped unitInterval ContDiff

set_option autoImplicit false

private def pairComplex (z : ℝ × ℝ) : ℂ := ⟨z.1, z.2⟩

private theorem pairComplex_ne_zero_iff {z : ℝ × ℝ} :
    pairComplex z ≠ 0 ↔ z ≠ 0 := by
  constructor
  · intro h hz
    subst z
    exact h rfl
  · intro h hz
    apply h
    apply Prod.ext
    · simpa [pairComplex] using congrArg Complex.re hz
    · simpa [pairComplex] using congrArg Complex.im hz

private theorem continuous_pairComplex : Continuous pairComplex := by
  change Continuous (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ)
  exact Complex.equivRealProdCLM.symm.continuous

private theorem contDiff_pairComplex : ContDiff ℝ ∞ pairComplex := by
  change ContDiff ℝ ∞ (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ)
  exact Complex.equivRealProdCLM.symm.contDiff

/-- Euclidean radius of a Cartesian pair, expressed through its associated
complex number. -/
def pairRadius (z : ℝ × ℝ) : ℝ := ‖pairComplex z‖

theorem continuous_pairRadius : Continuous pairRadius :=
  continuous_pairComplex.norm

theorem pairRadius_nonneg (z : ℝ × ℝ) : 0 ≤ pairRadius z :=
  norm_nonneg _

theorem pairRadius_eq_zero_iff {z : ℝ × ℝ} :
    pairRadius z = 0 ↔ z = 0 := by
  simpa [pairRadius] using not_congr (@pairComplex_ne_zero_iff z)

private def nonzeroCartesianCircleDirection (z : {z : ℝ × ℝ // z ≠ 0}) :
    Circle :=
  ⟨pairComplex z / ‖pairComplex z‖, by
    simp [Submonoid.unitSphere, pairComplex_ne_zero_iff.mpr z.property]⟩

private theorem continuous_nonzeroCartesianCircleDirection :
    Continuous nonzeroCartesianCircleDirection := by
  apply Continuous.subtype_mk
  exact (continuous_pairComplex.comp continuous_subtype_val).div
    ((Complex.ofRealCLM.continuous.comp continuous_pairRadius).comp
      continuous_subtype_val)
    (fun z => by
      exact_mod_cast (norm_ne_zero_iff.mpr
        (pairComplex_ne_zero_iff.mpr z.property)))

/-- Total angular direction.  Its value at the origin is arbitrary; the
radial collar makes every construction below locally independent of it. -/
def cartesianCircleDirection (z : ℝ × ℝ) : Circle :=
  if hz : pairComplex z = 0 then 1
  else ⟨pairComplex z / ‖pairComplex z‖, by
    simp [Submonoid.unitSphere, hz]⟩

theorem cartesianCircleDirection_of_ne {z : ℝ × ℝ} (hz : z ≠ 0) :
    (cartesianCircleDirection z : ℂ) = pairComplex z / pairRadius z := by
  rw [cartesianCircleDirection, dif_neg (pairComplex_ne_zero_iff.mpr hz)]
  rfl

theorem continuousAt_cartesianCircleDirection {z : ℝ × ℝ} (hz : z ≠ 0) :
    ContinuousAt cartesianCircleDirection z := by
  have hOn : ContinuousOn cartesianCircleDirection {w : ℝ × ℝ | w ≠ 0} := by
    rw [continuousOn_iff_continuous_restrict]
    have heq : Set.restrict {w : ℝ × ℝ | w ≠ 0}
        cartesianCircleDirection = nonzeroCartesianCircleDirection := by
      funext w
      change cartesianCircleDirection (w : ℝ × ℝ) =
        nonzeroCartesianCircleDirection w
      apply Circle.ext
      rw [cartesianCircleDirection_of_ne w.property]
      rfl
    rw [heq]
    exact continuous_nonzeroCartesianCircleDirection
  exact hOn.continuousAt (isOpen_ne.mem_nhds hz)

/-- The angular direction, transported to the additive-circle model used by
closed interval homotopies. -/
def cartesianAddCircleDirection (z : ℝ × ℝ) : AddCircle (1 : ℝ) :=
  (AddCircle.homeomorphCircle one_ne_zero).symm
    (cartesianCircleDirection z)

theorem continuousAt_cartesianAddCircleDirection {z : ℝ × ℝ}
    (hz : z ≠ 0) : ContinuousAt cartesianAddCircleDirection z :=
  (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.continuousAt.comp
    (continuousAt_cartesianCircleDirection hz)

/-- Cartesian coordinates of an additive-circle point. -/
def addCircleCartesian (a : AddCircle (1 : ℝ)) : ℝ × ℝ :=
  let c : ℂ := (AddCircle.homeomorphCircle one_ne_zero a : Circle)
  (c.re, c.im)

theorem continuous_addCircleCartesian : Continuous addCircleCartesian := by
  apply Continuous.prodMk
  · exact Complex.reCLM.continuous.comp
      (continuous_subtype_val.comp
        (AddCircle.homeomorphCircle one_ne_zero).continuous)
  · exact Complex.imCLM.continuous.comp
      (continuous_subtype_val.comp
        (AddCircle.homeomorphCircle one_ne_zero).continuous)

theorem addCircleCartesian_cartesianDirection_of_radius_one
    {z : ℝ × ℝ} (hz : pairRadius z = 1) :
    addCircleCartesian (cartesianAddCircleDirection z) = z := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    have hzero : pairRadius (0 : ℝ × ℝ) = 0 :=
      pairRadius_eq_zero_iff.mpr rfl
    rw [hzero] at hz
    norm_num at hz
  have hc : (cartesianCircleDirection z : ℂ) = pairComplex z := by
    rw [cartesianCircleDirection_of_ne hz0, hz]
    norm_num
  apply Prod.ext
  · simpa [addCircleCartesian, cartesianAddCircleDirection, pairComplex]
      using congrArg Complex.re hc
  · simpa [addCircleCartesian, cartesianAddCircleDirection, pairComplex]
      using congrArg Complex.im hc

/-- Ordinary Cartesian formula for the unit direction.  Only its restriction
away from the origin is used. -/
def normalizedCartesian (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / pairRadius z, z.2 / pairRadius z)

theorem addCircleCartesian_cartesianDirection_of_ne
    {z : ℝ × ℝ} (hz : z ≠ 0) :
    addCircleCartesian (cartesianAddCircleDirection z) = normalizedCartesian z := by
  have hc := cartesianCircleDirection_of_ne hz
  apply Prod.ext
  · simpa [addCircleCartesian, cartesianAddCircleDirection,
      normalizedCartesian, pairComplex]
      using congrArg Complex.re hc
  · simpa [addCircleCartesian, cartesianAddCircleDirection,
      normalizedCartesian, pairComplex]
      using congrArg Complex.im hc

theorem contDiffAt_pairRadius {z : ℝ × ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ pairRadius z :=
  contDiff_pairComplex.contDiffAt.norm ℝ (pairComplex_ne_zero_iff.mpr hz)

theorem contDiffAt_normalizedCartesian {z : ℝ × ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ normalizedCartesian z := by
  have hr0 : pairRadius z ≠ 0 := by
    rw [ne_eq, pairRadius_eq_zero_iff]
    exact hz
  exact (contDiff_fst.contDiffAt.div (contDiffAt_pairRadius hz) hr0).prodMk
    (contDiff_snd.contDiffAt.div (contDiffAt_pairRadius hz) hr0)

theorem pairRadius_sq (z : ℝ × ℝ) :
    pairRadius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  rw [pairRadius, Complex.sq_norm, Complex.normSq_apply]
  simp [pairComplex, pow_two]

theorem pairRadius_eq_one_of_sq {z : ℝ × ℝ}
    (hz : z.1 ^ 2 + z.2 ^ 2 = 1) : pairRadius z = 1 := by
  have hs := pairRadius_sq z
  have hn := pairRadius_nonneg z
  nlinarith

/-- Collar-flat homotopy time.  It is zero on a neighborhood of the real
time-zero plane and also on a neighborhood of the angular singularity. -/
def radialHomotopyTime (s : ℝ) (z : ℝ × ℝ) : I :=
  ⟨normRamp s * normRamp (pairRadius z),
    ⟨mul_nonneg (normRamp_nonneg s) (normRamp_nonneg (pairRadius z)),
      mul_le_one₀ (normRamp_le_one s) (normRamp_nonneg (pairRadius z))
        (normRamp_le_one (pairRadius z))⟩⟩

theorem continuous_radialHomotopyTime :
    Continuous fun p : ℝ × (ℝ × ℝ) => radialHomotopyTime p.1 p.2 := by
  apply Continuous.subtype_mk
  exact (contDiff_normRamp.continuous.comp continuous_fst).mul
    (contDiff_normRamp.continuous.comp
      (continuous_pairRadius.comp continuous_snd))

@[simp] theorem radialHomotopyTime_zero (z : ℝ × ℝ) :
    radialHomotopyTime 0 z = 0 := by
  apply Subtype.ext
  simp [radialHomotopyTime,
    normRamp_of_le_quarter (show (0 : ℝ) ≤ 1 / 4 by norm_num)]

theorem radialHomotopyTime_eq_zero_of_radius_le_quarter
    (s : ℝ) {z : ℝ × ℝ} (hz : pairRadius z ≤ 1 / 4) :
    radialHomotopyTime s z = 0 := by
  apply Subtype.ext
  simp [radialHomotopyTime, normRamp_of_le_quarter hz]

theorem radialHomotopyTime_eq_zero_of_time_le_quarter
    {s : ℝ} (hs : s ≤ 1 / 4) (z : ℝ × ℝ) :
    radialHomotopyTime s z = 0 := by
  apply Subtype.ext
  simp [radialHomotopyTime, normRamp_of_le_quarter hs]

theorem radialHomotopyTime_one_of_radius_one
    {z : ℝ × ℝ} (hz : pairRadius z = 1) :
    radialHomotopyTime 1 z = 1 := by
  apply Subtype.ext
  simp [radialHomotopyTime, hz,
    normRamp_of_three_quarter_le (show (3 / 4 : ℝ) ≤ 1 by norm_num)]

theorem radialHomotopyTime_eq_one_of_three_quarter_le
    {s : ℝ} {z : ℝ × ℝ} (hs : 3 / 4 ≤ s)
    (hz : 3 / 4 ≤ pairRadius z) :
    radialHomotopyTime s z = 1 := by
  apply Subtype.ext
  simp [radialHomotopyTime, normRamp_of_three_quarter_le hs,
    normRamp_of_three_quarter_le hz]

private theorem closedHomotopyOnAddCircle_zero_of_constant
    {Y : Type*} [TopologicalSpace Y]
    {f g : C(I, Y)} (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    {y₀ : Y} (hf : ∀ u : I, f u = y₀) (a : AddCircle (1 : ℝ)) :
    closedHomotopyOnAddCircle H hclosed (0, a) = y₀ := by
  obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) a
  let u : I := ⟨x, ⟨hx.1, hx.2.le⟩⟩
  calc
    closedHomotopyOnAddCircle H hclosed
        (0, ((x : ℝ) : AddCircle (1 : ℝ))) = H (0, u) := by
      simpa [u] using closedHomotopyOnAddCircle_coe H hclosed (0 : I) u
    _ = f u := H.apply_zero u
    _ = y₀ := hf u

private theorem closedHomotopyOnAddCircle_one_eq_cartesian
    {Y : Type*} [TopologicalSpace Y]
    {f g : C(I, Y)} (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    (G : ℝ × ℝ → Y)
    (hg : ∀ u : I,
      g u = G (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ)))))
    (a : AddCircle (1 : ℝ)) :
    closedHomotopyOnAddCircle H hclosed (1, a) = G (addCircleCartesian a) := by
  obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) a
  let u : I := ⟨x, ⟨hx.1, hx.2.le⟩⟩
  calc
    closedHomotopyOnAddCircle H hclosed
        (1, ((x : ℝ) : AddCircle (1 : ℝ))) = H (1, u) := by
      simpa [u] using closedHomotopyOnAddCircle_coe H hclosed (1 : I) u
    _ = g u := H.apply_one u
    _ = G (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ)))) := hg u

/-- Continuous radial extension before relative smoothing. -/
def radialClosedSOHomotopy
    {m : ℕ} {f g : C(I, SOGroup m)}
    (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    (s : ℝ) (z : ℝ × ℝ) : SOGroup m :=
  closedHomotopyOnAddCircle H hclosed
    (radialHomotopyTime s z, cartesianAddCircleDirection z)

@[simp] theorem radialClosedSOHomotopy_zero
    {m : ℕ} {f g : C(I, SOGroup m)}
    (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    (hf : ∀ u : I, f u = 1) (z : ℝ × ℝ) :
    radialClosedSOHomotopy H hclosed 0 z = 1 := by
  rw [radialClosedSOHomotopy, radialHomotopyTime_zero]
  exact closedHomotopyOnAddCircle_zero_of_constant H hclosed hf _

theorem radialClosedSOHomotopy_eq_one_of_radius_le_quarter
    {m : ℕ} {f g : C(I, SOGroup m)}
    (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    (hf : ∀ u : I, f u = 1) (s : ℝ) {z : ℝ × ℝ}
    (hz : pairRadius z ≤ 1 / 4) :
    radialClosedSOHomotopy H hclosed s z = 1 := by
  rw [radialClosedSOHomotopy,
    radialHomotopyTime_eq_zero_of_radius_le_quarter s hz]
  exact closedHomotopyOnAddCircle_zero_of_constant H hclosed hf _

theorem radialClosedSOHomotopy_eq_one_of_time_le_quarter
    {m : ℕ} {f g : C(I, SOGroup m)}
    (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    (hf : ∀ u : I, f u = 1) {s : ℝ} (hs : s ≤ 1 / 4)
    (z : ℝ × ℝ) :
    radialClosedSOHomotopy H hclosed s z = 1 := by
  rw [radialClosedSOHomotopy,
    radialHomotopyTime_eq_zero_of_time_le_quarter hs z]
  exact closedHomotopyOnAddCircle_zero_of_constant H hclosed hf _

theorem continuous_radialClosedSOHomotopy
    {m : ℕ} {f g : C(I, SOGroup m)}
    (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    (hf : ∀ u : I, f u = 1) :
    Continuous fun p : ℝ × (ℝ × ℝ) =>
      radialClosedSOHomotopy H hclosed p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.2 = 0
  · have hr0 : pairRadius p.2 = 0 := pairRadius_eq_zero_iff.mpr hp
    have hnear : {q : ℝ × (ℝ × ℝ) | pairRadius q.2 < 1 / 4} ∈ nhds p :=
      (isOpen_lt (continuous_pairRadius.comp continuous_snd)
        continuous_const).mem_nhds
          (show pairRadius p.2 < 1 / 4 by rw [hr0]; norm_num)
    apply (continuousAt_const : ContinuousAt
      (fun _ : ℝ × (ℝ × ℝ) => (1 : SOGroup m)) p).congr_of_eventuallyEq
    filter_upwards [hnear] with q hq
    exact radialClosedSOHomotopy_eq_one_of_radius_le_quarter
      H hclosed hf q.1 hq.le
  · exact (closedHomotopyOnAddCircle H hclosed).continuous.continuousAt.comp
      (continuous_radialHomotopyTime.continuousAt.prodMk
        ((continuousAt_cartesianAddCircleDirection hp).comp
          continuous_snd.continuousAt))

theorem radialClosedSOHomotopy_one_of_radius_one
    {m : ℕ} {f g : C(I, SOGroup m)}
    (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    (G : ℝ × ℝ → SOGroup m)
    (hg : ∀ u : I,
      g u = G (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ)))))
    {z : ℝ × ℝ} (hz : pairRadius z = 1) :
    radialClosedSOHomotopy H hclosed 1 z = G z := by
  rw [radialClosedSOHomotopy, radialHomotopyTime_one_of_radius_one hz,
    closedHomotopyOnAddCircle_one_eq_cartesian H hclosed G hg,
    addCircleCartesian_cartesianDirection_of_radius_one hz]

theorem radialClosedSOHomotopy_eq_endpoint_of_three_quarter_le
    {m : ℕ} {f g : C(I, SOGroup m)}
    (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    (G : ℝ × ℝ → SOGroup m)
    (hg : ∀ u : I,
      g u = G (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ)))))
    {s : ℝ} {z : ℝ × ℝ} (hs : 3 / 4 ≤ s)
    (hz : 3 / 4 ≤ pairRadius z) :
    radialClosedSOHomotopy H hclosed s z = G (normalizedCartesian z) := by
  have hz0 : z ≠ 0 := by
    intro h
    have hr0 : pairRadius z = 0 := pairRadius_eq_zero_iff.mpr h
    rw [hr0] at hz
    norm_num at hz
  rw [radialClosedSOHomotopy,
    radialHomotopyTime_eq_one_of_three_quarter_le hs hz,
    closedHomotopyOnAddCircle_one_eq_cartesian H hclosed G hg,
    addCircleCartesian_cartesianDirection_of_ne hz0]

/-! ## The relative collar and smoothing contract -/

/-- An explicit open neighborhood of the time-zero plane and endpoint unit
circle.  On its first component the radial family is constant; on its second
component it is the smooth radial pullback of the endpoint loop. -/
def radialSORelativeNeighborhood : Set (ℝ × (ℝ × ℝ)) :=
  {p | p.1 < 1 / 4} ∪
    {p | 3 / 4 < p.1 ∧ 3 / 4 < pairRadius p.2}

theorem isOpen_radialSORelativeNeighborhood :
    IsOpen radialSORelativeNeighborhood := by
  apply IsOpen.union
  · exact isOpen_lt continuous_fst continuous_const
  · exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const
        (continuous_pairRadius.comp continuous_snd))

theorem cartesianSORelativeSet_subset_radialNeighborhood :
    cartesianSORelativeSet ⊆ radialSORelativeNeighborhood := by
  intro p hp
  rcases hp with hp | hp
  · left
    change p.1 = 0 at hp
    change p.1 < 1 / 4
    rw [hp]
    norm_num
  · right
    change p.1 = 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 = 1 at hp
    change 3 / 4 < p.1 ∧ 3 / 4 < pairRadius p.2
    refine ⟨?_, ?_⟩
    · rw [hp.1]
      norm_num
    · rw [pairRadius_eq_one_of_sq hp.2]
      norm_num

theorem radialSORelativeNeighborhood_mem_nhdsSet :
    radialSORelativeNeighborhood ∈ nhdsSet cartesianSORelativeSet :=
  isOpen_radialSORelativeNeighborhood.mem_nhdsSet.mpr
    cartesianSORelativeSet_subset_radialNeighborhood

/-- The continuous radial extension is smooth on the explicit relative
collar whenever the endpoint loop has a smooth Cartesian representative. -/
theorem contDiffOn_radialClosedSOHomotopy_relative
    {m : ℕ} {f g : C(I, SOGroup m)}
    (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    (hf : ∀ u : I, f u = 1)
    (G : ℝ × ℝ → SOGroup m)
    (hg : ∀ u : I,
      g u = G (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ)))))
    (hG : ContDiff ℝ ∞
      (fun z : ℝ × ℝ => matrixToEuclidean
        ((G z : SOGroup m) : Matrix (Fin m) (Fin m) ℝ))) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × (ℝ × ℝ) => matrixToEuclidean
        ((radialClosedSOHomotopy H hclosed p.1 p.2 : SOGroup m) :
          Matrix (Fin m) (Fin m) ℝ))
      radialSORelativeNeighborhood := by
  intro p hp
  rcases hp with hp | hp
  · change p.1 < 1 / 4 at hp
    have hnear : {q : ℝ × (ℝ × ℝ) | q.1 < 1 / 4} ∈ nhds p :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hp
    have hc : ContDiffAt ℝ ∞
        (fun _ : ℝ × (ℝ × ℝ) => matrixToEuclidean
          (((1 : SOGroup m) : Matrix (Fin m) (Fin m) ℝ))) p :=
      contDiffAt_const
    apply (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hnear] with q hq
    rw [radialClosedSOHomotopy_eq_one_of_time_le_quarter
      H hclosed hf hq.le]
  · change 3 / 4 < p.1 ∧ 3 / 4 < pairRadius p.2 at hp
    have hz0 : p.2 ≠ 0 := by
      intro h
      have hr0 : pairRadius p.2 = 0 := pairRadius_eq_zero_iff.mpr h
      rw [hr0] at hp
      norm_num at hp
    have hnorm : ContDiffAt ℝ ∞
        (fun q : ℝ × (ℝ × ℝ) => normalizedCartesian q.2) p :=
      (contDiffAt_normalizedCartesian hz0).comp p contDiff_snd.contDiffAt
    have hcomp : ContDiffAt ℝ ∞
        (fun q : ℝ × (ℝ × ℝ) => matrixToEuclidean
          ((G (normalizedCartesian q.2) : SOGroup m) :
            Matrix (Fin m) (Fin m) ℝ)) p :=
      hG.contDiffAt.comp p hnorm
    have hnear :
        {q : ℝ × (ℝ × ℝ) | 3 / 4 < q.1 ∧
          3 / 4 < pairRadius q.2} ∈ nhds p :=
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const
          (continuous_pairRadius.comp continuous_snd))).mem_nhds hp
    apply (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hnear] with q hq
    rw [radialClosedSOHomotopy_eq_endpoint_of_three_quarter_le
      H hclosed G hg hq.1.le hq.2.le]

/-- Relative smoothing of the radial extension.  The output is the exact
jointly smooth Cartesian `SO(m)` homotopy consumed by `SOLocalExtension`. -/
theorem exists_contDiff_radialClosedSOHomotopy
    {m : ℕ} (hm : 0 < m) {f g : C(I, SOGroup m)}
    (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    (hf : ∀ u : I, f u = 1)
    (G : ℝ × ℝ → SOGroup m)
    (hg : ∀ u : I,
      g u = G (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ)))))
    (hG : ContDiff ℝ ∞
      (fun z : ℝ × ℝ => matrixToEuclidean
        ((G z : SOGroup m) : Matrix (Fin m) (Fin m) ℝ))) :
    ∃ Q : ℝ → ℝ × ℝ → SOGroup m,
      (∀ i j, ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) =>
        ((Q p.1 p.2 : SOGroup m) : Matrix (Fin m) (Fin m) ℝ) i j) ∧
      (∀ z, Q 0 z = 1) ∧
      (∀ z, z.1 ^ 2 + z.2 ^ 2 = 1 → Q 1 z = G z) := by
  obtain ⟨Q, hQ, hQzero, hQone⟩ :=
    exists_contDiff_curriedCartesianSOHomotopy hm
      (radialClosedSOHomotopy H hclosed)
      (continuous_radialClosedSOHomotopy H hclosed hf)
      (radialClosedSOHomotopy_zero H hclosed hf)
      radialSORelativeNeighborhood_mem_nhdsSet
      (contDiffOn_radialClosedSOHomotopy_relative H hclosed hf G hg hG)
  refine ⟨Q, hQ, hQzero, ?_⟩
  intro z hz
  rw [hQone z hz,
    radialClosedSOHomotopy_one_of_radius_one H hclosed G hg
      (pairRadius_eq_one_of_sq hz)]

/-- Stable-class equality is the only topological hypothesis needed.  The
classification theorem supplies the closed continuous homotopy; the radial
collar and relative approximation above make it jointly smooth without
changing the endpoint unit circle. -/
theorem exists_contDiff_cartesianSOHomotopy_of_loopClassZ2_eq
    {m : ℕ} (hm : 3 ≤ m) {f g : C(I, SOGroup m)}
    (hfclosed : f 0 = f 1) (hgclosed : g 0 = g 1)
    (hf : ∀ u : I, f u = 1)
    (hclass : loopClassZ2 f hfclosed = loopClassZ2 g hgclosed)
    (G : ℝ × ℝ → SOGroup m)
    (hg : ∀ u : I,
      g u = G (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ)))))
    (hG : ContDiff ℝ ∞
      (fun z : ℝ × ℝ => matrixToEuclidean
        ((G z : SOGroup m) : Matrix (Fin m) (Fin m) ℝ))) :
    ∃ Q : ℝ → ℝ × ℝ → SOGroup m,
      (∀ i j, ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) =>
        ((Q p.1 p.2 : SOGroup m) : Matrix (Fin m) (Fin m) ℝ) i j) ∧
      (∀ z, Q 0 z = 1) ∧
      (∀ z, z.1 ^ 2 + z.2 ^ 2 = 1 → Q 1 z = G z) := by
  obtain ⟨H, hHclosed⟩ := exists_loopHomotopy_of_loopClassZ2_eq
    hm hfclosed hgclosed hclass
  exact exists_contDiff_radialClosedSOHomotopy
    (lt_of_lt_of_le (by norm_num : 0 < 3) hm)
    H hHclosed hf G hg hG

end Submission
