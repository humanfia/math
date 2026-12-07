import Mathlib
import Submission.SOCartesianRadialExtension
import Submission.SOStableLocalRelativeNormalization

/-!
# Stable SO loops from Cartesian data smooth only near the unit circle

The supported finite gauge only evaluates its prescribed endpoint loop on a
unit circle.  Requiring an a priori Cartesian representative which is smooth
on the whole plane is therefore unnecessarily strong.  This file proves that
pointwise smoothness at the unit circle is enough.

The radial extension is unchanged.  In the relative-smoothing argument its
endpoint branch evaluates the Cartesian representative only at normalized
nonzero vectors, hence only on the unit circle.  Once the jointly smooth null
gauge has been produced, its time-one slice itself supplies the globally
smooth Cartesian representative expected by the older API.
-/

set_option autoImplicit false

noncomputable section

open Set Function Filter Topology
open scoped unitInterval ContDiff

namespace Submission

/-! ## Relative smoothing with only circle-local endpoint smoothness -/

/-- The continuous radial extension is smooth on the relative neighborhood
when its endpoint Cartesian representative is smooth merely at every point of
the unit circle. -/
theorem contDiffOn_radialClosedSOHomotopy_relative_of_circle
    {m : ℕ} {f g : C(I, SOGroup m)}
    (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    (hf : ∀ u : I, f u = 1)
    (G : ℝ × ℝ → SOGroup m)
    (hg : ∀ u : I,
      g u = G (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ)))))
    (hG : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = 1 →
      ContDiffAt ℝ ∞
        (fun w : ℝ × ℝ => matrixToEuclidean
          ((G w : SOGroup m) : Matrix (Fin m) (Fin m) ℝ)) z) :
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
    have hr0 : pairRadius p.2 ≠ 0 := by
      rw [ne_eq, pairRadius_eq_zero_iff]
      exact hz0
    have hunit :
        (normalizedCartesian p.2).1 ^ 2 +
            (normalizedCartesian p.2).2 ^ 2 = 1 := by
      rw [normalizedCartesian]
      change (p.2.1 / pairRadius p.2) ^ 2 +
          (p.2.2 / pairRadius p.2) ^ 2 = 1
      rw [div_pow, div_pow, ← add_div, ← pairRadius_sq]
      field_simp
    have hnorm : ContDiffAt ℝ ∞
        (fun q : ℝ × (ℝ × ℝ) => normalizedCartesian q.2) p :=
      (contDiffAt_normalizedCartesian hz0).comp p contDiff_snd.contDiffAt
    let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin m × Fin m) :=
      fun w => matrixToEuclidean
        ((G w : SOGroup m) : Matrix (Fin m) (Fin m) ℝ)
    have hΦ : ContDiffAt ℝ ∞ Φ (normalizedCartesian p.2) :=
      hG (normalizedCartesian p.2) hunit
    have hcomp' : ContDiffAt ℝ ∞
        (Φ ∘ fun q : ℝ × (ℝ × ℝ) => normalizedCartesian q.2) p :=
      hΦ.comp p hnorm
    have hcomp : ContDiffAt ℝ ∞
        (fun q : ℝ × (ℝ × ℝ) => matrixToEuclidean
          ((G (normalizedCartesian q.2) : SOGroup m) :
            Matrix (Fin m) (Fin m) ℝ)) p := by
      simpa [Φ, Function.comp_def] using hcomp'
    have hnear :
        {q : ℝ × (ℝ × ℝ) | 3 / 4 < q.1 ∧
          3 / 4 < pairRadius q.2} ∈ nhds p := by
      rw [Set.setOf_and]
      exact ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const
          (continuous_pairRadius.comp continuous_snd))).mem_nhds hp
    apply (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hnear] with q hq
    rw [radialClosedSOHomotopy_eq_endpoint_of_three_quarter_le
      H hclosed G hg hq.1.le hq.2.le]

/-- Relative smoothing of the radial extension under the sharp endpoint
condition: smoothness is needed only at unit-circle points. -/
theorem exists_contDiff_radialClosedSOHomotopy_of_circle
    {m : ℕ} (hm : 0 < m) {f g : C(I, SOGroup m)}
    (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    (hf : ∀ u : I, f u = 1)
    (G : ℝ × ℝ → SOGroup m)
    (hg : ∀ u : I,
      g u = G (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ)))))
    (hG : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = 1 →
      ContDiffAt ℝ ∞
        (fun w : ℝ × ℝ => matrixToEuclidean
          ((G w : SOGroup m) : Matrix (Fin m) (Fin m) ℝ)) z) :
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
      (contDiffOn_radialClosedSOHomotopy_relative_of_circle
        H hclosed hf G hg hG)
  refine ⟨Q, hQ, hQzero, ?_⟩
  intro z hz
  rw [hQone z hz,
    radialClosedSOHomotopy_one_of_radius_one H hclosed G hg
      (pairRadius_eq_one_of_sq hz)]

/-- Stable class equality, together with only circle-local smoothness of the
endpoint formula, produces the complete jointly smooth Cartesian homotopy. -/
theorem exists_contDiff_cartesianSOHomotopy_of_loopClassZ2_eq_of_circle
    {m : ℕ} (hm : 3 ≤ m) {f g : C(I, SOGroup m)}
    (hfclosed : f 0 = f 1) (hgclosed : g 0 = g 1)
    (hf : ∀ u : I, f u = 1)
    (hclass : loopClassZ2 f hfclosed = loopClassZ2 g hgclosed)
    (G : ℝ × ℝ → SOGroup m)
    (hg : ∀ u : I,
      g u = G (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ)))))
    (hG : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = 1 →
      ContDiffAt ℝ ∞
        (fun w : ℝ × ℝ => matrixToEuclidean
          ((G w : SOGroup m) : Matrix (Fin m) (Fin m) ℝ)) z) :
    ∃ Q : ℝ → ℝ × ℝ → SOGroup m,
      (∀ i j, ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) =>
        ((Q p.1 p.2 : SOGroup m) : Matrix (Fin m) (Fin m) ℝ) i j) ∧
      (∀ z, Q 0 z = 1) ∧
      (∀ z, z.1 ^ 2 + z.2 ^ 2 = 1 → Q 1 z = G z) := by
  obtain ⟨K, hKclosed⟩ := exists_loopHomotopy_of_loopClassZ2_eq
    hm hfclosed hgclosed hclass
  exact exists_contDiff_radialClosedSOHomotopy_of_circle
    (lt_of_lt_of_le (by norm_num : 0 < 3) hm)
    K hKclosed hf G hg hG

/-! ## A weaker loop package and conversion to the existing finite-gauge API -/

/-- A closed `SO(r)` loop with a Cartesian formula that is smooth only where
the finite supported gauge actually uses it: at the unit circle. -/
structure LocallySmoothCartesianSOLoop (r : ℕ) where
  loop : C(I, SOGroup r)
  closed : loop 0 = loop 1
  cartesian : ℝ × ℝ → SOGroup r
  loop_eq_cartesian : ∀ u : I,
    loop u = cartesian
      (addCircleCartesian (((u : ℝ) : AddCircle (1 : ℝ))))
  cartesian_smoothAt_circle : ∀ z : ℝ × ℝ,
    z.1 ^ 2 + z.2 ^ 2 = 1 →
      ContDiffAt ℝ ∞
        (fun w : ℝ × ℝ => matrixToEuclidean
          ((cartesian w : SOGroup r) : Matrix (Fin r) (Fin r) ℝ)) z

namespace LocallySmoothCartesianSOLoop

variable {r : ℕ}

private theorem addCircleCartesian_sq (a : AddCircle (1 : ℝ)) :
    (addCircleCartesian a).1 ^ 2 + (addCircleCartesian a).2 ^ 2 = 1 := by
  let c : ℂ := (AddCircle.homeomorphCircle one_ne_zero a : Circle)
  have hc : ‖c‖ = 1 := by
    simpa [c, Submonoid.unitSphere] using
      (AddCircle.homeomorphCircle one_ne_zero a : Circle).property
  have hs := Complex.sq_norm c
  rw [hc, one_pow, Complex.normSq_apply] at hs
  simp [addCircleCartesian, c, pow_two, hs]

/-- The smooth null-gauge output, stated independently of the stronger legacy
loop package. -/
structure NullGaugeData (L : LocallySmoothCartesianSOLoop r) where
  Q : ℝ → ℝ × ℝ → SOGroup r
  smooth : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) =>
    ((Q p.1 p.2 : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) i j
  zero : ∀ z, Q 0 z = 1
  endpoint_circle : ∀ z, z.1 ^ 2 + z.2 ^ 2 = 1 →
    Q 1 z = L.cartesian z

/-- Stable nullity constructs a null gauge from the circle-local package. -/
theorem nonempty_nullGaugeData (L : LocallySmoothCartesianSOLoop r)
    (hr : 3 ≤ r)
    (hclass : loopClassZ2 L.loop L.closed = 0) :
    Nonempty L.NullGaugeData := by
  let e : C(I, SOGroup r) := ContinuousMap.const I 1
  have heclosed : e 0 = e 1 := rfl
  have he : ∀ u : I, e u = 1 := fun _ => rfl
  have hclasses : loopClassZ2 e heclosed = loopClassZ2 L.loop L.closed := by
    rw [loopClassZ2_const, hclass]
  obtain ⟨Q, hQ, hQzero, hQone⟩ :=
    exists_contDiff_cartesianSOHomotopy_of_loopClassZ2_eq_of_circle
      hr heclosed L.closed he hclasses L.cartesian
      L.loop_eq_cartesian L.cartesian_smoothAt_circle
  exact ⟨⟨Q, hQ, hQzero, hQone⟩⟩

/-- The smooth time-one slice of the constructed null gauge upgrades a local
Cartesian formula to the globally smooth formula expected by the old API. -/
def NullGaugeData.toSmoothCartesianSOLoop
    {L : LocallySmoothCartesianSOLoop r} (D : L.NullGaugeData) :
    SmoothCartesianSOLoop r where
  loop := L.loop
  closed := L.closed
  cartesian := D.Q 1
  loop_eq_cartesian := by
    intro u
    rw [L.loop_eq_cartesian]
    apply (D.endpoint_circle _ _).symm
    exact addCircleCartesian_sq _
  cartesian_smooth := by
    rw [contDiff_piLp]
    intro k
    change ContDiff ℝ ∞ (fun z : ℝ × ℝ =>
      ((D.Q 1 z : SOGroup r) : Matrix (Fin r) (Fin r) ℝ) k.1 k.2)
    exact (D.smooth k.1 k.2).comp (contDiff_const.prodMk contDiff_id)

/-- Repackage the same jointly smooth family as null-gauge data for the
upgraded legacy loop. -/
def NullGaugeData.toSmoothNullGaugeData
    {L : LocallySmoothCartesianSOLoop r} (D : L.NullGaugeData) :
    D.toSmoothCartesianSOLoop.NullGaugeData where
  Q := D.Q
  smooth := D.smooth
  zero := D.zero
  endpoint_circle := by
    intro z _hz
    rfl

/-- Choose the constructed local null gauge. -/
def nullGaugeDataOfClassZero (L : LocallySmoothCartesianSOLoop r)
    (hr : 3 ≤ r)
    (hclass : loopClassZ2 L.loop L.closed = 0) : L.NullGaugeData :=
  Classical.choice (L.nonempty_nullGaugeData hr hclass)

/-- Direct legacy-loop output consumed by `CanonicalFiniteGauge`. -/
def smoothCartesianSOLoopOfClassZero
    (L : LocallySmoothCartesianSOLoop r)
    (hr : 3 ≤ r)
    (hclass : loopClassZ2 L.loop L.closed = 0) :
    SmoothCartesianSOLoop r :=
  (nullGaugeDataOfClassZero L hr hclass).toSmoothCartesianSOLoop

/-- Matching null-gauge data for `smoothCartesianSOLoopOfClassZero`. -/
def smoothNullGaugeDataOfClassZero
    (L : LocallySmoothCartesianSOLoop r)
    (hr : 3 ≤ r)
    (hclass : loopClassZ2 L.loop L.closed = 0) :
    (smoothCartesianSOLoopOfClassZero L hr hclass).NullGaugeData :=
  (nullGaugeDataOfClassZero L hr hclass).toSmoothNullGaugeData

end LocallySmoothCartesianSOLoop

end Submission
