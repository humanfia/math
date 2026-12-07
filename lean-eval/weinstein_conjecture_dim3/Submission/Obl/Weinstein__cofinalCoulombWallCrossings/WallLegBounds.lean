-- Adapted from this LOT tree, o074/x0186 at 7b8c284, WallLegBounds.lean.
-- Adapted from this LOT tree, o070 at 343d6cf, WallLegBounds.lean.
-- Adapted from this LOT tree, o063/935a6ef at 935a6ef, WallLegBounds.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.RampCoreBounds
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoordinateIsolation
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.WallIsolation

/-! Physical leg costs from entire trajectories at equal penalty parameter. -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.RampCoreBounds

open Set Filter CappedProfile Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Lib.FiniteMorseApproximation
open scoped Topology

private theorem derivative_off_core {t : ℝ} (ht : t ∉ Icc (0:ℝ) 1) : deriv step t = 0 := by
  rcases not_and_or.mp ht with l | r
  · have h : step =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_not_ge l)] with u hu using left hu.le
    rw [h.deriv_eq,deriv_const]
  · have h : step =ᶠ[𝓝 t] fun _ => (1:ℝ) := by
      filter_upwards [Ioi_mem_nhds (lt_of_not_ge r)] with u hu using right hu.le
    rw [h.deriv_eq,deriv_const]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {φ : Parameter → Flow ℝ X} (U : RampFamily φ 1) (A : Parameter → X → ℝ) {N : Set X}

omit [NormedSpace ℝ X] in
private theorem segment_cost (i j : Parameter) {s t C : ℝ} (hs : s ≤ 0) (ht : 1 ≤ t)
    (x : X) (F : ℝ → ℝ)
    (values : ∀ u, F u = blend (A i ((U.ramp i j).evolve () s u x)) (A j ((U.ramp i j).evolve () s u x)) u)
    (rate : ∀ u ∈ Icc s t, ∃ d, HasDerivAt F d u ∧
      d ≤ deriv step u * (A j ((U.ramp i j).evolve () s u x) - A i ((U.ramp i j).evolve () s u x)))
    (active : ∀ u ∈ Icc (0:ℝ) 1, A j ((U.ramp i j).evolve () s u x) - A i ((U.ramp i j).evolve () s u x) ≤ C) :
    A j ((U.ramp i j).evolve () s t x) ≤ A i x + C := by
  have cost := HarmonicWall.leg_cost hs ht F (deriv F) (fun u hu =>
    let ⟨_,d,_⟩ := rate u hu; d.deriv ▸ d) (by
    intro u hu
    obtain ⟨d,hd,b⟩ := rate u hu
    rw [hd.deriv]
    by_cases h : u ∈ Icc (0:ℝ) 1
    · exact b.trans ((mul_le_mul_of_nonneg_left (active u h) (speed u).1).trans_eq (mul_comm _ _))
    · simpa only [derivative_off_core h,zero_mul,mul_zero] using b)
  rw [values,values] at cost
  simpa only [blend,left hs,right ht,sub_zero,one_smul,zero_smul,add_zero,sub_self,zero_add,
    (U.ramp i j).refl] using cost

/-- Uniform costs follow from the action spread on entire paths with equal
penalty parameter. A pure downward penalty slide costs zero on any segment. -/
theorem leg_bounds {C : ℝ} (hN : IsCompact N) (ca : Continuous (Function.uncurry A))
    (spread : ∀ i j : Parameter, i.1 = j.1 → ∀ (t : unitInterval) x,
      (∀ s, (U.ramp i j).evolve () t s x ∈ N) → A j x - A i x < C)
    (down : ∀ i j : Parameter, i.2 = j.2 → j.1 ≤ i.1 → ∀ x, A j x ≤ A i x)
    (rate : ∀ i j s x u, let path := fun t => (U.ramp i j).evolve () s t x
      path u ∈ N → ∃ d, HasDerivAt (fun t => blend (A i (path t)) (A j (path t)) t) d u ∧
        d ≤ deriv step u * (A j (path u)-A i (path u))) :
    ∃ T ≥ (0:ℝ), ∃ κ > (0:ℝ), ∀ i j : Parameter, |(i.1:ℝ)-(j.1:ℝ)| < κ →
      FlowCoordinates.work N φ U A T i j C ∧ (i.2 = j.2 → j.1 ≤ i.1 → FlowCoordinates.work N φ U A T i j 0) := by
  let gap (z : Parameter × Parameter) := |(z.1.1:ℝ)-(z.2.1:ℝ)|
  let G := {z : ((Parameter × Parameter) × unitInterval) × X | A z.1.1.2 z.2 - A z.1.1.1 z.2 < C}
  have cg : Continuous gap := by unfold gap; fun_prop
  have op : IsOpen G := isOpen_lt
    ((ca.comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)).sub
      (ca.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))) continuous_const
  obtain ⟨κ,hκ,T,hT,test⟩ := near_collar_test U hN gap cg G op (by
    intro i j t x near inc
    exact spread i j (Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp near))) t x inc)
  refine ⟨T,hT,κ,hκ,?_⟩
  intro i j near
  have general (D : ℝ) (bound : ∀ (t : unitInterval) x,
      (∀ u ∈ Icc (-T) (1+T), (U.ramp i j).evolve () t u x ∈ N) → A j x - A i x ≤ D) :
      FlowCoordinates.work N φ U A T i j D := by
    intro a b ha hb x inc
    apply segment_cost U A i j (by linarith) (by linarith) x _ (fun _ => rfl)
      (fun u hu => rate i j a x u (inc u hu))
    intro u hu
    apply bound ⟨u,hu⟩
    intro v hv
    change (U.ramp i j).evolve () u v ((U.ramp i j).evolve () a u x) ∈ N
    rw [(U.ramp i j).trans]
    exact inc v ⟨ha.trans hv.1,hv.2.trans hb⟩
  exact ⟨general C (fun t x inc => (test i j t x near inc : A j x - A i x < C).le),
    fun same hdown => general 0 (fun _ x _ => sub_nonpos.mpr (down i j same hdown x))⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.RampCoreBounds
