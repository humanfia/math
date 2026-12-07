-- Adapted from this LOT tree, o008/x0024 at ccf3df7, Submission/Obl/Weinstein__fixedDegreeCriticalFamily/PhysicalTrial.lean.
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatColumns
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.ChartKernels
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.ScaledRows

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.PhysicalTrial

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2 Submission.Lib.FramedHeatTrace
open Submission.Lib.ContactMonopole HeatColumns ChartKernels SpatialKernels HeatDuhamel HeatScale
open Set MeasureTheory Filter Real
open scoped Manifold ContDiff Topology

noncomputable section

private def extendAtZero {X : Type*} (x : X) (v : ℝ → X) (s : ℝ) := if s = 0 then x else v s

private theorem extend_eq {X : Type*} (x : X) (v : ℝ → X) {s : ℝ} (hs : 0 < s) :
    extendAtZero x v =ᶠ[𝓝 s] v := by
  filter_upwards [lt_mem_nhds hs] with p hp
  simp [extendAtZero,hp.ne']

private theorem extend_continuous {X : Type*} [TopologicalSpace X] (x : X) (v : ℝ → X) {t : ℝ}
    (hlim : Tendsto v (𝓝[>] 0) (𝓝 x)) (hc : ∀ s ∈ Ioc 0 t, ContinuousAt v s) :
    ContinuousOn (extendAtZero x v) (Icc 0 t) := by
  intro s hs
  rcases eq_or_ne s 0 with rfl | hne
  · have h : ContinuousWithinAt (extendAtZero x v) (Ioi 0) 0 := by
      change Tendsto _ _ (𝓝 (extendAtZero x v 0))
      rw [show extendAtZero x v 0 = x by simp [extendAtZero]]
      apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hp' : 0 < p := hp
      simp [extendAtZero,hp'.ne']
    apply (h.insert' (y := 0)).mono
    intro p hp
    exact (eq_or_lt_of_le hp.1).elim (fun he => he ▸ mem_insert _ _) (fun he => mem_insert_of_mem _ he)
  · have hp := lt_of_le_of_ne hs.1 (Ne.symm hne)
    exact ((hc s ⟨hp,hs.2⟩).congr (extend_eq x v hp).symm).continuousWithinAt

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  [IsFiniteMeasure g.vol] {Z κ : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [CompleteSpace Z] [Fintype κ]

/-- A positive-time row of a physical trial kernel tested against an actual
smooth eigenbasis vector. -/
def row {r τ : ℝ} {u : Configuration I M} (m : Modes g r u τ)
    (K : C(M × M,Fiber →L[ℝ] Z)) (i : m.carrier) :=
  ContinuousMap.toLp 2 g.vol ℝ (applyKernel g.vol K (representative m i))

/-- Gaussian localization, the spatial squared Hessian residual, and the
initial limits suffice for both the squared row estimate and the normalized
inserted trace error. The constants precede all choices of physical modes. -/
theorem compare (b : OrthonormalBasis κ ℝ Z) (U A D L : ℝ)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hD : 0 ≤ D) (hL : 0 < L) :
    ∃ C ≥ (0:ℝ), ∀ (r : ℝ), 1 ≤ r → ∀ (u : Configuration I M) (τ : ℝ) (m : Modes g r u τ),
      ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor →
      ∀ (B : Lp Z 2 g.vol →L[ℝ] Lp Z 2 g.vol)
        (K dK : ℝ → C(M × M,Fiber →L[ℝ] Z)) (R : ℝ → Fin c.size → C(M × M,Fiber →L[ℝ] Z))
        (z : m.carrier → Lp Z 2 g.vol),
      ‖B‖ ≤ U*r →
      Summable (fun i => exp (-((m.ev i/width r)^2)/4)) →
      (∑' i, exp (-((m.ev i/width r)^2)/4)) ≤ A*r^(9/5:ℝ) →
      (∀ s ∈ Ioc 0 (time r), HasDerivAt K (dK s) s ∧
        Residual g r u τ (K s) (dK s) (∑ j, R s j) ∧ LocalBound c (L*sqrt s) (D*envelope r s) (R s)) →
      ContinuousOn (fun s => ∑ j, R s j) (Ioc 0 (time r)) →
      (∀ i, Tendsto (fun s => row g m (K s) i) (𝓝[>] 0) (𝓝 (z i))) →
      (∀ i, ‖z i‖ ≤ 1) →
      let y := fun i => row g m (K (time r)) i
      let q := fun i => exp (-((m.ev i/width r)^2))*inner ℝ (z i) (B (z i)) - inner ℝ (y i) (B (y i))
      (∀ S : Finset m.carrier, ∑ i ∈ S, ‖y i-exp (-time r*(m.ev i)^2) • z i‖^2 ≤ C*r^(6/5:ℝ)) ∧
        Summable (fun i => ‖q i‖) ∧ (width r)⁻¹*(∑' i, ‖q i‖) ≤ C*r^(19/10:ℝ) := by
  obtain ⟨J,hJ,hrows⟩ := physical_rows_uniform (U := Fiber) g b
  have hJ₀ := zero_le_one.trans hJ
  obtain ⟨C,hC,hbound⟩ := ScaledRows.trace_bound (H := Lp Z 2 g.vol) U A (J*D) L hU hA (mul_nonneg hJ₀ hD) hL
  refine ⟨C,hC,?_⟩
  intro r hr u τ m hu B K dK R z hB hs hg hres hcont h₀ hz
  have hrp := zero_lt_one.trans_le hr
  let t := time r
  have ht : 0 < t := time_pos hrp
  let X (i : m.carrier) := extendAtZero (z i) (fun s => row g m (K s) i)
  let Y (i : m.carrier) (s : ℝ) := row g m (∑ j, R s j) i
  have hder (i : m.carrier) (s : ℝ) (h : s ∈ Ioc 0 t) :
      HasDerivAt (fun p => row g m (K p) i) (Y i s-(m.ev i)^2 • row g m (K s) i) s :=
    row_derivative m hu K (dK s) _ (hres s h).1 (hres s h).2.1 i
  have hXc (i : m.carrier) : ContinuousOn (X i) (Icc 0 t) :=
    extend_continuous _ _ (h₀ i) (fun s h => (hder i s h).continuousAt)
  have hXd (i : m.carrier) (s : ℝ) (h : s ∈ Ioo 0 t) : HasDerivAt (X i) (Y i s-(m.ev i)^2 • X i s) s := by
    have he : X i s = row g m (K s) i := by simp [X,extendAtZero,h.1.ne']
    rw [he]
    exact (hder i s ⟨h.1,h.2.le⟩).congr_of_eventuallyEq (extend_eq _ _ h.1)
  have hYc (i : m.carrier) : ContinuousOn (Y i) (Ioc 0 t) := by
    let T := (ContinuousMap.toLp (E := Z) 2 g.vol ℝ).comp (integrateKernel g.vol (representative m i))
    exact T.continuous.comp_continuousOn hcont
  have hv : Orthonormal ℝ (fun i => ContinuousMap.toLp 2 g.vol ℝ (representative m i)) := by
    have he (i : m.carrier) : ContinuousMap.toLp 2 g.vol ℝ (representative m i) = m.basis i :=
      Lp.ext ((ContinuousMap.coeFn_toLp g.vol (𝕜 := ℝ) (representative m i)).trans (representative_ae m i).symm)
    simpa only [he] using m.basis.orthonormal
  have estimates (s : ℝ) (h : s ∈ Ioc 0 t) := by
    have hs' := h.1
    have henv : 0 ≤ envelope r s := by dsimp only [envelope]; positivity
    exact hrows m.carrier (L*sqrt s) (D*envelope r s) (mul_pos hL (sqrt_pos.mpr hs')) (mul_nonneg hD henv)
      (R s) (hres s h).2.2 (representative m) hv
  have hop (s : ℝ) (h : s ∈ Ioc 0 t) (i : m.carrier) : ‖Y i s‖ ≤ J*D*envelope r s :=
    ((estimates s h).1 i).trans_eq (mul_assoc ..).symm
  have hHS (s : ℝ) (h : s ∈ Ioc 0 t) (S : Finset m.carrier) :
      ∑ i ∈ S, ‖Y i s‖^2 ≤ (J*D*envelope r s)^2*((L*sqrt s)^3)⁻¹ := by
    have hJ₂ : J ≤ J^2 := by nlinarith only [mul_nonneg hJ₀ (sub_nonneg.mpr hJ)]
    refine ((estimates s h).2 S).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [mul_assoc J D,mul_pow J]
    exact mul_le_mul_of_nonneg_right hJ₂ (sq_nonneg _)
  have hx₀ (i : m.carrier) : X i 0 = z i := by simp [X,extendAtZero]
  have hxt (i : m.carrier) : X i (time r) = row g m (K (time r)) i := by simp [X,extendAtZero,show time r ≠ 0 from ht.ne']
  have h := hbound m.carrier r hr m.ev B X Y hB hs hg hXc hXd hYc (fun i => (hx₀ i).symm ▸ hz i) hop hHS
  simpa only [hx₀,hxt] using h

end
end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.PhysicalTrial
