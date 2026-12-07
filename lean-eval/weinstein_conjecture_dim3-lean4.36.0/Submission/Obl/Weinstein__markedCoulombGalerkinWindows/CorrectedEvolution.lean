-- Adapted from this LOT tree, o070/x0171 at deb4397, CorrectedEvolution.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, CorrectedEvolution.lean.
-- Adapted from this LOT tree, o060/x0156 at f0b88a6, CorrectedEvolution.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RadialFlow
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombKinetics

/-! # Complete corrected finite flows and harmonic perturbations -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open ContinuousLinearMap Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace NNReal

variable {V G Y P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem scalar_add (L : G →L[ℝ] V) (r k : V) : scalar L (r+k) = scalar L r+scalar L k := by
  simp [scalar,add_comm]

theorem tangent_add (L : G →L[ℝ] V) (r k : V) : tangent L (r+k) = tangent L r+tangent L k := by
  rw [tangent,scalar_add,map_add,tangent,tangent]
  abel

theorem velocity_add (j : V →L[ℝ] Y) (e σ : G →L[ℝ] Y) (r k : V) :
    velocity j e σ (r+k) = velocity j e σ r+velocity j e σ k := by
  simp only [velocity,tangent_add,scalar_add,map_add]
  abel

/-- An extra force orthogonal to all spinor phases, in particular a purely
harmonic connection penalty, has exactly its original velocity correction. -/
theorem velocity_penalty (j : V →L[ℝ] Y) (e σ : G →L[ℝ] Y) (r k : V)
    (harmonic : ∀ z, ⟪j k,σ z⟫ = 0) :
    velocity j e σ (r+k) = velocity j e σ r+j k := by
  let L := j.adjoint.comp σ
  have h : L.adjoint k = 0 := by
    apply ext_inner_right ℝ
    intro z
    rw [inner_zero_left,L.adjoint_inner_left]
    exact (j.adjoint_inner_right k (σ z)).trans (harmonic z)
  rw [velocity_add]
  suffices velocity j e σ k = j k by rw [this]
  change j (k-L (-(L.adjoint k)))+(e (-(L.adjoint k))+σ (-(L.adjoint k))) = j k
  simp [h]

/-- A differentiable perturbation of the trial action gives a uniformly
controlled perturbation of the physical velocity. -/
theorem velocity_bound (j : V →L[ℝ] Y) (e σ : G →L[ℝ] Y) (hj : ‖j‖ ≤ 1) (he : ‖e‖ ≤ 1)
    (k : V) : ‖velocity j e σ k‖ ≤ (1+(1+2*‖σ‖)*‖σ‖)*‖k‖ := by
  let L := j.adjoint.comp σ
  let z := scalar L k
  have l : ‖L‖ ≤ ‖σ‖ := (j.adjoint.opNorm_comp_le σ).trans (by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hj)
  have sz : ‖z‖ ≤ ‖σ‖*‖k‖ := by
    change ‖-(L.adjoint k)‖ ≤ _
    rw [norm_neg]
    exact (L.adjoint.le_opNorm k).trans (by rw [ContinuousLinearMap.adjoint.norm_map]; gcongr)
  have js (v) : ‖j v‖ ≤ ‖v‖ := (j.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hj)
  have es (v) : ‖e v‖ ≤ ‖v‖ := (e.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) he)
  have ls : ‖j (L z)‖ ≤ ‖σ‖*‖z‖ := (js _).trans ((L.le_opNorm z).trans (by gcongr))
  rw [velocity_eq]
  change ‖(j k+e z)+(σ z-j (L z))‖ ≤ _
  have er : ‖(j k+e z)+(σ z-j (L z))‖ ≤ ‖k‖ + (1+2*‖σ‖)*‖z‖ := by
    linarith only [norm_add_le (j k+e z) (σ z-j (L z)),norm_add_le (j k) (e z),
      norm_sub_le (σ z) (j (L z)),σ.le_opNorm z,ls,js k,es z]
  apply er.trans
  nlinarith only [mul_le_mul_of_nonneg_left sz (by positivity : 0 ≤ 1+2*‖σ‖)]

/-- The finite directional field of the corrected Coulomb metric. Its input
gradient may include any smooth action regularization. -/
def downward (L : V →L[ℝ] G →L[ℝ] V) (r : P × V → V) (q : P × V) := -tangent (L q.2) (r q)

theorem smooth_downward (L : V →L[ℝ] G →L[ℝ] V) {r : P × V → V} (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (downward L r) := by
  have hl : ContDiff ℝ ∞ (fun q : P × V => L q.2) := L.contDiff.comp contDiff_snd
  let D : (G →L[ℝ] V) →L[ℝ] (V →L[ℝ] G) := ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have adj : ContDiff ℝ ∞ (fun q : P × V => (L q.2).adjoint) := D.contDiff.comp hl
  exact (hr.sub (hl.clm_apply ((adj.clm_apply hr).neg))).neg

/-- A compactly parametrized family of corrected finite Coulomb equations has
a complete continuous evolution realizing the unmodified equations on the
chosen isolating ball. -/
theorem downward_evolution [FiniteDimensional ℝ V] (L : V →L[ℝ] G →L[ℝ] V)
    {r : P × V → V} (hr : ContDiff ℝ ∞ r) {R : ℝ} (hR : 0 ≤ R)
    {S : Set P} (hs : IsCompact S) (ρ : ℝ → P) (cρ : Continuous ρ) (range : ∀ t, ρ t ∈ S) :
    ∃ u : RegularizedFlow.Evolution (fun t x => RegularizedFlow.truncated (downward L r) R hR (ρ t,x)),
      ∀ s x t, ‖u.path s x t‖ ≤ R →
        HasDerivAt (u.path s x) (-tangent (L (u.path s x t)) (r (ρ t,u.path s x t))) t :=
  RegularizedFlow.cutoff_evolution (smooth_downward L hr) hR hs ρ cρ range

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
