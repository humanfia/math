-- Adapted from this LOT tree, o070/x0171 at deb4397, CorrectedRamps.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, CorrectedRamps.lean.
-- Adapted from this LOT tree, o060/x0156 at d118909, CorrectedRamps.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.DrivenRamps
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedEvolution

/-! # Realization and symmetry of the regularized Coulomb ramp family -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RegularizedFlow

open Set Filter
open scoped Topology NNReal ContDiff

variable {P V G Z : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Every continuous compact family of driving profiles gives the actual
capped ramp process of the truncated field. No differentiability in the
endpoints is needed. -/
theorem truncated_family {f : Z × V → V} (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : 0 ≤ R)
    {S : Set Z} (hs : IsCompact S) (a : P → Z) (ρ : P → P → ℝ → Z) (W : ℝ)
    (cρ : Continuous (fun z : (P × P) × ℝ => ρ z.1.1 z.1.2 z.2))
    (inside : ∀ p q t, ρ p q t ∈ S)
    (left : ∀ p q t, t ≤ 0 → ρ p q t = a p) (right : ∀ p q t, W ≤ t → ρ p q t = a q)
    (diag : ∀ p t, ρ p p t = a p) :
    Nonempty (DrivenFamily (fun p x => truncated f R hR (a p,x))
      (fun p q t x => truncated f R hR (ρ p q t,x)) W) := by
  obtain ⟨K,B,h⟩ := truncated_bounds hf hR hs
  apply driven_family _ _ W ((smooth_truncated hf hR).continuous.comp
    ((cρ.comp continuous_fst).prodMk continuous_snd)) K B
    (fun p q t => (h _ (inside p q t)).1) (fun p q t => (h _ (inside p q t)).2)
  · intro p q t ht
    rw [left p q t ht]
  · intro p q t ht
    rw [right p q t ht]
  · intro p t
    rw [diag p t]

/-- A solution of a smooth differential equation is smooth on the whole
time axis, as required for the measured cylinder representatives. -/
theorem path_smooth {f : ℝ × V → V} (hf : ContDiff ℝ ∞ f) {v : ℝ → V}
    (der : ∀ t, HasDerivAt v (f (t,v t)) t) : ContDiff ℝ ∞ v := by
  have dv : Differentiable ℝ v := fun t => (der t).differentiableAt
  have eqn : deriv v = fun t => f (t,v t) := funext fun t => (der t).deriv
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr dv.continuous
  | succ n hn =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨dv,fun h => (by simp at h),eqn ▸ (hf.of_le (by simp)).comp (contDiff_id.prodMk hn)⟩

variable {a : P → V → V} {f : P → P → ℝ → V → V} {W : ℝ}

/-- Evolution preserves every linear symmetry commuting with the instantaneous
vector field. In particular, the action on each finite spinor circle commutes
with all the forward and backward ramp maps. -/
theorem DrivenFamily.equivariant (u : DrivenFamily a f W) (p q : P)
    (K : ℝ≥0) (lip : ∀ t, LipschitzWith K (f p q t)) (U : V →L[ℝ] V)
    (comm : ∀ t x, f p q t (U x) = U (f p q t x)) (s t : ℝ) (x : V) :
    (u.ramps.ramp p q).evolve () s t (U x) = U ((u.ramps.ramp p q).evolve () s t x) := by
  let R := u.ramps.ramp p q
  apply congrFun (ODE_solution_unique_univ (s := fun _ => univ) (v := f p q)
    (fun t => (lip t).lipschitzOnWith) (fun t => ⟨u.derivative p q s (U x) t,trivial⟩)
    (g := fun t => U (R.evolve () s t x)) (fun t => ⟨(U.hasFDerivAt.comp_hasDerivAt t
      (u.derivative p q s x t)).congr_deriv (comm t _).symm,trivial⟩) (t₀ := s) ?_) t
  change R.evolve () s s (U x) = U (R.evolve () s s x)
  rw [R.refl,R.refl]

theorem DrivenFamily.resting (u : DrivenFamily a f W) (p : P) (K : ℝ≥0)
    (lip : LipschitzWith K (a p)) {x : V} (crit : a p x = 0) (t : ℝ) : u.flow p t x = x := by
  apply congrFun (ODE_solution_unique_univ (s := fun _ => univ) (v := fun _ => a p)
    (fun _ => lip.lipschitzOnWith) (fun t => ⟨u.auto_derivative p x t,trivial⟩)
    (g := fun _ => x) (fun t => ⟨crit ▸ hasDerivAt_const t x,trivial⟩) (t₀ := 0) ((u.flow p).map_zero_apply x)) t

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RegularizedFlow

namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric

open Set
open scoped Topology NNReal ContDiff RealInnerProductSpace

variable {V G Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Natural action of an isometry on the corrected Coulomb gradient.
The based exact-connection coordinates carry the trivial circle action. -/
theorem tangent_equivariant (L M : G →L[ℝ] V) (U : V ≃ₗᵢ[ℝ] V) (comm : ∀ z, M z = U (L z))
    (r : V) : tangent M (U r) = U (tangent L r) := by
  have adj : M.adjoint (U r) = L.adjoint r := by
    apply ext_inner_right ℝ
    intro z
    rw [M.adjoint_inner_left,L.adjoint_inner_left,comm,U.inner_map_map]
  change U r - M (-(M.adjoint (U r))) = U (r - L (-(L.adjoint r)))
  rw [adj,comm,map_sub]

theorem downward_equivariant (L : V →L[ℝ] G →L[ℝ] V) {r : Z × V → V}
    (U : V ≃ₗᵢ[ℝ] V) (hl : ∀ x z, L (U x) z = U (L x z)) (hr : ∀ p x, r (p,U x) = U (r (p,x)))
    {R : ℝ} (hR : 0 ≤ R) (p : Z) (x : V) :
    RegularizedFlow.truncated (downward L r) R hR (p,U x) =
      U (RegularizedFlow.truncated (downward L r) R hR (p,x)) := by
  have cut : RegularizedFlow.cutoff R hR (U x) = RegularizedFlow.cutoff R hR x := by
    unfold RegularizedFlow.cutoff
    rw [U.norm_map]
  change RegularizedFlow.cutoff R hR (U x) • -tangent (L (U x)) (r (p,U x)) =
    U (RegularizedFlow.cutoff R hR x • -tangent (L x) (r (p,x)))
  rw [cut,hr,tangent_equivariant (L x) (L (U x)) U (hl x),map_smul,map_neg]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombMetric
