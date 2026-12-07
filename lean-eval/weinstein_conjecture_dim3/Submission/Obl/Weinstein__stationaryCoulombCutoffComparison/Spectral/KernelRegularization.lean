-- Adapted from this LOT tree, o060/x0158 at 0829e7d, KernelRegularization.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.TrialGaugeProjection
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.RelativeCut

/-! # Resolving a stationary zero eigenspace while preserving scalar columns -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open Module Set
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The orthogonal projection to the zero eigenspace annihilates the scalar
column and its Hessian image. Shifting it by a nonzero constant opens a
physical spectral gap with the same orthonormal eigenvectors. -/
theorem kernel_regularization (A S : End ℝ V) (b : Resolution A) (ha : A.IsSymmetric)
    (hs : S.IsSymmetric) (horizontal : ∀ w, A w = 0 → S w = 0) :
    ∃ P : End ℝ V, P.IsSymmetric ∧ (∀ v, ‖P v‖ ≤ ‖v‖) ∧ (∀ v, 0 ≤ ⟪P v,v⟫) ∧
      (∀ v, P (S v) = 0) ∧ (∀ v, P (A (S v)) = 0) ∧
      ∀ t : ℝ, t ≠ 0 → ∃ d > (0:ℝ), ∀ v, d*‖v‖ ≤ ‖(A+t • P) v‖ := by
  classical
  let K := A.ker
  have eqK : band A {0} = K := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro v ⟨e,he,ev⟩
      rw [Set.mem_singleton_iff.mp he,zero_smul] at ev
      exact ev
    · intro v hv
      exact Submodule.subset_span ⟨0,rfl,by simpa only [zero_smul] using (LinearMap.mem_ker.mp hv)⟩
  let : FiniteDimensional ℝ K := eqK ▸ b.finite_band ha (J := {0}) (R := 0)
    (fun e he => by simp [Set.mem_singleton_iff.mp he])
  let P := K.starProjection.toLinearMap
  have hP : P.IsSymmetric := K.inner_starProjection_left_eq_right
  have p0 (v : V) (mem : v ∈ K) : P v = v := Submodule.starProjection_eq_self_iff.mpr mem
  have pperp (v : V) (orth : ∀ w ∈ K, ⟪v,w⟫ = 0) : P v = 0 := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
    simpa only [sub_zero] using orth
  have positive (v : V) : 0 ≤ ⟪P v,v⟫ := by
    have e := hP (P v) v
    rw [p0 (P v) (K.starProjection_apply_mem v),real_inner_self_eq_norm_sq] at e
    rw [e]; exact sq_nonneg _
  refine ⟨P,hP,K.norm_starProjection_apply_le,positive,?_,?_,?_⟩
  · intro v
    exact pperp _ (fun w hw => by rw [hs,horizontal w hw,inner_zero_right])
  · intro v
    exact pperp _ (fun w hw => by rw [ha,show A w = 0 from hw,inner_zero_right])
  intro t ht
  have sym := ha.add (hP.smul (c := t) rfl)
  let val (i : b.Index) := if b.value i = 0 then t else b.value i
  have eigen (i : b.Index) : (A+t • P) (b.vector i) = val i • b.vector i := by
    change A (b.vector i)+t • P (b.vector i) = _
    rw [b.eigen]
    by_cases hz : b.value i = 0
    · have mem : b.vector i ∈ K := by
        change A (b.vector i) = 0
        rw [b.eigen,hz,zero_smul]
      simp [val,hz,p0 _ mem]
    · have orth (w : V) (hw : w ∈ K) : ⟪b.vector i,w⟫ = 0 :=
        b.orthogonal_eigen ha (e := 0) (by simpa only [zero_smul] using (LinearMap.mem_ker.mp hw)) hz
      simp [val,hz,pperp _ orth]
  let shifted : Resolution (A+t • P) :=
    { Index := b.Index, basis := b.basis, vector := b.vector, value := val,
      included := b.included, eigen := eigen, finite := fun R => (b.finite (max R 0)).subset (by
        intro i hi
        change |val i| ≤ R at hi
        change |b.value i| ≤ max R 0
        by_cases hz : b.value i = 0
        · simpa only [hz,abs_zero] using le_max_right R 0
        · exact (by simpa [val,hz] using hi : |b.value i| ≤ R).trans (le_max_left ..)) }
  have gap : Gap (A+t • P) 0 := shifted.gap_of_value_ne sym (fun i => by
    change val i ≠ 0
    dsimp only [val]
    split_ifs with h <;> assumption)
  obtain ⟨d,hd,lower⟩ := shifted.gap_lower sym gap
  exact ⟨d,hd,fun v => by simpa only [zero_smul,sub_zero] using lower v⟩

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex
