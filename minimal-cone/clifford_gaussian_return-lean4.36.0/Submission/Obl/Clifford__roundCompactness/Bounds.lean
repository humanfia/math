import Mathlib
import Submission.Lib.CliffordRound
import Submission.Lib.CliffordRotations.RotationLinear
import Submission.Lib.CliffordElliptic.Jets
import Submission.Lib.CliffordJets
import Submission.Obl.Clifford__polynomialCompactness.Compactness

/-! Common angular energies give uniform bounds on all derivatives of
the weighted extension. -/

open Set Filter CliffordGaussianReturn
open Submission.Lib.CliffordRound Submission.Lib.CliffordSobolev
open Submission.Lib.CliffordElliptic (UJ J)
open scoped Topology ContDiff
noncomputable section

namespace Submission.Obl.Clifford__roundCompactness

open Submission.Lib.CliffordRotations

section Uniform
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set V} {d : ℕ}

theorem ujAdd {f g : ℕ → V → W} (hf : UJ K d f) (hg : UJ K d g) :
    UJ K d (f + g) :=
  (hf.pair hg).linear (ContinuousLinearMap.fst ℝ W W + ContinuousLinearMap.snd ℝ W W)

theorem ujSum {ι : Type} {f : ι → ℕ → V → W} (s : Finset ι)
    (hf : ∀ i, UJ K d (f i)) :
    UJ K d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact UJ.param K d (p := fun _ : ℕ => (0 : W)) (isCompact_singleton) (fun _ => rfl)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ujAdd (hf i) ih

theorem ujNext {f : ℕ → V → W} (hf : UJ K 0 f)
    (hd : UJ K d (fun i => fderiv ℝ (f i))) : UJ K (d+1) f := by
  refine ⟨hf.sm, ?_⟩
  rintro (_|j) hj
  · exact hf.bd 0 le_rfl
  · obtain ⟨C,hC,h⟩ := hd.bd j (Nat.le_of_succ_le_succ hj)
    exact ⟨C,hC,fun i x hx => by rw [← norm_iteratedFDeriv_fderiv]; exact h i x hx⟩

end Uniform

variable {k : ℕ} {u : ℕ → Fn k} {M : ℕ → ℝ} {K : Set (Pt k)}

theorem ujFDeriv {n : ℕ} (hp : ∀ j : Index k, UJ K n (fun i => Angular.part j (u i))) :
    UJ K n (fun i => fderiv ℝ (u i)) := by
  let L : Index k → ℝ →L[ℝ] Pt k →L[ℝ] ℝ :=
    fun j => ContinuousLinearMap.smulRightL ℝ (Pt k) ℝ (ContinuousLinearMap.proj j)
  let f (j : Index k) (i : ℕ) (p : Pt k) := L j (Angular.part j (u i) p)
  have he : (fun i => fderiv ℝ (u i)) = ∑ j, f j := by
    ext i p y
    have hy : ∑ j, y j • Angular.basisDir j = y := by
      ext l
      simp [Angular.basisDir, axis, Pi.single_apply]
    simp only [Finset.sum_apply, sum_apply]
    exact (congrArg (fderiv ℝ (u i) p) hy.symm).trans (by rw [map_sum]; simp only [map_smul]; rfl)
  rw [he]
  exact ujSum _ (fun j => (hp j).linear (L j))

/-- Allow an arbitrary weight and an arbitrary suffix of rotations, so
differentiating the extension stays in the same family. -/
theorem extensionBounds (hk : IsCompact K) (hs : ∀ i, Smooth (u i))
    (he : ∀ i, Energy M (u i)) (n : ℕ) {c : Fn k} (hc : Angular.Weight c)
    (I : List (Spin k)) : UJ K n (fun i => Angular.extend c (word I (u i))) := by
  have h0 {w : Fn k} (hw' : Angular.Weight w) (L : List (Spin k)) :
      UJ K 0 (fun i => Angular.extend w (word L (u i))) := by
    have hw i : Angular.smooth (word L (u i)) := smooth_word (hs i) L
    obtain ⟨C,hC⟩ := within_low (f := u) hs (within_energy he (L.length + (k+4))) L le_rfl
    obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hw'.diff.continuous.continuousOn
    refine ⟨fun i _ _ => (hw'.extend (hw i)).diff.contDiffAt, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    refine ⟨|D| * |C|,by positivity,fun i p hp => ?_⟩
    simp only [norm_iteratedFDeriv_zero,Pi.one_apply,mul_one]
    by_cases h : p ∈ Angular.band (Index k)
    · rw [Angular.extend,norm_mul]
      exact mul_le_mul ((hD p hp).trans (le_abs_self _))
        ((hC i _ (Angular.proj_mem (zero_lt_one.trans_le h.1))).trans (le_abs_self _))
        (norm_nonneg _) (abs_nonneg _)
    · rw [((hw'.extend (hw i)).off p h).eq_of_nhds,Pi.zero_apply,norm_zero]
      positivity
  induction n generalizing I c with
  | zero => exact h0 hc I
  | succ n ih =>
    refine ujNext (h0 hc I) (ujFDeriv fun j => ?_)
    have ha := ih (hc.part j) I
    have hb (l : Index k) := ih (hc.coeff l) ((l,j) :: I)
    apply (ujAdd ha (ujSum Finset.univ hb)).congr
    intro i x _
    apply EventuallyEq.of_eq
    rw [Pi.add_apply, Finset.sum_apply]
    exact Angular.part_extend hc (smooth_word (hs i) I) j

end Submission.Obl.Clifford__roundCompactness
