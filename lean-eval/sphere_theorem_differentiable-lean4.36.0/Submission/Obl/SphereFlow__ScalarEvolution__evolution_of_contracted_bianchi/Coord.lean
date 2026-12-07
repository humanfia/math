import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

/-!
# Coordinate formulas on an open set `J ×ˢ U`

The accepted coordinate formulas of `SphereFlow__ThreeD__positive_ricci_finite_lifetime` use
partial derivatives `pd s v` within a set `s ⊆ ℝ × E`. On an open product `J ×ˢ U` they are
ordinary derivatives; the spatial ones are derivatives of the time slices. Hence the curvature
formulas and the Laplacian built from space-time partial derivatives agree, at each point of
`J ×ˢ U`, with the same formulas built from derivatives of the time slice.
-/

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pd_of_isOpen {s : Set (ℝ × E)} (hs : IsOpen s) {p : ℝ × E} (hp : p ∈ s) (v : ℝ × E)
    (f : ℝ × E → ℝ) : pd s v f p = fderiv ℝ f p v := by
  simp only [pd, fderivWithin_of_isOpen hs hp]

theorem pd_space_open {J : Set ℝ} {U : Set E} (hJ : IsOpen J) (hU : IsOpen U) {f : ℝ × E → ℝ}
    {t : ℝ} {y : E} (ht : t ∈ J) (hy : y ∈ U) (hf : DifferentiableAt ℝ f (t, y)) (w : E) :
    pd (J ×ˢ U) ((0 : ℝ), w) f (t, y) = fderiv ℝ (fun y' => f (t, y')) y w := by
  rw [pd_of_isOpen (hJ.prod hU) ⟨ht, hy⟩]
  have hι : HasFDerivAt (fun y' : E => ((t, y') : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
    hasFDerivAt_prodMk_right t y
  have h2 : HasFDerivAt (fun y' => f (t, y'))
      ((fderiv ℝ f (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    hf.hasFDerivAt.comp y hι
  rw [h2.fderiv]
  rfl

theorem hasDerivAt_time_open {J : Set ℝ} {U : Set E} (hJ : IsOpen J) (hU : IsOpen U)
    {f : ℝ × E → ℝ} {t : ℝ} {y : E} (ht : t ∈ J) (hy : y ∈ U)
    (hf : DifferentiableAt ℝ f (t, y)) :
    HasDerivAt (fun t' => f (t', y)) (pd (J ×ˢ U) ((1 : ℝ), (0 : E)) f (t, y)) t := by
  rw [pd_of_isOpen (hJ.prod hU) ⟨ht, hy⟩]
  have hι : HasDerivAt (fun t' : ℝ => ((t', y) : ℝ × E)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  exact hf.hasFDerivAt.comp_hasDerivAt t hι

section Slice

variable {n : ℕ} {J : Set ℝ} {U : Set E} (hJ : IsOpen J) (hU : IsOpen U) (b : Fin n → E)
  {g : Fin n → Fin n → ℝ × E → ℝ} (hg : ∀ i j, ContDiffOn ℝ ∞ (g i j) (J ×ˢ U))
  {t : ℝ} (ht : t ∈ J)

include hJ hU hg ht

omit hg in
theorem pd_slice_open {f : ℝ × E → ℝ} (hf : ContDiffOn ℝ ∞ f (J ×ˢ U)) {y : E} (hy : y ∈ U)
    (w : E) :
    fderiv ℝ (fun y' => f (t, y')) y w = pd (J ×ˢ U) ((0 : ℝ), w) f (t, y) := by
  have hd : DifferentiableAt ℝ f (t, y) :=
    (hf.contDiffAt ((hJ.prod hU).mem_nhds ⟨ht, hy⟩)).differentiableAt (by simp)
  rw [pd_space_open hJ hU ht hy hd]

omit hg in
/-- Second spatial derivatives of a smooth function agree with those of its time slice. -/
theorem pd_pd_slice_open {f : ℝ × E → ℝ} (hf : ContDiffOn ℝ ∞ f (J ×ˢ U)) {y : E} (hy : y ∈ U)
    (v w : E) :
    fderiv ℝ (fun y' => fderiv ℝ (fun y'' => f (t, y'')) y' w) y v =
      pd (J ×ˢ U) ((0 : ℝ), v) (pd (J ×ˢ U) ((0 : ℝ), w) f) (t, y) := by
  have hs : UniqueDiffOn ℝ (J ×ˢ U) := (hJ.prod hU).uniqueDiffOn
  have h1 : (fun y' => fderiv ℝ (fun y'' => f (t, y'')) y' w) =ᶠ[𝓝 y]
      fun y' => pd (J ×ˢ U) ((0 : ℝ), w) f (t, y') := by
    filter_upwards [hU.mem_nhds hy] with y' hy'
    exact pd_slice_open hJ hU ht hf hy' w
  rw [h1.fderiv_eq]
  exact pd_slice_open hJ hU ht (pd_contDiffOn hs hf _) hy v

theorem chrisK_slice_open {y : E} (hy : y ∈ U) (i j k : Fin n) :
    chrisK (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y)) i j k y =
      chrisK (fun k => pd (J ×ˢ U) ((0 : ℝ), b k)) g i j k (t, y) := by
  simp only [chrisK, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    pd_slice_open hJ hU ht (hg _ _) hy]

omit ht in
theorem chrisK_contDiffOn_open (i j k : Fin n) :
    ContDiffOn ℝ ∞ (chrisK (fun k => pd (J ×ˢ U) ((0 : ℝ), b k)) g i j k) (J ×ˢ U) := by
  have hs : UniqueDiffOn ℝ (J ×ˢ U) := (hJ.prod hU).uniqueDiffOn
  unfold chrisK
  exact (((pd_contDiffOn hs (hg _ _) _).add (pd_contDiffOn hs (hg _ _) _)).sub
    (pd_contDiffOn hs (hg _ _) _)).const_smul (1 / 2 : ℝ)

theorem christ_slice_open {y : E} (hy : y ∈ U) (k i j : Fin n) :
    christ (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y))
        (invMat fun i j y => g i j (t, y)) k i j y =
      christ (fun k => pd (J ×ˢ U) ((0 : ℝ), b k)) g (invMat g) k i j (t, y) := by
  simp only [christ, Finset.sum_apply, Pi.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [chrisK_slice_open hJ hU b hg ht hy]
  rfl

theorem riemLow_slice_open {y : E} (hy : y ∈ U) (i j k l : Fin n) :
    riemLow (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y))
        (invMat fun i j y => g i j (t, y)) i j k l y =
      riemLow (fun k => pd (J ×ˢ U) ((0 : ℝ), b k)) g (invMat g) i j k l (t, y) := by
  have hK : ∀ a c e, ∀ y' ∈ U,
      chrisK (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y)) a c e y' =
        chrisK (fun k => pd (J ×ˢ U) ((0 : ℝ), b k)) g a c e (t, y') :=
    fun a c e y' hy' => chrisK_slice_open hJ hU b hg ht hy' a c e
  have hdK : ∀ m a c e,
      fderiv ℝ (chrisK (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y)) a c e) y
          (b m) =
        pd (J ×ˢ U) ((0 : ℝ), b m)
          (chrisK (fun k => pd (J ×ˢ U) ((0 : ℝ), b k)) g a c e) (t, y) := by
    intro m a c e
    rw [← pd_slice_open hJ hU ht (chrisK_contDiffOn_open hJ hU b hg a c e) hy]
    congr 1
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hU.mem_nhds hy] with y' hy'
    exact hK a c e y' hy'
  have hP : ∀ a c, invMat (fun i j y => g i j (t, y)) a c y = invMat g a c (t, y) :=
    fun _ _ => rfl
  simp only [riemLow, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, hdK,
    hK _ _ _ y hy, hP]

theorem ricci_slice_open {y : E} (hy : y ∈ U) (j k : Fin n) :
    ricci (fun k f y => fderiv ℝ f y (b k)) (fun i j y => g i j (t, y))
        (invMat fun i j y => g i j (t, y)) j k y =
      ricci (fun k => pd (J ×ˢ U) ((0 : ℝ), b k)) g (invMat g) j k (t, y) := by
  simp only [ricci, Finset.sum_apply, Pi.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [riemLow_slice_open hJ hU b hg ht hy]
  rfl

end Slice

end Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi
