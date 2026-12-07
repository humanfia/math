import Submission.Lib.TangentCircle

/-! # Continuous lifts of smooth circle cocycles -/

namespace Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces

open Set Filter Topology Submission.Lib.TangentCircle
open scoped Manifold ContDiff

theorem complex_sqrt_sq (z : ℂ) : z.sqrt ^ 2 = z :=
  Complex.cpow_nat_inv_pow z (by decide : 2 ≠ 0)

/-- The smooth branch through `a` of the square root near `a²`. -/
noncomputable def rootBranch (a z : ℂ) : ℂ := a * (z / a ^ 2).sqrt

theorem rootBranch_sq {a : ℂ} (ha : a ≠ 0) (z : ℂ) : rootBranch a z ^ 2 = z := by
  rw [rootBranch, mul_pow, complex_sqrt_sq]
  field_simp

theorem rootBranch_at_sq {a : ℂ} (ha : a ≠ 0) : rootBranch a (a ^ 2) = a := by
  simp [rootBranch, ha]

theorem contDiffAt_rootBranch {a : ℂ} (ha : a ≠ 0) : ContDiffAt ℝ ∞ (rootBranch a) (a ^ 2) := by
  have h : AnalyticAt ℂ Complex.sqrt 1 :=
    Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ Complex.one_mem_slitPlane
  have hs : ContDiffAt ℝ ∞ Complex.sqrt (a ^ 2 / a ^ 2) := by
    rw [div_self (pow_ne_zero _ ha)]
    exact (h.contDiffAt (n := ∞)).restrict_scalars ℝ
  have hd : ContDiffAt ℝ ∞ (fun z : ℂ => z / a ^ 2) (a ^ 2) := contDiffAt_id.div_const _
  exact contDiffAt_const.mul (hs.comp (f := fun z : ℂ => z / a ^ 2) _ hd)

variable {F K X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace X] [ChartedSpace K X] {J : ModelWithCorners ℝ F K}

/-- A continuous choice of a square root of a smooth nonvanishing function is smooth. -/
theorem contMDiffOn_of_sq {U : Set X} (hU : IsOpen U) {g h : X → ℂ}
    (hg : ContMDiffOn J 𝓘(ℝ, ℂ) ∞ g U) (hc : ContinuousOn h U)
    (hn : ∀ x ∈ U, h x ≠ 0) (hsq : ∀ x ∈ U, h x ^ 2 = g x) :
    ContMDiffOn J 𝓘(ℝ, ℂ) ∞ h U := by
  intro x hx
  have hN := hU.mem_nhds hx
  have hb := (contDiffAt_rootBranch (hn x hx)).contMDiffAt
  rw [hsq x hx] at hb
  have hs := hb.comp x (hg.contMDiffAt hN)
  have he : rootBranch (h x) (g x) = h x := by
    rw [← hsq x hx, rootBranch_at_sq (hn x hx)]
  have hne : h x + rootBranch (h x) (g x) ≠ 0 := by
    rw [he, ← two_mul]
    exact mul_ne_zero (by norm_num) (hn x hx)
  apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hN, ((hc.continuousAt hN).add hs.continuousAt).eventually_ne hne] with y hy hyne
  have hy' := (hsq y hy).trans (rootBranch_sq (hn x hx) (g y)).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy' with hyes | hno
  · exact hyes
  · exact False.elim (hyne (by change h y + rootBranch (h x) (g y) = 0; rw [hno, neg_add_cancel]))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- Compactness makes an arbitrary open refinement finite. Smoothness of its transition lifts
follows from the square identity, so continuity on pairwise intersections suffices. -/
theorem hasSquareRootOver_of_continuous [CompactSpace X] (c : CircleCocycle I M)
    {f : X → M} (hf : ContMDiff J I ∞ f) {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (r : ι → Fin c.size) (hr : ∀ i, MapsTo f (U i) (c.baseSet (r i)))
    (h : ι → ι → X → ℂ) (hc : ∀ i j, ContinuousOn (h i j) (U i ∩ U j))
    (hsq : ∀ i j, ∀ x ∈ U i ∩ U j, h i j x ^ 2 = c.change (r i) (r j) (f x))
    (hid : ∀ i, ∀ x ∈ U i, h i i x = 1)
    (hcomp : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, h j k x * h i j x = h i k x) :
    c.HasSquareRootOver J f := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr (hcover x))
  let atIndex (i : Fin t.card) : ι := (t.equivFin.symm i).1
  have hn (i j : ι) (x : X) (hx : x ∈ U i ∩ U j) : ‖h i j x‖ = 1 := by
    have he := c.norm_change (r i) (r j) (f x) ⟨hr i hx.1, hr j hx.2⟩
    rw [← hsq i j x hx, norm_pow] at he
    nlinarith [norm_nonneg (h i j x)]
  let d : CircleCocycle J X := {
    size := t.card
    baseSet i := U (atIndex i)
    isOpen_baseSet i := hU _
    cover x := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ x))
      obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
      exact ⟨t.equivFin ⟨i, hit⟩, by simpa [atIndex] using hxi⟩
    change i j := h (atIndex i) (atIndex j)
    smooth_change i j := by
      apply contMDiffOn_of_sq ((hU _).inter (hU _)) _ (hc _ _) _ (hsq _ _)
      · exact (c.smooth_change _ _).comp hf.contMDiffOn fun x hx => ⟨hr _ hx.1, hr _ hx.2⟩
      · intro x hx
        exact norm_pos_iff.mp (by rw [hn _ _ x hx]; norm_num)
    norm_change i j := hn _ _
    change_self i := hid _
    change_comp i j k := hcomp _ _ _ }
  exact ⟨d, r ∘ atIndex, fun i => hr _, fun i j => hsq _ _⟩

end Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces
