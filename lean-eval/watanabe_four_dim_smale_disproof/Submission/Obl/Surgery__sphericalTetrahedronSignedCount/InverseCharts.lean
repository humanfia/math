import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.PathTest

/-!
# All inverse branches around a finite regular fiber

Choose an inverse chart for each preimage and keep its determinant sign
fixed. Properness gives a common ball for which these charts exhaust the
inverse image, including the case of an empty fiber.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Set Filter Topology MeasureTheory Metric Function
open Submission.Lib.CubicalGraphStokes
open scoped ContDiff

noncomputable section

variable {n : ℕ}

/-- Charts for all roots, with a common target radius. -/
structure RegularCharts (D : Set (Coord n)) (f : Coord n → Coord n) (y : Coord n)
    (s : Finset (Coord n)) where
  patch : (i : s) → Set (Coord n)
  open_patch : ∀ i, IsOpen (patch i)
  in_domain : ∀ i, patch i ⊆ D
  injective_patch : ∀ i, InjOn f (patch i)
  sign_patch : ∀ i, ∀ x ∈ patch i, 0 < (fderiv ℝ f x).det ↔ 0 < (fderiv ℝ f i.val).det
  disjoint_patch : Pairwise (Disjoint on patch)
  radius : ℝ
  radius_pos : 0 < radius
  covers : D ∩ f ⁻¹' closedBall y radius ⊆ ⋃ i, patch i
  covers_target : ∀ i, closedBall y radius ⊆ f '' patch i

private theorem inverse_patch {D : Set (Coord n)} (hD : IsOpen D) {f : Coord n → Coord n}
    {s : Finset (Coord n)} (a : s) (ha : a.val ∈ D) (hf : ContDiffAt ℝ ∞ f a.val)
    (hreg : (fderiv ℝ f a.val).det ≠ 0) :
    ∃ U : Set (Coord n), IsOpen U ∧ a.val ∈ U ∧ U ⊆ D ∧ InjOn f U ∧ IsOpen (f '' U) ∧
      (∀ z ∈ U, 0 < (fderiv ℝ f z).det ↔ 0 < (fderiv ℝ f a.val).det) ∧
      ∀ z ∈ U, ∀ j : s, j ≠ a → dist z a.val < dist z j.val := by
  classical
  let L := fderiv ℝ f a.val
  have hk : L.toLinearMap.ker = ⊥ := not_ne_iff.mp (hreg ∘ LinearMap.det_eq_zero_iff_ker_ne_bot.mpr)
  let e := ContinuousLinearEquiv.ofBijective L hk (LinearMap.ker_eq_bot_iff_range_eq_top.mp hk)
  have hder : HasStrictFDerivAt f e.toContinuousLinearMap a.val :=
    hf.hasStrictFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt (by simp)
  let W := hder.toOpenPartialHomeomorph f
  have hw : a.val ∈ W.source := hder.mem_toOpenPartialHomeomorph_source
  have hdet : ContinuousAt (fun z ↦ (fderiv ℝ f z).det) a.val :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (hf.continuousAt_fderiv (by simp))
  have hsign : ∀ᶠ z in 𝓝 a.val, 0 < (fderiv ℝ f z).det ↔ 0 < (fderiv ℝ f a.val).det := by
    rcases lt_or_gt_of_ne hreg with h | h
    · filter_upwards [hdet.eventually_lt_const h] with z hz using iff_of_false (not_lt_of_ge hz.le) (not_lt_of_ge h.le)
    · filter_upwards [hdet.eventually_const_lt h] with z hz using iff_of_true hz h
  have hdists : ∀ᶠ z in 𝓝 a.val, ∀ j : s, j ≠ a → dist z a.val < dist z j.val := by
    apply eventually_all.mpr
    intro j
    by_cases h : j = a
    · exact .of_forall (by simp [h])
    · have hne : a.val ≠ j.val := fun he ↦ h (Subtype.ext he.symm)
      have ho : IsOpen {z : Coord n | dist z a.val < dist z j.val} :=
        isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
      have hn : ∀ᶠ z in 𝓝 a.val, dist z a.val < dist z j.val := ho.mem_nhds (by simpa using dist_pos.mpr hne)
      filter_upwards [hn] with z hz using fun _ ↦ hz
  have H : {z | z ∈ D ∧ z ∈ W.source ∧ (0 < (fderiv ℝ f z).det ↔ 0 < (fderiv ℝ f a.val).det) ∧
      ∀ j : s, j ≠ a → dist z a.val < dist z j.val} ∈ 𝓝 a.val := by
    filter_upwards [hD.mem_nhds ha,W.open_source.mem_nhds hw,hsign,hdists] with z hz hw' hs hd
    exact ⟨hz,hw',hs,hd⟩
  obtain ⟨U,hU,ho,haU⟩ := _root_.mem_nhds_iff.mp H
  have hW : U ⊆ W.source := fun z hz ↦ (hU hz).2.1
  exact ⟨U,ho,haU,fun z hz ↦ (hU hz).1,W.injOn.mono hW,W.isOpen_image_of_subset_source ho hW,
    fun z hz ↦ (hU hz).2.2.1, fun z hz ↦ (hU hz).2.2.2⟩

theorem exists_regularCharts {D T : Set (Coord n)} (hD : IsOpen D) (hT : IsOpen T)
    {f : Coord n → Coord n} (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x) (hproper : CompactOver D f T)
    {y : Coord n} (hy : y ∈ T) (s : Finset (Coord n))
    (hmem : ∀ x, x ∈ s ↔ x ∈ D ∧ f x = y) (hreg : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) :
    Nonempty (RegularCharts D f y s) := by
  classical
  have hm (a : s) := (hmem a.val).mp a.property
  choose U hU hroot hUD hInj hopen hsign hdist using
    fun a : s ↦ inverse_patch hD a (hm a).1 (hf _ (hm a).1) (hreg _ a.property)
  have hdis : Pairwise (Disjoint on U) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hx hy ↦ (hdist i _ hx j hij.symm).not_gt (hdist j _ hy i hij)
  obtain ⟨R,hR,hRT⟩ := nhds_basis_closedBall.mem_iff.mp (hT.mem_nhds hy)
  let B := closedBall y R
  let C := (D ∩ f ⁻¹' B) \ (⋃ i, U i)
  have hC : IsCompact C := (hproper (isCompact_closedBall y R) hRT).diff (isOpen_iUnion hU)
  have hclosed : IsClosed (f '' C) := (hC.image_of_continuousOn
    (fun x hx ↦ (hf _ hx.1.1).continuousAt.continuousWithinAt)).isClosed
  have hmiss : y ∉ f '' C := by
    rintro ⟨x,hx,he⟩
    let a : s := ⟨x,(hmem x).mpr ⟨hx.1.1,he⟩⟩
    exact hx.2 (mem_iUnion.mpr ⟨a,hroot a⟩)
  have htarget : (⋂ a, f '' U a) ∈ 𝓝 y := by
    apply (isOpen_iInter_of_finite hopen).mem_nhds
    exact mem_iInter.mpr fun a ↦ ⟨a.val,hroot a,(hm a).2⟩
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem (closedBall_mem_nhds y hR) (hclosed.isOpen_compl.mem_nhds hmiss)) htarget)
  refine ⟨⟨U,hU,hUD,hInj,hsign,hdis,r,hr,?_,?_⟩⟩
  · rintro x ⟨hx,hfx⟩
    by_contra hn
    exact (hsub hfx).1.2 ⟨x,⟨⟨hx,(hsub hfx).1.1⟩,hn⟩,rfl⟩
  · intro i _ hz
    exact mem_iInter.mp (hsub hz).2 i

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
