import Submission.Obl.k4_critical_derivative_evaluation_lists.GeoHorizontalJointSpacetimeCover

/- Pointwise variants of `original_group_scalar_support_cover` (GeoGroupScalarSupport)
   and `original_horizontal_group_spacetime_cover_of_joint_caps`
   (GeoHorizontalJointSpacetimeCover), adapted from this LOT tree, obligation o107,
   session x0353, commit 96bcaa7b51cc: the proofs are the same, and the cover
   is stated at every point of the given set instead of almost everywhere. -/

/-! Small scalar spacetime support of a group, at every point of the group. -/

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal Classical

theorem group_scalar_support_cover_pointwise
    {Y I : Type*} [DecidableEq I] (U : Set Y)
    (point : Y → Fin 3 → ℝ) (value : Y → ℝ) (label : Y → I)
    (A : I → Fin 4 → ℝ) (allowed : ℤ → Finset I) (p : Fin 3 → ℝ)
    (D a K B R : ℝ) (hD : 0 ≤ D) (ha : 0 < a) (ha1 : a ≤ 1)
    (hDa : D ≤ a) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hp₀ : |p 0| ≤ K) (hp₂ : |p 2| ≤ K)
    (hA : ∀ i, ∀ j : Fin 3, |A i j.succ| ≤ K)
    (hunit : ∀ y ∈ U, point y 0 ∈ Set.Icc (0 : ℝ) 1)
    (hvalue : ∀ y ∈ U, |value y| ≤ R)
    (hZ : ∀ y ∈ U, |point y 1 - referenceZ p (point y 0)| ≤ 2 * D)
    (hY : ∀ y ∈ U, |point y 2 - referenceY p (point y 0)| ≤ 3 * D)
    (hfit : ∀ y ∈ U, |value y - affineBaseEval (A (label y)) (point y)| ≤ K * a)
    (hallowed : ∀ j, ((allowed j).card : ℝ) ≤ B)
    (hcover : ∀ y ∈ U, label y ∈ allowed ⌊point y 0 / a⌋) :
    ∃ F : Finset (ℤ × ℤ), (F.card : ℝ) ≤ 98304 * K ^ 2 * B / a ∧
      ∀ y ∈ U, (⌊point y 0 / a⌋, ⌊value y / a⌋) ∈ F := by
  let joint : Y → ℤ × ℤ := fun y => (⌊point y 0 / a⌋, ⌊value y / a⌋)
  have hbounded : ∀ y : U, ∀ i : Fin 2, |(![point y 0, value y] : Fin 2 → ℝ) i| ≤ max 1 R := by
    intro y i
    fin_cases i
    · change |point y 0| ≤ max 1 R
      have ht := hunit y y.property
      exact (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩).trans (le_max_left _ _)
    · exact (hvalue y y.property).trans (le_max_right _ _)
  have hfinvec := Submission.Lib.K4ContinuousPlanks.finite_range_floor_code
    (fun y : U => ![point y 0, value y]) (max 1 R) hbounded ha
  have hfinite : (joint '' U).Finite := (hfinvec.image (fun q => (q 0, q 1))).subset (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(fun i => ⌊(![point y 0, value y] : Fin 2 → ℝ) i / a⌋), ⟨⟨y, hy⟩, rfl⟩, rfl⟩)
  -- one representative incidence for every occurring joint code
  let codes := hfinite.toFinset
  have hrep : ∀ q ∈ codes, ∃ y ∈ U, joint y = q := by
    intro q hq
    obtain ⟨y, hy, hq⟩ := hfinite.mem_toFinset.mp hq
    exact ⟨y, hy, hq⟩
  let rep : codes → Y := fun q => Classical.choose (hrep q.1 q.2)
  have hrepU (q : codes) : rep q ∈ U := (Classical.choose_spec (hrep q.1 q.2)).1
  have hrepJ (q : codes) : joint (rep q) = q.1 := (Classical.choose_spec (hrep q.1 q.2)).2
  refine ⟨codes, ?_, ?_⟩
  · have himage : codes = Finset.univ.image (fun q : codes => joint (rep q)) := by
      ext q
      constructor
      · intro hq
        exact Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_univ _, hrepJ ⟨q, hq⟩⟩
      · intro hq
        obtain ⟨q', -, hq'⟩ := Finset.mem_image.mp hq
        rw [← hq', hrepJ q']
        exact q'.2
    rw [himage]
    exact finite_group_scalar_support_count Finset.univ (fun q => point (rep q))
      (fun q => value (rep q)) (fun q => label (rep q)) A allowed p D a K B hD ha ha1
      hDa hK hB hp₀ hp₂ hA (fun q _ => hunit _ (hrepU q))
      (fun q _ => hZ _ (hrepU q)) (fun q _ => hY _ (hrepU q))
      (fun q _ => hfit _ (hrepU q)) hallowed (fun q _ => hcover _ (hrepU q))
  · intro y hy
    exact hfinite.mem_toFinset.mpr ⟨y, hy, rfl⟩

theorem horizontal_group_spacetime_cover_pointwise
    {Y I : Type*} [MeasurableSpace Y] [Fintype I] [DecidableEq I]
    (μ₀ : Measure Y) [IsFiniteMeasure μ₀]
    (U : Set Y)
    (point : Y → Fin 3 → ℝ) (value frozenValue : Y → ℝ) (label : Y → I)
    (hpointm : Measurable point) (hfrozenm : Measurable frozenValue)
    (witness : I → Set Y) (c : I → Fin 5 → ℝ) (A : I → Fin 4 → ℝ)
    (block : I → ℤ) (p : Fin 3 → ℝ) (h K D a d R δ C : ℝ)
    (hh : 0 < h) (hh1 : h ≤ 1) (hK : 3 ≤ K) (ha : 0 < a) (ha1 : a ≤ 1)
    (hah : a ≤ h) (hD : 0 ≤ D) (hDa : D ≤ a) (hDh : D ≤ h ^ 2)
    (hp₀ : |p 0| ≤ K) (hp₂ : |p 2| ≤ K)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hδh : δ ≤ h / 2) (hδh2 : δ ≤ h ^ 2)
    (hm : ∀ i, |((block i : ℝ) + 1 / 2) * h| ≤ 1)
    (hdisj : ∀ i j, i ≠ j → block i = block j → Disjoint (witness i) (witness j))
    (hmeas : ∀ i, MeasurableSet (witness i))
    (hfloor : ∀ i, ENNReal.ofReal (h ^ 4 * a ^ d / K) ≤ μ₀ (witness i))
    (hfrozen : ∀ i, ∀ y ∈ witness i, |frozenValue y| ≤ K)
    (hcap : ∀ (j : Fin 3 → ℤ) (n : ℤ),
      μ₀ {y | baseGridCode δ (point y) = j ∧ ⌊frozenValue y⌋ = n} ≤
        ENNReal.ofReal (C * δ ^ 3))
    (hpoint : ∀ i, ∀ y ∈ witness i,
      point y ∈ horizontalTrueBox (c i) (((block i : ℝ) + 1 / 2) * h) h K)
    (hc : ∀ i, |c i 1| ≤ K)
    (hcenter : ∀ i, |c i 3 + c i 0 + (((block i : ℝ) + 1 / 2) * h) * c i 1| ≤ K * h)
    (htilt : ∀ i, |c i 4 - (((block i : ℝ) + 1 / 2) * h)| ≤ K * h)
    (hA : ∀ i, ∀ j : Fin 3, |A i j.succ| ≤ K)
    (hunit : ∀ y ∈ U, point y 0 ∈ Set.Icc (0 : ℝ) 1)
    (hvalue : ∀ y ∈ U, |value y| ≤ R)
    (hZ : ∀ y ∈ U, |point y 1 - referenceZ p (point y 0)| ≤ 2 * D)
    (hY : ∀ y ∈ U, |point y 2 - referenceY p (point y 0)| ≤ 3 * D)
    (hcurrent : ∀ y ∈ U,
      point y ∈ horizontalTrueBox (c (label y)) (((block (label y) : ℝ) + 1 / 2) * h) h K)
    (hfit : ∀ y ∈ U, |value y - affineBaseEval (A (label y)) (point y)| ≤ K * a) :
    ∃ F : Finset (ℤ × ℤ), (F.card : ℝ) ≤ 2473901162496 * C * K ^ 7 / (a * a ^ d) ∧
      ∀ y ∈ U, (⌊point y 0 / a⌋, ⌊value y / a⌋) ∈ F := by
  have hK1 : 1 ≤ K := by linarith
  let allowed : ℤ → Finset I := fun n => Finset.univ.filter (fun i =>
    ∃ y ∈ U, label y = i ∧ ⌊point y 0 / a⌋ = n)
  have hallowed (n : ℤ) : ((allowed n).card : ℝ) ≤ 25165824 * C * K ^ 5 / a ^ d := by
    apply true_labels_contacting_fine_time_bin_of_joint_caps μ₀ point frozenValue hpointm
      hfrozenm (allowed n) witness c block p
      h K D a d δ C n hh hh1 hK1 ha hah hDh hp₀ hp₂ hδ hC hδh hδh2
    · exact fun i _ => hm i
    · exact fun i _ j _ hij hblock => hdisj i j hij hblock
    · exact fun i _ => hmeas i
    · exact fun i _ => hfloor i
    · exact fun i _ y hy => hfrozen i y hy
    · exact hcap
    · exact fun i _ y hy => hpoint i y hy
    · exact fun i _ => hc i
    · exact fun i _ => hcenter i
    · exact fun i _ => htilt i
    · intro i hi
      obtain ⟨y, hy, hlabel, htime⟩ := (Finset.mem_filter.mp hi).2
      refine ⟨point y, ?_, ?_, ?_, htime⟩
      · simpa only [hlabel] using hcurrent y hy
      · exact (hZ y hy).trans (by nlinarith only [hD, mul_nonneg (sub_nonneg.mpr hK) hD])
      · exact (hY y hy).trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hK) hD])
  obtain ⟨F, hF, hsupport⟩ := group_scalar_support_cover_pointwise U point value label
    A allowed p D a K (25165824 * C * K ^ 5 / a ^ d) R hD ha ha1 hDa hK1
    (by positivity) hp₀ hp₂ hA hunit hvalue hZ hY hfit hallowed (by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, rfl, rfl⟩)
  refine ⟨F, hF.trans_eq ?_, hsupport⟩
  ring

end

end Submission.Obl.k4_critical_derivative_evaluation_lists
