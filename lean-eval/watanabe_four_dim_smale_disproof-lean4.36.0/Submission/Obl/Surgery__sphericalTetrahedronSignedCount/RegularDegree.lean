import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.InverseCharts

/-!
# The signed count at regular values

On each of the finitely many inverse charts the oriented change of
variables contributes one signed copy of the test mass. Transporting a
common test bump therefore identifies the integer counts at regular
values joined through the good target region.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Set Filter Topology MeasureTheory Metric Function
open Submission.Lib.CubicalGraphStokes
open scoped ContDiff

noncomputable section

def fiberSum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → X) (s : Finset X) : ℤ :=
  ∑ x ∈ s, if 0 < (fderiv ℝ f x).det then 1 else -1

variable {n : ℕ}

theorem testIntegral_of_regularCharts {D : Set (Coord n)} (hD : IsOpen D)
    {f : Coord n → Coord n} (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x)
    {y : Coord n} {s : Finset (Coord n)} (C : RegularCharts D f y s)
    {b : Coord n → ℝ} (hb : Integrable b) (hbs : support b ⊆ closedBall 0 C.radius) :
    testIntegral D f b y = (fiberSum f s : ℝ) * ∫ x, b x := by
  classical
  let J (x : Coord n) := (fderiv ℝ f x).det
  let V (x : Coord n) := b (x-y)
  let F (x : Coord n) := V (f x) * J x
  let sig (i : s) : ℝ := if 0 < J i.val then 1 else -1
  have hVin : Integrable V := (measurePreserving_sub_right volume y).integrable_comp_of_integrable hb
  have hsup {u : Coord n} (hu : V u ≠ 0) : u ∈ closedBall y C.radius := by
    simpa [dist_eq_norm] using (hbs hu : u-y ∈ closedBall 0 C.radius)
  have hDF (i : s) (x : Coord n) (hx : x ∈ C.patch i) :
      HasFDerivWithinAt f (fderiv ℝ f x) (C.patch i) x :=
    ((hf _ (C.in_domain i hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have he (i : s) (x : Coord n) (hx : x ∈ C.patch i) :
      F x = sig i * (|J x| • V (f x)) := by
    have hs : 0 < J x ↔ 0 < J i.val := C.sign_patch i x hx
    by_cases h : 0 < J i.val
    · simp [F,sig,h,abs_of_pos (hs.mpr h),mul_comm]
    · simp [F,sig,h,abs_of_nonpos (le_of_not_gt (h ∘ hs.mp)),mul_comm]
  have hInt (i : s) : IntegrableOn F (C.patch i) := by
    have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (C.open_patch i).measurableSet (hDF i) (C.injective_patch i) V).mp hVin.integrableOn
    exact (hI.const_mul (sig i)).congr (ae_restrict_of_forall_mem
      (C.open_patch i).measurableSet fun x hx ↦ (he i x hx).symm)
  have hpatch (i : s) : (∫ x in C.patch i, F x) = sig i * ∫ x, b x := by
    rw [setIntegral_congr_fun (C.open_patch i).measurableSet (he i), integral_const_mul]
    have hI := integral_image_eq_integral_abs_det_fderiv_smul volume (C.open_patch i).measurableSet
      (hDF i) (C.injective_patch i) V
    change (∫ x in f '' C.patch i, V x) = ∫ x in C.patch i, |J x| • V (f x) at hI
    rw [← hI, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦
      not_ne_iff.mp (fun h ↦ hx (C.covers_target i (hsup h))))]
    exact congrArg (sig i * ·) (integral_sub_right_eq_self b y)
  have hunion : (∫ x in D, F x) = ∫ x in ⋃ i, C.patch i, F x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet (iUnion_subset C.in_domain)
      (fun x hx ↦ by
        have hz : V (f x) = 0 := not_ne_iff.mp fun h ↦ hx.2 (C.covers ⟨hx.1,hsup h⟩)
        simp [F,hz])
  have hsum := integral_biUnion_finset (μ := volume) (Finset.univ : Finset s)
    (fun i _ ↦ (C.open_patch i).measurableSet) (fun i _ j _ hij ↦ C.disjoint_patch hij)
    (fun i _ ↦ hInt i)
  simp only [Finset.mem_univ,iUnion_true,hpatch,← Finset.sum_mul] at hsum
  change (∫ x in D, F x) = _
  rw [hunion,hsum]
  congr 1
  simp only [fiberSum,Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_neg,sig,J]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach s (fun x ↦ if 0 < (fderiv ℝ f x).det then (1 : ℝ) else -1)

/-- Equality of oriented finite fiber counts along a path in the good
target region, even if there are critical values on the path. -/
theorem fiberSum_eq_of_joined {D T : Set (Coord n)} (hD : IsOpen D) (hT : IsOpen T)
    {f : Coord n → Coord n} (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x) (hproper : CompactOver D f T)
    {y₁ y₂ : Coord n} (hj : JoinedIn T y₁ y₂)
    {s₁ s₂ : Finset (Coord n)} (hm₁ : ∀ x, x ∈ s₁ ↔ x ∈ D ∧ f x = y₁)
    (hr₁ : ∀ x ∈ s₁, (fderiv ℝ f x).det ≠ 0)
    (hm₂ : ∀ x, x ∈ s₂ ↔ x ∈ D ∧ f x = y₂)
    (hr₂ : ∀ x ∈ s₂, (fderiv ℝ f x).det ≠ 0) : fiberSum f s₁ = fiberSum f s₂ := by
  obtain ⟨C₁⟩ := exists_regularCharts hD hT hf hproper hj.source_mem _ hm₁ hr₁
  obtain ⟨C₂⟩ := exists_regularCharts hD hT hf hproper hj.target_mem _ hm₂ hr₂
  obtain ⟨r,hr,hmove⟩ := testIntegral_joined hD hT hf hproper hj
  let ρ := min r (min C₁.radius C₂.radius)
  have hρ : 0 < ρ := lt_min hr (lt_min C₁.radius_pos C₂.radius_pos)
  let b : ContDiffBump (0 : Coord n) := ⟨ρ/2,ρ,half_pos hρ,half_lt_self hρ⟩
  have hs : support (b.normed volume) ⊆ closedBall 0 ρ := by
    rw [b.support_normed_eq]
    exact ball_subset_closedBall
  have he := hmove (b.normed volume) b.contDiff_normed (hs.trans (closedBall_subset_closedBall (min_le_left ..)))
  have h₁ : ρ ≤ C₁.radius := (min_le_right ..).trans (min_le_left ..)
  have h₂ : ρ ≤ C₂.radius := (min_le_right ..).trans (min_le_right ..)
  rw [testIntegral_of_regularCharts hD hf C₁ b.integrable_normed (hs.trans (closedBall_subset_closedBall h₁)),
    testIntegral_of_regularCharts hD hf C₂ b.integrable_normed (hs.trans (closedBall_subset_closedBall h₂)),
    b.integral_normed, mul_one, mul_one] at he
  exact_mod_cast he

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
