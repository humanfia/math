import Submission.Lib.CliffordSobolev.Projection

/-! # A sup estimate by rotational energies on a sphere

Adapted from: here:o021

Take an annular extension, apply the coordinate integral estimate,
and expand the mixed derivative recursively. At each step only one
more rotation is needed.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordSobolev.Angular
variable {ι : Type} [Fintype ι] [DecidableEq ι]


def word : List (ι × ι) → (E ι → ℝ) → E ι → ℝ
  | [], u => u
  | i :: I, u => rot i (word I u)

def energy (u : E ι → ℝ) := ∫ p in band ι, (u (proj p))^2

def Good (m : ℕ) (M : ℝ) (u : E ι → ℝ) :=
  smooth u ∧ ∀ I : List (ι × ι), I.length ≤ m → energy (word I u) ≤ M

variable {u c f g : E ι → ℝ} {n : ℕ} {A B M : ℝ}

omit [Fintype ι] in
theorem word_snoc (I : List (ι × ι)) (j : ι × ι) :
    word (I ++ [j]) u = word I (rot j u) := by
  induction I with
  | nil => rfl
  | cons i I ih => exact congrArg (rot i) ih

theorem Good.down (h : Good (n+1) M u) : Good n M u :=
  ⟨h.1, fun I hI => h.2 I (Nat.le_succ_of_le hI)⟩

theorem Good.rot (h : Good (n+1) M u) (j : ι × ι) : Good n M (rot j u) := by
  refine ⟨h.1.rot j, fun I hI => ?_⟩
  rw [← word_snoc]
  exact h.2 _ (by simpa using hI)

omit [DecidableEq ι] in
theorem Weight.support (hc : Weight c) : HasCompactSupport c :=
  HasCompactSupport.intro band_compact fun x hx => (hc.off x hx).eq_of_nhds

theorem mixed_add (L : List ι) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    mixed L (f + g) = mixed L f + mixed L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons i L ih =>
    have he : part i (f + g) = part i f + part i g := by
      funext x
      rw [part, fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
      rfl
    rw [mixed, he]
    exact ih (part_smooth hf i) (part_smooth hg i)

structure Est (L : List ι) (f : E ι → ℝ) (B : ℝ) : Prop where
  diff : ContDiff ℝ ∞ f
  support : HasCompactSupport f
  bound : (∫ p, |mixed L f p|) ≤ B

variable {L : List ι}

theorem Est.integrable (hf : Est L f A) : Integrable (mixed L f) :=
  (mixed_smooth hf.diff L).continuous.integrable_of_hasCompactSupport
    (mixed_support hf.support L)

theorem Est.add (hf : Est L f A) (hg : Est L g B) : Est L (f + g) (A + B) := by
  refine ⟨hf.diff.add hg.diff, hf.support.add hg.support, ?_⟩
  rw [mixed_add L hf.diff hg.diff]
  refine (integral_mono (hf.integrable.add hg.integrable).abs
    (hf.integrable.abs.add hg.integrable.abs) (fun x => abs_add_le _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hf.integrable.abs hg.integrable.abs]
  exact add_le_add hf.bound hg.bound

theorem Est.zero (L : List ι) : Est L 0 0 := by
  have he : mixed L 0 = 0 := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      have hz : part i 0 = 0 := by ext; simp [part]
      rw [mixed,hz,ih]
  exact ⟨contDiff_const,HasCompactSupport.zero,by simp [he]⟩

theorem Est.sum (s : Finset ι) (F : ι → E ι → ℝ) (B : ι → ℝ)
    (h : ∀ i, Est L (F i) (B i)) : Est L (∑ i ∈ s, F i) (∑ i ∈ s, B i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Est.zero L
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih


omit [DecidableEq ι] in
theorem smooth.projected (hu : smooth u) : ContinuousOn (u ∘ proj) (band ι) := by
  intro x hx
  have hpos := lt_of_lt_of_le zero_lt_one hx.1
  exact ((hu _ (proj_mem hpos)).continuousAt.comp (proj_smooth hpos).continuousAt).continuousWithinAt

theorem est_base (M : ℝ) (hc : Weight c) :
    ∃ B : ℝ, ∀ u : E ι → ℝ, Good 0 M u → Est [] (extend c u) B := by
  obtain ⟨B,hB⟩ := band_compact.bddAbove_image hc.diff.continuous.abs.continuousOn
  refine ⟨|B| * ((∫ _ in band ι, (1:ℝ)) + M), fun u hu => ?_⟩
  have h := hc.extend hu.1
  refine ⟨h.diff, h.support, ?_⟩
  rw [mixed, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := band ι)
    (fun x hx => by simp [(h.off x hx).eq_of_nhds])]
  have hi : IntegrableOn (fun _ : E ι => (1:ℝ)) (band ι) :=
    continuousOn_const.integrableOn_compact band_compact
  have hj : IntegrableOn (fun p => (u (proj p))^2) (band ι) :=
    (hu.1.projected.pow 2).integrableOn_compact band_compact
  have hk := (h.diff.continuous.abs.continuousOn.integrableOn_compact
    (μ := volume) band_compact)
  refine (integral_mono_ae hk ((hi.add hj).const_mul |B|) ?_).trans ?_
  · filter_upwards [ae_restrict_mem band_compact.measurableSet] with p hp
    simp only [extend, abs_mul, Pi.add_apply]
    apply mul_le_mul ((hB (mem_image_of_mem _ hp)).trans (le_abs_self B)) ?_
      (abs_nonneg _) (abs_nonneg _)
    nlinarith [sq_nonneg (|u (proj p)| - 1), sq_abs (u (proj p)), sq_nonneg (u (proj p))]
  · rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add hi hj]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hu.2 [] le_rfl)) (abs_nonneg _)

theorem mixed_bound (L : List ι) (M : ℝ) (hc : Weight c) :
    ∃ B : ℝ, ∀ u : E ι → ℝ, Good L.length M u → Est L (extend c u) B := by
  induction L generalizing c with
  | nil => exact est_base M hc
  | cons j L ih =>
    obtain ⟨A,hA⟩ := ih (hc.part j)
    choose B hB using fun i => ih (hc.coeff i)
    refine ⟨A + ∑ i, B i, fun u hu => ?_⟩
    have h := hc.extend hu.1
    refine ⟨h.diff, h.support, ?_⟩
    rw [mixed,part_extend hc hu.1]
    exact ((hA u hu.down).add (Est.sum _ _ B (fun i => hB i _ (hu.rot (i,j))))).bound


open Submission.Lib.CliffordProfile

def cutoff (x : E ι) := Real.smoothTransition (2 * (dot x x - 1)) *
  Real.smoothTransition (2 * (2 - dot x x))

omit [DecidableEq ι] in
theorem cutoff_weight : Weight (cutoff (ι := ι)) := by
  refine ⟨(Real.smoothTransition.contDiff.comp (contDiff_const.mul (dotCont.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub dotCont))), ?_⟩
  intro x hx
  change ¬ (1 ≤ dot x x ∧ dot x x ≤ 2) at hx
  by_cases h : dot x x < 1
  · filter_upwards [dotCont.continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy
    have hy' : dot y y < 1 := hy
    rw [cutoff,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]
    rfl
  have h' : 2 < dot x x := lt_of_not_ge (fun he => hx ⟨le_of_not_gt h,he⟩)
  filter_upwards [dotCont.continuous.continuousAt.eventually (lt_mem_nhds h')] with y hy
  have hy' : 2 < dot y y := hy
  rw [cutoff,Real.smoothTransition.zero_of_nonpos (x := 2 * (2 - dot y y)) (by linarith),mul_zero]
  rfl

omit [DecidableEq ι] in
theorem rescale {x : E ι} (hx : dot x x = 1) :
    extend cutoff u (Real.sqrt (3/2) • x) = u x := by
  have hd : dot (Real.sqrt (3/2) • x) (Real.sqrt (3/2) • x) = 3/2 := by
    rw [dot_left,dot_right,hx,mul_one,← sq,Real.sq_sqrt (by norm_num)]
  rw [extend,cutoff,proj,hd,inv_smul_smul₀ (by positivity),
    Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num),one_mul,one_mul]

/-- Uniform control on the sphere requires at most one rotation per
ambient coordinate in the annular integral estimates. -/
theorem sobolev (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℝ) :
    ∃ C : ℝ, ∀ u : E ι → ℝ, Good (Fintype.card ι) M u → ∀ p, dot p p = 1 → |u p| ≤ C := by
  obtain ⟨L,hL,h⟩ := grid_estimate ι
  obtain ⟨C,hC⟩ := mixed_bound L M cutoff_weight
  refine ⟨C, fun u hu p hp => ?_⟩
  have he := hC u (by rwa [hL])
  rw [← rescale (u := u) hp]
  exact (h _ he.diff he.support _).trans he.bound

end Submission.Lib.CliffordSobolev.Angular
