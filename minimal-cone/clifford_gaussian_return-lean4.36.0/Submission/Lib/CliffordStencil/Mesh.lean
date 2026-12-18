import Submission.Lib.CliffordStencil.Local

/-! # A finite set of interior nodes for all the sections -/

open Set Filter Metric
open CliffordGaussianReturn hiding disk
open Submission.Lib.CliffordProfile Submission.Lib.CliffordPolynomial
open Submission.Lib.CliffordJets Submission.Lib.CliffordCollocation
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

namespace Submission.Lib.CliffordStencil

abbrev Center := {x : X // dot x x < 1}

theorem net {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset Center, ∀ y ∈ disk, ∃ x ∈ S, dist y x.val < r := by
  let U (x : Center) := ball x.val r
  have covers : disk ⊆ ⋃ x, U x := by
    intro y hy
    have hc : Continuous (fun a : ℝ => a • y) := by fun_prop
    have h : ∀ᶠ a : ℝ in 𝓝 1, a • y ∈ ball y r := by
      apply (hc.tendsto 1).eventually
      simpa only [one_smul] using (show ∀ᶠ z in 𝓝 y, z ∈ ball y r from ball_mem_nhds y hr)
    obtain ⟨a, ha, h₀, h₁⟩ := (h.and (lt_mem_nhds zero_lt_one)).exists_lt
    have h₂ : dot (a • y) (a • y) < 1 := by
      rw [dot_left, dot_right, ← mul_assoc]
      have hpos : (0:ℝ) < a := h₁
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show dot y y ≤ 1 from hy)
        (mul_self_nonneg a)) ?_
      nlinarith
    refine mem_iUnion.mpr ⟨⟨a • y,h₂⟩, ?_⟩
    exact mem_ball.mpr ((dist_comm _ _).trans_lt (mem_ball.mp h₀))
  obtain ⟨S,hS⟩ := compact_disk.elim_finite_subcover U (fun _ => isOpen_ball) covers
  refine ⟨S, fun y hy => ?_⟩
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hS hy)
  exact ⟨x, hx, mem_ball.mp hxy⟩

/-- Only inequalities on the samples are used, with a common additive error. -/
def good (δ C ε l : ℝ) (P : X → ℝ) (x : X) : Prop :=
  let g := gx (lift P) (embed x)
  let slack := C * |P x| + ε
  δ ≤ dot g g + slack ∧
  δ * dot x x ≤ dot x x * dot g g - dot x g ^ 2 + slack ∧
  |equation l (lift P) (embed x)| ≤ slack

/-- Uniform linear rate. The same fraction of r works for all centers
(including rim centers), spacings, and polynomials, independently of degree. -/
theorem detects {δ C : ℝ} (hδ : 0 < δ) (hc : 0 ≤ C) (M : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x ∈ disk,
      let z := shrink r x
      let S := stencil z (a*r)
      (∀ u ∈ S, dot u u < 1 ∧ dist u z ≤ r/100) ∧
      ∀ P : X → ℝ, ContDiff ℝ ∞ P →
        (∀ y : X, dot y y ≤ 4 → ‖iteratedFDeriv ℝ 2 P y‖ ≤ M) →
        δ ≤ dot (gx (lift P) (embed z)) (gx (lift P) (embed z)) + C * |P z| →
        ∃ u ∈ S, a^2*r < |P u| := by
  classical
  obtain ⟨R,hR,hrd⟩ := direction_bound
  let B (a : ℝ) := 2*a + |M| * a * R^2 + a^2 * R
  let A (a : ℝ) := 5 * B a ^ 2 + C * a^2
  have ha : Continuous A := by unfold A B; fun_prop
  have ha' : A 0 < δ := by simpa [A, B] using hδ
  have hs : ∀ᶠ a : ℝ in 𝓝 0, a * R < 1/100 :=
    ((continuous_id'.mul continuous_const).tendsto (0 : ℝ)).eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨a,ha₀,hR',hA⟩ := (hs.and ((ha.tendsto 0).eventually (gt_mem_nhds ha'))).exists_gt
  refine ⟨a,ha₀,fun r hr hr' x hx => ?_⟩
  set z := shrink r x
  have hz : z ∈ disk := (shrink_inside hr hr' hx (u := z) (by rw [dist_self]; positivity)).le
  have hstep (i : Fin 5) : a*r * ‖stepDir z i‖ ≤ r/100 := by
    calc a*r * ‖stepDir z i‖
      _ ≤ a*r * R := by gcongr; exact (hrd z hz i).1
      _ = (a*R)*r := by ring
      _ ≤ (1/100)*r := by gcongr
      _ = r/100 := by ring
  refine ⟨fun u hu => ?_, fun P hp hb hq => ?_⟩
  · suffices h : dist u z ≤ r/100 from ⟨shrink_inside hr hr' hx h, h⟩
    rcases Finset.mem_insert.mp hu with rfl | hm
    · rw [dist_self]; positivity
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos ha₀ hr)]
    exact hstep i
  by_contra! hn
  have h₀ := hn z (mem_stencil _ _)
  have h₀' : |P z| ≤ a^2 := h₀.trans (mul_le_of_le_one_right (sq_nonneg _) hr')
  apply not_lt_of_ge hq
  refine lt_of_le_of_lt (add_le_add ?_ (mul_le_mul_of_nonneg_left h₀' hc)) (show A a < δ from hA)
  have hcomp (i : Fin 5) : |gx (lift P) (embed z) i| ≤ B a := by
    have h₁ := hn (z + (a*r) • stepDir z i) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hd := small_direction (M := M) (c := a) hp (mul_pos ha₀ hr)
      (v := stepDir z i) (x := z)
      (fun y hy => hb y ((shrink_inside hr hr' hx
        ((mem_closedBall.mp hy).trans (hstep i))).le.trans (by norm_num)))
      (by linarith only [h₀]) (by linarith only [h₁])
    rw [lift_component hp]
    apply (abs_add_le _ _).trans
    refine add_le_add (hd.trans ?_) ?_
    · have ht : a*r ≤ a := mul_le_of_le_one_right ha₀.le hr'
      have hv := (hrd z hz i).1
      gcongr
    rw [abs_mul]
    exact mul_le_mul h₀' (hrd z hz i).2 (abs_nonneg _) (sq_nonneg _)
  rw [dot_def]
  have hsum := Finset.sum_le_card_nsmul Finset.univ
    (fun i => gx (lift P) (embed z) i * gx (lift P) (embed z) i) (B a ^ 2)
    (fun i _ => by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcomp i) 2)
  simpa using hsum

/-- A finite test set chosen before the sections.  The slack in the
sample constraints can be any fixed multiple of the mesh size. -/
theorem linear_mesh {δ C K : ℝ} (hδ : 0 < δ) (hc : 0 ≤ C) (M : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → K*r ≤ δ/2 →
    ∃ S : Finset X, (∀ x ∈ S, dot x x < 1) ∧
    ∀ (l : ℝ) (P : X → ℝ), ContDiff ℝ ∞ P →
      (∀ y : X, dot y y ≤ 4 → ‖iteratedFDeriv ℝ 2 P y‖ ≤ M) →
      (∀ x ∈ S, good δ C (K*r) l P x) → ∀ y ∈ disk,
        ∃ u ∈ S, ‖u - y‖ ≤ r ∧ d*r < |P u| := by
  classical
  obtain ⟨a,ha,hdet⟩ := detects (half_pos hδ) hc M
  refine ⟨a^2, sq_pos_of_pos ha, fun r hr hr' hk => ?_⟩
  obtain ⟨T,hT⟩ := net (half_pos hr)
  have hd (x : Center) := hdet r hr hr' x.val x.property.le
  refine ⟨T.biUnion fun x => stencil (shrink r x.val) (a*r), ?_,
    fun l P hp hb hg y hy => ?_⟩
  · intro u hu
    obtain ⟨x,_,hu⟩ := Finset.mem_biUnion.mp hu
    exact ((hd x).1 u hu).1
  obtain ⟨x,hx,hxy⟩ := hT y hy
  let z := shrink r x.val
  have hm := (hg z (Finset.mem_biUnion.mpr ⟨x,hx,mem_stencil _ _⟩)).1
  obtain ⟨u,hu,hu'⟩ := (hd x).2 P hp hb (by linarith only [hm, hk])
  refine ⟨u, Finset.mem_biUnion.mpr ⟨x,hx,hu⟩, ?_, hu'⟩
  rw [← dist_eq_norm, dist_comm]
  have hu₁ : dist u z ≤ r/100 := ((hd x).1 u hu).2
  rw [dist_comm] at hu₁
  linarith [dist_triangle y x.val z, dist_triangle y z u,
    show dist x.val z ≤ r/4 from shrink_dist hr x.property.le]

end Submission.Lib.CliffordStencil
