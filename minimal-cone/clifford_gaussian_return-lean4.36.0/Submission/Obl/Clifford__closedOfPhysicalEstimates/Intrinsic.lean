import Submission.Obl.Clifford__closedOfPhysicalEstimates.Stability
import Submission.Obl.Clifford__closedOfPhysicalEstimates.Cap

/-! # Uniform margins from one-sided proximity of the physical jets

The derivative is only controlled at points of the moving domain. Along
a vertical segment the chord between the endpoint values stays in the
admissible range. A crossing argument uses the derivatives where the
function meets that chord. -/
open Set Filter Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordGraph
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Intrinsic

open Peak (triangle triangle_compact)
open Stability (side_margin)
variable {a g : Scalar} {η δ : ℝ}

abbrev Sample := Base × ℝ × (Base →L[ℝ] ℝ)
def sample (a : Scalar) (z : Base) : Sample := (z,a z,fderiv ℝ a z)

theorem sample_dist {z w : Base} (hz : ‖z-w‖ ≤ η)
    (h₀ : ‖iteratedFDeriv ℝ 0 g z - iteratedFDeriv ℝ 0 a w‖ ≤ η)
    (h₁ : ‖iteratedFDeriv ℝ 1 g z - iteratedFDeriv ℝ 1 a w‖ ≤ η) :
    dist (sample g z) (sample a w) ≤ η := by
  rw [dist_eq_norm,Prod.norm_def]
  refine max_le hz ?_
  change ‖(g z - a w, fderiv ℝ g z - fderiv ℝ a w)‖ ≤ η
  rw [Prod.norm_def]
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] at h₀
  simp only [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_zero_eq_comp,
    Function.comp_apply] at h₁
  rw [← dist_eq_norm,(continuousMultilinearCurryRightEquiv' ℝ 0 Base ℝ).symm.isometry.dist_eq,
    dist_eq_norm,← map_sub,LinearIsometryEquiv.norm_map] at h₁
  exact max_le h₀ h₁

theorem compact_domain (h : Shape a) : IsCompact (domain a) := by
  have he : domain a = triangle ∩ {z | |a z| ≤ z.1} := by
    ext z
    exact ⟨fun h => ⟨⟨(abs_nonneg _).trans h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [he]
  exact triangle_compact.inter_right (isClosed_le h.smooth.continuous.abs continuous_fst)

theorem persistent (h : Shape a) {u : Sample → ℝ} (hc : Continuous u)
    (hp : ∀ z ∈ domain a, 0 < u (sample a z)) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : Sample, ∀ z ∈ domain a, dist p (sample a z) ≤ r → r ≤ u p := by
  have hs : Continuous (sample a) :=
    continuous_id.prodMk (h.smooth.continuous.prodMk (h.smooth.continuous_fderiv (by simp)))
  have hn : ((0,0) : Base) ∈ domain a :=
    ⟨by simp [Stability.origin (a := a) ⟨h.smooth,h.odd⟩],by norm_num⟩
  obtain ⟨w,hw,hm⟩ := (compact_domain h).exists_isMinOn ⟨_,hn⟩ (hc.comp hs).continuousOn
  let m := u (sample a w)
  have hpos : 0 < m := hp _ hw
  have ho : IsOpen {p | m/2 < u p} := isOpen_lt continuous_const hc
  have hsub : sample a '' domain a ⊆ {p | m/2 < u p} := by
    rintro _ ⟨z,hz,rfl⟩
    exact lt_of_lt_of_le (half_lt_self hpos) (hm hz)
  obtain ⟨r,hr,hδ⟩ := ((compact_domain h).image hs).exists_cthickening_subset_open ho hsub
  refine ⟨min r (m/2),by positivity,fun p z hz hd => ?_⟩
  have hu : m/2 < u p := hδ (mem_cthickening_of_dist_le p (sample a z) _ _
    (mem_image_of_mem _ hz) (hd.trans (min_le_left _ _)))
  exact (min_le_right _ _).trans hu.le

def vertical (p : Sample) := p.2.2 (0,1)
def side (σ : ℝ) (p : Sample) :=
  |p.2.1 - σ*p.1.1| + |p.2.2 (-2*p.1.2,1) + 2*σ*p.1.2|

def margin (c : ℝ) (p : Sample) :=
  min (max p.1.1 (|c| - |vertical p - c|)) (min (side 1 p) (side (-1) p))

theorem margin_cont (c : ℝ) : Continuous (margin c) := by
  unfold margin vertical side
  fun_prop

theorem margin_pos (h : Shape a) (z : Base) (hz : z ∈ domain a) :
    0 < margin (fderiv ℝ a (0,0) (0,1)) (sample a z) := by
  have ht : z ∈ triangle := ⟨(abs_nonneg _).trans hz.1,hz.2⟩
  have hs (σ : ℝ) (hσ : |σ| = 1) : 0 < side σ (sample a z) := by
    obtain ⟨m,hm,hb⟩ := side_margin h σ hσ
    apply lt_of_lt_of_le hm
    simpa only [Stability.angle,side,sample,mul_right_comm (2:ℝ) z.2 σ,add_comm (2*σ*z.2)]
      using hb z ht
  refine lt_min ?_ (lt_min (hs 1 abs_one) (hs (-1) (by norm_num)))
  rcases ht.1.eq_or_lt with he|he
  · have hy : z.2 = 0 := by
      by_contra hy
      apply h.pole z.2 (by linarith [hz.2]) hy
      rw [he,show (z.1,z.2) = z from rfl]
      exact (abs_eq_zero.mp (le_antisymm (hz.1.trans_eq he.symm) (abs_nonneg _))).trans he
    rw [show z = (0,0) from Prod.ext he.symm hy]
    exact lt_max_of_lt_right (by simpa [sample,vertical] using abs_pos.mpr h.center)
  · exact lt_max_of_lt_left he

theorem chord_contact (h : SmoothOdd g) {z : Base} (hz : z ∈ domain g)
    {c r : ℝ} (hr : 0 < r) (hv : ∀ w ∈ domain g,
      r ≤ max w.1 (|c| - |vertical (sample g w) - c|)) :
    r * |z.2| ≤ z.1 := by
  by_contra! hbad
  have hy : |z.2| ≤ 1 := abs_le.mpr ⟨by nlinarith [hz.2,hz.1,abs_nonneg (g z)],
    by nlinarith [hz.2,hz.1,abs_nonneg (g z)]⟩
  have hq : z.1 < r := by nlinarith
  let x (t : ℝ) : Base := (z.1,t*z.2)
  let F (t : ℝ) := g (x t) - t*g z
  have hd (t : ℝ) : HasDerivAt F (vertical (sample g (x t)) * z.2 - g z) t := by
    have h₁ : HasDerivAt x (z.2 • ((0,1) : Base)) t := by
      simpa [x] using! (hasDerivAt_const t z.1).prodMk ((hasDerivAt_id' t).mul_const z.2)
    have h₂ := ((h.1.differentiable (by simp) (x t)).hasFDerivAt.comp_hasDerivAt t h₁).sub
      ((hasDerivAt_id' t).mul_const (g z))
    rw [map_smul,smul_eq_mul,mul_comm z.2,one_mul] at h₂
    exact h₂
  have h₀ : g (z.1,0) = 0 := by
    have he := h.2 (z.1,0)
    simp [turn] at he
    linarith
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let u := c*z.2
  refine Cap.crossing (a := 0) (b := 1) ((continuous_const (y := u)).mul hc) ?_ (by simp [F,x,h₀])
    (by simp [F,x]) zero_lt_one
  intro t ht he
  have hn : u ≠ 0 := by
    have hh := (le_max_iff.mp (hv z hz)).resolve_left hq.not_ge
    have hu : 0 < |u| := by
      rw [show u = c*z.2 from rfl,abs_mul]
      nlinarith [abs_nonneg (vertical (sample g z)-c),abs_nonneg z.2,
        hz.1,abs_nonneg (g z)]
    exact abs_pos.mp hu
  have he' : g (x t) = t*g z := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)
  have hm : x t ∈ domain g := by
    constructor
    · rw [he',abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hz.1
    · have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
      change z.1 + (t*z.2)^2 ≤ 1
      rw [mul_pow]
      nlinarith [sq_nonneg z.2,hz.2]
  have hh := (le_max_iff.mp (hv _ hm)).resolve_left hq.not_ge
  let v := vertical (sample g (x t))
  have hb : |v*z.2 - g z - u| < |u| := by
    rw [show u = c*z.2 from rfl,show v*z.2 - g z - c*z.2 = (v-c)*z.2-g z by ring,abs_mul]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul]
    change r ≤ |c| - |v - c| at hh
    nlinarith [hz.1,abs_nonneg z.2]
  change 0 < deriv (fun y => u * F y) t
  rw [((hd t).const_mul u).deriv]
  change 0 < u * (v*z.2 - g z)
  rcases hn.lt_or_gt with hn|hn
  · rw [abs_of_neg hn,abs_lt] at hb
    exact mul_pos_of_neg_of_neg hn (by linarith [hb.2])
  · rw [abs_of_pos hn,abs_lt] at hb
    exact mul_pos hn (by linarith [hb.1])

/-- A first jet above each actual point suffices. No control is needed in
the complement or in the opposite direction. -/
theorem stable (ha : Shape a) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : Scalar, SmoothOdd g →
      (∀ z ∈ domain g, ∃ w ∈ domain a, ‖z-w‖ ≤ r ∧
        ∀ j : ℕ, j ≤ 1 → ‖iteratedFDeriv ℝ j g z - iteratedFDeriv ℝ j a w‖ ≤ r) →
      ∀ z ∈ domain g, r * |z.2| ≤ z.1 ∧
        ∀ σ : ℝ, |σ| = 1 → r ≤ |g z - σ*z.1| + |fderiv ℝ g z (-2*z.2,1) + 2*σ*z.2| := by
  let c := fderiv ℝ a (0,0) (0,1)
  obtain ⟨r,hr,hm⟩ := persistent ha (margin_cont c) (margin_pos ha)
  refine ⟨r,hr,fun g hg h => ?_⟩
  have hh (z : Base) (hz : z ∈ domain g) : r ≤ margin c (sample g z) := by
    obtain ⟨w,hw,hd,hj⟩ := h _ hz
    exact hm _ w hw (sample_dist hd (hj 0 (by norm_num)) (hj 1 le_rfl))
  intro z hz
  refine ⟨chord_contact (c := c) hg hz hr (fun w hw => (le_min_iff.mp (hh w hw)).1),?_⟩
  have hs := le_min_iff.mp (le_min_iff.mp (hh z hz)).2
  intro σ hσ
  rcases le_total 0 σ with hp|hp
  · rw [abs_of_nonneg hp] at hσ
    rw [hσ]
    exact hs.1
  · rw [abs_of_nonpos hp] at hσ
    rw [neg_eq_iff_eq_neg.mp hσ]
    exact hs.2

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Intrinsic
