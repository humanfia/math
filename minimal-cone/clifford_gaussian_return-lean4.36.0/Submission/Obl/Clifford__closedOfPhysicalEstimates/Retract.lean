import Submission.Obl.Clifford__closedOfPhysicalEstimates.Closure
import Submission.Obl.Clifford__closedOfPhysicalEstimates.ImplicitCap

/-! # Retracting onto a physical domain with a common Lipschitz bound -/
open Set Filter Metric
open scoped ContDiff Topology NNReal
open Submission.Lib.CliffordGraph
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
open Peak (triangle triangle_compact)
open Cap (radius arc)

theorem triangle_convex : Convex ℝ triangle := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ a*x.1+b*y.1 ∧ a*x.1+b*y.1 + (a*x.2 + b*y.2)^2 ≤ 1
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),?_⟩
  have hh : (a*x.2+b*y.2)^2 = a*x.2^2 + b*y.2^2 - a*b*(x.2-y.2)^2 := by
    linear_combination (a*x.2^2+b*y.2^2)*hab
  rw [hh]
  linarith only [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb,hab,
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2-y.2))]

theorem triangle_radius {z : Base} (hz : z ∈ triangle) : radius z ∈ unit :=
  ⟨add_nonneg hz.1 (sq_nonneg _),hz.2⟩

theorem domain_sub (g : Scalar) : domain g ⊆ triangle :=
  fun _ hz => ⟨(abs_nonneg _).trans hz.1,hz.2⟩

def clipped (p : Base) := max (-p.2) (min p.1 p.2)

theorem clipped_lip : LipschitzWith 1 clipped := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  apply le_trans (abs_max_sub_max_le_max _ _ _ _)
  exact max_le (by rw [neg_sub_neg,abs_sub_comm]; exact le_max_right _ _)
    (abs_min_sub_min_le_max _ _ _ _)

def clamp (c : Endpoints) (z : Base) := clipped (z.2,c (radius z))
def retract (c : Endpoints) (z : Base) := arc (radius z) (clamp c z)

variable {c : Endpoints} {g : Scalar} {L : ℝ≥0}

theorem retract_cont (h : Continuous c) : Continuous (retract c) := by
  have hr : Continuous radius := continuous_fst.add (continuous_snd.pow 2)
  have ht : Continuous (clamp c) := clipped_lip.continuous.comp
    (continuous_snd.prodMk (h.comp hr))
  exact (hr.sub (ht.pow 2)).prodMk ht

theorem clamp_le (c : Endpoints) (z : Base) (h : 0 ≤ c (radius z)) :
    |clamp c z| ≤ c (radius z) :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self h) (min_le_right _ _)⟩

theorem retract_id {z : Base} (hz : z ∈ region c) : retract c z = z := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz.2
  simp only [retract,clamp,clipped,min_eq_left h₂,max_eq_right h₁]
  simp [arc,radius]

theorem Frame.retract_mem (h : Frame g c L) {z : Base} (hz : z ∈ triangle) :
    retract c z ∈ domain g := by
  have hr := triangle_radius hz
  have he : radius (retract c z) = radius z := sub_add_cancel _ _
  rw [← h.exact_region]
  exact ⟨he.symm ▸ hr,by rw [he]; exact clamp_le c z (h.range _ hr).1⟩

theorem retract_lip (L : ℝ≥0) :
    ∃ N : ℝ≥0, ∀ {g : Scalar} {c : Endpoints}, Frame g c L →
      LipschitzOnWith N (retract c) triangle := by
  have hr : ContDiff ℝ 1 radius := contDiff_fst.add (contDiff_snd.pow 2)
  obtain ⟨B,hB⟩ := hr.contDiffOn.exists_lipschitzOnWith one_ne_zero triangle_convex triangle_compact
  obtain ⟨D,hD⟩ := toBase_smooth.contDiffOn.exists_lipschitzOnWith (by simp) rect_convex rect_compact
  refine ⟨D * max B (1 * max 1 (L*B)),?_⟩
  intro g c hc
  have hm : MapsTo radius triangle unit := fun _ => triangle_radius
  have ht := (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).lipschitzOnWith.prodMk
    (hc.lip.comp hB hm)
  have hv : LipschitzOnWith (1 * max 1 (L*B)) (clamp c) triangle :=
    clipped_lip.comp_lipschitzOnWith ht
  have hw : MapsTo (fun z => (radius z,clamp c z)) triangle rect := by
    intro z hz
    have hu := hc.range _ (triangle_radius hz)
    exact ⟨triangle_radius hz,abs_le.mp ((clamp_le _ _ hu.1).trans hu.2)⟩
  have hh := hD.comp (hB.prodMk hv) hw
  simpa only [Function.comp_def,toBase,retract] using! hh

theorem remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Base → Base} {M N : ℝ≥0} (hp : Continuous p) (hl : LipschitzOnWith N p triangle)
    {f : Base → E} (hf : ContDiff ℝ 1 f)
    (hd : LipschitzOnWith M (fderiv ℝ f ∘ p) triangle)
    {x y : Base} (hx : x ∈ triangle) (hy : y ∈ triangle) :
    ‖f (p y) - f (p x) - fderiv ℝ f (p x) (p y - p x)‖ ≤
      (M+1:ℝ)*N*‖y-x‖^2 := by
  by_cases he : y = x
  · simp [he]
  let T := fderiv ℝ f (p x)
  let F := fun z => f z - T z
  let R := ‖y - x‖₊
  have hr : 0 < ‖y-x‖ := norm_sub_pos_iff.mpr he
  let K := triangle ∩ closedBall x ‖y-x‖
  have hb (z : Base) (hz : z ∈ K) : ‖fderiv ℝ F (p z)‖₊ < (M+1)*R := by
    have h₁ := hd.norm_sub_le hz.1 hx
    have h₂ : ‖z-x‖ ≤ ‖y-x‖ := by simpa [mem_closedBall,dist_eq_norm] using hz.2
    rw [← NNReal.coe_lt_coe,coe_nnNorm,
      show fderiv ℝ F (p z) = _ from
        (((hf.differentiable one_ne_zero) _).hasFDerivAt.sub T.hasFDerivAt).fderiv]
    simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,R,coe_nnNorm]
    exact (h₁.trans (mul_le_mul_of_nonneg_left h₂ M.coe_nonneg)).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_one _) hr)
  have hc : Convex ℝ K := triangle_convex.inter (convex_closedBall x _)
  have hm := compose_bound hc hp (hl.mono inter_subset_left)
    (show ContDiff ℝ 1 F from hf.sub T.contDiff) hb
  have h₃ : x ∈ K := ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
  have h₄ : y ∈ K := ⟨hy,by rw [mem_closedBall,dist_eq_norm]⟩
  have ht := hm.norm_sub_le h₄ h₃
  simp only [Function.comp_apply,F,R,T,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,
    coe_nnNorm] at ht
  rw [map_sub,sub_sub_sub_comm]
  exact ht.trans_eq (by ring)

theorem retract_limit {C : ℕ → Endpoints} (h : Converging C c) {z : Base}
    (hz : z ∈ region c) :
    Tendsto (fun n => retract (C n) z) atTop (𝓝 z) := by
  have ht := h.point hz.1
  have he : Tendsto (fun n => clamp (C n) z) atTop (𝓝 (clamp c z)) :=
    (clipped_lip.continuous.tendsto (z.2,c (radius z))).comp
      (tendsto_const_nhds.prodMk_nhds ht)
  have hu : Tendsto (fun n => retract (C n) z) atTop (𝓝 (retract c z)) :=
    (tendsto_const_nhds.sub (he.pow 2)).prodMk_nhds he
  rwa [retract_id hz] at hu

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
