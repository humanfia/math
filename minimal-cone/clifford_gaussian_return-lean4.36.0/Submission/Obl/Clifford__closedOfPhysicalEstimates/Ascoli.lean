import Submission.Obl.Clifford__closedOfPhysicalEstimates.Endpoints
import Submission.Obl.Clifford__collocationCompactness.Upgrade

/-! # Low-order compactness in moving graph coordinates -/
open Set Filter Metric
open scoped ContDiff Topology NNReal
open Submission.Lib.CliffordGraph
open Submission.Obl.Clifford__collocationCompactness (compactLipschitz)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch

/-- On a convex source, control of the differential along the image
of a Lipschitz map suffices. The image need not be convex. -/
theorem compose_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set Base} (hK : Convex ℝ K)
    {p : Base → Base} {L M : ℝ≥0} (hp : Continuous p) (hl : LipschitzOnWith L p K)
    {f : Base → E} (hf : ContDiff ℝ 1 f) (hb : ∀ x ∈ K, ‖fderiv ℝ f (p x)‖₊ < M) :
    LipschitzOnWith (M*L) (f ∘ p) K := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy x hx
  let r (t : ℝ) := x + t • (y-x)
  let q := p ∘ r
  have hq : Continuous q := hp.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : r t ∈ K := hK.add_smul_sub_mem hx hy ht
  let D : ℝ := ↑M * ↑L * ‖y-x‖
  let S := {t : ℝ | dist (f (q t)) (f (p x)) ≤ D*t}
  have hc : IsClosed (S ∩ Icc 0 1) :=
    (isClosed_le ((hf.continuous.comp hq).dist continuous_const)
      (continuous_const.mul continuous_id)).inter isClosed_Icc
  have h₀ : 0 ∈ S := by simp [S,q,r]
  have ha : Icc (0:ℝ) 1 ⊆ S := by
    apply hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h₀
    intro t ht hs
    have ht' := hs (right_mem_Icc.mpr ht.1)
    have hrt := hm t ⟨ht.1,ht.2.le⟩
    obtain ⟨U,hU,hf'⟩ := (hf.contDiffAt (x := q t)).exists_lipschitzOnWith_of_nnNorm_lt
      M (hb _ hrt)
    filter_upwards [Ioo_mem_nhdsGT ht.2,mem_nhdsWithin_of_mem_nhds
        (hq.continuousAt hU)] with u hu hu'
    have hru := hm u ⟨ht.1.trans hu.1.le,hu.2.le⟩
    have hd : dist (r u) (r t) = (u-t)*‖y-x‖ := by
      rw [dist_eq_norm,show r u - r t = (u-t) • (y-x) by
        dsimp only [r]; rw [add_sub_add_left_eq_sub,sub_smul],norm_smul,Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hu.1)]
    have hfu := lipschitzOnWith_iff_dist_le_mul.mp hf' _ hu' _ (mem_of_mem_nhds hU)
    have hpu := lipschitzOnWith_iff_dist_le_mul.mp hl _ hru _ hrt
    rw [hd] at hpu
    change dist (f (q u)) (f (p x)) ≤ D*u
    refine le_trans (dist_triangle _ (f (q t)) _) ?_
    refine le_trans (add_le_add (hfu.trans
      (mul_le_mul_of_nonneg_left hpu M.coe_nonneg)) ht') ?_
    dsimp [D]
    apply le_of_eq
    ring
  have hh : dist (f (q 1)) (f (p x)) ≤ D*1 := ha (right_mem_Icc.mpr zero_le_one)
  simpa [q,r,D,dist_eq_norm] using hh

def rect : Set Base := Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
def coord (c : Endpoints) (w : Base) := Cap.arc w.1 (w.2 * c w.1)

theorem rect_compact : IsCompact rect := isCompact_Icc.prod isCompact_Icc
theorem rect_convex : Convex ℝ rect := (convex_Icc _ _).prod (convex_Icc _ _)

theorem coord_cont {c : Endpoints} (hc : Continuous c) : Continuous (coord c) := by
  have hu := continuous_snd (X := ℝ) (Y := ℝ)
  have ht := hu.mul (hc.comp continuous_fst)
  exact (continuous_fst.sub (ht.pow 2)).prodMk ht

theorem coord_lip (L : ℝ≥0) :
    ∃ B : ℝ≥0, ∀ c : Endpoints, LipschitzOnWith L c (Icc 0 1) →
      (∀ r ∈ Icc (0:ℝ) 1, c r ∈ Icc (0:ℝ) 1) → LipschitzOnWith B (coord c) rect := by
  let Q : Base × ℝ → Base := fun p => Cap.arc p.1.1 (p.1.2 * p.2)
  have hQ : ContDiff ℝ 1 Q := by unfold Q Cap.arc; fun_prop
  obtain ⟨C,hC⟩ := hQ.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (rect_convex.prod (convex_Icc 0 1)) (rect_compact.prod isCompact_Icc)
  refine ⟨C * max 1 (L*1),fun c hl hc => ?_⟩
  have hm : MapsTo (@Prod.fst ℝ ℝ) rect (Icc (0:ℝ) 1) := fun _ h => h.1
  have hi : LipschitzOnWith 1 (fun x : Base => x) rect := LipschitzWith.id.lipschitzOnWith
  have hc' : LipschitzOnWith (L*1) (c ∘ Prod.fst) rect := hl.comp LipschitzWith.prod_fst.lipschitzOnWith hm
  have ht := hi.prodMk hc'
  have hu : MapsTo (fun z : Base => (z,c z.1)) rect (rect ×ˢ Icc (0:ℝ) 1) := fun z h => ⟨h,hc _ h.1⟩
  have hv := hC.comp ht hu
  simpa only [coord,Function.comp_def,Q] using! hv

theorem coord_range {c : Endpoints} (hc : ∀ r ∈ Icc (0:ℝ) 1, 0 ≤ c r) :
    coord c '' rect = region c := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hr : Cap.radius (coord c w) = w.1 := sub_add_cancel _ _
    refine ⟨hr.symm ▸ hw.1,?_⟩
    rw [hr]
    change |w.2 * c w.1| ≤ c w.1
    rw [abs_mul,abs_of_nonneg (hc _ hw.1)]
    exact mul_le_of_le_one_left (hc _ hw.1) (abs_le.mpr hw.2)
  · rintro ⟨hr,hy⟩
    let r := Cap.radius z
    obtain ⟨y,hy',he⟩ : ∃ y ∈ Icc (-1:ℝ) 1, y*c r = z.2 := by
      rcases (hc r hr).eq_or_lt with h|h
      · change |z.2| ≤ c r at hy
        rw [← h,abs_nonpos_iff] at hy
        exact ⟨0,⟨by norm_num,zero_le_one⟩,by rw [zero_mul,hy]⟩
      refine ⟨z.2/c r,abs_le.mp ?_,div_mul_cancel₀ _ h.ne'⟩
      rw [abs_div,abs_of_pos h,div_le_one h]
      exact hy
    refine ⟨(r,y),⟨hr,hy'⟩,?_⟩
    simp only [coord,Cap.arc,he]; simp [r,Cap.radius]

abbrev Jets (m : ℕ) := ∀ j : Fin (m+1), Base [×j.val]→L[ℝ] ℝ
def pullJets (m : ℕ) (g : Scalar) (c : Endpoints) (w : Base) : Jets m :=
  fun j => iteratedFDeriv ℝ j.val g (coord c w)
def record (m : ℕ) (g : Scalar) (c : Endpoints) (w : Base) : ℝ × Jets m :=
  (c w.1, pullJets m g c w)

structure Frame (g : Scalar) (c : Endpoints) (L : ℝ≥0) : Prop where
  smooth : ContDiff ℝ ∞ g
  cont : Continuous c
  lip : LipschitzOnWith L c (Icc 0 1)
  range : ∀ r ∈ Icc (0:ℝ) 1, c r ∈ Icc (0:ℝ) 1
  exact_region : region c = domain g

def Bounded (m : ℕ) (g : Scalar) (B : ℝ) :=
  ∀ z ∈ domain g, ∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j g z‖ ≤ B

variable {L : ℝ≥0} {m : ℕ} {c : Endpoints} {g : Scalar} {B : ℝ}

theorem Frame.maps (h : Frame g c L) : MapsTo (coord c) rect (domain g) := by
  rw [← h.exact_region,← coord_range (c := c) (fun r hr => (h.range r hr).1)]
  exact mapsTo_image _ _

theorem Frame.lip_record {N : ℝ≥0} (h : Frame g c L) (hl : LipschitzOnWith N (coord c) rect)
    (hb : Bounded (m+1) g B) :
    LipschitzOnWith (max (L*1) ((B.toNNReal+1)*N)) (record m g c) rect := by
  have ht : LipschitzOnWith (L*1) (c ∘ Prod.fst) rect :=
    h.lip.comp LipschitzWith.prod_fst.lipschitzOnWith (fun _ h => h.1)
  have hd (j : Fin (m+1)) : LipschitzOnWith ((B.toNNReal+1)*N)
      ((iteratedFDeriv ℝ j.val g) ∘ coord c) rect := by
    apply compose_bound rect_convex (coord_cont h.cont) hl
      (h.smooth.iteratedFDeriv_right (by simp))
    intro x hx
    apply lt_of_le_of_lt _ (lt_add_one _)
    rw [← NNReal.coe_le_coe,coe_nnNorm,norm_fderiv_iteratedFDeriv]
    exact (hb _ (h.maps hx) (j.val+1) j.isLt).trans (Real.le_coe_toNNReal _)
  have hj : LipschitzOnWith ((B.toNNReal+1)*N) (pullJets m g c) rect := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    exact (hd j).norm_sub_le hx hy
  exact ht.prodMk hj

theorem Frame.bound_record (h : Frame g c L) (hb : Bounded (m+1) g B)
    (w : Base) (hw : w ∈ rect) : ‖record m g c w‖ ≤ max 1 B := by
  rw [record,Prod.norm_def]
  refine max_le ?_ ?_
  · have hc := h.range _ hw.1
    rw [Real.norm_eq_abs,abs_of_nonneg hc.1]
    exact hc.2.trans (le_max_left _ _)
  · rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_left 1 B))]
    exact fun j => (hb _ (h.maps hw) _ j.isLt.le).trans (le_max_right _ _)

/-- Uniform bounds on actual jets through order m+1 and on the Lipschitz
constants of the caps give compactness of the caps and the pulled-back
jets through order m on the entire closed rectangle. -/
theorem compact {C : ℕ → Endpoints} {G : ℕ → Scalar} (hf : ∀ n, Frame (G n) (C n) L)
    (hb : ∀ n, Bounded (m+1) (G n) B) :
    ∃ (k : ℕ → ℕ) (P : Base → ℝ × Jets m), StrictMono k ∧ ContinuousOn P rect ∧
      TendstoUniformlyOn (fun n => record m (G (k n)) (C (k n))) P atTop rect := by
  obtain ⟨N,hN⟩ := coord_lip L
  have hl (n : ℕ) := (hf n).lip_record (hN _ (hf n).lip (hf n).range) (hb n)
  let (j : ℕ) : FiniteDimensional ℝ (Base [×j]→L[ℝ] ℝ) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  obtain ⟨k,P,hk,hp⟩ := compactLipschitz rect_compact hl
    (fun n => (hf n).bound_record (hb n))
  exact ⟨k,P,hk,hp.continuousOn
    (Eventually.of_forall fun n => (hl (k n)).continuousOn).frequently,hp⟩

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
