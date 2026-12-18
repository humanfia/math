import Submission.Obl.Clifford__gaussianProfile.Parabolic

/-! # Normalization in parabolic cylinders -/
open Set Filter Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordElliptic
open Submission.Obl.Clifford__displacementSpatialBounds.Flow
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Regularity

variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {u : Field E} {a R B : ℝ} {o p : E × ℝ}

def shrink (o : E × ℝ) (a : ℝ) (p : E × ℝ) :=
  (o.1+a • p.1,o.2+a^2*p.2)

def zoom (o : E × ℝ) (a : ℝ) (u : Field E) : Field E :=
  fun p => a⁻¹ • (u (shrink o a p) - u o)

theorem shrink_zero (o : E × ℝ) (a : ℝ) : shrink o a 0 = o := by simp [shrink]

theorem zoom_sm (hu : ContDiff ℝ ∞ u) (o : E × ℝ) (a : ℝ) :
    ContDiff ℝ ∞ (zoom o a u) :=
  ((hu.comp (f := shrink o a) (by unfold shrink; fun_prop)).sub (contDiff_const (c := u o))).const_smul a⁻¹

theorem cut_zoom (o : E × ℝ) (a s : ℝ) (u : Field E) :
    cut (zoom o a u) s = a⁻¹ • (fun x => cut u (o.2+a^2*s) (o.1+a • x) - u o) := rfl

theorem cut_smooth (hu : ContDiff ℝ ∞ u) (s : ℝ) : ContDiff ℝ ∞ (cut u s) :=
  hu.comp (contDiff_id.prodMk contDiff_const)

theorem dx_zoom (hu : ContDiff ℝ ∞ u) (ha : 0 < a) (o : E × ℝ) (s : ℝ) :
    fderiv ℝ (cut (zoom o a u) s) =
      fun x => fderiv ℝ (cut u (o.2+a^2*s)) (o.1 + a • x) := by
  ext1 x
  have hd : Differentiable ℝ (fun x => cut u (o.2+a^2*s) (o.1+a • x) - u o) :=
    (((cut_smooth hu _).comp
      (contDiff_const.add (contDiff_const.smul contDiff_id))).sub contDiff_const).differentiable
      (by simp)
  rw [cut_zoom,fderiv_const_smul (hd x),fderiv_sub_const,
    fderiv_comp_smul (f := fun x => cut u (o.2+a^2*s) (o.1+x)),
    fderiv_comp_add_left,inv_smul_smul₀ ha.ne']

theorem dd_zoom (hu : ContDiff ℝ ∞ u) (ha : 0 < a) (o p : E × ℝ) :
    dd (cut (zoom o a u) p.2) p.1 = a • dd (cut u (shrink o a p).2) (shrink o a p).1 := by
  rw [dd,dx_zoom hu ha,fderiv_comp_smul
    (f := fun x => fderiv ℝ (cut u (o.2+a^2*p.2)) (o.1+x)),fderiv_comp_add_left]
  rfl

def mag (n : ℕ) (u : Field E) (p : E × ℝ) := ‖iteratedFDeriv ℝ n (cut u p.2) p.1‖

theorem zoom_mag (hu : ContDiff ℝ ∞ u) (ha : 0 < a) (o p : E × ℝ) (j : ℕ) :
    mag (j+1) (zoom o a u) p = a^j * mag (j+1) u (shrink o a p) := by
  have hv : ContDiff ℝ j (fun x => fderiv ℝ (cut u (o.2+a^2*p.2)) (o.1+x)) :=
    ((cut_smooth hu _).fderiv_right (by simp)).comp (contDiff_const.add contDiff_id)
  rw [mag,mag,← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,
    dx_zoom hu ha,iteratedFDeriv_comp_const_smul _ hv]
  simp only [iteratedFDeriv_comp_add_left,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos ha _)]
  rfl

theorem dt_zoom (hu : ContDiff ℝ ∞ u) (ha : 0 < a) (o p : E × ℝ) :
    dt (zoom o a u) p = a * dt u (shrink o a p) := by
  let F : ℝ → E × ℝ := fun r => (p.1,r)
  have hv : HasDerivAt F (0,1) p.2 :=
    (hasDerivAt_const _ p.1).prodMk (hasDerivAt_id' _)
  have ht : HasDerivAt (shrink o a ∘ F) (0,a^2) p.2 := by
    simpa only [mul_one] using!
      (hasDerivAt_const p.2 (o.1+a • p.1)).prodMk
        (((hasDerivAt_id' p.2).const_mul (a^2)).const_add o.2)
  have he := ((zoom_sm hu o a).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt _ hv
  have hz := (((hu.differentiable (by simp) (shrink o a p)).hasFDerivAt.comp_hasDerivAt
    (f := shrink o a ∘ F) p.2 ht).sub_const (u o)).const_mul a⁻¹
  have hw : dt (zoom o a u) p = a⁻¹ * fderiv ℝ u (shrink o a p) (0,a^2) :=
    he.unique hz
  rw [hw,show ((0:E),a^2) = a^2 • ((0,1) : E × ℝ) by simp,map_smul,smul_eq_mul]
  unfold dt dir
  field_simp

theorem shrink_small (ha : 0 < a) (hl : a ≤ 1) (o : E × ℝ) (hp : p ∈ box E 1) :
    ‖shrink o a p - o‖ ≤ a := by
  have hx := mem_closedBall_zero_iff.mp hp.1
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,shrink]
  simp only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha,max_le_iff]
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hp.2.1)]
  exact ⟨mul_le_of_le_one_right ha.le hx,
    (mul_le_of_le_one_right (sq_nonneg _) hp.2.2).trans (by nlinarith)⟩

theorem zoom_value (hu : ContDiff ℝ ∞ u) (ha : 0 < a) (hl : a ≤ 1)
    (hb : ∀ p ∈ box E R, ‖fderiv ℝ u p‖ ≤ B) (hB : 0 ≤ B)
    (ho : o ∈ box E R) (hm : MapsTo (shrink o a) (box E 1) (box E R)) (hp : p ∈ box E 1) :
    ‖zoom o a u p‖ ≤ B := by
  have hv : Convex ℝ (box E R) := (convex_closedBall ..).prod (convex_Icc ..)
  have hh := hv.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hu.differentiable (by simp) x)
    hb ho (hm hp)
  rw [zoom,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_left (shrink_small ha hl o hp) hB)

abbrev Center (E T : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Input E T × ℝ

def expand (z : Input E (Center E T)) : Input E T :=
  let h := z.1.1.1
  let a := z.1.1.2
  ((h.1.1,h.1.2+a^2*z.1.2),h.2.1+a • z.2.1,h.2.2.1 + a*z.2.2.1,z.2.2.2)

theorem expand_sm : ContDiff ℝ ∞ (expand (E := E) (T := T)) := by
  unfold expand; fun_prop

omit [NormedAddCommGroup T] [NormedSpace ℝ T] in
theorem expand_state (hu : ContDiff ℝ ∞ u) (ha : 0 < a) (o p : E × ℝ) (t : T) :
    expand (state (state t u o,a) (zoom o a u) p) = state t u (shrink o a p) := by
  simp only [expand,state,oneJet,dx_zoom hu ha]
  have he : u o + a * zoom o a u p = u (shrink o a p) := by
    rw [zoom,smul_eq_mul,mul_inv_cancel_left₀ ha.ne',add_sub_cancel]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext he rfl))

variable [FiniteDimensional ℝ E]

def Model.scaled (q : Model E T) (B : ℝ) : Model E (Center E T) where
  K := (((q.K ×ˢ Icc (0:ℝ) 1) ×ˢ Icc (0:ℝ) 1) ×ˢ closedBall 0 1 ×ˢ
    closedBall 0 B ×ˢ ((fun x : Input E T => x.2.2.2) '' q.K)) ∩ expand ⁻¹' q.K
  a := q.a ∘ expand
  g := fun z => z.1.1.2 * q.g (expand z)
  compact :=
    ((((q.compact.prod isCompact_Icc).prod isCompact_Icc).prod
      ((isCompact_closedBall ..).prod ((isCompact_closedBall ..).prod
        (q.compact.image (f := fun x => x.2.2.2) (by fun_prop))))).inter_right
          (q.compact.isClosed.preimage expand_sm.continuous))
  sm := fun z hz => ⟨(q.sm (expand z) hz.2).1.comp _ expand_sm.contDiffAt,
    ContDiffAt.mul (by fun_prop) ((q.sm (expand z) hz.2).2.comp _ expand_sm.contDiffAt)⟩
  pos := fun z hz => q.pos (expand z) hz.2

theorem Solves.zoomed {q : Model E T} {t : T} (h : Solves q R t u)
    (ha : 0 < a) (hl : a ≤ 1) (hb : ∀ p ∈ box E R, ‖fderiv ℝ u p‖ ≤ B) (hB : 0 ≤ B)
    (ho : o ∈ box E R) (hm : MapsTo (shrink o a) (box E 1) (box E R)) :
    Solves (q.scaled B) 1 (state t u o,a) (zoom o a u) := by
  refine ⟨zoom_sm h.sm _ _,?_,?_⟩
  · intro p hp
    refine ⟨⟨⟨⟨h.mem ho,ha.le,hl⟩,hp.2⟩,hp.1,mem_closedBall_zero_iff.mpr
      (zoom_value h.sm ha hl hb hB ho hm hp),?_⟩,?_⟩
    · refine ⟨_,h.mem (hm hp),?_⟩
      simp only [state,oneJet,dx_zoom h.sm ha]
      rfl
    · exact mem_preimage.mpr ((expand_state h.sm ha o p t).symm ▸ h.mem (hm hp))
  · intro p hp
    simp only [Model.scaled,Function.comp_apply,expand_state h.sm ha,dd_zoom h.sm ha,
      dt_zoom h.sm ha,map_smul,smul_eq_mul]
    rw [← mul_add,h.pde _ (hm hp)]
    rfl

end Submission.Obl.Clifford__gaussianProfile.Regularity
