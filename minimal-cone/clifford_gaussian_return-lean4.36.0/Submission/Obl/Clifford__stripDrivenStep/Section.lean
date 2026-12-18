import Submission.Obl.Clifford__stripDrivenStep.Transfer

/-! The section and its transverse perturbations on the round sphere. -/
open Set Filter CliffordGaussianReturn
open scoped Topology ContDiff
open Submission.Lib.CliffordRound Submission.Lib.CliffordProfile
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordAngular.BlockGraph
open Submission.Lib.CliffordPolynomial (embed)
open Submission.Lib.CliffordWindowChart (compact)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripDrivenStep

variable {k : ℕ} {A : Shape} {p : Pair} {w e : ℝ} {P : Pt k}

def shrink (d w : ℝ) := Real.sqrt (1-d) / scaleH w
def axScale (k : ℕ) (w : ℝ) := (Real.sqrt (scale k) * scaleH w)⁻¹

theorem shrink_pos (h : |bend A p w| < 1) :
    0 < shrink (bend A p w) w ∧ 0 < shrink (-bend A p w) w := by
  have h₁ := sub_pos.mpr (abs_lt.mp h).2
  have h₂ := sub_pos.mpr (neg_lt.mp (abs_lt.mp h).1)
  exact ⟨div_pos (Real.sqrt_pos.mpr h₁) (scaleH_pos _),
    div_pos (Real.sqrt_pos.mpr h₂) (scaleH_pos _)⟩

theorem axScale_pos (hk : 2 ≤ k) (w : ℝ) : 0 < axScale k w :=
  inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (scale_pos hk)) (scaleH_pos _))

theorem axScale_sq (hk : 2 ≤ k) (w : ℝ) :
    scale k * axScale k w ^ 2 = 1 / (1+w^2) := by
  have hs := scale_pos hk
  rw [axScale,inv_pow,mul_pow,Real.sq_sqrt hs.le,scaleH_sq]
  field_simp

def sides (z : Triple) : Pair :=
  ((z.1-z.2.1^2+z.2.2)/2,(z.1-z.2.1^2-z.2.2)/2)

theorem sides_frame (h : |bend A p w| < 1) :
    sides (frame A (pack p w)) =
    (shrink (bend A p w) w ^ 2 * ((p.1+p.2)/2),
      shrink (-bend A p w) w ^ 2 * ((p.1-p.2)/2)) := by
  have h₁ := sub_pos.mpr (abs_lt.mp h).2
  have h₂ := sub_pos.mpr (neg_lt.mp (abs_lt.mp h).1)
  simp only [shrink,div_pow,Real.sq_sqrt h₁.le,Real.sq_sqrt h₂.le,sides,frame,basePt,
    pack,scaleH_sq,T]
  unfold bend
  ext <;> field_simp <;> ring

theorem sides_invs (x : X) : sides (invs x) = (x 0 ^ 2+x 1 ^ 2,x 2 ^ 2+x 3 ^ 2) := by
  simp only [sides,invs,normX,bX]
  ext <;> ring

theorem sides_inj {x z : Triple} (hs : sides x = sides z) (ht : x.2.1 = z.2.1) : x = z := by
  simp only [sides,Prod.mk.injEq,ht] at hs
  exact Prod.ext (by linarith) (Prod.ext ht (by linarith))

theorem triangle_of_frame {B : Shape} {q : Pair} (hq : q ∈ domain)
    (hb : |q.2| * B q ^ 2 < 1) (h : |bend A p w| < 1)
    (he : frame A (pack p w) = data B q) : p ∈ domain := by
  have h₀ : |bend B q 0| < 1 := by
    rw [show bend B q 0 = q.2 * B q^2 by unfold bend; ring,abs_mul,abs_sq]
    exact hb
  have hs := sides_frame h
  rw [he,← frame_zero,sides_frame h₀,Prod.mk.injEq] at hs
  have h₁ : 0 ≤ (p.1+p.2)/2 :=
    nonneg_of_mul_nonneg_right (hs.1 ▸ (show 0 ≤ shrink (bend B q 0) 0 ^ 2 * ((q.1+q.2)/2)
      from mul_nonneg (sq_nonneg _) (by linarith [(abs_le.mp hq.1).1]))) (pow_pos (shrink_pos h).1 _)
  have h₂ : 0 ≤ (p.1-p.2)/2 :=
    nonneg_of_mul_nonneg_right (hs.2 ▸ (show 0 ≤ shrink (-bend B q 0) 0 ^ 2 * ((q.1-q.2)/2)
      from mul_nonneg (sq_nonneg _) (by linarith [(abs_le.mp hq.1).2]))) (pow_pos (shrink_pos h).2 _)
  have hr : (p.1+w^2)/(1+w^2) = q.1 := congrArg Prod.fst he
  have hh := (div_le_one (show 0 < 1+w^2 by positivity)).mp (hr.trans_le hq.2)
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩

def sect (A : Shape) (P : Pt k) (w : ℝ) : W k :=
  let p := coord P
  let l := shrink (bend A p w) w
  let r := shrink (-bend A p w) w
  Sum.elim ![l * foot P 0,l * foot P 1,r * foot P 2,r * foot P 3,(T A p+w)/scaleH w]
    (axScale k w • axial P)

theorem sect_frame (h : |bend A (coord P) w| < 1) :
    invs (partX (sect A P w)) = frame A (pack (coord P) w) := by
  refine sides_inj ?_ rfl
  rw [sides_invs,sides_frame h]
  let l := shrink (bend A (coord P) w) w
  let r := shrink (-bend A (coord P) w) w
  change ((l*foot P 0)^2+(l*foot P 1)^2,(r*foot P 2)^2+(r*foot P 3)^2) =
    (l^2*((left (foot P)+right (foot P)+(left (foot P)-right (foot P)))/2),
    r^2*((left (foot P)+right (foot P)-(left (foot P)-right (foot P)))/2))
  unfold left right
  ext <;> ring

theorem sect_orbit (hk : 2 ≤ k) (hp : P ∈ shell k) (h : |bend A (coord P) w| < 1) :
    orbit (scale k) (sect A P w) = embed (partX (sect A P w)) := by
  have hr : dot (partX (sect A P w)) (partX (sect A P w)) =
      ((coord P).1+w^2)/(1+w^2) := congrArg Prod.fst (sect_frame h)
  refine Prod.ext rfl ?_
  change scale k * dot (axScale k w • axial P) (axScale k w • axial P) =
    1 - dot (partX (sect A P w)) (partX (sect A P w))
  rw [hr,dot_left,dot_right,coord_axial hp,← mul_assoc (axScale k w),← pow_two,← mul_assoc,axScale_sq hk]
  field_simp
  ring

theorem center_bend (h : Center A) (hp : p ∈ domain) : |bend A p 0| < 1 := by
  rw [show bend A p 0 = p.2 * A p^2 by unfold bend; ring,abs_mul,abs_sq]
  exact h.upper hp

theorem bend_sm (h : Center A) : ContDiff ℝ ∞ (Function.uncurry (bend A)) := by
  have ha := h.amp.1.comp (contDiff_fst (F := ℝ))
  exact ha.mul ((contDiff_fst.snd.mul ha).add (contDiff_const.mul contDiff_snd))

structure Width (C : Tube A) (e : ℝ) : Prop where
  pos : 0 < e
  ok : ∀ p ∈ domain, ∀ w : ℝ, |w| < e →
    |bend A p w| < 1 ∧ C.pin (frame A (pack p w)) = pack p w ∧
    ∀ᶠ x in 𝓝 (frame A (pack p w)), frame A (C.pin x) = x

theorem width_exists (h : Center A) (C : Tube A) : ∃ e, Width C e := by
  have h₀ : ∀ᶠ w : ℝ in 𝓝 0, ∀ p ∈ domain,
      |bend A p w| < 1 ∧ C.pin (frame A (pack p w)) = pack p w ∧
      ∀ᶠ x in 𝓝 (frame A (pack p w)), frame A (C.pin x) = x := by
    apply compact.eventually_forall_of_forall_eventually
    intro p hp
    have hj : Continuous (fun z : ℝ × Pair => pack z.2 z.1) := by unfold pack; fun_prop
    have h₁ : Continuous (fun z : ℝ × Pair => |bend A z.2 z.1|) :=
      ((bend_sm h).continuous.comp continuous_swap).abs
    have h₂ := C.rightInv h hp
    rw [← frame_zero] at h₂
    exact ((h₁.tendsto (0,p)).eventually (gt_mem_nhds (center_bend h hp))).and
      (((hj.tendsto (0,p)).eventually (C.inv p hp)).and
      ((((frame_sm h.amp.1).continuous.comp hj).tendsto (0,p)).eventually h₂.eventually_nhds))
  obtain ⟨e,he,he'⟩ := Metric.eventually_nhds_iff.mp h₀
  exact ⟨e,he,fun p hp w hw => he' (by simpa [Real.dist_eq] using hw) p hp⟩

theorem Width.bound {C : Tube A} (he : Width C e) {c : ℝ} (hc : |c| < 1) : |-e*c| < e := by
  rw [abs_mul,abs_neg,abs_of_pos he.pos]
  exact mul_lt_of_lt_one_right he.pos hc

end Submission.Obl.Clifford__stripDrivenStep
