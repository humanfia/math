import Submission.Lib.CliffordAngular.Angular
import Mathlib

/-!
# A polynomial graph chart preserving the angular strip

Use a displacement on the original section, and move the independent
variables and height together. Each of the three inequalities defining
the physical domain is multiplied by a smooth positive factor for small
displacements. At the tip the differential still has full normal rank.
-/
open Set Filter Submission.Lib.CliffordAngular.Angular
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStrip

abbrev Plane := ℝ × ℝ

def h (z : Plane) := z.1 - z.2^2
def strip (G : Function2) : Set Plane := {z | z.1 ≤ 1 ∧ |G z| ≤ h z}

structure Signed (G : Function2) : Prop where
  smooth : ContDiff ℝ ∞ G
  odd : ∀ r t, G (r,-t) = -G (r,t)

structure Regular (G : Function2) : Prop extends Signed G where
  tip : 0 < dt G (0,0)
  edge : ∀ z ∈ strip G, 0 < z.1 → 0 < gram (dt G z) z.1 z.2 (G z)

def free (G : Function2) (z : Plane) := h z ^ 2 - G z ^ 2
def angular (G : Function2) (z : Plane) := h z * dt G z + 2 * z.2 * G z
def axialDir (G : Function2) (z : Plane) :=
  -((1 - z.2^2)*dt G z + 2*z.2*G z + 2*z.2*(1-z.1)*dr G z)
def weight (G : Function2) (z : Plane) :=
  free G z + angular G z ^ 2 + axialDir G z ^ 2

def cap (G : Function2) (z : Plane) (u : ℝ) :=
  1 - (2*z.2*axialDir G z*u + (1-z.2^2)*axialDir G z^2*u^2)

def factor (G : Function2) (z : Plane) (u : ℝ) :=
  let p := angular G z
  let b := axialDir G z
  1 + 2*z.2*(p-b)*u + ((1-z.2^2)*(2*b*p-b^2)-h z*p^2)*u^2

def base (G : Function2) (z : Plane) (u : ℝ) : Plane :=
  (1 - (1-z.1)*cap G z u, z.2 + ((1-z.2^2)*axialDir G z - h z*angular G z)*u)

def height (G : Function2) (z : Plane) (u : ℝ) :=
  G z * factor G z u + free G z * u

def Safe (G : Function2) (z : Plane) (u : ℝ) : Prop :=
  0 < cap G z u ∧
  0 < factor G z u + (h z - G z)*u ∧
  0 < factor G z u - (h z + G z)*u

variable {G : ℝ × ℝ → ℝ} {z : Plane} {u : ℝ}

theorem cap_eq (G : Function2) (z : Plane) (u : ℝ) :
    1 - (base G z u).1 = (1-z.1)*cap G z u := by simp [base]

theorem factor_eq (G : Function2) (z : Plane) (u : ℝ) :
    h (base G z u) = h z * factor G z u := by
  dsimp only [base, cap, factor, h]
  ring

theorem plus_eq (G : Function2) (z : Plane) (u : ℝ) :
    h (base G z u) + height G z u = (h z + G z)*(factor G z u + (h z - G z)*u) := by
  rw [factor_eq, height, free]
  ring

theorem minus_eq (G : Function2) (z : Plane) (u : ℝ) :
    h (base G z u) - height G z u = (h z - G z)*(factor G z u - (h z + G z)*u) := by
  rw [factor_eq, height, free]
  ring

theorem Safe.mem_iff (hs : Safe G z u) {F : Function2} (hf : F (base G z u) = height G z u) :
    base G z u ∈ strip F ↔ z ∈ strip G := by
  have he (a b : ℝ) : |a| ≤ b ↔ 0 ≤ b+a ∧ 0 ≤ b-a := by
    rw [abs_le]
    constructor <;>
      rintro ⟨_,_⟩ <;> constructor <;> linarith
  change ( _ ≤ 1 ∧ |F _| ≤ _) ↔ (_ ≤ 1 ∧ |G _| ≤ _)
  rw [hf, he, he, ← sub_nonneg, cap_eq, plus_eq, minus_eq,
    mul_nonneg_iff_of_pos_right hs.1, mul_nonneg_iff_of_pos_right hs.2.1,
    mul_nonneg_iff_of_pos_right hs.2.2, sub_nonneg]

theorem safe_zero (G : Function2) (z : Plane) : Safe G z 0 := by
  simp [Safe, factor, cap]

theorem base_zero (G : Function2) (z : Plane) : base G z 0 = z := by simp [base, cap]
theorem height_zero (G : Function2) (z : Plane) : height G z 0 = G z := by simp [height, factor]

theorem range_bounds (hz : z ∈ strip G) : 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ z.2^2 ≤ z.1 := by
  have ht := (abs_nonneg _).trans hz.2
  exact ⟨(sq_nonneg _).trans (sub_nonneg.mp ht), hz.1, sub_nonneg.mp ht⟩

theorem strip_compact (hg : Continuous G) : IsCompact (strip G) := by
  apply (isCompact_Icc (a := ((0,-1) : Plane)) (b := (1,1))).of_isClosed_subset
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le hg.abs (by delta h; fun_prop)))
  intro z hz
  obtain ⟨ha,hb,hc⟩ := range_bounds hz
  exact ⟨⟨ha, by dsimp; nlinarith⟩, hb, by dsimp; nlinarith⟩

theorem Regular.weight_pos (hg : Regular G) (hz : z ∈ strip G) : 0 < weight G z := by
  obtain ⟨hr,_,ht⟩ := range_bounds hz
  have hf : 0 ≤ free G z := by
    rw [free, sub_nonneg, ← sq_abs (G z)]
    exact pow_le_pow_left₀ (abs_nonneg _) hz.2 _
  rw [weight]
  rcases hr.eq_or_lt with hr|hr
  · have ht' : z.2 = 0 := by nlinarith
    have he : z = (0,0) := Prod.ext hr.symm ht'
    have hn : axialDir G z ≠ 0 := by simpa [he, axialDir] using hg.tip.ne'
    exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero hn)
  have ha := hg.edge z hz hr
  have hh : 0 < h z := by
    by_contra! hb
    have hc : h z = 0 := le_antisymm hb (sub_nonneg.mpr ht)
    have hd : G z = 0 := abs_nonpos_iff.mp (hz.2.trans hb)
    rw [gram,hd,show z.1 - z.2^2 = 0 from hc] at ha
    norm_num at ha
  have he : 0 < angular G z ^ 2 + 4*z.1*free G z :=
    (gram_split z.1 z.2 (G z) (dt G z)) ▸ mul_pos hh ha
  apply add_pos_of_pos_of_nonneg _ (sq_nonneg _)
  rcases hf.eq_or_lt with h0|h0
  · rw [← h0] at he ⊢
    linarith
  exact add_pos_of_pos_of_nonneg h0 (sq_nonneg _)

theorem smooth_weight (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (weight G) := by
  have ha := dr_smooth hg
  have hb := dt_smooth hg
  delta weight free axialDir angular h
  fun_prop

theorem smooth_base (hg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun p : Plane × ℝ => base G p.1 p.2) := by
  have ha := dr_smooth hg
  have hb := dt_smooth hg
  delta base cap axialDir angular h
  fun_prop

theorem smooth_height (hg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun p : Plane × ℝ => height G p.1 p.2) := by
  have ha := dr_smooth hg
  have hb := dt_smooth hg
  delta height factor free axialDir angular h
  dsimp only
  fun_prop


theorem Signed.reflect (hg : Signed G) (r t : ℝ) :
    dr G (r,-t) = -dr G (r,t) ∧ dt G (r,-t) = dt G (r,t) := by
  have hd := hg.smooth.differentiable (by simp)
  have h₂ (s : ℝ) : HasDerivAt (fun a => G (a,s)) (dr G (r,s)) r :=
    (hd (r,s)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r s))
  constructor
  · exact (h₂ (-t)).unique ((h₂ t).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun a => hg.odd a t))
  have h₃ : HasDerivAt (fun s => G (r,s)) (dt G (r,t)) t :=
    (hd (r,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))
  have h₄ : HasDerivAt (fun s => G (r,-s)) (fderiv ℝ G (r,-t) (0,-1)) t :=
    (hd (r,-t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t).neg)
  have he := h₄.unique (h₃.neg.congr_of_eventuallyEq
    (Eventually.of_forall fun s => hg.odd r s))
  rw [show ((0,-1) : Plane) = -((0,1) : Plane) by simp, map_neg] at he
  exact neg_injective he

def mirror (z : Plane) : Plane := (z.1,-z.2)

theorem Signed.parity (hg : Signed G) (z : Plane) :
    angular G (mirror z) = angular G z ∧ axialDir G (mirror z) = axialDir G z ∧
    h (mirror z) = h z ∧ free G (mirror z) = free G z := by
  obtain ⟨ha,hb⟩ := hg.reflect z.1 z.2
  simp only [mirror, angular, axialDir, free, h, hg.odd, ha, hb, Prod.mk.eta]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem Signed.symmetry (hg : Signed G) (z : Plane) (u : ℝ) :
    base G (mirror z) (-u) = mirror (base G z u) ∧
    height G (mirror z) (-u) = -height G z u := by
  obtain ⟨ha,hb,hc,hd⟩ := hg.parity z
  have he : G (mirror z) = -G z := hg.odd _ _
  dsimp only [base, cap, height, factor]
  rw [ha,hb,hc,hd,he]
  dsimp only [mirror]
  constructor
  · apply Prod.ext <;> dsimp only <;> ring
  · ring

theorem Signed.weight_mul {U : Function2} (hg : Signed G) (hu : Signed U) :
    Signed (weight G * U) := by
  refine ⟨(smooth_weight hg.smooth).mul hu.smooth, fun r t => ?_⟩
  have he : weight G (mirror (r,t)) = weight G (r,t) := by
    obtain ⟨ha,hb,_,hd⟩ := hg.parity (r,t)
    rw [weight,ha,hb,hd]; rfl
  simp only [Pi.mul_apply,hu.odd,mul_neg,show weight G (r,-t) = _ from he]

theorem fderiv_pair (G : Function2) (z : Plane) (a b : ℝ) :
    fderiv ℝ G z (a,b) = a*dr G z + b*dt G z := by
  rw [show (a,b) = a • ((1,0) : Plane) + b • ((0,1) : Plane) by simp,
    map_add, map_smul, map_smul]
  rfl

/-- The infinitesimal normal displacement measured at the old graph. -/
theorem velocity (hg : ContDiff ℝ ∞ G) (z : Plane) :
    HasDerivAt (fun u => height G z u - G (base G z u)) (weight G z) 0 := by
  have hd := hasDerivAt_id' (0:ℝ)
  have hd₂ : HasDerivAt (fun u : ℝ => u^2) 0 0 := by simpa using (hasDerivAt_pow 2 (0:ℝ))
  have hc : HasDerivAt (cap G z) (-(2*z.2*axialDir G z)) 0 := by
    simpa [cap] using! (((hd.const_mul (2*z.2*axialDir G z)).add
      (hd₂.const_mul ((1-z.2^2)*axialDir G z^2))).const_sub 1)
  have hf : HasDerivAt (factor G z) (2*z.2*(angular G z-axialDir G z)) 0 := by
    simpa [factor] using! (((hd.const_mul (2*z.2*(angular G z-axialDir G z))).const_add 1).add
      (hd₂.const_mul ((1-z.2^2)*(2*axialDir G z*angular G z-axialDir G z^2)-h z*angular G z^2)))
  have hb := (((hc.const_mul (1-z.1)).const_sub 1).prodMk
    ((hd.const_mul ((1-z.2^2)*axialDir G z - h z*angular G z)).const_add z.2))
  have hs := ((hf.const_mul (G z)).add (hd.const_mul (free G z))).sub
    ((hg.differentiable (by simp) (base G z 0)).hasFDerivAt.comp_hasDerivAt 0 hb)
  rw [base_zero, fderiv_pair] at hs
  convert hs using 1 <;> try rfl
  dsimp only [weight, axialDir, angular]
  ring
end Submission.Lib.CliffordStrip
