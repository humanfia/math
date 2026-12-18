import Submission.Obl.Clifford__stripDrivenStep.Section

/-! The inverse of the section, defined on a conical neighborhood.
The formulas still apply when either block or the axial vector vanishes. -/
open Set Filter CliffordGaussianReturn
open scoped Topology ContDiff
open Submission.Lib.CliffordRound Submission.Lib.CliffordProfile
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordPolynomial (embed)
open Submission.Lib.CliffordJets
open Submission.Obl.Clifford__roundDescent (split_dot)
open Submission.Obl.Clifford__roundOperator (Model)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripDrivenStep

variable {k : ℕ} {A : Shape} {P : Pt k} {w e : ℝ} {y : W k}

def rad (y : W k) := radius (orbit (scale k) y)
def unitX (y : W k) := Submission.Lib.CliffordJets.normalize (orbit (scale k) y)
def idx (y : W k) := invs (unitX y)
def Nonzero (y : W k) := 0 < dot (partX y) (partX y) + scale k * dot (partZ y) (partZ y)

theorem rad_sm (hy : Nonzero y) : ContDiffAt ℝ ∞ rad y :=
  (radius_smooth (q := orbit (scale k) y) hy).comp y (orbit_smooth k _).contDiffAt

theorem unit_sm (hy : Nonzero y) : ContDiffAt ℝ ∞ unitX y :=
  (normalize_smooth (q := orbit (scale k) y) hy).comp y (orbit_smooth k _).contDiffAt

theorem idx_sm (hy : Nonzero y) : ContDiffAt ℝ ∞ idx y :=
  invs_sm.contDiffAt.comp _ (unit_sm hy)

theorem radial_axial (hy : Nonzero y) :
    scale k * dot ((rad y)⁻¹ • partZ y) ((rad y)⁻¹ • partZ y) = 1 - (idx y).1 := by
  have hp : 0 < rad y := Real.sqrt_pos.mpr hy
  have hr : rad y^2 = dot (partX y) (partX y) + scale k * dot (partZ y) (partZ y) :=
    Real.sq_sqrt (le_of_lt hy)
  change _ = 1 - dot ((rad y)⁻¹ • partX y) ((rad y)⁻¹ • partX y)
  rw [dot_left,dot_right,dot_left,dot_right]
  field_simp
  linarith

theorem at_sect (hk : 2 ≤ k) (hp : P ∈ shell k) (h : |bend A (coord P) w| < 1) :
    Nonzero (sect A P w) ∧ rad (sect A P w) = 1 ∧ unitX (sect A P w) = partX (sect A P w) ∧
    idx (sect A P w) = frame A (pack (coord P) w) := by
  have he := sect_orbit hk hp h
  have hn : Nonzero (sect A P w) := by
    let z := orbit (scale k) (sect A P w)
    change 0 < dot z.1 z.1 + z.2
    unfold z
    rw [he]
    exact pos_embed _
  exact ⟨hn,by rw [rad,he,radius_embed],by rw [unitX,he,normalize_embed],
    by rw [idx,unitX,he,normalize_embed,sect_frame h]⟩

namespace Tube
variable (C : Tube A)

def amount (y : W k) := bend A (C.point (idx y)) (C.height (idx y))
def Valid (y : W k) :=
  Nonzero y ∧ |C.amount y| < 1 ∧ frame A (C.pin (idx y)) = idx y

def raw (y : W k) : Pt k :=
  let w := C.height (idx y)
  let l := shrink (C.amount y) w
  let r := shrink (-C.amount y) w
  let x := unitX y
  Sum.elim ![x 0/l,x 1/l,x 2/r,x 3/r]
    ((axScale k w)⁻¹ • ((rad y)⁻¹ • partZ y))

theorem raw_sect (he : Width C e) (hk : 2 ≤ k) (hp : P ∈ shell k) (hw : |w| < e) :
    C.raw (sect A P w) = P := by
  obtain ⟨hb,hi,_⟩ := he.ok _ (coord_mem hp) _ hw
  obtain ⟨_,hr,hu,hx⟩ := at_sect hk hp hb
  obtain ⟨hl,hr'⟩ := shrink_pos hb
  have h₁ : C.height (idx (sect A P w)) = w := congrArg (fun x => x.2.2) ((congrArg C.pin hx).trans hi)
  have h₂ : C.point (idx (sect A P w)) = coord P := congrArg basePt ((congrArg C.pin hx).trans hi)
  simp only [raw,amount,h₁,h₂,hu,hr,inv_one,one_smul]
  have hz : partZ (sect A P w) = axScale k w • axial P := rfl
  rw [hz,inv_smul_smul₀ (axScale_pos hk w).ne']
  funext i
  cases i with
  | inl j =>
    fin_cases j <;>
      simp [partX,sect,foot,mul_div_cancel_left₀ _ hl.ne',mul_div_cancel_left₀ _ hr'.ne']
  | inr j => rfl

theorem raw_coord (hy : C.Valid y) : coord (C.raw y) = C.point (idx y) := by
  let p := C.point (idx y)
  let w := C.height (idx y)
  have h : |bend A p w| < 1 := hy.2.1
  let l := shrink (bend A p w) w
  let r := shrink (-bend A p w) w
  obtain ⟨hl,hr⟩ : 0 < l ∧ 0 < r := shrink_pos h
  have hf : frame A (pack p w) = invs (unitX y) := hy.2.2
  have hs := sides_frame h
  rw [hf,sides_invs,Prod.mk.injEq] at hs
  have h₁ : left (foot (C.raw y)) = (p.1+p.2)/2 := by
    change (unitX y 0/l)^2+(unitX y 1/l)^2 = _
    rw [div_pow,div_pow,← add_div,hs.1,mul_div_cancel_left₀ _ (pow_pos hl _).ne']
  have h₂ : right (foot (C.raw y)) = (p.1-p.2)/2 := by
    change (unitX y 2/r)^2+(unitX y 3/r)^2 = _
    rw [div_pow,div_pow,← add_div,hs.2,mul_div_cancel_left₀ _ (pow_pos hr _).ne']
  rw [coord,h₁,h₂]
  change _ = p
  ext <;> ring

theorem raw_shell (hk : 2 ≤ k) (hy : C.Valid y) : C.raw y ∈ shell k := by
  let p := C.point (idx y)
  let w := C.height (idx y)
  have h₀ := axScale_pos hk w
  have h₁ := scale_pos hk
  have h₂ : dot (foot (C.raw y)) (foot (C.raw y)) = p.1 := by
    rw [← sum_lr]
    exact congrArg Prod.fst (C.raw_coord hy)
  have h₃ : (p.1+w^2)/(1+w^2) = (idx y).1 := congrArg Prod.fst hy.2.2
  have h₄ := radial_axial hy.1
  rw [← h₃] at h₄
  have hz : axial (C.raw y) = (axScale k w)⁻¹ • ((rad y)⁻¹ • partZ y) := rfl
  change dot (C.raw y) (C.raw y) = 1
  rw [split_dot,h₂,hz,dot_left,dot_right]
  field_simp
  have h₅ := axScale_sq hk w
  field_simp at h₄ h₅
  apply mul_left_cancel₀ h₁.ne'
  apply mul_left_cancel₀ (show 1+w^2 ≠ 0 by positivity)
  linear_combination h₄ + (p.1 - 1) * h₅

theorem amount_sm (h : Center A) (hy : Nonzero y) : ContDiffAt ℝ ∞ C.amount y :=
  (bend_sm h).contDiffAt.comp y ((C.point_sm.prodMk C.height_sm).contDiffAt.comp _ (idx_sm hy))

theorem near_sect (h : Center A) (he : Width C e) (hk : 2 ≤ k) (hp : P ∈ shell k) (hw : |w| < e) :
    ∀ᶠ y in 𝓝 (sect A P w), C.Valid y := by
  obtain ⟨hb,hi,hi'⟩ := he.ok _ (coord_mem hp) _ hw
  obtain ⟨hn,_,_,hx⟩ := at_sect hk hp hb
  have h₁ : |C.amount (sect A P w)| < 1 := by
    unfold amount point height
    rw [hx,hi]
    exact hb
  have hc : Continuous (fun y : W k => dot (partX y) (partX y)+scale k*dot (partZ y) (partZ y)) := by
    unfold partX partZ dot
    fun_prop
  rw [← hx] at hi'
  exact ((hc.tendsto _).eventually (lt_mem_nhds hn)).and
    (((C.amount_sm h hn).continuousAt.abs.eventually (gt_mem_nhds h₁)).and
      ((idx_sm hn).continuousAt.eventually hi'))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
  {d b : E → ℝ}

theorem shrink_sm (hd : ContDiffAt ℝ ∞ d z) (hb : ContDiffAt ℝ ∞ b z) (h : |d z| < 1) :
    ContDiffAt ℝ ∞ (fun u => shrink (d u) (b u)) z ∧
    ContDiffAt ℝ ∞ (fun u => shrink (-d u) (b u)) z := by
  have h₁ := sub_pos.mpr (abs_lt.mp h).2
  have h₂ := sub_pos.mpr (neg_lt.mp (abs_lt.mp h).1)
  have hs := scaleH_sm.contDiffAt.comp z hb
  exact ⟨((contDiffAt_const.sub hd).sqrt h₁.ne').div hs (scaleH_pos _).ne',
    ((contDiffAt_const.sub hd.neg).sqrt h₂.ne').div hs (scaleH_pos _).ne'⟩

theorem axScale_sm (hk : 2 ≤ k) (hb : ContDiffAt ℝ ∞ b z) :
    ContDiffAt ℝ ∞ (fun u => axScale k (b u)) z :=
  (contDiffAt_const.mul (scaleH_sm.contDiffAt.comp z hb)).inv
    (mul_pos (Real.sqrt_pos.mpr (scale_pos hk)) (scaleH_pos _)).ne'
end

theorem raw_sm (h : Center A) (hk : 2 ≤ k) (hy : C.Valid y) :
    ContDiffAt ℝ ∞ C.raw y := by
  have hw := C.height_sm.contDiffAt.comp y (idx_sm hy.1)
  obtain ⟨hl,hr⟩ := shrink_sm (C.amount_sm h hy.1) hw hy.2.1
  obtain ⟨hl',hr'⟩ := shrink_pos hy.2.1
  have hu := contDiffAt_pi.mp (unit_sm hy.1)
  apply contDiffAt_pi.mpr
  rintro (i|i)
  · fin_cases i
    · exact (hu 0).div hl hl'.ne'
    · exact (hu 1).div hl hl'.ne'
    · exact (hu 2).div hr hr'.ne'
    · exact (hu 3).div hr hr'.ne'
  · have hz : ContDiffAt ℝ ∞ (fun u : W k => partZ u i) y := by unfold partZ; fun_prop
    exact ((axScale_sm hk hw).inv (axScale_pos hk _).ne').mul
      (((rad_sm hy.1).inv (Real.sqrt_pos.mpr hy.1).ne').mul hz)

def model (k : ℕ) (e : ℝ) : Model k where
  F := lifted k C.height
  R y := rad y * e
  P := C.raw
  γ z := sect A z.1 (-e*z.2)
  D _ := 0
  t := 0

theorem gamma_sm (h : Center A) (hk : 2 ≤ k) {z : Pt k × ℝ}
    (hb : |bend A (coord z.1) (-e*z.2)| < 1) : ContDiffAt ℝ ∞ (C.model k e).γ z := by
  have hc := coord_sm.contDiffAt.comp z contDiffAt_fst
  have hw : ContDiffAt ℝ ∞ (fun q : Pt k × ℝ => -e*q.2) z := contDiffAt_const.mul contDiffAt_snd
  have hd := (bend_sm h).contDiffAt.comp z (hc.prodMk hw)
  obtain ⟨hl,hr⟩ := shrink_sm hd hw hb
  have hf (i) : ContDiffAt ℝ ∞ (fun q : Pt k × ℝ => foot q.1 i) z := by unfold foot; fun_prop
  apply contDiffAt_pi.mpr
  rintro (i|i)
  · fin_cases i
    · exact hl.mul (hf 0)
    · exact hl.mul (hf 1)
    · exact hr.mul (hf 2)
    · exact hr.mul (hf 3)
    · exact ((hc.snd.mul (h.amp.1.contDiffAt.comp z hc)).add hw).div
        (scaleH_sm.contDiffAt.comp z hw) (scaleH_pos _).ne'
  · exact (axScale_sm hk hw).mul
      (show ContDiffAt ℝ ∞ (fun q : Pt k × ℝ => axial q.1 i) z by unfold axial; fun_prop)


theorem chart (h : Center A) (he : Width C e) (hk : 2 ≤ k) : (C.model k e).Chart e := by
  refine ⟨he.pos,?_,?_,?_,?_,?_⟩
  · intro p hp
    have hc : Continuous (fun z : Pt k × ℝ => |bend A (coord z.1) (-e*z.2)|) :=
      ((bend_sm h).continuous.comp ((coord_sm.continuous.comp continuous_fst).prodMk
        (continuous_const.mul continuous_snd))).abs
    have hb : |bend A (coord p) (-e*0)| < 1 := by rw [mul_zero]; exact center_bend h (coord_mem hp)
    filter_upwards [(hc.tendsto (p,0)).eventually (gt_mem_nhds hb)] with z hz
    exact C.gamma_sm h hk hz
  · intro p hp c hc
    filter_upwards [C.near_sect h he hk hp (he.bound hc)] with y hy
    exact ⟨⟨(rad_sm hy.1).mul (C.height_sm.contDiffAt.comp y (idx_sm hy.1)),
      (rad_sm hy.1).mul contDiffAt_const,C.raw_sm h hk hy,contDiffAt_const⟩,C.raw_shell hk hy⟩
  · exact fun _ hp _ hc => C.raw_sect he hk hp (he.bound hc)
  · intro p hp
    change rad (sect A p (-e*0)) * e = e
    rw [mul_zero,(at_sect hk hp (center_bend h (coord_mem hp))).2.1,one_mul]
  · intro p hp c hc
    obtain ⟨hb,hi,_⟩ := he.ok _ (coord_mem hp) _ (he.bound hc)
    obtain ⟨_,hr,_,hx⟩ := at_sect hk hp hb
    change rad (sect A p (-e*c)) * C.height (idx (sect A p (-e*c))) = -e*c
    rw [hr,hx,one_mul,height,hi]
    rfl

theorem field_eq (h : Center A) (he : Width C e) (hk : 2 ≤ k) (hp : P ∈ shell k)
    (hw : |w| < e) {V : Shape} {u : Fn k} (hu : Reads u V) (a : ℝ) :
    (C.model k e).field (a • u) =ᶠ[𝓝 (sect A P w)] lifted k (C.level (e*a) V) := by
  filter_upwards [C.near_sect h he hk hp hw] with y hy
  change rad y * C.height (idx y) + rad y * e * (a * u (C.raw y)) =
    rad y * (C.height (idx y) + e*a*T V (C.point (idx y)))
  rw [hu _ (C.raw_shell hk hy),C.raw_coord hy]
  ring

end Tube
end Submission.Obl.Clifford__stripDrivenStep
