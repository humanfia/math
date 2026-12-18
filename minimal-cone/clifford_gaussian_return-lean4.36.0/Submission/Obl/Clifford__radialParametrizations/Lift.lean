import Submission.Obl.Clifford__radialParametrizations.Profile

/-! Weighted dilation of the compact section, including the terminal face. -/
open CliffordGaussianReturn Filter Set Submission.Lib.CliffordProfile
  Submission.Lib.CliffordLift Submission.Lib.CliffordChart Submission.Lib.CliffordReturn
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__radialParametrizations

def inc (v : Y) : X := Fin.snoc v 0
def drop (x : X) : Y := Fin.init x

theorem incSmooth : ContDiff ℝ ∞ inc := by
  rw [contDiff_pi]
  intro i
  induction i using Fin.lastCases with
  | last => simp only [inc,Fin.snoc_last]; exact contDiff_const
  | cast i => simp [inc]; fun_prop

theorem dropSmooth : ContDiff ℝ ∞ drop := by
  unfold drop Fin.init
  fun_prop

theorem incSmul (a : ℝ) (v : Y) : inc (a • v) = a • inc v := by
  ext i
  induction i using Fin.lastCases <;> simp only [inc,Pi.smul_apply,Fin.snoc_last,Fin.snoc_castSucc,smul_zero]

theorem incDot (v : Y) : dot (inc v) (inc v) = dot v v := by
  rw [dot_def, Fin.sum_univ_castSucc]
  simp only [inc,Fin.snoc_last,Fin.snoc_castSucc,mul_zero,add_zero,dot_def]

theorem dropInc (v : Y) : drop (inc v) = v := Fin.init_snoc _ _

theorem incDrop {x : X} (hx : x 4 = 0) : inc (drop x) = x := by
  change Fin.snoc (Fin.init x) (0:ℝ) = x
  rw [← hx]
  exact Fin.snoc_init_self x

def rho (p : X × ℝ) := Real.sqrt (dot p.1 p.1 + p.2)

def point (p : X × ℝ) := (rho p)⁻¹ • p.1

def liftMap (F : X → X) (p : X × ℝ) := rho p • F (point p)

variable {x : X} {s : ℝ} {F G : X → X} {H : Profile}

theorem positive (hs : 0 ≤ s) (hn : (x,s) ≠ (0:X × ℝ)) : 0 < dot x x + s := by
  by_cases h : x = 0
  · subst x
    exact add_pos_of_nonneg_of_pos (dot_nonneg _)
      (lt_of_le_of_ne hs fun he => hn (Prod.ext rfl he.symm))
  exact add_pos_of_pos_of_nonneg
    (lt_of_le_of_ne (dot_nonneg x) (Ne.symm (mt (dot_eq_zero x).mp h))) hs

theorem rhoPos (hs : 0 ≤ s) (hn : (x,s) ≠ (0:X × ℝ)) : 0 < rho (x,s) :=
  Real.sqrt_pos.mpr (positive hs hn)

theorem normEq (hs : 0 ≤ s) (hn : (x,s) ≠ (0:X × ℝ)) :
    dot (point (x,s)) (point (x,s)) = (dot x x + s)⁻¹ * dot x x := by
  unfold point rho
  rw [sqscale,inv_pow,Real.sq_sqrt (positive hs hn).le]

theorem pointMem (hs : 0 ≤ s) (hn : (x,s) ≠ (0:X × ℝ)) : point (x,s) ∈ ball 1 := by
  change dot _ _ ≤ _
  rw [normEq hs hn, inv_mul_le_iff₀ (positive hs hn),mul_one]
  exact le_add_of_nonneg_right hs

theorem pointInt (x : X) : dot (point (x,1)) (point (x,1)) < 1 := by
  rw [normEq zero_le_one (one_ne x),inv_mul_lt_iff₀ (positive zero_le_one (one_ne x)),mul_one]
  exact lt_add_one _

theorem rhoPoint (hs : 0 ≤ s) (hn : (x,s) ≠ (0:X × ℝ)) :
    rho (x,s) • point (x,s) = x := smul_inv_smul₀ (rhoPos hs hn).ne' _

theorem liftRad (h : Half 1 F G) (x : X) (hs : 0 ≤ s) :
    dot (liftMap F (x,s)) (liftMap F (x,s)) = dot x x := by
  by_cases hn : (x,s) = (0:X × ℝ)
  · have hx : x = 0 := congrArg Prod.fst hn
    rw [hn,hx]; simp [liftMap,rho,dot_def]
  · unfold liftMap
    rw [sqscale,h.rad (pointMem hs hn),← sqscale,rhoPoint hs hn]

theorem liftRho (h : Half 1 F G) (x : X) (hs : 0 ≤ s) :
    rho (liftMap F (x,s),s) = rho (x,s) := by simp only [rho,liftRad h x hs]

theorem liftLeft (h : Half 1 F G) (x : X) (hs : 0 ≤ s) :
    liftMap G (liftMap F (x,s),s) = x := by
  rw [liftMap,point,liftRho h x hs]
  by_cases hn : (x,s) = (0:X × ℝ)
  · have hx : x = 0 := congrArg Prod.fst hn
    rw [hn,hx]; simp [rho,dot_def]
  · change rho (x,s) • G ((rho (x,s))⁻¹ • rho (x,s) • F (point (x,s))) = _
    rw [inv_smul_smul₀ (rhoPos hs hn).ne',h.left (pointMem hs hn),rhoPoint hs hn]

theorem liftHomog (F : X → X) (x : X) (s : ℝ) {a : ℝ} (ha : 0 < a) :
    liftMap F (a • x,a^2*s) = a • liftMap F (x,s) := by
  have he : rho (a • x,a^2*s) = a * rho (x,s) := by
    simp only [rho,sqscale,← mul_add,Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  unfold liftMap point
  rw [he,mul_inv_rev,mul_smul,mul_smul]
  simp only [inv_smul_smul₀ ha.ne']

theorem liftZero (h : Flat 1 (sec H) F G) (hh : Admissible H) (x : X) (hs : 0 ≤ s) :
    H (x,s) = 0 ↔ liftMap F (x,s) 4 = 0 := by
  by_cases hn : (x,s) = (0:X × ℝ)
  · rw [hn,show (0:X × ℝ) = (0,0) from rfl,zeroProfile hh 0 le_rfl]
    simp [liftMap,rho,dot_def]
  have hm := pointMem hs hn
  have he : rho (x,s)^2 * (1 - dot (point (x,s)) (point (x,s))) = s := by
    rw [normEq hs hn, mul_sub,mul_one,← mul_assoc]
    change (Real.sqrt (dot x x + s))^2 - (Real.sqrt (dot x x + s))^2 * _ * _ = _
    rw [Real.sq_sqrt (positive hs hn).le, mul_inv_cancel₀ (positive hs hn).ne',one_mul]
    ring
  have hp := rhoPos hs hn
  have e := hh.homog (point (x,s)) _ (sub_nonneg.mpr hm) _ hp
  rw [rhoPoint hs hn,he] at e
  rw [e,mul_eq_zero,or_iff_right hp.ne']
  change sec H (point (x,s)) = 0 ↔ (rho (x,s) • F (point (x,s))) 4 = 0
  rw [h.eq _ hm,Pi.smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right hp.ne']


theorem rhoSmooth (hs : 0 ≤ s) (hn : (x,s) ≠ (0:X × ℝ)) :
    ∀ᶠ p in 𝓝 (x,s), ContDiffAt ℝ ∞ rho p ∧ ContDiffAt ℝ ∞ point p := by
  have h : ContDiff ℝ ∞ (fun p : X × ℝ => dot p.1 p.1 + p.2) :=
    (dotSmooth.comp contDiff_fst).add contDiff_snd
  filter_upwards [h.continuous.continuousAt.eventually (lt_mem_nhds (positive hs hn))] with p hp
  have he : ContDiffAt ℝ ∞ rho p := h.contDiffAt.sqrt hp.ne'
  exact ⟨he, (he.inv (Real.sqrt_pos.mpr hp).ne').smul contDiffAt_fst⟩

theorem liftSmooth (h : Half 1 F G) (hs : 0 ≤ s) (hn : (x,s) ≠ (0:X × ℝ)) :
    ∀ᶠ p in 𝓝 (x,s), ContDiffAt ℝ ∞ (liftMap F) p := by
  have he := rhoSmooth hs hn
  filter_upwards [he, he.self_of_nhds.2.continuousAt.eventually (h _ (pointMem hs hn))]
    with p hp hf
  exact hp.1.smul (hf.1.comp p hp.2)

def incl (p : Y × ℝ) := (inc p.1, p.2)

theorem inclSmooth : ContDiff ℝ ∞ incl :=
  (incSmooth.comp contDiff_fst).prodMk contDiff_snd

theorem inclNe {v : Y} (hn : (v,s) ≠ (0:Y × ℝ)) : (inc v,s) ≠ (0:X × ℝ) := by
  intro he
  have e : inc v = 0 := congrArg Prod.fst he
  have hv := (dot_eq_zero v).mp ((incDot v).symm.trans ((dot_eq_zero _).mpr e))
  exact hn (Prod.ext hv (show s = 0 from congrArg Prod.snd he))

def raw (G : X → X) : Param := liftMap G ∘ incl

theorem rawSmooth (h : Half 1 G F) {v : Y} (hs : 0 ≤ s) (hn : (v,s) ≠ (0:Y × ℝ)) :
    ∀ᶠ p in 𝓝 (v,s), ContDiffAt ℝ ∞ (raw G) p := by
  have e : Tendsto incl (𝓝 (v,s)) (𝓝 (inc v,s)) := inclSmooth.continuous.tendsto _
  filter_upwards [e.eventually (liftSmooth h hs (inclNe hn))] with p hp
  exact hp.comp _ inclSmooth.contDiffAt

theorem rawLeft (h : Pair 1 F G) (hs : 0 ≤ s) :
    Function.LeftInverse (fun x => drop (liftMap F (x,s))) (fun v => raw G (v,s)) :=
  fun v => (congrArg drop (liftLeft h.2 (inc v) hs)).trans (dropInc v)

theorem rawRank (h : Pair 1 F G) {v : Y} (hs : 0 ≤ s) (hn : (v,s) ≠ (0:Y × ℝ)) :
    Function.Injective (fderiv ℝ (fun w => raw G (w,s)) v) := by
  let f := fun w => raw G (w,s)
  let g := fun x => drop (liftMap F (x,s))
  have he : g ∘ f = id := funext (rawLeft h hs)
  have hd : ContDiffAt ℝ ∞ f v :=
    (rawSmooth h.2 hs hn).self_of_nhds.comp (f := fun w => (w,s)) v (by fun_prop)
  have hn' : (f v,s) ≠ (0:X × ℝ) := by
    intro hz
    have hm : liftMap G (inc v,s) = 0 := congrArg Prod.fst hz
    have hi := (dot_eq_zero (inc v)).mp ((liftRad h.2 (inc v) hs).symm.trans
      ((dot_eq_zero _).mpr hm))
    exact inclNe hn (Prod.ext hi (show s = 0 from congrArg Prod.snd hz))
  have hg : ContDiffAt ℝ ∞ g (f v) :=
    dropSmooth.comp_contDiffAt (f v) ((liftSmooth h.1 hs hn').self_of_nhds.comp
      (f := fun x => (x,s)) _ (by fun_prop))
  have e := fderiv_comp v (g := g) (f := f)
    (hg.differentiableAt (by simp)) (hd.differentiableAt (by simp))
  rw [he,fderiv_id] at e
  exact Function.LeftInverse.injective (g := fderiv ℝ g (f v)) fun w =>
    DFunLike.congr_fun e.symm w

theorem rawImage (h : Flat 1 (sec H) F G) (hh : Admissible H) (hs : 0 ≤ s) :
    range (fun v => raw G (v,s)) = {x | H (x,s) = 0} := by
  ext x
  change _ ↔ H (x,s) = 0
  rw [liftZero h hh x hs]
  constructor
  · rintro ⟨v,rfl⟩
    change liftMap F (liftMap G (inc v,s),s) 4 = 0
    rw [liftLeft h.pair.2 _ hs]
    exact Fin.snoc_last _ _
  · intro hx
    exact ⟨drop (liftMap F (x,s)),by
      change liftMap G (inc (drop (liftMap F (x,s))),s) = x
      rw [incDrop hx,liftLeft h.pair.1 _ hs]⟩


/-- Retain the map for s ≥ 0, cutting it off smoothly away from its good
neighborhood. The origin is the only point where no smoothness is needed. -/
theorem extendSmooth (h : Half 1 G F) :
    ∃ J : Param, ContDiffOn ℝ ∞ J {0}ᶜ ∧ ∀ v s, 0 ≤ s → J (v,s) = raw G (v,s) := by
  let S := interior {p | ContDiffAt ℝ ∞ (raw G) p}
  have hm (p : Y × ℝ) (hp : p ≠ 0) (hs : 0 ≤ p.2) : p ∈ S :=
    mem_interior_iff_mem_nhds.mpr (rawSmooth h hs hp)
  obtain ⟨u,hu,du,_⟩ := (show IsOpen S from isOpen_interior).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨w,hw,dw,_⟩ := (show IsOpen {p : Y × ℝ | p.2 < 0} from
    isOpen_lt continuous_snd continuous_const).exists_contDiff_support_eq (n := ⊤)
  have hu' (p) : u p ≠ 0 ↔ p ∈ S := by rw [← hu]; rfl
  have hw' (p) : w p ≠ 0 ↔ p.2 < 0 := by rw [← Function.mem_support,hw]; rfl
  let a := fun p => 2 * u p ^ 2 / (u p ^ 2 + w p ^ 2) - 1
  let J : Param := fun p => Real.smoothTransition (a p) • raw G p
  refine ⟨J,?_,?_⟩
  · intro p hp
    change p ≠ 0 at hp
    have hd : 0 < u p ^ 2 + w p ^ 2 := by
      rcases lt_or_ge p.2 0 with hs|hs
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ((hw' p).mpr hs))
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ((hu' p).mpr (hm p hp hs))) (sq_nonneg _)
    have da : ContDiffAt ℝ ∞ a p :=
      ((contDiffAt_const.mul (du.contDiffAt.pow 2)).div
        ((du.contDiffAt.pow 2).add (dw.contDiffAt.pow 2)) hd.ne').sub contDiffAt_const
    apply ContDiffAt.contDiffWithinAt
    by_cases h' : p ∈ S
    · have hg : ContDiffAt ℝ ∞ (raw G) p := interior_subset h'
      exact (Real.smoothTransition.contDiff.comp_contDiffAt _ da).smul hg
    · have hz : u p = 0 := not_ne_iff.mp (mt (hu' p).mp h')
      have he : a p < 0 := by simp [a,hz]
      refine (contDiffAt_const (c := (0:X))).congr_of_eventuallyEq ?_
      filter_upwards [da.continuousAt.eventually (gt_mem_nhds he)] with y hy
      exact (congrArg (fun t : ℝ => t • raw G y)
        (Real.smoothTransition.zero_of_nonpos hy.le)).trans (zero_smul _ _)
  · intro v s hs
    by_cases hp : (v,s) = (0:Y × ℝ)
    · rw [hp]
      have hz : raw G 0 = 0 := by
        change liftMap G (inc 0,0) = 0
        rw [← dot_eq_zero, liftRad h _ le_rfl,incDot]
        exact (dot_eq_zero _).mpr rfl
      simp [J,hz]
    have hn := (hu' _).mpr (hm (v,s) hp hs)
    have hz : w (v,s) = 0 := not_ne_iff.mp (mt (hw' _).mp (not_lt.mpr hs))
    have he : a (v,s) = 1 := by
      unfold a
      rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero,mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
      norm_num
    simp only [J,he, Real.smoothTransition.one_of_one_le le_rfl, one_smul]

theorem realize (h : Flat 1 (sec H) F G) (hh : Admissible H) :
    ∃ J, Parametrizes H J ∧ ∀ v s, 0 ≤ s → J (v,s) = raw G (v,s) := by
  obtain ⟨J,hs,he⟩ := extendSmooth h.pair.2
  refine ⟨J, ⟨hs,?_,?_,?_,?_,?_⟩,he⟩
  · intro v s h' a ha
    rw [he _ _ (mul_nonneg (sq_nonneg a) h'), he _ _ h']
    simp only [raw,Function.comp_apply,incl,incSmul,liftHomog _ _ _ ha]
  · intro v s h'
    rw [he _ _ h']
    exact (liftRad h.pair.2 _ h').trans (incDot _)
  · intro s h'
    simp_rw [he _ s h']
    exact (rawLeft h.pair h').injective
  · intro v s h' hn
    simp_rw [he _ s h']
    exact rawRank h.pair h' hn
  · intro s h'
    simp_rw [he _ s h']
    exact rawImage h hh h'

end Submission.Obl.Clifford__radialParametrizations
