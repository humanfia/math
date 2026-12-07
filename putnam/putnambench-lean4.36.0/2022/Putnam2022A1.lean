import Mathlib

open Polynomial
open Filter

-- {(a, b) | (a = 0 ∧ b = 0) ∨ 1 ≤ |a| ∨ (0 < |a| ∧ |a| < 1 ∧ letI rm := (1 - √(1 - a ^ 2)) / a; letI rp := (1 + √(1 - a ^ 2)) / a; (b < Real.log (1 + rm ^ 2) - a * rm ∨ b > Real.log (1 + rp ^ 2) - a * rp))}
/--
Determine all ordered pairs of real numbers $(a,b)$ such that the line $y = ax+b$ intersects the curve $y = \ln(1+x^2)$ in exactly one point.
-/
theorem putnam_2022_a1
: {(a, b) | ∃! x : ℝ, a * x + b = Real.log (1 + x^2)} = (({(a, b) | (a = 0 ∧ b = 0) ∨ 1 ≤ |a| ∨ (0 < |a| ∧ |a| < 1 ∧ letI rm := (1 - √(1 - a ^ 2)) / a; letI rp := (1 + √(1 - a ^ 2)) / a; (b < Real.log (1 + rm ^ 2) - a * rm ∨ b > Real.log (1 + rp ^ 2) - a * rp))}) : Set (ℝ × ℝ) ) := by
  classical
  have log_sublinear :
      Asymptotics.IsLittleO Filter.atTop (fun x : ℝ => Real.log (1 + x^2)) id := by
    have hbig :
        Asymptotics.IsBigO Filter.atTop (fun x : ℝ => Real.log (1 + x^2)) Real.log := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨3, ?_⟩
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hxpos : 0 < x := by linarith
      have hxone : 1 ≤ x := by linarith
      have hxlognonneg : 0 ≤ Real.log x := Real.log_nonneg hxone
      have hargpos : 0 < 1 + x^2 := by nlinarith [sq_nonneg x]
      have hargone : 1 ≤ 1 + x^2 := by nlinarith [sq_nonneg x]
      have hlognonneg : 0 ≤ Real.log (1 + x^2) := Real.log_nonneg hargone
      have hle_arg : 1 + x^2 ≤ x^3 := by nlinarith [sq_nonneg (x - 1), hx]
      have hle_log : Real.log (1 + x^2) ≤ Real.log (x^3) :=
        Real.log_le_log hargpos hle_arg
      rw [Real.norm_of_nonneg hlognonneg, Real.norm_of_nonneg hxlognonneg]
      calc
        Real.log (1 + x^2) ≤ Real.log (x^3) := hle_log
        _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
    exact hbig.trans_isLittleO Real.isLittleO_log_id_atTop
  have cont_g : ∀ a : ℝ, Continuous fun x : ℝ => Real.log (1 + x^2) - a * x := by
    intro a
    have hlog : Continuous fun x : ℝ => Real.log (1 + x^2) :=
      Continuous.log (by fun_prop) (fun x => by nlinarith [sq_nonneg x])
    fun_prop
  have deriv_g :
      ∀ a x : ℝ, deriv (fun x : ℝ => Real.log (1 + x^2) - a * x) x =
        2 * x / (1 + x^2) - a := by
    intro a x
    have hder : HasDerivAt (fun x : ℝ => Real.log (1 + x^2) - a * x)
        (2 * x / (1 + x^2) - a) x := by
      have hne : 1 + x^2 ≠ 0 := by nlinarith [sq_nonneg x]
      have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x^2))
          ((2 * x) / (1 + x^2)) x := by
        have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
        exact h1.log hne
      have hlin : HasDerivAt (fun x : ℝ => a * x) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      exact hlog.fun_sub hlin
    exact hder.deriv
  have tendsto_g_atTop :
      ∀ {a : ℝ}, 0 < a →
        Tendsto (fun x : ℝ => Real.log (1 + x^2) - a * x) Filter.atTop Filter.atBot := by
    intro a ha
    have hlogdiv : Tendsto (fun x : ℝ => Real.log (1 + x^2) / x) Filter.atTop (nhds 0) := by
      simpa [id] using log_sublinear.tendsto_div_nhds_zero
    have hcoef : Tendsto (fun x : ℝ => Real.log (1 + x^2) / x - a) Filter.atTop (nhds (-a)) := by
      simpa using hlogdiv.sub tendsto_const_nhds
    have hprod : Tendsto (fun x : ℝ => x * (Real.log (1 + x^2) / x - a))
        Filter.atTop Filter.atBot := by
      exact Filter.Tendsto.atTop_mul_neg (by linarith : (-a) < 0) tendsto_id hcoef
    refine hprod.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    field_simp [hx]
  have tendsto_g_atBot :
      ∀ {a : ℝ}, 0 < a →
        Tendsto (fun x : ℝ => Real.log (1 + x^2) - a * x) Filter.atBot Filter.atTop := by
    intro a ha
    have hF : Tendsto (fun t : ℝ => Real.log (1 + (-t)^2) - a * (-t))
        Filter.atTop Filter.atTop := by
      have hlin : Tendsto (fun x : ℝ => a * x) Filter.atTop Filter.atTop := by
        simpa [mul_comm] using tendsto_id.const_mul_atTop ha
      refine tendsto_atTop_mono' Filter.atTop ?_ hlin
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have hlognonneg : 0 ≤ Real.log (1 + x^2) := by
        apply Real.log_nonneg
        nlinarith [sq_nonneg x]
      ring_nf
      nlinarith
    have hc := hF.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using! hc
  have zero_case :
      ∀ b : ℝ, (∃! x : ℝ, (0 : ℝ) * x + b = Real.log (1 + x^2)) ↔ b = 0 := by
    intro b
    constructor
    · intro h
      rcases h with ⟨x, hx, huniq⟩
      have hneg : (0 : ℝ) * (-x) + b = Real.log (1 + (-x)^2) := by
        simpa [sq] using hx
      have hxeq : -x = x := huniq (-x) hneg
      have hx0 : x = 0 := by linarith
      subst x
      simpa using hx
    · intro hb
      subst b
      refine ⟨0, by simp, ?_⟩
      intro y hy
      have hlog : Real.log (1 + y^2) = 0 := by simpa using hy.symm
      have hpos : 0 < 1 + y^2 := by nlinarith [sq_nonneg y]
      have hone : 1 + y^2 = 1 := Real.eq_one_of_pos_of_log_eq_zero hpos hlog
      nlinarith [sq_nonneg y]
  have level_shape :
      ∀ {g : ℝ → ℝ} {rm rp b : ℝ}, rm < rp → Continuous g →
        StrictAntiOn g (Set.Iic rm) → StrictMonoOn g (Set.Icc rm rp) →
        StrictAntiOn g (Set.Ici rp) → Tendsto g Filter.atTop Filter.atBot →
        Tendsto g Filter.atBot Filter.atTop →
        ((∃! x : ℝ, g x = b) ↔ b < g rm ∨ g rp < b) := by
    intro g rm rp b hrm_rp hg_cont hleft hmid hright htop hbot
    have hgrm_grp : g rm < g rp := by
      exact (hmid.lt_iff_lt
        (by simp [hrm_rp.le] : rm ∈ Set.Icc rm rp)
        (by simp [hrm_rp.le] : rp ∈ Set.Icc rm rp)).2 hrm_rp
    have hle_left_mid : ∀ x : ℝ, x ≤ rp → g rm ≤ g x := by
      intro x hxrp
      by_cases hxrm : x ≤ rm
      · exact (hleft.le_iff_ge
          (by simp : rm ∈ Set.Iic rm)
          (by simpa using hxrm : x ∈ Set.Iic rm)).2 hxrm
      · have hxrm' : rm ≤ x := le_of_lt (lt_of_not_ge hxrm)
        exact (hmid.le_iff_le
          (by simp [hrm_rp.le] : rm ∈ Set.Icc rm rp)
          (by exact ⟨hxrm', hxrp⟩ : x ∈ Set.Icc rm rp)).2 hxrm'
    have hle_mid_right : ∀ x : ℝ, rm ≤ x → g x ≤ g rp := by
      intro x hxrm
      by_cases hxrp : x ≤ rp
      · exact (hmid.le_iff_le
          (by exact ⟨hxrm, hxrp⟩ : x ∈ Set.Icc rm rp)
          (by simp [hrm_rp.le] : rp ∈ Set.Icc rm rp)).2 hxrp
      · have hrpx : rp ≤ x := le_of_lt (lt_of_not_ge hxrp)
        exact (hright.le_iff_ge
          (by simpa using hrpx : x ∈ Set.Ici rp)
          (by simp : rp ∈ Set.Ici rp)).2 hrpx
    have exists_right : b < g rp → ∃ x : ℝ, rp < x ∧ g x = b := by
      intro hb
      rcases ((htop.eventually_lt_atBot b).and (eventually_gt_atTop rp)).exists with
        ⟨y, hyb, hyrp⟩
      have hbmem : b ∈ Set.Icc (g y) (g rp) := ⟨le_of_lt hyb, le_of_lt hb⟩
      rcases intermediate_value_Icc' (le_of_lt hyrp) hg_cont.continuousOn hbmem with
        ⟨x, hxI, hxg⟩
      have hrpx : rp < x := by
        rcases lt_or_eq_of_le hxI.1 with hlt | heq
        · exact hlt
        · exfalso
          subst x
          linarith
      exact ⟨x, hrpx, hxg⟩
    have exists_left : g rm < b → ∃ x : ℝ, x < rm ∧ g x = b := by
      intro hb
      rcases ((hbot.eventually_gt_atTop b).and (eventually_lt_atBot rm)).exists with
        ⟨y, hyb, hyrm⟩
      have hbmem : b ∈ Set.Icc (g rm) (g y) := ⟨le_of_lt hb, le_of_lt hyb⟩
      rcases intermediate_value_Icc' (le_of_lt hyrm) hg_cont.continuousOn hbmem with
        ⟨x, hxI, hxg⟩
      have hxrm : x < rm := by
        rcases lt_or_eq_of_le hxI.2 with hlt | heq
        · exact hlt
        · exfalso
          subst x
          linarith
      exact ⟨x, hxrm, hxg⟩
    have exists_mid : g rm ≤ b → b ≤ g rp → ∃ x : ℝ, x ∈ Set.Icc rm rp ∧ g x = b := by
      intro hbmin hbmax
      rcases intermediate_value_Icc hrm_rp.le hg_cont.continuousOn
          (show b ∈ Set.Icc (g rm) (g rp) from ⟨hbmin, hbmax⟩) with
        ⟨x, hxI, hxg⟩
      exact ⟨x, hxI, hxg⟩
    constructor
    · intro hu
      by_contra hout
      have hbmin : g rm ≤ b := le_of_not_gt (by intro hb; exact hout (Or.inl hb))
      have hbmax : b ≤ g rp := le_of_not_gt (by intro hb; exact hout (Or.inr hb))
      rcases lt_or_eq_of_le hbmax with hblt | hbeq
      · rcases exists_right hblt with ⟨xr, hxrrp, hxr⟩
        rcases exists_mid hbmin hbmax with ⟨xm, hxmI, hxm⟩
        rcases hu with ⟨w, _hw, huw⟩
        have hxmw : xm = w := huw xm hxm
        have hxrw : xr = w := huw xr hxr
        have hxmr : xm = xr := hxmw.trans hxrw.symm
        have : xm < xr := lt_of_le_of_lt hxmI.2 hxrrp
        exact (ne_of_lt this) hxmr
      · rcases exists_left (by linarith) with ⟨xl, hxlrm, hxl⟩
        rcases hu with ⟨w, _hw, huw⟩
        have hxlw : xl = w := huw xl hxl
        have hrpw : rp = w := huw rp (by simp [hbeq])
        have hxlrp : xl = rp := hxlw.trans hrpw.symm
        have : xl < rp := hxlrm.trans hrm_rp
        exact (ne_of_lt this) hxlrp
    · intro h
      rcases h with hb | hb
      · have hb_rp : b < g rp := hb.trans hgrm_grp
        rcases exists_right hb_rp with ⟨x, hxrp, hxg⟩
        refine ⟨x, hxg, ?_⟩
        intro y hyg
        have hyrp : rp < y := by
          by_contra hy
          have hyle : y ≤ rp := le_of_not_gt hy
          have hge : g rm ≤ g y := hle_left_mid y hyle
          linarith
        exact hright.injOn
          (by simpa using le_of_lt hyrp : y ∈ Set.Ici rp)
          (by simpa using le_of_lt hxrp : x ∈ Set.Ici rp)
          (hyg.trans hxg.symm)
      · have hb_rm : g rm < b := hgrm_grp.trans hb
        rcases exists_left hb_rm with ⟨x, hxrm, hxg⟩
        refine ⟨x, hxg, ?_⟩
        intro y hyg
        have hyrm : y < rm := by
          by_contra hy
          have hyle : rm ≤ y := le_of_not_gt hy
          have hle : g y ≤ g rp := hle_mid_right y hyle
          linarith
        exact hleft.injOn
          (by simpa using le_of_lt hyrm : y ∈ Set.Iic rm)
          (by simpa using le_of_lt hxrm : x ∈ Set.Iic rm)
          (hyg.trans hxg.symm)
  have pos_small :
      ∀ {a b : ℝ}, 0 < a → a < 1 →
        ((∃! x : ℝ, a * x + b = Real.log (1 + x^2)) ↔
          (let rm := (1 - √(1 - a^2)) / a
           let rp := (1 + √(1 - a^2)) / a
           b < Real.log (1 + rm^2) - a * rm ∨
             b > Real.log (1 + rp^2) - a * rp)) := by
    intro a b ha0 ha1
    let s : ℝ := √(1 - a^2)
    let rm : ℝ := (1 - s) / a
    let rp : ℝ := (1 + s) / a
    let g : ℝ → ℝ := fun x => Real.log (1 + x^2) - a * x
    have ha_ne : a ≠ 0 := ha0.ne'
    have hpos1 : 0 < 1 - a^2 := by
      nlinarith [mul_pos ha0 (sub_pos.mpr ha1)]
    have hs_sq : s^2 = 1 - a^2 := by
      subst s
      exact Real.sq_sqrt (le_of_lt hpos1)
    have hs_pos : 0 < s := by
      subst s
      exact Real.sqrt_pos.2 hpos1
    have hrm_rp : rm < rp := by
      subst rm
      subst rp
      field_simp [ha_ne]
      nlinarith
    have hg_cont : Continuous g := by
      simpa [g] using cont_g a
    have hg_deriv : ∀ x : ℝ, deriv g x = 2 * x / (1 + x^2) - a := by
      intro x
      simpa [g] using deriv_g a x
    have hfactor : ∀ x : ℝ, 2 * x / (1 + x^2) - a =
        -(a * (x - rm) * (x - rp)) / (1 + x^2) := by
      intro x
      subst rm
      subst rp
      field_simp [ha_ne]
      ring_nf at hs_sq ⊢
      nlinarith
    have hleft : StrictAntiOn g (Set.Iic rm) := by
      apply strictAntiOn_of_deriv_neg (convex_Iic rm) hg_cont.continuousOn
      intro x hx
      rw [interior_Iic, Set.mem_Iio] at hx
      rw [hg_deriv x, hfactor x]
      have hden : 0 < 1 + x^2 := by nlinarith [sq_nonneg x]
      have hprod : 0 < a * (x - rm) * (x - rp) := by
        have hax : a * (x - rm) < 0 := mul_neg_of_pos_of_neg ha0 (sub_neg.mpr hx)
        exact mul_pos_of_neg_of_neg hax (sub_neg.mpr (hx.trans hrm_rp))
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hprod) hden
    have hmid : StrictMonoOn g (Set.Icc rm rp) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc rm rp) hg_cont.continuousOn
      intro x hx
      rw [interior_Icc, Set.mem_Ioo] at hx
      rw [hg_deriv x, hfactor x]
      have hden : 0 < 1 + x^2 := by nlinarith [sq_nonneg x]
      have hprod : a * (x - rm) * (x - rp) < 0 := by
        have hax : 0 < a * (x - rm) := mul_pos ha0 (sub_pos.mpr hx.1)
        exact mul_neg_of_pos_of_neg hax (sub_neg.mpr hx.2)
      exact div_pos (neg_pos.mpr hprod) hden
    have hright : StrictAntiOn g (Set.Ici rp) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici rp) hg_cont.continuousOn
      intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [hg_deriv x, hfactor x]
      have hden : 0 < 1 + x^2 := by nlinarith [sq_nonneg x]
      have hprod : 0 < a * (x - rm) * (x - rp) := by
        have hax : 0 < a * (x - rm) := mul_pos ha0 (sub_pos.mpr (hrm_rp.trans hx))
        exact mul_pos hax (sub_pos.mpr hx)
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hprod) hden
    have hlevel : (∃! x : ℝ, g x = b) ↔ b < g rm ∨ g rp < b :=
      level_shape hrm_rp hg_cont hleft hmid hright (tendsto_g_atTop ha0) (tendsto_g_atBot ha0)
    have heq : (∃! x : ℝ, a * x + b = Real.log (1 + x^2)) ↔ ∃! x : ℝ, g x = b := by
      exact existsUnique_congr fun x => by
        subst g
        constructor <;> intro hx <;> linarith
    simpa [g, rm, rp, gt_iff_lt] using heq.trans hlevel
  have single_neg :
      ∀ a b : ℝ,
        ((∃! x : ℝ, (-a) * x + b = Real.log (1 + x^2)) ↔
          (∃! x : ℝ, a * x + b = Real.log (1 + x^2))) := by
    intro a b
    refine (Equiv.neg ℝ).existsUnique_congr ?_
    intro x
    constructor <;> intro h <;>
      simpa [sq, mul_comm, mul_left_comm, mul_assoc] using h
  have large_nonneg :
      ∀ {a b : ℝ}, 1 ≤ a → ∃! x : ℝ, a * x + b = Real.log (1 + x^2) := by
    intro a b ha
    have unique_of_strictAnti :
        ∀ {c d : ℝ}, 0 < c →
          StrictAnti (fun x : ℝ => Real.log (1 + x^2) - c * x) →
          ∃! x : ℝ, c * x + d = Real.log (1 + x^2) := by
      intro c d hc hanti
      let g : ℝ → ℝ := fun x => Real.log (1 + x^2) - c * x
      have hlevel : ∃! x : ℝ, g x = d := by
        rcases (((tendsto_g_atBot hc).eventually_gt_atTop d).and
            (eventually_lt_atBot (0 : ℝ))).exists with ⟨y, hyb, hy0⟩
        rcases (((tendsto_g_atTop hc).eventually_lt_atBot d).and
            (eventually_gt_atTop (0 : ℝ))).exists with ⟨z, hzb, hz0⟩
        have hyz : y ≤ z := le_of_lt (hy0.trans hz0)
        have hbmem : d ∈ Set.Icc (g z) (g y) := ⟨le_of_lt hzb, le_of_lt hyb⟩
        have hgcont : Continuous g := by simpa [g] using cont_g c
        rcases intermediate_value_Icc' hyz hgcont.continuousOn hbmem with ⟨x, _hxI, hxg⟩
        refine ⟨x, hxg, ?_⟩
        intro w hw
        exact hanti.injective (hw.trans hxg.symm)
      exact (existsUnique_congr (fun x => by
        subst g
        constructor <;> intro hx <;> linarith)).2 hlevel
    rcases lt_or_eq_of_le ha with hgt | heq
    · have hanti : StrictAnti (fun x : ℝ => Real.log (1 + x^2) - a * x) := by
        apply strictAnti_of_deriv_neg
        intro x
        rw [deriv_g a x]
        have hden : 0 < 1 + x^2 := by nlinarith [sq_nonneg x]
        have hle : 2 * x / (1 + x^2) ≤ 1 := by
          rw [div_le_one hden]
          nlinarith [sq_nonneg (x - 1)]
        linarith
      exact unique_of_strictAnti (by linarith) hanti
    · subst a
      have hanti : StrictAnti (fun x : ℝ => Real.log (1 + x^2) - (1 : ℝ) * x) := by
        let g : ℝ → ℝ := fun x => Real.log (1 + x^2) - x
        have hg_cont' : Continuous g := by simpa [g] using cont_g 1
        have hg_deriv' : ∀ x : ℝ, deriv g x = 2 * x / (1 + x^2) - 1 := by
          intro x
          simpa [g] using deriv_g 1 x
        have hleft : StrictAntiOn g (Set.Iic (1 : ℝ)) := by
          apply strictAntiOn_of_deriv_neg (convex_Iic (1 : ℝ)) hg_cont'.continuousOn
          intro x hx
          rw [interior_Iic, Set.mem_Iio] at hx
          rw [hg_deriv' x]
          have hden : 0 < 1 + x^2 := by nlinarith [sq_nonneg x]
          have hlt : 2 * x / (1 + x^2) < 1 := by
            rw [div_lt_one hden]
            nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hx))]
          linarith
        have hright : StrictAntiOn g (Set.Ici (1 : ℝ)) := by
          apply strictAntiOn_of_deriv_neg (convex_Ici (1 : ℝ)) hg_cont'.continuousOn
          intro x hx
          rw [interior_Ici, Set.mem_Ioi] at hx
          rw [hg_deriv' x]
          have hden : 0 < 1 + x^2 := by nlinarith [sq_nonneg x]
          have hlt : 2 * x / (1 + x^2) < 1 := by
            rw [div_lt_one hden]
            nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hx))]
          linarith
        have hanti' : StrictAnti g := by
          intro x y hxy
          by_cases hy : y ≤ 1
          · exact hleft (by exact hxy.le.trans hy : x ∈ Set.Iic (1 : ℝ))
              (by exact hy : y ∈ Set.Iic (1 : ℝ)) hxy
          · by_cases hx : 1 ≤ x
            · exact hright (by exact hx : x ∈ Set.Ici (1 : ℝ))
                (by exact hx.trans hxy.le : y ∈ Set.Ici (1 : ℝ)) hxy
            · have hx1 : x < 1 := lt_of_not_ge hx
              have h1y : 1 < y := lt_of_not_ge hy
              have h1x : g 1 < g x := hleft
                (by exact le_of_lt hx1 : x ∈ Set.Iic (1 : ℝ))
                (by simp : (1 : ℝ) ∈ Set.Iic (1 : ℝ)) hx1
              have hy1 : g y < g 1 := hright
                (by simp : (1 : ℝ) ∈ Set.Ici (1 : ℝ))
                (by exact le_of_lt h1y : y ∈ Set.Ici (1 : ℝ)) h1y
              exact hy1.trans h1x
        simpa [g] using hanti'
      simpa using unique_of_strictAnti (c := (1 : ℝ)) (d := b) zero_lt_one hanti
  ext p
  rcases p with ⟨a, b⟩
  simp only [Set.mem_setOf_eq]
  by_cases ha0 : a = 0
  · subst a
    constructor
    · intro h
      left
      exact ⟨rfl, (zero_case b).1 h⟩
    · intro h
      have hb : b = 0 := by
        rcases h with h0 | h
        · exact h0.2
        · rcases h with hlarge | hsmall
          · norm_num at hlarge
          · rcases hsmall with ⟨hpos, _hlt, _hrest⟩
            norm_num at hpos
      exact (zero_case b).2 hb
  · by_cases hnonneg : 0 ≤ a
    · have ha_pos : 0 < a := lt_of_le_of_ne hnonneg (Ne.symm ha0)
      by_cases hlarge : 1 ≤ a
      · have hsingle : ∃! x : ℝ, a * x + b = Real.log (1 + x^2) :=
          large_nonneg hlarge
        constructor
        · intro _h
          exact Or.inr (Or.inl (by simpa [abs_of_nonneg hnonneg] using hlarge))
        · intro _h
          exact hsingle
      · have ha_lt1 : a < 1 := lt_of_not_ge hlarge
        have hiff := pos_small (a := a) (b := b) ha_pos ha_lt1
        simpa [ha0, abs_of_pos ha_pos, hlarge, ha_pos, ha_lt1, gt_iff_lt] using hiff
    · have ha_neg : a < 0 := lt_of_not_ge hnonneg
      let A : ℝ := -a
      have hApos : 0 < A := by
        subst A
        exact neg_pos.mpr ha_neg
      by_cases hlarge : 1 ≤ A
      · have hsingleA : ∃! x : ℝ, A * x + b = Real.log (1 + x^2) :=
          large_nonneg hlarge
        have hsingle : ∃! x : ℝ, a * x + b = Real.log (1 + x^2) := by
          have hs : ((∃! x : ℝ, a * x + b = Real.log (1 + x^2)) ↔
              (∃! x : ℝ, A * x + b = Real.log (1 + x^2))) := by
            simpa [A] using single_neg A b
          exact hs.2 hsingleA
        constructor
        · intro _h
          exact Or.inr (Or.inl (by simpa [A, abs_of_neg ha_neg] using hlarge))
        · intro _h
          exact hsingle
      · have hAlt1 : A < 1 := lt_of_not_ge hlarge
        have hsym : ((∃! x : ℝ, a * x + b = Real.log (1 + x^2)) ↔
            (∃! x : ℝ, A * x + b = Real.log (1 + x^2))) := by
          have hs := single_neg A b
          simpa [A] using hs
        have hpos := pos_small (a := A) (b := b) hApos hAlt1
        have hcond :
            ((let rm := (1 - √(1 - A^2)) / A
              let rp := (1 + √(1 - A^2)) / A
              b < Real.log (1 + rm^2) - A * rm ∨
                b > Real.log (1 + rp^2) - A * rp) ↔
             (let rm := (1 - √(1 - a^2)) / a
              let rp := (1 + √(1 - a^2)) / a
              b < Real.log (1 + rm^2) - a * rm ∨
                b > Real.log (1 + rp^2) - a * rp)) := by
          subst A
          simp
          ring_nf
        have hiff := hsym.trans (hpos.trans hcond)
        simpa [ha0, A, abs_of_neg ha_neg, hlarge, hApos, hAlt1, gt_iff_lt] using hiff
