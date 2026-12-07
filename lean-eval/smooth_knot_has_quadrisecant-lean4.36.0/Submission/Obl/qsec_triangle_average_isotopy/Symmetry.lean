import Submission.Obl.qsec_triangle_average_isotopy.Isotopy

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant (period_pos)

namespace Submission.Obl.qsec_triangle_average_isotopy

lemma symmetric_inj {x y : ℝ → ℝ} (hxp : Function.Periodic x period)
    (hyp : Function.Periodic y period) (hxo : ∀ t, x (-t) = -x t)
    (hye : ∀ t, y (-t) = y t)
    (hxpos : ∀ t ∈ Set.Ioo 0 Real.pi, 0 < x t)
    (hi : Set.InjOn (fun t => (x t,y t)) (Set.Icc 0 Real.pi)) :
    Set.InjOn (fun t => (x t,y t)) (Set.Ico 0 period) := by
  have hx0 : x 0 = 0 := by have := hxo 0; simp only [neg_zero] at this; linarith
  have hxπ : x Real.pi = 0 := by
    have h := hxp (-Real.pi)
    rw [show -Real.pi + period = Real.pi by unfold period; ring, hxo] at h
    linarith
  have hxnn : ∀ t ∈ Set.Icc 0 Real.pi, 0 ≤ x t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact hx0.ge
    rcases ht.2.eq_or_lt with rfl | htπ
    · exact hxπ.ge
    exact (hxpos t ⟨ht0,htπ⟩).le
  have hreflect (t : ℝ) : x (period - t) = -x t ∧ y (period - t) = y t := by
    rw [show period - t = -t + period by ring, hxp, hyp, hxo, hye]
    exact ⟨rfl,rfl⟩
  have hcross : ∀ a ∈ Set.Icc 0 Real.pi, ∀ b ∈ Set.Ioo Real.pi period,
      (x a,y a) ≠ (x b,y b) := by
    intro a ha b hb he
    have he1 : x a = x b := congrArg Prod.fst he
    have hp := hxpos (period - b) ⟨by linarith [hb.2], by unfold period at *; linarith [hb.1]⟩
    rw [(hreflect b).1] at hp
    linarith [hxnn a ha]
  intro a ha b hb he
  by_cases haπ : a ≤ Real.pi
  · by_cases hbπ : b ≤ Real.pi
    · exact hi ⟨ha.1,haπ⟩ ⟨hb.1,hbπ⟩ he
    · exact (hcross a ⟨ha.1,haπ⟩ b ⟨lt_of_not_ge hbπ,hb.2⟩ he).elim
  · by_cases hbπ : b ≤ Real.pi
    · exact (hcross b ⟨hb.1,hbπ⟩ a ⟨lt_of_not_ge haπ,ha.2⟩ he.symm).elim
    · have h : period - a = period - b := by
        apply hi
        · constructor <;> unfold period at * <;> linarith [ha.2]
        · constructor <;> unfold period at * <;> linarith [hb.2]
        · apply Prod.ext
          · change x (period - a) = x (period - b)
            rw [(hreflect a).1, (hreflect b).1]
            exact congrArg Neg.neg (congrArg Prod.fst he)
          · change y (period - a) = y (period - b)
            rw [(hreflect a).2, (hreflect b).2]
            exact congrArg Prod.snd he
      linarith

lemma symmetric_regular {x y : ℝ → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hxp : Function.Periodic x period) (hyp : Function.Periodic y period)
    (hxo : ∀ t, x (-t) = -x t) (hye : ∀ t, y (-t) = y t)
    (hxpos : ∀ t ∈ Set.Ioo 0 Real.pi, 0 < x t)
    (hi : Set.InjOn (fun t => (x t,y t)) (Set.Icc 0 Real.pi))
    (hreg : ∀ t ∈ Set.Icc 0 Real.pi, (deriv x t,deriv y t) ≠ (0,0)) :
    Regular (fun t => (x t,y t)) := by
  have hd (t : ℝ) : deriv (fun t => (x t,y t)) t = (deriv x t,deriv y t) :=
    ((hx.differentiable_one t).hasDerivAt.prodMk (hy.differentiable_one t).hasDerivAt).deriv
  have hper : Function.Periodic (fun t => (x t,y t)) period := fun t => Prod.ext (hxp t) (hyp t)
  refine ⟨hx.prodMk hy, hper, symmetric_inj hxp hyp hxo hye hxpos hi, ?_⟩
  have hdp : Function.Periodic (deriv (fun t => (x t,y t))) period := by
    intro t
    rw [← deriv_comp_add_const, hper.funext]
  have hdx (t : ℝ) : deriv x (-t) = deriv x t := by
    have h := congrArg (fun f : ℝ → ℝ => deriv f t) (funext hxo)
    rw [deriv_comp_neg] at h
    change -deriv x (-t) = deriv (-x) t at h
    rw [deriv.neg] at h
    linarith
  have hdy (t : ℝ) : deriv y (-t) = -deriv y t := by
    have h := congrArg (fun f : ℝ → ℝ => deriv f t) (funext hye)
    rw [deriv_comp_neg] at h
    linarith
  intro t
  obtain ⟨u, hu, he⟩ := hdp.exists_mem_Ico₀ period_pos t
  rw [he]
  by_cases huπ : u ≤ Real.pi
  · rw [hd]
    exact hreg u ⟨hu.1,huπ⟩
  · intro hzero
    have hdneg : deriv (fun t => (x t,y t)) (period - u) =
        (deriv x u,-deriv y u) := by
      rw [show period - u = -u + period by ring, hdp, hd, hdx, hdy]
    have hu' : period - u ∈ Set.Icc 0 Real.pi := by
      constructor <;> unfold period at * <;> linarith [hu.2]
    apply hreg (period - u) hu'
    have hzero' : (deriv x u,deriv y u) = (0,0) := by simpa only [hd, Prod.zero_eq_mk] using hzero
    have he' : (deriv x (period - u),deriv y (period - u)) =
        (deriv x u,-deriv y u) := by simpa only [hd] using hdneg
    rw [he', show deriv x u = 0 from congrArg Prod.fst hzero',
      show deriv y u = 0 from congrArg Prod.snd hzero', neg_zero]

lemma half_inj_of_derivatives {x y : ℝ → ℝ} {A : ℝ}
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y) (hA : 0 < A) (hAπ : A < Real.pi)
    (hyd : ∀ t ∈ Set.Ioo 0 A, deriv y t < 0)
    (hydd : ∀ t ∈ Set.Ioo 0 Real.pi, deriv y t ≤ 0)
    (hxd : ∀ t ∈ Set.Ioo A Real.pi, deriv x t < 0) :
    Set.InjOn (fun t => (x t,y t)) (Set.Icc 0 Real.pi) := by
  have hya : AntitoneOn y (Set.Icc 0 Real.pi) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hy.continuous.continuousOn
      hy.differentiable_one.differentiableOn (by simpa only [interior_Icc] using hydd)
  have hys : StrictAntiOn y (Set.Icc 0 A) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hy.continuous.continuousOn
      (by simpa only [interior_Icc] using hyd)
  have hxs : StrictAntiOn x (Set.Icc A Real.pi) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hx.continuous.continuousOn
      (by simpa only [interior_Icc] using hxd)
  have hneq : ∀ a ∈ Set.Icc 0 Real.pi, ∀ b ∈ Set.Icc 0 Real.pi, a < b →
      (x a,y a) ≠ (x b,y b) := by
    intro a ha b hb hab he
    obtain ⟨he1,he2⟩ := Prod.mk.inj he
    by_cases haA : a < A
    · by_cases hbA : b ≤ A
      · have := hys ⟨ha.1,haA.le⟩ ⟨hb.1,hbA⟩ hab
        linarith
      · have := hys ⟨ha.1,haA.le⟩ ⟨hA.le,le_rfl⟩ haA
        have := hya ⟨hA.le,hAπ.le⟩ hb (le_of_not_ge hbA)
        linarith
    · have := hxs ⟨le_of_not_gt haA,ha.2⟩ ⟨by linarith,hb.2⟩ hab
      linarith
  intro a ha b hb he
  rcases lt_trichotomy a b with h | h | h
  · exact (hneq a ha b hb h he).elim
  · exact h
  · exact (hneq b hb a ha h he.symm).elim

lemma symmetric_isotopy {x y : ℝ → ℝ} (hr : Regular (fun t => (x t,y t)))
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hxo : ∀ t, x (-t) = -x t) (hye : ∀ t, y (-t) = y t)
    (hxpos : ∀ t ∈ Set.Ioo 0 Real.pi, 0 < x t)
    (hyd : ∀ t ∈ Set.Ioo 0 Real.pi, deriv y t ≤ 0)
    (hx0 : 0 < deriv x 0) (hxπ : deriv x Real.pi < 0) :
    Isotopic (fun t => (x t,y t)) (fun t => (Real.sin t,Real.cos t)) := by
  let X : ℝ → ℝ → ℝ := fun t s => (1 - s) * x t + s * Real.sin t
  let Y : ℝ → ℝ → ℝ := fun t s => (1 - s) * y t + s * Real.cos t
  have hxC (s : ℝ) : ContDiff ℝ 1 (fun t => X t s) := by dsimp [X]; fun_prop
  have hyC (s : ℝ) : ContDiff ℝ 1 (fun t => Y t s) := by dsimp [Y]; fun_prop
  have hXd (t s : ℝ) : HasDerivAt (fun t => X t s)
      ((1 - s) * deriv x t + s * Real.cos t) t :=
    ((hx.differentiable_one t).hasDerivAt.const_mul _).add
      ((Real.hasDerivAt_sin t).const_mul _)
  have hYd (t s : ℝ) : HasDerivAt (fun t => Y t s)
      ((1 - s) * deriv y t - s * Real.sin t) t := by
    convert ((hy.differentiable_one t).hasDerivAt.const_mul (1 - s)).add
      ((Real.hasDerivAt_cos t).const_mul s) using 1 <;> ring
  have hxp : Function.Periodic x period := fun t => congrArg Prod.fst (hr.2.1 t)
  have hyp : Function.Periodic y period := fun t => congrArg Prod.snd (hr.2.1 t)
  have hdata (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      Regular (fun t => (X t s,Y t s)) := by
    rcases hs.1.eq_or_lt with rfl | hspos
    · simpa only [X,Y,sub_zero,one_mul,zero_mul,add_zero] using hr
    have hYn (t : ℝ) (ht : t ∈ Set.Ioo 0 Real.pi) : deriv (fun t => Y t s) t < 0 := by
      rw [(hYd _ _).deriv]
      have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) (hyd t ht)
      have hp := mul_pos hspos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
      linarith
    have hanti : StrictAntiOn (fun t => Y t s) (Set.Icc 0 Real.pi) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) (hyC s).continuous.continuousOn
        (by simpa only [interior_Icc] using hYn)
    apply symmetric_regular (hxC s) (hyC s)
    · intro t
      dsimp [X]
      rw [hxp t]
      simp [period, Real.sin_add_two_pi]
    · intro t
      dsimp [Y]
      rw [hyp t]
      simp [period, Real.cos_add_two_pi]
    · intro t
      dsimp [X]
      rw [hxo, Real.sin_neg]
      ring
    · intro t
      dsimp [Y]
      rw [hye, Real.cos_neg]
    · intro t ht
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hs.2) (hxpos t ht).le)
        (mul_pos hspos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2))
    · intro a ha b hb he
      exact hanti.injOn ha hb (congrArg Prod.snd he)
    · intro t ht he
      rcases ht.1.eq_or_lt with rfl | ht0
      · have hd0 : 0 < deriv (fun t => X t s) 0 := by
          rw [(hXd _ _).deriv, Real.cos_zero, mul_one]
          exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hx0.le) hspos
        exact hd0.ne' (congrArg Prod.fst he)
      rcases ht.2.eq_or_lt with rfl | htπ
      · have hdπ : deriv (fun t => X t s) Real.pi < 0 := by
          rw [(hXd _ _).deriv, Real.cos_pi, mul_neg_one]
          have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hxπ.le
          linarith
        exact hdπ.ne (congrArg Prod.fst he)
      · exact (hYn t ⟨ht0,htπ⟩).ne (congrArg Prod.snd he)
  refine ⟨fun t s => (X t s,Y t s), ?_, fun s => (hxC s).prodMk (hyC s), ?_, hdata, ?_, ?_⟩
  · dsimp [X,Y]
    fun_prop
  · have he : (fun p : ℝ × ℝ => deriv (fun t => (X t p.2,Y t p.2)) p.1) =
        fun p => ((1-p.2) * deriv x p.1 + p.2 * Real.cos p.1,
          (1-p.2) * deriv y p.1 - p.2 * Real.sin p.1) := by
      funext p
      exact ((hXd p.1 p.2).prodMk (hYd p.1 p.2)).deriv
    rw [he]
    have hx' := hx.continuous_deriv le_rfl
    have hy' := hy.continuous_deriv le_rfl
    fun_prop
  · intro t
    simp [X,Y]
  · intro t
    simp [X,Y]

end Submission.Obl.qsec_triangle_average_isotopy
