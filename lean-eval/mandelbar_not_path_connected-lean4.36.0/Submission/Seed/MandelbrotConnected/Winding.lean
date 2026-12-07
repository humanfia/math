import Submission.Port.RealIrreducible
import Mathlib

-- v4.36 port: noncomputable section
noncomputable section


namespace Submission.Seed.MandelbrotConnected.Winding

open Function Set
open scoped unitInterval

noncomputable section

/-- One period of the complex exponential. -/
private def expPeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem expPeriod_ne_zero : expPeriod ≠ 0 := by
  simp [expPeriod, Real.pi_ne_zero]

private theorem exp_int_mul_period (n : ℤ) :
    Complex.exp ((n : ℂ) * expPeriod) = 1 := by
  rw [Complex.exp_int_mul]
  simp [expPeriod, Complex.exp_mul_I]

/-- A logarithmic lift of a nonvanishing circle map, with its endpoint
displacement recorded as an integer. -/
def HasWinding (g : C(Circle, ℂ)) (n : ℤ) : Prop :=
  ∃ L : C(ℝ, ℂ),
    (∀ t, Complex.exp (L t) = g (Circle.exp t)) ∧
      L Real.pi = L (-Real.pi) + (n : ℂ) * expPeriod

theorem exists_hasWinding (g : C(Circle, ℂ)) (hg : ∀ z, g z ≠ 0) :
    ∃ n : ℤ, HasWinding g n := by
  let f : C(ℝ, ℂ) := g.comp Circle.exp
  have hf0 : f 0 ≠ 0 := hg _
  obtain ⟨L, hL, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
      (a₀ := (0 : ℝ)) (e₀ := Complex.log (f 0)) (Complex.exp_log hf0)
      (fun t ↦ by
        change f t ≠ 0
        simpa [f] using hg (Circle.exp t))
  have hlift (t : ℝ) : Complex.exp (L t) = g (Circle.exp t) := by
    simpa only [f, ContinuousMap.coe_comp, ContinuousMap.coe_mk,
      Function.comp_apply] using congrFun hL.2 t
  have hcircle : Circle.exp Real.pi = Circle.exp (-Real.pi) := by
    apply Circle.exp_eq_exp.mpr
    refine ⟨1, by norm_num; ring⟩
  have hexp : Complex.exp (L Real.pi) = Complex.exp (L (-Real.pi)) := by
    rw [hlift, hlift, hcircle]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  exact ⟨n, L, hlift, by simpa only [expPeriod] using hn⟩

theorem hasWinding_unique {g : C(Circle, ℂ)} {n m : ℤ}
    (hg : ∀ z, g z ≠ 0) (hn : HasWinding g n) (hm : HasWinding g m) :
    n = m := by
  obtain ⟨L, hLlift, hLend⟩ := hn
  obtain ⟨K, hKlift, hKend⟩ := hm
  have hexp0 : Complex.exp (L 0) = Complex.exp (K 0) := by
    rw [hLlift, hKlift]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp0
  let K' : C(ℝ, ℂ) :=
    ⟨fun t ↦ K t + (k : ℂ) * expPeriod,
      K.continuous.add continuous_const⟩
  have hK'lift (t : ℝ) : Complex.exp (K' t) = g (Circle.exp t) := by
    rw [show K' t = K t + (k : ℂ) * expPeriod by rfl,
      Complex.exp_add, exp_int_mul_period, mul_one, hKlift]
  let f : C(ℝ, ℂ) := g.comp Circle.exp
  have he0 : Complex.exp (L 0) = f 0 := by simpa [f] using hLlift 0
  obtain ⟨_, _, huniq⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
      (a₀ := (0 : ℝ)) (e₀ := L 0) he0
      (fun t ↦ by
        change f t ≠ 0
        simpa [f] using hg (Circle.exp t))
  have hLK : L = K' :=
    (huniq L ⟨rfl, by
      funext t
      simpa [f] using hLlift t⟩).trans
      (huniq K' ⟨by
        change K 0 + (k : ℂ) * expPeriod = L 0
        simpa only [expPeriod] using hk.symm, by
        funext t
        simpa [f] using hK'lift t⟩).symm
  have hdiff : L Real.pi - L (-Real.pi) =
      K Real.pi - K (-Real.pi) := by
    have h :=
      congrArg (fun Q : C(ℝ, ℂ) ↦ Q Real.pi - Q (-Real.pi)) hLK
    simpa only [K', ContinuousMap.coe_mk, add_sub_add_right_eq_sub] using h
  rw [hLend, hKend] at hdiff
  simp only [add_sub_cancel_left] at hdiff
  have hcast : (n : ℂ) = (m : ℂ) :=
    mul_right_cancel₀ expPeriod_ne_zero hdiff
  exact_mod_cast hcast

/-- The winding number of a nonvanishing continuous circle map. -/
def winding (g : C(Circle, ℂ)) (hg : ∀ z, g z ≠ 0) : ℤ :=
  Classical.choose (exists_hasWinding g hg)

theorem winding_spec (g : C(Circle, ℂ)) (hg : ∀ z, g z ≠ 0) :
    HasWinding g (winding g hg) :=
  Classical.choose_spec (exists_hasWinding g hg)

theorem winding_eq_of_hasWinding {g : C(Circle, ℂ)}
    (hg : ∀ z, g z ≠ 0) {n : ℤ} (hn : HasWinding g n) :
    winding g hg = n :=
  hasWinding_unique hg (winding_spec g hg) hn

theorem winding_congr {g h : C(Circle, ℂ)} (hgh : g = h)
    (hg : ∀ z, g z ≠ 0) (hh : ∀ z, h z ≠ 0) :
    winding g hg = winding h hh := by
  subst h
  rfl

theorem hasWinding_mul {g h : C(Circle, ℂ)} {n m : ℤ}
    (hg : HasWinding g n) (hh : HasWinding h m) :
    HasWinding (g * h) (n + m) := by
  obtain ⟨G, hGlift, hGend⟩ := hg
  obtain ⟨H, hHlift, hHend⟩ := hh
  refine ⟨G + H, ?_, ?_⟩
  · intro t
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply,
      Complex.exp_add, hGlift, hHlift]
  · simp only [ContinuousMap.add_apply, hGend, hHend, Int.cast_add]
    ring

theorem winding_mul (g h : C(Circle, ℂ)) (hg : ∀ z, g z ≠ 0)
    (hh : ∀ z, h z ≠ 0) :
    winding (g * h) (fun z ↦ mul_ne_zero (hg z) (hh z)) =
      winding g hg + winding h hh := by
  apply winding_eq_of_hasWinding
  exact hasWinding_mul (winding_spec g hg) (winding_spec h hh)

/-- Pointwise integer powers of a nonvanishing continuous complex map. -/
def zpowMap (g : C(Circle, ℂ)) (hg : ∀ z, g z ≠ 0)
    (n : ℤ) : C(Circle, ℂ) :=
  ⟨fun z ↦ g z ^ n, g.continuous.zpow₀ n fun z ↦ Or.inl (hg z)⟩

@[simp]
theorem zpowMap_apply (g : C(Circle, ℂ)) (hg : ∀ z, g z ≠ 0)
    (n : ℤ) (z : Circle) :
    zpowMap g hg n z = g z ^ n := rfl

theorem zpowMap_ne_zero (g : C(Circle, ℂ)) (hg : ∀ z, g z ≠ 0)
    (n : ℤ) (z : Circle) :
    zpowMap g hg n z ≠ 0 :=
  zpow_ne_zero n (hg z)

theorem hasWinding_zpow {g : C(Circle, ℂ)} {d : ℤ}
    (hg : ∀ z, g z ≠ 0) (hd : HasWinding g d) (n : ℤ) :
    HasWinding (zpowMap g hg n) (n * d) := by
  obtain ⟨G, hGlift, hGend⟩ := hd
  let L : C(ℝ, ℂ) :=
    ⟨fun t ↦ (n : ℂ) * G t, continuous_const.mul G.continuous⟩
  refine ⟨L, ?_, ?_⟩
  · intro t
    change Complex.exp ((n : ℂ) * G t) = g (Circle.exp t) ^ n
    rw [Complex.exp_int_mul, hGlift]
  · change (n : ℂ) * G Real.pi =
      (n : ℂ) * G (-Real.pi) + ((n * d : ℤ) : ℂ) * expPeriod
    rw [hGend]
    push_cast
    ring

theorem winding_zpow (g : C(Circle, ℂ)) (hg : ∀ z, g z ≠ 0)
    (n : ℤ) :
    winding (zpowMap g hg n) (zpowMap_ne_zero g hg n) =
      n * winding g hg := by
  apply winding_eq_of_hasWinding
  exact hasWinding_zpow hg (winding_spec g hg) n

/-- The tautological inclusion of the unit circle in the complex plane. -/
def circleCoe : C(Circle, ℂ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

@[simp]
theorem circleCoe_apply (z : Circle) : circleCoe z = (z : ℂ) := rfl

theorem circleCoe_ne_zero (z : Circle) : circleCoe z ≠ 0 :=
  Circle.coe_ne_zero z

theorem winding_circleCoe : winding circleCoe circleCoe_ne_zero = 1 := by
  apply winding_eq_of_hasWinding
  let L : C(ℝ, ℂ) := ⟨fun t ↦ (t : ℂ) * Complex.I, by fun_prop⟩
  refine ⟨L, ?_, ?_⟩
  · intro t
    rfl
  · dsimp only [L, ContinuousMap.coe_mk]
    dsimp [expPeriod]
    push_cast
    ring

/-- Multiplication by a fixed nonzero scalar does not change winding. -/
def constMulMap (a : ℂ) (g : C(Circle, ℂ)) : C(Circle, ℂ) :=
  ContinuousMap.const Circle a * g

theorem constMulMap_ne_zero {a : ℂ} (ha : a ≠ 0)
    (g : C(Circle, ℂ)) (hg : ∀ z, g z ≠ 0) (z : Circle) :
    constMulMap a g z ≠ 0 :=
  mul_ne_zero ha (hg z)

theorem winding_constMulMap {a : ℂ} (ha : a ≠ 0)
    (g : C(Circle, ℂ)) (hg : ∀ z, g z ≠ 0) :
    winding (constMulMap a g) (constMulMap_ne_zero ha g hg) =
      winding g hg := by
  let c : C(Circle, ℂ) := ContinuousMap.const Circle a
  have hc : ∀ z, c z ≠ 0 := fun _ ↦ ha
  have hcwind : winding c hc = 0 := by
    apply winding_eq_of_hasWinding
    refine ⟨ContinuousMap.const ℝ (Complex.log a), ?_, ?_⟩
    · intro t
      simpa [c] using Complex.exp_log ha
    · simp
  change winding (c * g) _ = _
  rw [winding_mul c g hc hg, hcwind, zero_add]

/-- Winding is unchanged through a nonvanishing homotopy of circle maps. -/
theorem winding_homotopy (H : C(I × Circle, ℂ))
    (hH : ∀ x, H x ≠ 0) :
    let g₀ : C(Circle, ℂ) :=
      H.comp (ContinuousMap.const Circle (0 : I) |>.prodMk
        (ContinuousMap.id Circle))
    let g₁ : C(Circle, ℂ) :=
      H.comp (ContinuousMap.const Circle (1 : I) |>.prodMk
        (ContinuousMap.id Circle))
    winding g₀ (fun z ↦ hH (0, z)) =
      winding g₁ (fun z ↦ hH (1, z)) := by
  dsimp only
  let g₀ : C(Circle, ℂ) :=
    H.comp (ContinuousMap.const Circle (0 : I) |>.prodMk
      (ContinuousMap.id Circle))
  let g₁ : C(Circle, ℂ) :=
    H.comp (ContinuousMap.const Circle (1 : I) |>.prodMk
      (ContinuousMap.id Circle))
  let n := winding g₀ (fun z ↦ hH (0, z))
  obtain ⟨L, hLlift, hLend⟩ :=
    winding_spec g₀ (fun z ↦ hH (0, z))
  let base : C(I × ℝ, {z : ℂ // z ≠ 0}) :=
    { toFun := fun x ↦ ⟨H (x.1, Circle.exp x.2), hH _⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact H.continuous.comp
          (continuous_fst.prodMk
            (Circle.exp.continuous.comp continuous_snd)) }
  let start : C(ℝ, ℂ) := L
  have hstart (t : ℝ) :
      base (0, t) =
        (fun z : ℂ ↦
          (⟨Complex.exp z, Complex.exp_ne_zero z⟩ :
            {z : ℂ // z ≠ 0})) (start t) := by
    apply Subtype.ext
    simpa [base, start, g₀] using (hLlift t).symm
  let lift : C(I × ℝ, ℂ) :=
    Complex.isCoveringMap_exp.liftHomotopy base start hstart
  have hlifts :
      (fun z : ℂ ↦
          (⟨Complex.exp z, Complex.exp_ne_zero z⟩ :
            {z : ℂ // z ≠ 0})) ∘ lift = base :=
    Complex.isCoveringMap_exp.liftHomotopy_lifts base start hstart
  have hzero (t : ℝ) : lift (0, t) = L t :=
    Complex.isCoveringMap_exp.liftHomotopy_zero base start hstart t
  let A : C(I, ℂ) :=
    ⟨fun s ↦ lift (s, Real.pi),
      lift.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let B : C(I, ℂ) :=
    ⟨fun s ↦ lift (s, -Real.pi) + (n : ℂ) * expPeriod,
      (lift.continuous.comp
        (continuous_id.prodMk continuous_const)).add continuous_const⟩
  have hABzero : A 0 = B 0 := by
    change lift (0, Real.pi) =
      lift (0, -Real.pi) + (n : ℂ) * expPeriod
    rw [hzero, hzero]
    exact hLend
  have hexp (s : I) : Complex.exp (A s) = Complex.exp (B s) := by
    change Complex.exp (lift (s, Real.pi)) =
      Complex.exp (lift (s, -Real.pi) + (n : ℂ) * expPeriod)
    rw [Complex.exp_add, exp_int_mul_period, mul_one]
    have hp :
        Complex.exp (lift (s, Real.pi)) =
          H (s, Circle.exp Real.pi) := by
      simpa [base, Function.comp_apply] using
        congrArg Subtype.val (congrFun hlifts (s, Real.pi))
    have hm :
        Complex.exp (lift (s, -Real.pi)) =
          H (s, Circle.exp (-Real.pi)) := by
      simpa [base, Function.comp_apply] using
        congrArg Subtype.val (congrFun hlifts (s, -Real.pi))
    rw [hp, hm]
    congr 2
    apply Circle.exp_eq_exp.mpr
    refine ⟨1, by norm_num; ring⟩
  have hAB : A = B := by
    ext s
    exact congrFun
      (Complex.isCoveringMap_exp.eq_of_comp_eq
        A.continuous B.continuous
        (by
          funext u
          apply Subtype.ext
          exact hexp u)
        (0 : I) hABzero) s
  have hend :
      lift (1, Real.pi) =
        lift (1, -Real.pi) + (n : ℂ) * expPeriod := by
    have := congrArg (fun Q : C(I, ℂ) ↦ Q 1) hAB
    simpa [A, B] using this
  apply (winding_eq_of_hasWinding (fun z ↦ hH (1, z)) ?_).symm
  refine ⟨⟨fun t ↦ lift (1, t),
    lift.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ?_, hend⟩
  intro t
  have h :=
    congrArg Subtype.val (congrFun hlifts (1, t))
  simpa [base, g₁] using h

end

end Submission.Seed.MandelbrotConnected.Winding
