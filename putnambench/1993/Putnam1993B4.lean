import Mathlib

open Set MeasureTheory intervalIntegral

/--
The function $K(x,y)$ is positive and continuous for $0 \leq x \leq 1,0 \leq y \leq 1$, and the functions $f(x)$ and $g(x)$ are positive and continuous for $0 \leq x \leq 1$. Suppose that for all $x$, $0 \leq x \leq 1$, $\int_0^1 f(y)K(x,y)\,dy=g(x)$ and $\int_0^1 g(y)K(x,y)\,dy=f(x)$. Show that $f(x)=g(x)$ for $0 \leq x \leq 1$.
-/
theorem putnam_1993_b4
(K : ℝ × ℝ → ℝ)
(f g : ℝ → ℝ)
(Kpos : ∀ x y : Set.Icc (0 : ℝ) 1, K (x, y) > 0)
(Kcont : ContinuousOn K {(x, y) : ℝ × ℝ | x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1})
(fgpos : ∀ x : Set.Icc (0 : ℝ) 1, f x > 0 ∧ g x > 0)
(fgcont : ContinuousOn f (Set.Icc 0 1) ∧ ContinuousOn g (Set.Icc 0 1))
(fgint : ∀ x : Set.Icc (0 : ℝ) 1, (∫ y in Set.Ioo 0 1, f y * K (x, y)) = g x ∧ (∫ y in Set.Ioo 0 1, g y * K (x, y)) = f x)
: ∀ x : Set.Icc (0 : ℝ) 1, f x = g x :=
by
  classical
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let u : ℝ → ℝ := fun x => f x + g x
  let v : ℝ → ℝ := fun x => f x - g x
  let q : ℝ → ℝ := fun x => v x / u x
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have h01lt : (0 : ℝ) < 1 := by norm_num
  have hfc : ContinuousOn f I := by simpa [I] using fgcont.1
  have hgc : ContinuousOn g I := by simpa [I] using fgcont.2
  have hu_pos : ∀ x ∈ I, 0 < u x := by
    intro x hx
    have hfpos : 0 < f x := (fgpos ⟨x, by simpa [I] using hx⟩).1
    have hgpos : 0 < g x := (fgpos ⟨x, by simpa [I] using hx⟩).2
    dsimp [u]
    positivity
  have hu_ne : ∀ x ∈ I, u x ≠ 0 := fun x hx => (hu_pos x hx).ne'
  have huc : ContinuousOn u I := by
    simpa [u] using hfc.add hgc
  have hvc : ContinuousOn v I := by
    simpa [v] using hfc.sub hgc
  have hqc : ContinuousOn q I := by
    simpa [q] using hvc.div huc hu_ne
  have hKc : ∀ x ∈ I, ContinuousOn (fun y : ℝ => K (x, y)) I := by
    intro x hx
    have hpair : ContinuousOn (fun y : ℝ => (x, y)) I := by fun_prop
    simpa [I, Function.comp_def] using
      Kcont.comp hpair (by intro y hy; exact ⟨by simpa [I] using hx, by simpa [I] using hy⟩)
  have hfK_int :
      ∀ x ∈ I, IntervalIntegrable (fun y : ℝ => f y * K (x, y)) volume 0 1 := by
    intro x hx
    have hcont : ContinuousOn (fun y : ℝ => f y * K (x, y)) I := hfc.mul (hKc x hx)
    simpa [I] using hcont.intervalIntegrable_of_Icc h01
  have hgK_int :
      ∀ x ∈ I, IntervalIntegrable (fun y : ℝ => g y * K (x, y)) volume 0 1 := by
    intro x hx
    have hcont : ContinuousOn (fun y : ℝ => g y * K (x, y)) I := hgc.mul (hKc x hx)
    simpa [I] using hcont.intervalIntegrable_of_Icc h01
  have huK_int :
      ∀ x ∈ I, IntervalIntegrable (fun y : ℝ => u y * K (x, y)) volume 0 1 := by
    intro x hx
    have hcont : ContinuousOn (fun y : ℝ => u y * K (x, y)) I := huc.mul (hKc x hx)
    simpa [I] using hcont.intervalIntegrable_of_Icc h01
  have hvK_int :
      ∀ x ∈ I, IntervalIntegrable (fun y : ℝ => v y * K (x, y)) volume 0 1 := by
    intro x hx
    have hcont : ContinuousOn (fun y : ℝ => v y * K (x, y)) I := hvc.mul (hKc x hx)
    simpa [I] using hcont.intervalIntegrable_of_Icc h01
  have hfK_eq :
      ∀ x ∈ I, (∫ y in (0 : ℝ)..1, f y * K (x, y)) = g x := by
    intro x hx
    have hset := (fgint ⟨x, by simpa [I] using hx⟩).1
    simpa [intervalIntegral.integral_of_le h01, integral_Ioc_eq_integral_Ioo] using hset
  have hgK_eq :
      ∀ x ∈ I, (∫ y in (0 : ℝ)..1, g y * K (x, y)) = f x := by
    intro x hx
    have hset := (fgint ⟨x, by simpa [I] using hx⟩).2
    simpa [intervalIntegral.integral_of_le h01, integral_Ioc_eq_integral_Ioo] using hset
  have huK_eq : ∀ x ∈ I, (∫ y in (0 : ℝ)..1, u y * K (x, y)) = u x := by
    intro x hx
    calc
      (∫ y in (0 : ℝ)..1, u y * K (x, y))
          = ∫ y in (0 : ℝ)..1, f y * K (x, y) + g y * K (x, y) := by
              refine intervalIntegral.integral_congr ?_
              intro y hy
              dsimp [u]
              ring
      _ = (∫ y in (0 : ℝ)..1, f y * K (x, y)) +
            ∫ y in (0 : ℝ)..1, g y * K (x, y) := by
              exact intervalIntegral.integral_add (hfK_int x hx) (hgK_int x hx)
      _ = u x := by
              rw [hfK_eq x hx, hgK_eq x hx]
              dsimp [u]
              ring
  have hvK_eq : ∀ x ∈ I, (∫ y in (0 : ℝ)..1, v y * K (x, y)) = -v x := by
    intro x hx
    calc
      (∫ y in (0 : ℝ)..1, v y * K (x, y))
          = ∫ y in (0 : ℝ)..1, f y * K (x, y) - g y * K (x, y) := by
              refine intervalIntegral.integral_congr ?_
              intro y hy
              dsimp [v]
              ring
      _ = (∫ y in (0 : ℝ)..1, f y * K (x, y)) -
            ∫ y in (0 : ℝ)..1, g y * K (x, y) := by
              exact intervalIntegral.integral_sub (hfK_int x hx) (hgK_int x hx)
      _ = -v x := by
              rw [hfK_eq x hx, hgK_eq x hx]
              dsimp [v]
              ring
  have hweighted_zero :
      ∀ x ∈ I, (∫ y in (0 : ℝ)..1, (q y + q x) * u y * K (x, y)) = 0 := by
    intro x hx
    calc
      (∫ y in (0 : ℝ)..1, (q y + q x) * u y * K (x, y))
          = ∫ y in (0 : ℝ)..1, v y * K (x, y) + q x * (u y * K (x, y)) := by
              refine intervalIntegral.integral_congr ?_
              intro y hy
              have hyI : y ∈ I := by
                simpa [I, uIcc_of_le h01] using hy
              have hqu : q y * u y = v y := by
                dsimp [q]
                exact div_mul_cancel₀ (v y) (hu_ne y hyI)
              calc
                (q y + q x) * u y * K (x, y)
                    = (q y * u y) * K (x, y) + q x * (u y * K (x, y)) := by ring
                _ = v y * K (x, y) + q x * (u y * K (x, y)) := by rw [hqu]
      _ = (∫ y in (0 : ℝ)..1, v y * K (x, y)) +
            ∫ y in (0 : ℝ)..1, q x * (u y * K (x, y)) := by
              exact intervalIntegral.integral_add (hvK_int x hx) ((huK_int x hx).const_mul (q x))
      _ = (∫ y in (0 : ℝ)..1, v y * K (x, y)) +
            q x * (∫ y in (0 : ℝ)..1, u y * K (x, y)) := by
              rw [intervalIntegral.integral_const_mul]
      _ = 0 := by
              rw [hvK_eq x hx, huK_eq x hx]
              have hqux : q x * u x = v x := by
                dsimp [q]
                exact div_mul_cancel₀ (v x) (hu_ne x hx)
              linarith
  obtain ⟨x0, hx0, hxmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h01) hqc.abs
  let C : ℝ := |q x0|
  have habs_le : ∀ y ∈ I, |q y| ≤ C := by
    have hmax' : ∀ y, 0 ≤ y → y ≤ 1 → |q y| ≤ |q x0| := by
      simpa [IsMaxOn, IsMaxFilter, Filter.eventually_principal] using hxmax
    intro y hy
    exact by simpa [C] using hmax' y (by simpa [I] using hy.1) (by simpa [I] using hy.2)
  by_cases hC0 : C = 0
  · intro x
    have hxI : (x : ℝ) ∈ I := x.property
    have hq0 : q x = 0 := by
      have habs0 : |q x| ≤ 0 := by simpa [hC0] using habs_le (x : ℝ) hxI
      exact abs_eq_zero.mp (le_antisymm habs0 (abs_nonneg _))
    have hv0 : v x = 0 := by
      have hdiv : v x / u x = 0 := by simpa [q] using hq0
      rcases div_eq_zero_iff.mp hdiv with hv | hu
      · exact hv
      · exact False.elim ((hu_ne (x : ℝ) hxI) hu)
    have : f x - g x = 0 := by simpa [v] using hv0
    linarith
  · exfalso
    have hCpos : 0 < C :=
      lt_of_le_of_ne (by dsimp [C]; positivity) (Ne.symm hC0)
    by_cases hq0_nonneg : 0 ≤ q x0
    · have hqx0 : q x0 = C := by
        simpa [C] using (abs_of_nonneg hq0_nonneg).symm
      have hFcont : ContinuousOn (fun y : ℝ => (q y + C) * u y * K (x0, y)) I :=
        ((hqc.add continuousOn_const).mul huc).mul (hKc x0 hx0)
      have hFnonneg :
          ∀ y ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ (q y + C) * u y * K (x0, y) := by
        intro y hy
        have hyI : y ∈ I := ⟨le_of_lt hy.1, hy.2⟩
        have hqge : -C ≤ q y := (abs_le.mp (habs_le y hyI)).1
        have hsum : 0 ≤ q y + C := by linarith
        exact mul_nonneg (mul_nonneg hsum (le_of_lt (hu_pos y hyI)))
          (le_of_lt (Kpos ⟨x0, by simpa [I] using hx0⟩ ⟨y, by simpa [I] using hyI⟩))
      have hFpos_at : 0 < (q x0 + C) * u x0 * K (x0, x0) := by
        have hsum : 0 < q x0 + C := by linarith
        exact mul_pos (mul_pos hsum (hu_pos x0 hx0))
          (Kpos ⟨x0, by simpa [I] using hx0⟩ ⟨x0, by simpa [I] using hx0⟩)
      have hFpos :
          0 < ∫ y in (0 : ℝ)..1, (q y + C) * u y * K (x0, y) :=
        intervalIntegral.integral_pos h01lt (by simpa [I] using hFcont) hFnonneg
          ⟨x0, by simpa [I] using hx0, hFpos_at⟩
      have hFzero :
          (∫ y in (0 : ℝ)..1, (q y + C) * u y * K (x0, y)) = 0 := by
        simpa [hqx0] using hweighted_zero x0 hx0
      linarith
    · have hq0_lt : q x0 < 0 := lt_of_not_ge hq0_nonneg
      have hCeq : C = -q x0 := by simpa [C] using abs_of_neg hq0_lt
      have hqx0 : q x0 = -C := by linarith
      have hFcont : ContinuousOn (fun y : ℝ => (C - q y) * u y * K (x0, y)) I :=
        (((continuousOn_const.sub hqc).mul huc).mul (hKc x0 hx0))
      have hFnonneg :
          ∀ y ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ (C - q y) * u y * K (x0, y) := by
        intro y hy
        have hyI : y ∈ I := ⟨le_of_lt hy.1, hy.2⟩
        have hqle : q y ≤ C := (abs_le.mp (habs_le y hyI)).2
        have hdiff : 0 ≤ C - q y := by linarith
        exact mul_nonneg (mul_nonneg hdiff (le_of_lt (hu_pos y hyI)))
          (le_of_lt (Kpos ⟨x0, by simpa [I] using hx0⟩ ⟨y, by simpa [I] using hyI⟩))
      have hFpos_at : 0 < (C - q x0) * u x0 * K (x0, x0) := by
        have hdiff : 0 < C - q x0 := by linarith
        exact mul_pos (mul_pos hdiff (hu_pos x0 hx0))
          (Kpos ⟨x0, by simpa [I] using hx0⟩ ⟨x0, by simpa [I] using hx0⟩)
      have hFpos :
          0 < ∫ y in (0 : ℝ)..1, (C - q y) * u y * K (x0, y) :=
        intervalIntegral.integral_pos h01lt (by simpa [I] using hFcont) hFnonneg
          ⟨x0, by simpa [I] using hx0, hFpos_at⟩
      have hraw :
          (∫ y in (0 : ℝ)..1, (q y - C) * u y * K (x0, y)) = 0 := by
        simpa [hqx0, sub_eq_add_neg] using hweighted_zero x0 hx0
      have hFzero :
          (∫ y in (0 : ℝ)..1, (C - q y) * u y * K (x0, y)) = 0 := by
        have hneg := congrArg Neg.neg hraw
        rw [← intervalIntegral.integral_neg] at hneg
        have hcongr :
            (∫ y in (0 : ℝ)..1, -((q y - C) * u y * K (x0, y))) =
              ∫ y in (0 : ℝ)..1, (C - q y) * u y * K (x0, y) := by
          refine intervalIntegral.integral_congr ?_
          intro y hy
          ring
        rw [hcongr] at hneg
        simpa using hneg
      linarith
