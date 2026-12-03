import Mathlib

open Matrix Function Filter Topology

-- Note: uses (ℝ → ℝ) instead of (Set.Icc (-1 : ℝ) 1 → ℝ)
noncomputable abbrev putnam_2012_a3_solution : ℝ → ℝ := fun x : ℝ => Real.sqrt (1 - x^2)

private noncomputable abbrev putnam_2012_a3_phi (x : ℝ) : ℝ := x^2/(2-x^2)

private lemma putnam_2012_a3_sq_le_one_of_mem_Icc {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : x^2 ≤ 1 := by
  nlinarith [hx.1, hx.2, sq_nonneg (x - 1), sq_nonneg (x + 1)]

private lemma putnam_2012_a3_phi_mem_Icc {x : ℝ} (hx1 : x^2 ≤ 1) :
    putnam_2012_a3_phi x ∈ Set.Icc (0 : ℝ) 1 := by
  have hdpos : 0 < 2 - x^2 := by nlinarith
  constructor
  · unfold putnam_2012_a3_phi
    positivity
  · unfold putnam_2012_a3_phi
    rw [div_le_one₀ hdpos]
    nlinarith

private lemma putnam_2012_a3_phi_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hxlt : x < 1) :
    putnam_2012_a3_phi x < 1 := by
  have hx1 : x^2 < 1 := by nlinarith [sq_nonneg x, sq_nonneg (x - 1)]
  have hdpos : 0 < 2 - x^2 := by nlinarith
  unfold putnam_2012_a3_phi
  rw [div_lt_one₀ hdpos]
  nlinarith

private lemma putnam_2012_a3_phi_le_sq {x : ℝ} (hx1 : x^2 ≤ 1) :
    putnam_2012_a3_phi x ≤ x^2 := by
  have hdpos : 0 < 2 - x^2 := by nlinarith
  unfold putnam_2012_a3_phi
  rw [div_le_iff₀ hdpos]
  nlinarith [sq_nonneg x]

private lemma putnam_2012_a3_solution_functional {x : ℝ} (hx1 : x^2 ≤ 1) :
    putnam_2012_a3_solution x =
      ((2 - x^2)/2) * putnam_2012_a3_solution (putnam_2012_a3_phi x) := by
  have hnonneg : 0 ≤ 1 - x^2 := by nlinarith
  have hdpos : 0 < 2 - x^2 := by nlinarith
  have hrhs_nonneg :
      0 ≤ ((2 - x^2)/2) * putnam_2012_a3_solution (putnam_2012_a3_phi x) := by
    positivity
  rw [Real.sqrt_eq_iff_eq_sq hnonneg hrhs_nonneg]
  unfold putnam_2012_a3_solution putnam_2012_a3_phi
  rw [mul_pow]
  rw [Real.sq_sqrt]
  · field_simp [hdpos.ne']
    ring
  · have : 0 ≤ 1 - (x ^ 2 / (2 - x ^ 2)) ^ 2 := by
      field_simp [hdpos.ne']
      nlinarith [sq_nonneg (x^2 - 1)]
    simpa using this

private lemma putnam_2012_a3_iterate_phi_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, (putnam_2012_a3_phi^[n]) x ∈ Set.Icc (0 : ℝ) 1 := by
  intro n
  induction n with
  | zero => simpa using And.intro hx0 hx1
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact putnam_2012_a3_phi_mem_Icc (by nlinarith [ih.1, ih.2])

private lemma putnam_2012_a3_iterate_phi_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hxlt : x < 1) :
    ∀ n : ℕ, (putnam_2012_a3_phi^[n]) x < 1 := by
  intro n
  induction n with
  | zero => simpa
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact putnam_2012_a3_phi_lt_one (putnam_2012_a3_iterate_phi_mem_Icc hx0 hxlt.le n).1 ih

private lemma putnam_2012_a3_iterate_phi_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, (putnam_2012_a3_phi^[n]) x ≤ x ^ ((2 : ℕ) ^ n) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hmem := putnam_2012_a3_iterate_phi_mem_Icc hx0 hx1 n
      have hphi_le : putnam_2012_a3_phi ((putnam_2012_a3_phi^[n]) x) ≤
          ((putnam_2012_a3_phi^[n]) x)^2 :=
        putnam_2012_a3_phi_le_sq (by nlinarith [hmem.1, hmem.2])
      have hsq_le : ((putnam_2012_a3_phi^[n]) x)^2 ≤
          (x ^ ((2 : ℕ) ^ n))^2 := by
        exact (sq_le_sq₀ hmem.1 (pow_nonneg hx0 _)).2 ih
      calc
        putnam_2012_a3_phi ((putnam_2012_a3_phi^[n]) x) ≤
            ((putnam_2012_a3_phi^[n]) x)^2 := hphi_le
        _ ≤ (x ^ ((2 : ℕ) ^ n))^2 := hsq_le
        _ = x ^ ((2 : ℕ) ^ n.succ) := by
          simpa [pow_succ, Nat.mul_comm] using (pow_mul x ((2 : ℕ) ^ n) 2).symm

private lemma putnam_2012_a3_iterate_phi_tendsto_zero {x : ℝ} (hx0 : 0 ≤ x) (hxlt : x < 1) :
    Tendsto (fun n : ℕ => (putnam_2012_a3_phi^[n]) x) atTop (𝓝 0) := by
  have hx1 : x ≤ 1 := hxlt.le
  refine squeeze_zero (fun n => (putnam_2012_a3_iterate_phi_mem_Icc hx0 hx1 n).1)
    (fun n => putnam_2012_a3_iterate_phi_bound hx0 hx1 n) ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hxlt).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 2 by norm_num))

private lemma putnam_2012_a3_unique_nonneg {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hrec : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      f x = ((2 - x^2)/2) * f (x^2/(2 - x^2)))
    (hf0 : f 0 = 1) {x : ℝ} (hx0 : 0 ≤ x) (hxlt : x < 1) :
    f x = putnam_2012_a3_solution x := by
  have hx1 : x ≤ 1 := hxlt.le
  have ratio_step : ∀ {t : ℝ}, 0 ≤ t → t < 1 →
      f t / putnam_2012_a3_solution t =
        f (putnam_2012_a3_phi t) / putnam_2012_a3_solution (putnam_2012_a3_phi t) := by
    intro t ht0 htlt
    have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> nlinarith
    have ht_sq_le : t^2 ≤ 1 := putnam_2012_a3_sq_le_one_of_mem_Icc ht_mem
    have hrec_t : f t = ((2 - t^2)/2) * f (putnam_2012_a3_phi t) := by
      simpa [putnam_2012_a3_phi] using hrec t ht_mem
    have hsol_t : putnam_2012_a3_solution t =
        ((2 - t^2)/2) * putnam_2012_a3_solution (putnam_2012_a3_phi t) :=
      putnam_2012_a3_solution_functional ht_sq_le
    have hfac_ne : ((2 - t^2)/2 : ℝ) ≠ 0 := by
      have : 0 < ((2 - t^2)/2 : ℝ) := by nlinarith [sq_nonneg t, sq_nonneg (t - 1)]
      exact this.ne'
    calc
      f t / putnam_2012_a3_solution t =
          (((2 - t^2)/2) * f (putnam_2012_a3_phi t)) /
            (((2 - t^2)/2) * putnam_2012_a3_solution (putnam_2012_a3_phi t)) := by
        rw [hrec_t, hsol_t]
      _ = f (putnam_2012_a3_phi t) / putnam_2012_a3_solution (putnam_2012_a3_phi t) := by
        exact mul_div_mul_left (f (putnam_2012_a3_phi t))
          (putnam_2012_a3_solution (putnam_2012_a3_phi t)) hfac_ne
  have ratio_iter : ∀ n : ℕ,
      f x / putnam_2012_a3_solution x =
        f ((putnam_2012_a3_phi^[n]) x) / putnam_2012_a3_solution ((putnam_2012_a3_phi^[n]) x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          f x / putnam_2012_a3_solution x =
              f ((putnam_2012_a3_phi^[n]) x) /
                putnam_2012_a3_solution ((putnam_2012_a3_phi^[n]) x) := ih
          _ = f ((putnam_2012_a3_phi^[n.succ]) x) /
                putnam_2012_a3_solution ((putnam_2012_a3_phi^[n.succ]) x) := by
            rw [Function.iterate_succ_apply']
            exact ratio_step (putnam_2012_a3_iterate_phi_mem_Icc hx0 hx1 n).1
              (putnam_2012_a3_iterate_phi_lt_one hx0 hxlt n)
  have hseq : Tendsto (fun n : ℕ => (putnam_2012_a3_phi^[n]) x) atTop (𝓝 0) :=
    putnam_2012_a3_iterate_phi_tendsto_zero hx0 hxlt
  have hseq_mem : ∀ n : ℕ, (putnam_2012_a3_phi^[n]) x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro n
    have hmem := putnam_2012_a3_iterate_phi_mem_Icc hx0 hx1 n
    constructor <;> nlinarith [hmem.1, hmem.2]
  have hf_tendsto : Tendsto (fun n : ℕ => f ((putnam_2012_a3_phi^[n]) x)) atTop (𝓝 (f 0)) := by
    have hwithin : Tendsto (fun n : ℕ => (putnam_2012_a3_phi^[n]) x) atTop
        (𝓝[Set.Icc (-1 : ℝ) 1] 0) := by
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq (Eventually.of_forall hseq_mem)
    exact (hcont.continuousWithinAt (by norm_num)).tendsto.comp hwithin
  have hsol_tendsto : Tendsto (fun n : ℕ => putnam_2012_a3_solution ((putnam_2012_a3_phi^[n]) x))
      atTop (𝓝 (putnam_2012_a3_solution 0)) := by
    have h : Tendsto (fun n : ℕ => Real.sqrt (1 - ((putnam_2012_a3_phi^[n]) x)^2)) atTop
        (𝓝 (Real.sqrt (1 - (0 : ℝ)^2))) := by
      exact (tendsto_const_nhds.sub (hseq.pow 2)).sqrt
    simpa [putnam_2012_a3_solution] using h
  have hratio_tendsto : Tendsto
      (fun n : ℕ => f ((putnam_2012_a3_phi^[n]) x) /
        putnam_2012_a3_solution ((putnam_2012_a3_phi^[n]) x))
      atTop (𝓝 (f 0 / putnam_2012_a3_solution 0)) := by
    exact hf_tendsto.div hsol_tendsto (by norm_num [putnam_2012_a3_solution])
  have hconst_tendsto : Tendsto (fun _ : ℕ => f x / putnam_2012_a3_solution x) atTop
      (𝓝 (f 0 / putnam_2012_a3_solution 0)) := by
    exact hratio_tendsto.congr' (Eventually.of_forall fun n => (ratio_iter n).symm)
  have hratio_one : f x / putnam_2012_a3_solution x = 1 := by
    have hlim_one : Tendsto (fun _ : ℕ => f x / putnam_2012_a3_solution x) atTop (𝓝 1) := by
      simpa [hf0, putnam_2012_a3_solution] using hconst_tendsto
    exact tendsto_nhds_unique tendsto_const_nhds hlim_one
  have hsol_pos : 0 < putnam_2012_a3_solution x := by
    unfold putnam_2012_a3_solution
    exact Real.sqrt_pos_of_pos (by nlinarith [sq_nonneg x, sq_nonneg (x - 1)])
  exact (div_eq_one_iff_eq hsol_pos.ne').1 hratio_one
/--
Let $f: [-1, 1] \to \mathbb{R}$ be a continuous function such that
\begin{itemize}
\item[(i)]
$f(x) = \frac{2-x^2}{2} f \left( \frac{x^2}{2-x^2} \right)$ for every $x$ in $[-1, 1]$,
\item[(ii)]
$f(0) = 1$, and
\item[(iii)]
$\lim_{x \to 1^-} \frac{f(x)}{\sqrt{1-x}}$ exists and is finite.
\end{itemize}
Prove that $f$ is unique, and express $f(x)$ in closed form.
-/
theorem putnam_2012_a3
(S : Set ℝ)
(hS : S = Set.Icc (-1 : ℝ) 1)
(fsat : (ℝ → ℝ) → Prop)
(hfsat : fsat = fun f : ℝ → ℝ => ContinuousOn f S ∧
(∀ x ∈ S, f x = ((2 - x^2)/2)*f (x^2/(2 - x^2))) ∧ f 0 = 1 ∧
(∃ y : ℝ, leftLim (fun x : ℝ => (f x)/Real.sqrt (1 - x)) 1 = y))
: fsat putnam_2012_a3_solution ∧ ∀ f : ℝ → ℝ, fsat f → ∀ x ∈ S, f x = putnam_2012_a3_solution x :=
by
  subst S
  rw [hfsat]
  constructor
  · constructor
    · unfold putnam_2012_a3_solution
      exact ((continuous_const.sub (continuous_id.pow 2)).continuousOn).sqrt
    · constructor
      · intro x hx
        have hx_sq_le : x^2 ≤ 1 := putnam_2012_a3_sq_le_one_of_mem_Icc hx
        simpa [putnam_2012_a3_phi] using putnam_2012_a3_solution_functional hx_sq_le
      · constructor
        · norm_num [putnam_2012_a3_solution]
        · exact ⟨leftLim (fun x : ℝ => putnam_2012_a3_solution x / Real.sqrt (1 - x)) 1, rfl⟩
  · intro f hf x hx
    rcases hf with ⟨hcont, hrec, hf0, _⟩
    have hx_sq_le : x^2 ≤ 1 := putnam_2012_a3_sq_le_one_of_mem_Icc hx
    have hf_one : f 1 = 0 := by
      have h := hrec 1 (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
      norm_num at h
      nlinarith
    have hnonneg_eq : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → f y = putnam_2012_a3_solution y := by
      intro y hy0 hy1
      by_cases hylt : y < 1
      · exact putnam_2012_a3_unique_nonneg hcont hrec hf0 hy0 hylt
      · have hy_eq : y = 1 := le_antisymm hy1 (le_of_not_gt hylt)
        subst y
        simpa [putnam_2012_a3_solution] using hf_one
    by_cases hx0 : 0 ≤ x
    · exact hnonneg_eq x hx0 hx.2
    · have hphi_mem := putnam_2012_a3_phi_mem_Icc hx_sq_le
      calc
        f x = ((2 - x^2)/2) * f (putnam_2012_a3_phi x) := by
          simpa [putnam_2012_a3_phi] using hrec x hx
        _ = ((2 - x^2)/2) * putnam_2012_a3_solution (putnam_2012_a3_phi x) := by
          rw [hnonneg_eq (putnam_2012_a3_phi x) hphi_mem.1 hphi_mem.2]
        _ = putnam_2012_a3_solution x := (putnam_2012_a3_solution_functional hx_sq_le).symm
