import Mathlib

noncomputable section

private def putnam_1986_a5_linearPart (n : ℕ) (C : Fin n → Fin n → ℝ) (i : Fin n) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin n, ((1 / 2 : ℝ) * C i j) •
    (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)

private def putnam_1986_a5_residual (n : ℕ) (f : Fin n → ((Fin n → ℝ) → ℝ))
    (C : Fin n → Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  f i x - putnam_1986_a5_linearPart n C i x

private def putnam_1986_a5_form (n : ℕ) (f : Fin n → ((Fin n → ℝ) → ℝ))
    (C : Fin n → Fin n → ℝ) : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
  fun x => ∑ i : Fin n, ((putnam_1986_a5_residual n f C i x : ℝ) •
    (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →L[ℝ] ℝ)

private def putnam_1986_a5_formDeriv (n : ℕ) (f : Fin n → ((Fin n → ℝ) → ℝ))
    (C : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
  ∑ i : Fin n, (fderiv ℝ (putnam_1986_a5_residual n f C i) x).smulRight
    (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)

private lemma putnam_1986_a5_linearPart_single
    (n : ℕ) (C : Fin n → Fin n → ℝ) (i j : Fin n) :
    putnam_1986_a5_linearPart n C i (Pi.single j (1 : ℝ)) = (1 / 2 : ℝ) * C i j := by
  rw [putnam_1986_a5_linearPart, ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hfun :
      (fun k : Fin n => (1 / 2 : ℝ) * C i k * ((Pi.single j (1 : ℝ) : Fin n → ℝ) k)) =
        Pi.single j ((1 / 2 : ℝ) * C i j) := by
    funext k
    by_cases hkj : k = j
    · subst k
      simp
    · rw [Pi.single_eq_of_ne hkj]
      rw [Pi.single_eq_of_ne]
      · ring
      · exact hkj
  rw [hfun]
  exact Fintype.sum_pi_single' j ((1 / 2 : ℝ) * C i j)

private lemma putnam_1986_a5_form_single
    (n : ℕ) (f : Fin n → ((Fin n → ℝ) → ℝ))
    (C : Fin n → Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    putnam_1986_a5_form n f C x (Pi.single i (1 : ℝ)) =
      putnam_1986_a5_residual n f C i x := by
  rw [putnam_1986_a5_form, ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hfun :
      (fun k : Fin n =>
        putnam_1986_a5_residual n f C k x * ((Pi.single i (1 : ℝ) : Fin n → ℝ) k)) =
        Pi.single i (putnam_1986_a5_residual n f C i x) := by
    funext k
    by_cases hki : k = i
    · subst k
      simp
    · rw [Pi.single_eq_of_ne hki]
      rw [Pi.single_eq_of_ne]
      · ring
      · exact hki
  rw [hfun]
  exact Fintype.sum_pi_single' i (putnam_1986_a5_residual n f C i x)

private lemma putnam_1986_a5_residual_differentiableAt
    (n : ℕ) (f : Fin n → ((Fin n → ℝ) → ℝ)) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (C : Fin n → Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (putnam_1986_a5_residual n f C i) x := by
  exact ((hf i).differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x).sub
    ((putnam_1986_a5_linearPart n C i).differentiableAt)

private lemma putnam_1986_a5_residual_fderiv_single
    (n : ℕ) (f : Fin n → ((Fin n → ℝ) → ℝ)) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (C : Fin n → Fin n → ℝ) (i j : Fin n) (x : Fin n → ℝ) :
    fderiv ℝ (putnam_1986_a5_residual n f C i) x (Pi.single j (1 : ℝ)) =
      fderiv ℝ (f i) x (Pi.single j (1 : ℝ)) - (1 / 2 : ℝ) * C i j := by
  change fderiv ℝ (fun x => f i x - putnam_1986_a5_linearPart n C i x) x
      (Pi.single j (1 : ℝ)) = _
  rw [fderiv_fun_sub ((hf i).differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x)
    ((putnam_1986_a5_linearPart n C i).differentiableAt)]
  rw [(putnam_1986_a5_linearPart n C i).hasFDerivAt.fderiv]
  simp [ContinuousLinearMap.sub_apply, putnam_1986_a5_linearPart_single]

private lemma putnam_1986_a5_C_skew
    (n : ℕ) (f : Fin n → ((Fin n → ℝ) → ℝ)) (C : Fin n → Fin n → ℝ)
    (hf' : ∀ i j : Fin n, ∀ x : Fin n → ℝ,
      fderiv ℝ (f i) x (Pi.single j 1) - fderiv ℝ (f j) x (Pi.single i 1) = C i j)
    (i j : Fin n) : C j i = - C i j := by
  have h1 := hf' i j 0
  have h2 := hf' j i 0
  linarith

private lemma putnam_1986_a5_residual_fderiv_single_symm
    (n : ℕ) (f : Fin n → ((Fin n → ℝ) → ℝ)) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (C : Fin n → Fin n → ℝ)
    (hf' : ∀ i j : Fin n, ∀ x : Fin n → ℝ,
      fderiv ℝ (f i) x (Pi.single j 1) - fderiv ℝ (f j) x (Pi.single i 1) = C i j)
    (i j : Fin n) (x : Fin n → ℝ) :
    fderiv ℝ (putnam_1986_a5_residual n f C i) x (Pi.single j (1 : ℝ)) =
      fderiv ℝ (putnam_1986_a5_residual n f C j) x (Pi.single i (1 : ℝ)) := by
  rw [putnam_1986_a5_residual_fderiv_single n f hf C i j x,
    putnam_1986_a5_residual_fderiv_single n f hf C j i x]
  have hcurl := hf' i j x
  have hskew := putnam_1986_a5_C_skew n f C hf' i j
  linarith

private lemma putnam_1986_a5_decomp (n : ℕ) (x : Fin n → ℝ) :
    (∑ j : Fin n, x j • (Pi.single j (1 : ℝ) : Fin n → ℝ)) = x := by
  ext i
  simp [Pi.single_apply, mul_ite]

private lemma putnam_1986_a5_clm_expand
    (n : ℕ) (L : (Fin n → ℝ) →L[ℝ] ℝ) (x : Fin n → ℝ) :
    L x = ∑ j : Fin n, x j * L (Pi.single j (1 : ℝ)) := by
  conv_lhs => rw [← putnam_1986_a5_decomp n x]
  simp [map_sum, map_smul]

private lemma putnam_1986_a5_symmetric_sum
    (n : ℕ) (D : Fin n → Fin n → ℝ)
    (hD : ∀ i j, D i j = D j i) (x y : Fin n → ℝ) :
    (∑ i : Fin n, (∑ j : Fin n, x j * D i j) * y i) =
      ∑ i : Fin n, (∑ j : Fin n, y j * D i j) * x i := by
  calc
    (∑ i : Fin n, (∑ j : Fin n, x j * D i j) * y i)
        = ∑ i : Fin n, ∑ j : Fin n, x j * D i j * y i := by
          simp [Finset.sum_mul]
    _ = ∑ j : Fin n, ∑ i : Fin n, x j * D i j * y i := by
          rw [Finset.sum_comm]
    _ = ∑ j : Fin n, ∑ i : Fin n, y i * D j i * x j := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [← hD i j]
          ring
    _ = ∑ i : Fin n, ∑ j : Fin n, y j * D i j * x i := by
          rw [Finset.sum_comm]
    _ = ∑ i : Fin n, (∑ j : Fin n, y j * D i j) * x i := by
          simp [Finset.sum_mul]

private lemma putnam_1986_a5_form_hasFDerivAt
    (n : ℕ) (f : Fin n → ((Fin n → ℝ) → ℝ)) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (C : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (𝕜 := ℝ) (putnam_1986_a5_form n f C)
      (putnam_1986_a5_formDeriv n f C x) x := by
  let A : Fin n → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) := fun i y =>
    ((putnam_1986_a5_residual n f C i y : ℝ) •
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℝ) →L[ℝ] ℝ)
  let A' : Fin n → (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) := fun i =>
    (fderiv ℝ (putnam_1986_a5_residual n f C i) x).smulRight
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
  have hterms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (𝕜 := ℝ) (A i) (A' i) x := by
    intro i hi
    exact (putnam_1986_a5_residual_differentiableAt n f hf C i x).hasFDerivAt.smul_const
      (𝕜' := ℝ) (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
  have hsum := HasFDerivAt.sum (𝕜 := ℝ) (u := (Finset.univ : Finset (Fin n)))
    (A := A) (A' := A') hterms
  have h2 : putnam_1986_a5_formDeriv n f C x = ∑ i, A' i := rfl
  rw [h2]
  convert hsum using 1
  all_goals first
    | rfl
    | (ext y v; simp [putnam_1986_a5_form, A, ContinuousLinearMap.sum_apply])

private lemma putnam_1986_a5_form_fderiv_symmetric
    (n : ℕ) (f : Fin n → ((Fin n → ℝ) → ℝ)) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (C : Fin n → Fin n → ℝ)
    (hf' : ∀ i j : Fin n, ∀ x : Fin n → ℝ,
      fderiv ℝ (f i) x (Pi.single j 1) - fderiv ℝ (f j) x (Pi.single i 1) = C i j)
    (a x y : Fin n → ℝ) :
    ((fderiv ℝ (putnam_1986_a5_form n f C) a) x) y =
      ((fderiv ℝ (putnam_1986_a5_form n f C) a) y) x := by
  rw [(putnam_1986_a5_form_hasFDerivAt n f hf C a).fderiv]
  simp only [putnam_1986_a5_formDeriv, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  let D : Fin n → Fin n → ℝ := fun i j =>
    fderiv ℝ (putnam_1986_a5_residual n f C i) a (Pi.single j (1 : ℝ))
  have hD : ∀ i j, D i j = D j i := by
    intro i j
    exact putnam_1986_a5_residual_fderiv_single_symm n f hf C hf' i j a
  have hx : ∀ i : Fin n,
      fderiv ℝ (putnam_1986_a5_residual n f C i) a x =
        ∑ j : Fin n, x j * D i j := by
    intro i
    simpa [D] using
      (putnam_1986_a5_clm_expand n (fderiv ℝ (putnam_1986_a5_residual n f C i) a) x)
  have hy : ∀ i : Fin n,
      fderiv ℝ (putnam_1986_a5_residual n f C i) a y =
        ∑ j : Fin n, y j * D i j := by
    intro i
    simpa [D] using
      (putnam_1986_a5_clm_expand n (fderiv ℝ (putnam_1986_a5_residual n f C i) a) y)
  calc
    (∑ i : Fin n, fderiv ℝ (putnam_1986_a5_residual n f C i) a x * y i)
        = ∑ i : Fin n, (∑ j : Fin n, x j * D i j) * y i := by
          simp [hx]
    _ = ∑ i : Fin n, (∑ j : Fin n, y j * D i j) * x i :=
          putnam_1986_a5_symmetric_sum n D hD x y
    _ = ∑ i : Fin n, fderiv ℝ (putnam_1986_a5_residual n f C i) a y * x i := by
          simp [hy]

/--
Suppose $f_1(x),f_2(x),\dots,f_n(x)$ are functions of $n$ real variables $x=(x_1,\dots,x_n)$ with continuous second-order partial derivatives everywhere on $\mathbb{R}^n$. Suppose further that there are constants $c_{ij}$ such that $\frac{\partial f_i}{\partial x_j}-\frac{\partial f_j}{\partial x_i}=c_{ij}$ for all $i$ and $j$, $1 \leq i \leq n$, $1 \leq j \leq n$. Prove that there is a function $g(x)$ on $\mathbb{R}^n$ such that $f_i+\partial g/\partial x_i$ is linear for all $i$, $1 \leq i \leq n$. (A linear function is one of the form $a_0+a_1x_1+a_2x_2+\dots+a_nx_n$.)
-/
theorem putnam_1986_a5
  (n : ℕ) (hn : 1 ≤ n)
  (f : Fin n → ((Fin n → ℝ) → ℝ))
  (hf : ∀ i, ContDiff ℝ 2 (f i))
  (C : Fin n → Fin n → ℝ)
  (hf' : ∀ i j : Fin n, ∀ x : Fin n → ℝ, fderiv ℝ (f i) x (Pi.single j 1) - fderiv ℝ (f j) x (Pi.single i 1) = C i j)
  : ∃ g : (Fin n → ℝ) → ℝ, ∀ i : Fin n, IsLinearMap ℝ (λ x ↦ f i x + fderiv ℝ g x (Pi.single i 1)) :=
by
  have _ : 1 ≤ n := hn
  have hformdiff : DifferentiableOn ℝ (putnam_1986_a5_form n f C) Set.univ := by
    intro x hx
    exact (putnam_1986_a5_form_hasFDerivAt n f hf C x).differentiableAt.differentiableWithinAt
  have hformsymm :
      ∀ a ∈ (Set.univ : Set (Fin n → ℝ)), ∀ x y : Fin n → ℝ,
        ((fderiv ℝ (putnam_1986_a5_form n f C) a) x) y =
          ((fderiv ℝ (putnam_1986_a5_form n f C) a) y) x := by
    intro a ha x y
    exact putnam_1986_a5_form_fderiv_symmetric n f hf C hf' a x y
  obtain ⟨G, hG⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric
    (s := (Set.univ : Set (Fin n → ℝ))) isOpen_univ hformdiff hformsymm
  refine ⟨fun x => -G x, ?_⟩
  intro i
  convert (putnam_1986_a5_linearPart n C i).toLinearMap.isLinear using 1
  ext x
  have hGderiv : fderiv ℝ G x = putnam_1986_a5_form n f C x := (hG x (Set.mem_univ x)).fderiv
  rw [fderiv_fun_neg, hGderiv]
  simp [ContinuousLinearMap.neg_apply, putnam_1986_a5_form_single, putnam_1986_a5_residual]
