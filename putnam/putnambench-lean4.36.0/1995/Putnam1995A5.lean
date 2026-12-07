import Mathlib

open Filter Topology Real

open scoped Matrix BigOperators

abbrev putnam_1995_a5_solution : Prop := True
-- True

private lemma putnam_1995_a5_exists_complex_root_re_pos {n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℂ) (htrace : 0 < A.trace.re) :
    ∃ μ : ℂ, μ ∈ A.charpoly.roots ∧ 0 < μ.re := by
  by_contra h
  have hnonpos : ∀ μ ∈ A.charpoly.roots, μ.re ≤ 0 := by
    intro μ hμ
    by_contra hpos
    exact h ⟨μ, hμ, lt_of_not_ge hpos⟩
  have hsum_nonpos : (A.charpoly.roots.sum).re ≤ 0 := by
    have hneg : 0 ≤ (A.charpoly.roots.map fun μ => -μ.re).sum := by
      exact Multiset.sum_nonneg (by
        intro r hr
        rcases Multiset.mem_map.mp hr with ⟨μ, hμ, rfl⟩
        exact neg_nonneg.mpr (hnonpos μ hμ))
    have hsum_re :
        (A.charpoly.roots.map Complex.re).sum = (A.charpoly.roots.sum).re := by
      simpa [Complex.coe_reAddGroupHom] using
        (map_multiset_sum Complex.reAddGroupHom A.charpoly.roots).symm
    have hsum_map :
        (A.charpoly.roots.map fun μ => -μ.re).sum = -(A.charpoly.roots.sum).re := by
      rw [← hsum_re]
      exact Multiset.sum_map_neg
    linarith
  have htrace_eq : A.trace = A.charpoly.roots.sum := Matrix.trace_eq_sum_roots_charpoly A
  linarith [show A.trace.re = (A.charpoly.roots.sum).re from congrArg Complex.re htrace_eq]

private lemma putnam_1995_a5_scalar_combo_eq_zero {n : ℕ}
    (x : Fin n → ℝ → ℝ) (a : Fin n → Fin n → ℝ)
    (b : Fin n → ℂ) (μ : ℂ)
    (hμ : 0 < μ.re)
    (hdiff : ∀ i, Differentiable ℝ (x i))
    (hderiv : ∀ t i, (deriv (x i)) t = ∑ j : Fin n, a i j * x j t)
    (hlim : ∀ i, Tendsto (x i) atTop (𝓝 0))
    (hb : ∀ j, ∑ i : Fin n, b i * (a i j : ℂ) = μ * b j) :
    ∀ t : ℝ, ∑ i : Fin n, b i * (x i t : ℂ) = 0 := by
  let y : ℝ → ℂ := fun t => ∑ i : Fin n, b i * (x i t : ℂ)
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (μ * y t) t := by
    intro t
    have hsum : HasDerivAt (fun t : ℝ => ∑ i : Fin n, b i * (x i t : ℂ))
        (∑ i : Fin n, b i * (((deriv (x i)) t : ℝ) : ℂ)) t := by
      simpa using (HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun i t => b i * (x i t : ℂ))
        (A' := fun i => b i * (((deriv (x i)) t : ℝ) : ℂ))
        (x := t)
        (fun i _ => (((hdiff i t).hasDerivAt).ofReal_comp.const_mul (b i))))
    have hderiv_eq :
        ∑ i : Fin n, b i * (((deriv (x i)) t : ℝ) : ℂ) =
          μ * ∑ j : Fin n, b j * (x j t : ℂ) := by
      calc
        ∑ i : Fin n, b i * (((deriv (x i)) t : ℝ) : ℂ)
            = ∑ i : Fin n, b i *
                (∑ j : Fin n, (a i j : ℂ) * (x j t : ℂ)) := by
                congr 1
                ext i
                rw [hderiv t i]
                simp [Complex.ofReal_sum]
        _ = ∑ j : Fin n, (∑ i : Fin n, b i * (a i j : ℂ)) *
              (x j t : ℂ) := by
                simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
                rw [Finset.sum_comm]
        _ = μ * ∑ j : Fin n, b j * (x j t : ℂ) := by
                rw [Finset.sum_congr rfl (fun j _ => by rw [hb j])]
                rw [Finset.mul_sum]
                simp_rw [mul_assoc]
    simpa [y] using hsum.congr_deriv hderiv_eq
  let g : ℝ → ℂ := fun t => Complex.exp ((-μ) * (t : ℂ)) * y t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => (-μ) * (s : ℂ)) (-μ) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).const_mul (-μ))
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((-μ) * (s : ℂ)))
        (Complex.exp ((-μ) * (t : ℂ)) * (-μ)) t := hlin.cexp
    have hprod := hexp.mul (hy_deriv t)
    have hprod_eq :
        Complex.exp ((-μ) * (t : ℂ)) * (-μ) * y t +
            Complex.exp ((-μ) * (t : ℂ)) * (μ * y t) = 0 := by
      ring
    exact hprod.congr_deriv hprod_eq
  have hg_diff : Differentiable ℝ g := fun t => (hg_deriv t).differentiableAt
  have hg_deriv_eq : ∀ t : ℝ, deriv g t = 0 := fun t => (hg_deriv t).deriv
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t =>
    is_const_of_deriv_eq_zero hg_diff hg_deriv_eq t 0
  have hy_lim : Tendsto y atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum (s := Finset.univ)
      (f := fun i t => b i * (x i t : ℂ))
      (a := fun _ : Fin n => (0 : ℂ))
      (fun i _ => by
        simpa using (Filter.tendsto_ofReal_iff.mpr (hlim i)).const_mul (b i))
    simpa [y] using hsum
  have hexp_lim : Tendsto (fun t : ℝ => Complex.exp ((-μ) * (t : ℂ))) atTop (𝓝 0) := by
    refine Complex.tendsto_exp_nhds_zero_iff.mpr ?_
    have hcoef : (-μ).re < 0 := by simpa using neg_neg_of_pos hμ
    simpa [Complex.mul_re] using (tendsto_const_nhds.neg_mul_atTop hcoef tendsto_id)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using hexp_lim.mul hy_lim
  have hg_const_lim : Tendsto (fun _ : ℝ => g 0) atTop (𝓝 (g 0)) := tendsto_const_nhds
  have hg_const_lim_zero : Tendsto (fun _ : ℝ => g 0) atTop (𝓝 0) := by
    refine hg_lim.congr' ?_
    filter_upwards with t
    exact hg_const t
  have hg0 : g 0 = 0 := tendsto_nhds_unique hg_const_lim hg_const_lim_zero
  intro t
  have hgt : g t = 0 := by rw [hg_const t, hg0]
  dsimp [g, y] at hgt
  exact (mul_eq_zero.mp hgt).resolve_left (Complex.exp_ne_zero _)
/--
Let $x_{1},x_{2},\dots,x_{n}$ be differentiable (real-valued) functions of a single variable $f$ which satisfy \begin{align*} \frac{dx_{1}}{dt} &= a_{11}x_{1} + a_{12}x_{2} + \cdots + a_{1n}x_{n} \ \frac{dx_{2}}{dt} &= a_{21}x_{1} + a_{22}x_{2} + \cdots + a_{2n}x_{n} \ \vdots && \vdots \ \frac{dx_{n}}{dt} &= a_{n1}x_{1} + a_{n2}x_{2} + \cdots + a_{nn}x_{n} \end{align*} for some constants $a_{ij}>0$. Suppose that for all $i$, $x_{i}(t) \to 0$ as $t \to \infty$. Are the functions $x_{1},x_{2},\dots,x_{n}$ necessarily linearly dependent?
-/
theorem putnam_1995_a5 :
  putnam_1995_a5_solution ↔
  (∀ (n : ℕ) (x : Fin n → (ℝ → ℝ)) (a : Fin n → Fin n → ℝ),
    (0 < n) →
    (∀ i, Differentiable ℝ (x i)) →
    (∀ i j, a i j > 0) →
    (∀ t i, (deriv (x i)) t = ∑ j : Fin n, (a i j) * ((x j) t)) →
    (∀ i, Tendsto (x i) atTop (𝓝 0)) →
    ¬(∀ b : Fin n → ℝ, (∀ t : ℝ, ∑ i : Fin n, (b i) * ((x i) t) = 0) →
      (∀ i, b i = 0))) :=
by
  constructor
  · intro _ n x a hn hdiff hpos hderiv hlim hlin
    haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let A : Matrix (Fin n) (Fin n) ℂ := fun j i => (a i j : ℂ)
    have htrace_pos : 0 < A.trace.re := by
      have hsum_pos : 0 < ∑ i : Fin n, a i i := by
        exact Finset.sum_pos (fun i _ => hpos i i) Finset.univ_nonempty
      simpa [A, Matrix.trace, Matrix.diag] using hsum_pos
    obtain ⟨μ, hμ_root_mem, hμ_pos⟩ :=
      putnam_1995_a5_exists_complex_root_re_pos A htrace_pos
    have hμ_root : A.charpoly.IsRoot μ := Polynomial.isRoot_of_mem_roots hμ_root_mem
    have hμ_mem_matrix : μ ∈ spectrum ℂ A := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ_root
    have hμ_mem_lin : μ ∈ spectrum ℂ (Matrix.toLin' A) := by
      simpa using hμ_mem_matrix
    have hμ_eig : Module.End.HasEigenvalue (Matrix.toLin' A) μ :=
      Module.End.HasEigenvalue.of_mem_spectrum hμ_mem_lin
    obtain ⟨b, hb_eig⟩ := hμ_eig.exists_hasEigenvector
    have hb_ne : b ≠ 0 := hb_eig.2
    have hb_left : ∀ j : Fin n, ∑ i : Fin n, b i * (a i j : ℂ) = μ * b j := by
      intro j
      have hb_apply := hb_eig.apply_eq_smul
      have hcomp := congrFun hb_apply j
      rw [Matrix.toLin'_apply] at hcomp
      simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hcomp
    have hscalar :
        ∀ t : ℝ, ∑ i : Fin n, b i * (x i t : ℂ) = 0 :=
      putnam_1995_a5_scalar_combo_eq_zero x a b μ hμ_pos hdiff hderiv hlim hb_left
    by_cases hre_zero : (fun i : Fin n => (b i).re) = 0
    · have him_ne : (fun i : Fin n => (b i).im) ≠ 0 := by
        intro him_zero
        apply hb_ne
        funext i
        apply Complex.ext
        · exact congrFun hre_zero i
        · exact congrFun him_zero i
      have hrel_im : ∀ t : ℝ, ∑ i : Fin n, (b i).im * x i t = 0 := by
        intro t
        have h := congrArg Complex.im (hscalar t)
        simpa [Complex.im_sum, Complex.mul_im] using h
      have him_all_zero := hlin (fun i : Fin n => (b i).im) hrel_im
      exact him_ne (funext him_all_zero)
    · have hrel_re : ∀ t : ℝ, ∑ i : Fin n, (b i).re * x i t = 0 := by
        intro t
        have h := congrArg Complex.re (hscalar t)
        simpa [Complex.re_sum, Complex.mul_re] using h
      have hre_all_zero := hlin (fun i : Fin n => (b i).re) hrel_re
      exact hre_zero (funext hre_all_zero)
  · intro _
    trivial
