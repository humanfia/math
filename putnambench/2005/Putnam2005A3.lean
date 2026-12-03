import Mathlib

open scoped BigOperators

private lemma putnam_2005_a3_cpow_nat_half_sq (w : ℂ) (n : ℕ) :
    (w ^ ((n : ℂ) / 2)) ^ 2 = w ^ n := by
  by_cases hw : w = 0
  · subst w
    cases n with
    | zero => norm_num [Complex.cpow_def]
    | succ n =>
        simp [Complex.cpow_def, Nat.cast_add, Nat.cast_one]
        exact_mod_cast (Nat.succ_ne_zero n)
  · rw [Complex.cpow_def, if_neg hw]
    rw [← Complex.exp_nat_mul (Complex.log w * ((n : ℂ) / 2)) 2]
    conv_rhs => rw [← Complex.exp_log hw]
    rw [← Complex.exp_nat_mul (Complex.log w) n]
    congr 1
    norm_num [div_eq_mul_inv]
    ring

private lemma putnam_2005_a3_sq_fun_eq
    (p : Polynomial ℂ) (n : ℕ) (g : ℂ → ℂ)
    (hg : ∀ w : ℂ, g w = (p.eval w) / w ^ ((n : ℂ) / 2)) (w : ℂ) :
    g w ^ 2 = (p.eval w) ^ 2 / w ^ n := by
  rw [hg w, div_pow, putnam_2005_a3_cpow_nat_half_sq w n]

private lemma putnam_2005_a3_log_deriv_eq
    (p : Polynomial ℂ) (n : ℕ) (hn : 0 < n) (g : ℂ → ℂ)
    (hg : ∀ w : ℂ, g w = (p.eval w) / w ^ ((n : ℂ) / 2))
    {z : ℂ} (hz0 : z ≠ 0) (hpz : p.eval z ≠ 0)
    (hgdiff : DifferentiableAt ℂ g z) (hderiv : deriv g z = 0) :
    z * (p.derivative.eval z / p.eval z) = (n : ℂ) / 2 := by
  have hsq_deriv_zero : deriv (fun w : ℂ => g w ^ 2) z = 0 := by
    rw [deriv_fun_pow hgdiff 2, hderiv]
    ring
  have hsq_eventually : (fun w : ℂ => g w ^ 2) =ᶠ[nhds z]
      (fun w : ℂ => (p.eval w) ^ 2 / w ^ n) :=
    Filter.Eventually.of_forall (fun w => putnam_2005_a3_sq_fun_eq p n g hg w)
  have hrat_deriv_zero : deriv (fun w : ℂ => (p.eval w) ^ 2 / w ^ n) z = 0 := by
    rw [hsq_eventually.symm.deriv_eq]
    exact hsq_deriv_zero
  have hnumdiff : DifferentiableAt ℂ (fun w : ℂ => (p.eval w) ^ 2) z :=
    ((p.hasDerivAt z).differentiableAt).pow 2
  have hdendiff : DifferentiableAt ℂ (fun w : ℂ => w ^ n) z := differentiableAt_id.pow n
  have hden_ne : z ^ n ≠ 0 := pow_ne_zero n hz0
  have hderiv_div' : deriv (fun w : ℂ => (p.eval w) ^ 2 / w ^ n) z =
      (deriv (fun w : ℂ => (p.eval w) ^ 2) z * z ^ n -
        (p.eval z) ^ 2 * deriv (fun w : ℂ => w ^ n) z) / (z ^ n) ^ 2 := by
    simpa only [Pi.div_apply] using deriv_div hnumdiff hdendiff hden_ne
  have hnum_deriv : deriv (fun w : ℂ => (p.eval w) ^ 2) z =
      2 * p.eval z * p.derivative.eval z := by
    rw [deriv_fun_pow (p.hasDerivAt z).differentiableAt 2, (p.hasDerivAt z).deriv]
    ring
  have hden_deriv : deriv (fun w : ℂ => w ^ n) z = (n : ℂ) * z ^ (n - 1) := by
    rw [deriv_fun_pow differentiableAt_id n]
    simp
  have hzero_num : (2 * p.eval z * p.derivative.eval z) * z ^ n -
      (p.eval z) ^ 2 * ((n : ℂ) * z ^ (n - 1)) = 0 := by
    have h := hrat_deriv_zero
    rw [hderiv_div', hnum_deriv, hden_deriv] at h
    exact (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 hden_ne)
  have hzpow : z ^ n = z ^ (n - 1) * z := by
    cases n with
    | zero => cases hn
    | succ k => simp [pow_succ]
  have hzpow_ne : z ^ (n - 1) ≠ 0 := pow_ne_zero _ hz0
  have hmain : 2 * p.derivative.eval z * z = (n : ℂ) * p.eval z := by
    have h := hzero_num
    rw [hzpow] at h
    apply mul_left_cancel₀ (mul_ne_zero hpz hzpow_ne)
    calc
      p.eval z * z ^ (n - 1) * (2 * p.derivative.eval z * z) =
          (2 * p.eval z * p.derivative.eval z) * (z ^ (n - 1) * z) := by ring
      _ = (p.eval z) ^ 2 * ((n : ℂ) * z ^ (n - 1)) := by
        exact sub_eq_zero.mp h
      _ = p.eval z * z ^ (n - 1) * ((n : ℂ) * p.eval z) := by ring
  have hmain' : p.derivative.eval z * z = ((n : ℂ) * p.eval z) / 2 := by
    have htwo : (2 : ℂ) ≠ 0 := by norm_num
    rw [eq_div_iff htwo]
    calc
      p.derivative.eval z * z * 2 = 2 * p.derivative.eval z * z := by ring
      _ = (n : ℂ) * p.eval z := hmain
  calc
    z * (p.derivative.eval z / p.eval z) = (p.derivative.eval z * z) / p.eval z := by ring
    _ = (((n : ℂ) * p.eval z) / 2) / p.eval z := by rw [hmain']
    _ = (n : ℂ) / 2 := by field_simp [hpz]

private lemma putnam_2005_a3_root_re_identity {z a : ℂ}
    (ha : Complex.normSq a = 1) (hza : z ≠ a) :
    (z * (1 / (z - a))).re =
      (1 : ℝ) / 2 + (Complex.normSq z - 1) / (2 * Complex.normSq (z - a)) := by
  have hd : Complex.normSq (z - a) ≠ 0 := by
    intro h
    exact hza (sub_eq_zero.mp (Complex.normSq_eq_zero.mp h))
  have hmul : 2 * Complex.normSq (z - a) * (z * (1 / (z - a))).re =
      Complex.normSq (z - a) + (Complex.normSq z - 1) := by
    rw [show z * (1 / (z - a)) = z / (z - a) by ring, Complex.div_re]
    field_simp [hd]
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at ha ⊢
    nlinarith [ha]
  field_simp [hd]
  ring_nf at hmul ⊢
  nlinarith [hmul]

/--
Let $p(z)$ be a polynomial of degree $n$ all of whose zeros have absolute value $1$ in the complex plane. Put $g(z)=p(z)/z^{n/2}$. Show that all zeros of $g'(z)=0$ have absolute value $1$.
-/
theorem putnam_2005_a3
    (p : Polynomial ℂ)
    (n : ℕ)
    (hn : 0 < n)
    (g : ℂ → ℂ)
    (pdeg : p.degree = n)
    (pzeros : ∀ z : ℂ, p.eval z = 0 → ‖z‖ = 1)
    (hg : ∀ z : ℂ, g z = (p.eval z) / z ^ ((n : ℂ) / 2))
    (z : ℂ)
    (hz : z ≠ 0 ∧ DifferentiableAt ℂ g z ∧ deriv g z = 0) :
    ‖z‖ = 1 :=
  by
  classical
  rcases hz with ⟨hz0, hgdiff, hgderiv⟩
  by_cases hpz : p.eval z = 0
  · exact pzeros z hpz
  have hp_ne : p ≠ 0 := by
    intro hp_eq
    have hdeg_bot : p.degree = ⊥ := Polynomial.degree_eq_bot.mpr hp_eq
    rw [pdeg] at hdeg_bot
    simp at hdeg_bot
  have hcard : p.roots.card = n := by
    calc
      p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
      _ = n := Polynomial.natDegree_eq_of_degree_eq_some pdeg
  have hroot_normSq : ∀ a ∈ p.roots, Complex.normSq a = 1 := by
    intro a ha
    have haroot : p.eval a = 0 := by
      simpa [Polynomial.IsRoot] using (Polynomial.mem_roots hp_ne).mp ha
    have hnorm : ‖a‖ = 1 := pzeros a haroot
    rw [Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hz_ne_root : ∀ a ∈ p.roots, z ≠ a := by
    intro a ha hza
    apply hpz
    rw [hza]
    simpa [Polynomial.IsRoot] using (Polynomial.mem_roots hp_ne).mp ha
  have hlog := putnam_2005_a3_log_deriv_eq p n hn g hg hz0 hpz hgdiff hgderiv
  have hpolylog : p.derivative.eval z / p.eval z =
      (p.roots.map fun a => 1 / (z - a)).sum :=
    (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpz
  have hsum_complex : (p.roots.map fun a => z * (1 / (z - a))).sum = (n : ℂ) / 2 := by
    rw [hpolylog] at hlog
    rw [← Multiset.sum_map_mul_left] at hlog
    exact hlog
  have hre_sum : (p.roots.map fun a => (z * (1 / (z - a))).re).sum = (n : ℝ) / 2 := by
    have hre_map : (p.roots.map fun a => (z * (1 / (z - a))).re).sum =
        ((p.roots.map fun a => z * (1 / (z - a))).sum).re := by
      simpa [Complex.coe_reAddGroupHom, Multiset.map_map] using
        (Multiset.sum_hom (p.roots.map fun a => z * (1 / (z - a))) Complex.reAddGroupHom)
    rw [hre_map, hsum_complex]
    simp
  let T : ℝ := (p.roots.map fun a => 1 / (2 * Complex.normSq (z - a))).sum
  have hsum_formula : (p.roots.map fun a => (z * (1 / (z - a))).re).sum =
      p.roots.card / 2 + (Complex.normSq z - 1) * T := by
    have hconst : (p.roots.map fun _ : ℂ => (1 : ℝ) / 2).sum = p.roots.card / 2 := by
      simp [nsmul_eq_mul, div_eq_mul_inv]
    have hfactor : (p.roots.map fun a => (Complex.normSq z - 1) /
        (2 * Complex.normSq (z - a))).sum = (Complex.normSq z - 1) * T := by
      dsimp [T]
      simp_rw [div_eq_mul_inv, one_mul]
      rw [← Multiset.sum_map_mul_left]
    calc
      (p.roots.map fun a => (z * (1 / (z - a))).re).sum =
          (p.roots.map fun a =>
            (1 : ℝ) / 2 + (Complex.normSq z - 1) / (2 * Complex.normSq (z - a))).sum := by
        apply congrArg Multiset.sum
        refine Multiset.map_congr rfl ?_
        intro a ha
        exact putnam_2005_a3_root_re_identity (hroot_normSq a ha) (hz_ne_root a ha)
      _ = (p.roots.map fun _ : ℂ => (1 : ℝ) / 2).sum +
          (p.roots.map fun a => (Complex.normSq z - 1) /
            (2 * Complex.normSq (z - a))).sum := by
        rw [Multiset.sum_map_add]
      _ = p.roots.card / 2 + (Complex.normSq z - 1) * T := by
        rw [hconst, hfactor]
  have hT_pos : 0 < T := by
    have hroots_nonempty : p.roots ≠ 0 := by
      rw [← Multiset.card_pos, hcard]
      exact hn
    rcases Multiset.exists_mem_of_ne_zero hroots_nonempty with ⟨a, ha⟩
    dsimp [T]
    rw [← Multiset.cons_erase ha]
    rw [Multiset.map_cons, Multiset.sum_cons]
    have hterm_pos : 0 < 1 / (2 * Complex.normSq (z - a)) := by
      have hdpos : 0 < Complex.normSq (z - a) := by
        rw [Complex.normSq_pos]
        exact sub_ne_zero.mpr (hz_ne_root a ha)
      positivity
    have hrest_nonneg :
        0 ≤ (Multiset.map (fun a => 1 / (2 * Complex.normSq (z - a)))
          (p.roots.erase a)).sum := by
      apply Multiset.sum_nonneg
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
      have hb_roots : b ∈ p.roots := Multiset.mem_of_mem_erase hb
      have hdpos : 0 < Complex.normSq (z - b) := by
        rw [Complex.normSq_pos]
        exact sub_ne_zero.mpr (hz_ne_root b hb_roots)
      positivity
    exact add_pos_of_pos_of_nonneg hterm_pos hrest_nonneg
  have hnormSq_eq : Complex.normSq z = 1 := by
    have hzero : (Complex.normSq z - 1) * T = 0 := by
      rw [hsum_formula, hcard] at hre_sum
      nlinarith
    rcases mul_eq_zero.mp hzero with hleft | hright
    · nlinarith
    · exact False.elim ((ne_of_gt hT_pos) hright)
  have hsq : ‖z‖ ^ 2 = (1 : ℝ) := by
    simpa [Complex.normSq_eq_norm_sq] using hnormSq_eq
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
