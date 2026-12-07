import Mathlib

open Polynomial BigOperators Filter
open scoped Topology

private lemma putnam1999A2_isSumSq_C_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    IsSumSq (Polynomial.C c) := by
  refine IsSquare.isSumSq ⟨Polynomial.C (Real.sqrt c), ?_⟩
  rw [← Polynomial.C_mul, ← sq, Real.sq_sqrt hc]

private lemma putnam1999A2_monic_mul_divByMonic_eq_of_dvd {p q : Polynomial ℝ}
    (hqM : q.Monic) (hdiv : q ∣ p) : q * (p /ₘ q) = p := by
  have hmod : p %ₘ q = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hqM).2 hdiv
  have h := Polynomial.modByMonic_add_div p hqM
  rw [hmod, zero_add] at h
  exact h

private lemma putnam1999A2_quotient_nonneg_of_pos_factor {p q : Polynomial ℝ}
    (hp : ∀ x : ℝ, 0 ≤ p.eval x) (hdiv : q ∣ p) (hqM : q.Monic)
    (hqpos : ∀ x : ℝ, 0 < q.eval x) :
    ∀ x : ℝ, 0 ≤ (p /ₘ q).eval x := by
  have hp_eq : q * (p /ₘ q) = p :=
    putnam1999A2_monic_mul_divByMonic_eq_of_dvd hqM hdiv
  intro x
  have hmul : q.eval x * (p /ₘ q).eval x = p.eval x := by
    simpa [Polynomial.eval_mul] using congrArg (fun r : Polynomial ℝ => r.eval x) hp_eq
  exact nonneg_of_mul_nonneg_left (by rw [mul_comm, hmul]; exact hp x) (hqpos x)

private lemma putnam1999A2_square_factor_quotient_nonneg {p : Polynomial ℝ} {a : ℝ}
    (hp : ∀ x : ℝ, 0 ≤ p.eval x)
    (hdiv : (Polynomial.X - Polynomial.C a) ^ 2 ∣ p) :
    ∀ x : ℝ, 0 ≤ (p /ₘ ((Polynomial.X - Polynomial.C a) ^ 2)).eval x := by
  let d : Polynomial ℝ := (Polynomial.X - Polynomial.C a) ^ 2
  let r : Polynomial ℝ := p /ₘ d
  have hdM : d.Monic := by
    dsimp [d]
    exact (Polynomial.monic_X_sub_C a).pow 2
  have hp_eq : d * r = p :=
    putnam1999A2_monic_mul_divByMonic_eq_of_dvd hdM (by simpa [d] using hdiv)
  have haway : ∀ y : ℝ, y ≠ a → 0 ≤ r.eval y := by
    intro y hy
    have hdpos : 0 < d.eval y := by
      dsimp [d]
      simp [pow_two]
      exact sub_ne_zero.mpr hy
    have hmul : d.eval y * r.eval y = p.eval y := by
      simpa [Polynomial.eval_mul] using congrArg (fun s : Polynomial ℝ => s.eval y) hp_eq
    exact nonneg_of_mul_nonneg_left (by rw [mul_comm, hmul]; exact hp y) hdpos
  intro x
  by_cases hx : x = a
  · subst x
    have htend_arg : Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
      simpa [add_zero] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have htend : Tendsto (fun n : ℕ => r.eval (a + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (r.eval a)) := by
      exact ((Polynomial.continuous r).continuousAt.tendsto).comp htend_arg
    exact ge_of_tendsto htend (Filter.Eventually.of_forall (fun n => by
      apply haway
      intro hEq
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have : 1 / ((n : ℝ) + 1) = 0 := by linarith
      linarith))
  · simpa [r, d] using haway x hx

private lemma putnam1999A2_monic_irreducible_no_real_root_sos_and_pos {q : Polynomial ℝ}
    (hqM : q.Monic) (hqI : Irreducible q) (hno : ∀ x : ℝ, q.eval x ≠ 0) :
    IsSumSq q ∧ ∀ x : ℝ, 0 < q.eval x := by
  have hdeg_ne_one : q.natDegree ≠ 1 := by
    intro hdeg1
    obtain ⟨r, hr⟩ := Polynomial.isMonicOfDegree_one_iff.mp
      (Polynomial.IsMonicOfDegree.mk hdeg1 hqM)
    have hroot : q.eval (-r) = 0 := by
      simp [hr]
    exact hno (-r) hroot
  have hdeg : q.natDegree = 2 := by
    have hpos : 0 < q.natDegree := hqI.natDegree_pos
    have hle : q.natDegree ≤ 2 := hqI.natDegree_le_two
    omega
  obtain ⟨b, c, hqeq⟩ := Polynomial.isMonicOfDegree_two_iff.mp
    (Polynomial.IsMonicOfDegree.mk hdeg hqM)
  let d : ℝ := c - (b / 2) ^ 2
  have hcomp : ∀ x : ℝ, q.eval x = (x + b / 2) ^ 2 + d := by
    intro x
    rw [hqeq]
    simp [d]
    ring
  have hd_nonneg : 0 ≤ d := by
    by_contra hd
    have hdlt : d < 0 := lt_of_not_ge hd
    let x0 : ℝ := -b / 2 + Real.sqrt (-d)
    have hxcenter : x0 + b / 2 = Real.sqrt (-d) := by
      dsimp [x0]
      ring
    have hroot : q.eval x0 = 0 := by
      rw [hcomp x0, hxcenter, Real.sq_sqrt]
      · ring
      · linarith
    exact hno x0 hroot
  have hsqrt_mul : Real.sqrt d * Real.sqrt d = d := by
    rw [← sq, Real.sq_sqrt hd_nonneg]
  have hpoly : q = (Polynomial.X + Polynomial.C (b / 2)) *
      (Polynomial.X + Polynomial.C (b / 2)) +
      Polynomial.C (Real.sqrt d) * Polynomial.C (Real.sqrt d) := by
    apply Polynomial.funext
    intro x
    rw [hcomp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    rw [hsqrt_mul]
    ring
  constructor
  · rw [hpoly]
    exact (IsSumSq.mul_self (Polynomial.X + Polynomial.C (b / 2) : Polynomial ℝ)).add
      (IsSumSq.mul_self (Polynomial.C (Real.sqrt d) : Polynomial ℝ))
  · intro x
    have hnonneg : 0 ≤ q.eval x := by
      rw [hcomp x]
      exact add_nonneg (sq_nonneg _) hd_nonneg
    exact lt_of_le_of_ne hnonneg (Ne.symm (hno x))

private lemma putnam1999A2_nonnegative_poly_isSumSq
    (p : Polynomial ℝ) (hp : ∀ x : ℝ, 0 ≤ p.eval x) : IsSumSq p := by
  classical
  generalize hn : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
      by_cases hpzero : p = 0
      · simp [hpzero]
      by_cases hdeg0 : p.natDegree = 0
      · have hpCcoeff : p = Polynomial.C (p.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hpC : p = Polynomial.C (p.eval 0) := by
          rw [hpCcoeff]
          simp
        rw [hpC]
        exact putnam1999A2_isSumSq_C_of_nonneg (hp 0)
      by_cases hroot : ∃ a : ℝ, p.eval a = 0
      · obtain ⟨a, ha⟩ := hroot
        have hlocal : IsLocalMin (fun x : ℝ => p.eval x) a := by
          exact Filter.Eventually.of_forall fun x => by simpa [ha] using hp x
        have hder : p.derivative.eval a = 0 := hlocal.hasDerivAt_eq_zero (p.hasDerivAt a)
        have hrootp : p.IsRoot a := by simpa [Polynomial.IsRoot] using ha
        have hrootder : p.derivative.IsRoot a := by simpa [Polynomial.IsRoot] using hder
        have hrm : 1 < Polynomial.rootMultiplicity a p :=
          (Polynomial.one_lt_rootMultiplicity_iff_isRoot hpzero).2 ⟨hrootp, hrootder⟩
        have h2le : 2 ≤ Polynomial.rootMultiplicity a p := by omega
        have hdiv : (Polynomial.X - Polynomial.C a) ^ 2 ∣ p :=
          dvd_trans (pow_dvd_pow (Polynomial.X - Polynomial.C a) h2le)
            (Polynomial.pow_rootMultiplicity_dvd p a)
        let d : Polynomial ℝ := (Polynomial.X - Polynomial.C a) ^ 2
        let r : Polynomial ℝ := p /ₘ d
        have hdM : d.Monic := by
          dsimp [d]
          exact (Polynomial.monic_X_sub_C a).pow 2
        have hddeg : d.natDegree = 2 := by
          dsimp [d]
          rw [(Polynomial.monic_X_sub_C a).natDegree_pow, Polynomial.natDegree_X_sub_C]
        have hrnonneg : ∀ x : ℝ, 0 ≤ r.eval x := by
          simpa [r, d] using putnam1999A2_square_factor_quotient_nonneg hp hdiv
        have hrdeg : r.natDegree < p.natDegree := by
          have hdivdeg : r.natDegree = p.natDegree - d.natDegree := by
            simpa [r] using Polynomial.natDegree_divByMonic p hdM
          rw [hdivdeg, hddeg]
          have hpdegpos : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg0
          omega
        have hrsos : IsSumSq r := ih r.natDegree (by rw [← hn]; exact hrdeg) r hrnonneg rfl
        have hdsos : IsSumSq d := by
          dsimp [d]
          simp [pow_two]
        have hp_eq : d * r = p :=
          putnam1999A2_monic_mul_divByMonic_eq_of_dvd hdM (by simpa [d] using hdiv)
        have : IsSumSq (d * r) := hdsos.mul hrsos
        simpa [hp_eq] using this
      · have hno : ∀ x : ℝ, p.eval x ≠ 0 := by
          intro x hx
          exact hroot ⟨x, hx⟩
        have hpdegpos : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg0
        obtain ⟨q, hqM, hqI, hqdiv⟩ :=
          Polynomial.exists_monic_irreducible_factor p
            (Polynomial.not_isUnit_of_natDegree_pos p hpdegpos)
        have hqno : ∀ x : ℝ, q.eval x ≠ 0 := by
          intro x hx
          rcases hqdiv with ⟨r, hr⟩
          have hp_at : p.eval x = 0 := by
            rw [hr, Polynomial.eval_mul, hx, zero_mul]
          exact hno x hp_at
        have hqdata := putnam1999A2_monic_irreducible_no_real_root_sos_and_pos hqM hqI hqno
        let r : Polynomial ℝ := p /ₘ q
        have hrnonneg : ∀ x : ℝ, 0 ≤ r.eval x := by
          simpa [r] using putnam1999A2_quotient_nonneg_of_pos_factor hp hqdiv hqM hqdata.2
        have hrdeg : r.natDegree < p.natDegree := by
          have hdivdeg : r.natDegree = p.natDegree - q.natDegree := by
            simpa [r] using Polynomial.natDegree_divByMonic p hqM
          rw [hdivdeg]
          have hqdegpos : 0 < q.natDegree := hqI.natDegree_pos
          omega
        have hrsos : IsSumSq r := ih r.natDegree (by rw [← hn]; exact hrdeg) r hrnonneg rfl
        have hp_eq : q * r = p := putnam1999A2_monic_mul_divByMonic_eq_of_dvd hqM hqdiv
        have : IsSumSq (q * r) := hqdata.1.mul hrsos
        simpa [hp_eq] using this

private lemma putnam1999A2_isSumSq_to_exists {p : Polynomial ℝ} (hp : IsSumSq p) :
    ∃ᵉ (k) (f : Fin k → Polynomial ℝ),
      k > 0 ∧
      ∀ x : ℝ, p.eval x = ∑ j : Fin k, ((f j).eval x) ^ 2 := by
  induction hp with
  | zero =>
      refine ⟨1, fun _ => 0, by norm_num, ?_⟩
      intro x
      simp
  | sq_add a hs ih =>
      rcases ih with ⟨k, f, hk, hsum⟩
      refine ⟨k + 1, Fin.lastCases a f, by omega, ?_⟩
      intro x
      rw [Fin.sum_univ_castSucc]
      simp [Fin.lastCases_castSucc, Fin.lastCases_last, hsum x, Polynomial.eval_add,
        Polynomial.eval_mul, pow_two]
      ring

/--
Let $p(x)$ be a polynomial that is nonnegative for all real $x$.  Prove that for some $k$, there are polynomials $f_1(x),\dots,f_k(x$) such that \[p(x) =  \sum_{j=1}^k (f_j(x))^2.\]
-/
theorem putnam_1999_a2
(p : Polynomial ℝ)
(hp : ∀ x, p.eval x ≥ 0)
: ∃ᵉ (k) (f : Fin k → Polynomial ℝ),
    k > 0 ∧
    ∀ x : ℝ, p.eval x = ∑ j : Fin k, ((f j).eval x) ^ 2 :=
by
  exact putnam1999A2_isSumSq_to_exists (putnam1999A2_nonnegative_poly_isSumSq p hp)
