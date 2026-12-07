import Mathlib

private lemma putnam_2015_b1_five_ordered_roots {F : ℝ → ℝ}
    (hzeros : ({x : ℝ | F x = 0}.encard ≥ (5 : ℕ))) :
    ∃ x0 x1 x2 x3 x4 : ℝ,
      x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧ x3 < x4 ∧
      F x0 = 0 ∧ F x1 = 0 ∧ F x2 = 0 ∧ F x3 = 0 ∧ F x4 = 0 := by
  classical
  obtain ⟨t, htsub, htcard⟩ :=
    Set.exists_subset_encard_eq (s := {x : ℝ | F x = 0}) hzeros
  have htfin : t.Finite := Set.finite_of_encard_eq_coe htcard
  let T : Finset ℝ := htfin.toFinset
  have hTcard : T.card = 5 := by
    have henc := htfin.encard_eq_coe_toFinset_card
    rw [htcard] at henc
    exact_mod_cast henc.symm
  let e : Fin 5 ↪o ℝ := T.orderEmbOfFin hTcard
  have hroot : ∀ i : Fin 5, F (e i) = 0 := by
    intro i
    have hmemT : e i ∈ T := Finset.orderEmbOfFin_mem T hTcard i
    have hmemt : e i ∈ t := by simpa [T] using hmemT
    exact htsub hmemt
  refine ⟨e 0, e 1, e 2, e 3, e 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e.strictMono (by decide)
  · exact e.strictMono (by decide)
  · exact e.strictMono (by decide)
  · exact e.strictMono (by decide)
  · exact hroot 0
  · exact hroot 1
  · exact hroot 2
  · exact hroot 3
  · exact hroot 4

private lemma putnam_2015_b1_rolle_three {F : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F)
    (hzeros : ({x : ℝ | F x = 0}.encard ≥ (5 : ℕ))) :
    ({x : ℝ | iteratedDeriv 3 F x = 0}.encard ≥ (2 : ℕ)) := by
  classical
  obtain ⟨x0, x1, x2, x3, x4, hx01, hx12, hx23, hx34,
    hF0, hF1, hF2, hF3, hF4⟩ := putnam_2015_b1_five_ordered_roots hzeros
  have hFcont : Continuous F := hF.continuous
  have hdFcont : Continuous (deriv F) := hF.continuous_deriv (by norm_num)
  have hF2cont : Continuous (iteratedDeriv 2 F) :=
    hF.continuous_iteratedDeriv 2 (by norm_num)
  obtain ⟨y0, hy0int, hy0zero⟩ :=
    exists_deriv_eq_zero hx01 hFcont.continuousOn (by rw [hF0, hF1])
  obtain ⟨y1, hy1int, hy1zero⟩ :=
    exists_deriv_eq_zero hx12 hFcont.continuousOn (by rw [hF1, hF2])
  obtain ⟨y2, hy2int, hy2zero⟩ :=
    exists_deriv_eq_zero hx23 hFcont.continuousOn (by rw [hF2, hF3])
  obtain ⟨y3, hy3int, hy3zero⟩ :=
    exists_deriv_eq_zero hx34 hFcont.continuousOn (by rw [hF3, hF4])
  have hy01 : y0 < y1 := by linarith [hy0int.2, hy1int.1]
  have hy12 : y1 < y2 := by linarith [hy1int.2, hy2int.1]
  have hy23 : y2 < y3 := by linarith [hy2int.2, hy3int.1]
  obtain ⟨z0, hz0int, hz0zero'⟩ :=
    exists_deriv_eq_zero hy01 hdFcont.continuousOn (by rw [hy0zero, hy1zero])
  obtain ⟨z1, hz1int, hz1zero'⟩ :=
    exists_deriv_eq_zero hy12 hdFcont.continuousOn (by rw [hy1zero, hy2zero])
  obtain ⟨z2, hz2int, hz2zero'⟩ :=
    exists_deriv_eq_zero hy23 hdFcont.continuousOn (by rw [hy2zero, hy3zero])
  have hz0zero : iteratedDeriv 2 F z0 = 0 := by
    simpa [iteratedDeriv_succ] using hz0zero'
  have hz1zero : iteratedDeriv 2 F z1 = 0 := by
    simpa [iteratedDeriv_succ] using hz1zero'
  have hz2zero : iteratedDeriv 2 F z2 = 0 := by
    simpa [iteratedDeriv_succ] using hz2zero'
  have hz01 : z0 < z1 := by linarith [hz0int.2, hz1int.1]
  have hz12 : z1 < z2 := by linarith [hz1int.2, hz2int.1]
  obtain ⟨w0, hw0int, hw0zero'⟩ :=
    exists_deriv_eq_zero hz01 hF2cont.continuousOn (by rw [hz0zero, hz1zero])
  obtain ⟨w1, hw1int, hw1zero'⟩ :=
    exists_deriv_eq_zero hz12 hF2cont.continuousOn (by rw [hz1zero, hz2zero])
  have hw0zero : iteratedDeriv 3 F w0 = 0 := by
    simpa [iteratedDeriv_succ] using hw0zero'
  have hw1zero : iteratedDeriv 3 F w1 = 0 := by
    simpa [iteratedDeriv_succ] using hw1zero'
  have hw01 : w0 < w1 := by linarith [hw0int.2, hw1int.1]
  have hpair : ({w0, w1} : Set ℝ) ⊆ {x : ℝ | iteratedDeriv 3 F x = 0} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq] at hx ⊢
    rcases hx with rfl | rfl
    · exact hw0zero
    · exact hw1zero
  calc
    (2 : ℕ∞) = ({w0, w1} : Set ℝ).encard :=
      (Set.encard_pair (ne_of_lt hw01)).symm
    _ ≤ ({x : ℝ | iteratedDeriv 3 F x = 0}.encard) := Set.encard_mono hpair

private lemma putnam_2015_b1_deriv_exp_half (x : ℝ) :
    deriv (fun y : ℝ => Real.exp (y / 2)) x = (1 / 2 : ℝ) * Real.exp (x / 2) := by
  have hlin : HasDerivAt (fun y : ℝ => y / 2) (1 / 2 : ℝ) x := by
    simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
  have hderiv := ((Real.hasDerivAt_exp (x / 2)).comp x hlin).deriv
  change deriv (Real.exp ∘ fun y : ℝ => y / 2) x = (1 / 2 : ℝ) * Real.exp (x / 2)
  rw [hderiv]
  ring

private lemma putnam_2015_b1_deriv_mul_exp_half (u : ℝ → ℝ) (hu : Differentiable ℝ u) :
    deriv (fun x => Real.exp (x / 2) * u x) =
      fun x => Real.exp (x / 2) * (deriv u x + u x / 2) := by
  funext x
  have hE : DifferentiableAt ℝ (fun y : ℝ => Real.exp (y / 2)) x := by fun_prop
  rw [show deriv (fun y : ℝ => Real.exp (y / 2) * u y) x =
      deriv (fun y : ℝ => Real.exp (y / 2)) x * u x +
        Real.exp (x / 2) * deriv u x by
        simpa using! deriv_mul hE (hu x)]
  rw [putnam_2015_b1_deriv_exp_half]
  ring

private lemma putnam_2015_b1_hasDerivAt_div_const (f : ℝ → ℝ) {x c : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun y : ℝ => f y / c) (deriv f x / c) x := by
  simpa [div_eq_mul_inv, mul_comm] using hf.hasDerivAt.const_mul (c⁻¹)

private lemma putnam_2015_b1_iteratedDeriv_two_exp_mul (f : ℝ → ℝ) (hf2 : ContDiff ℝ 2 f) :
    iteratedDeriv 2 (fun x => Real.exp (x / 2) * f x) =
      fun x => Real.exp (x / 2) * (iteratedDeriv 2 f x + deriv f x + f x / 4) := by
  have hf : Differentiable ℝ f := hf2.differentiable (by norm_num)
  have hdf : Differentiable ℝ (deriv f) := hf2.differentiable_deriv_two
  have hF1 : deriv (fun x => Real.exp (x / 2) * f x) =
      fun x => Real.exp (x / 2) * (deriv f x + f x / 2) :=
    putnam_2015_b1_deriv_mul_exp_half f hf
  funext x
  rw [show iteratedDeriv 2 (fun x => Real.exp (x / 2) * f x) =
      deriv (deriv (fun x => Real.exp (x / 2) * f x)) by
        simp [iteratedDeriv_succ], hF1]
  have hBdiff : Differentiable ℝ (fun y : ℝ => deriv f y + f y / 2) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using!
      hdf.add (hf.const_mul (1 / 2 : ℝ))
  rw [putnam_2015_b1_deriv_mul_exp_half (fun y : ℝ => deriv f y + f y / 2) hBdiff]
  dsimp
  have hBderiv : deriv (fun y : ℝ => deriv f y + f y / 2) x =
      iteratedDeriv 2 f x + deriv f x / 2 := by
    have h1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
      simpa [iteratedDeriv_succ] using (hdf x).hasDerivAt
    exact (h1.add (putnam_2015_b1_hasDerivAt_div_const f (hf x) (c := 2))).deriv
  rw [hBderiv]
  ring

private lemma putnam_2015_b1_iteratedDeriv_three_exp_mul (f : ℝ → ℝ)
    (hf2 : ContDiff ℝ 2 f) (hf2diff : Differentiable ℝ (iteratedDeriv 2 f)) :
    iteratedDeriv 3 (fun x => Real.exp (x / 2) * f x) =
      fun x => Real.exp (x / 2) *
        (iteratedDeriv 3 f x + (3 / 2 : ℝ) * iteratedDeriv 2 f x +
          (3 / 4 : ℝ) * deriv f x + f x / 8) := by
  have hf : Differentiable ℝ f := hf2.differentiable (by norm_num)
  have hdf : Differentiable ℝ (deriv f) := hf2.differentiable_deriv_two
  have hF2 := putnam_2015_b1_iteratedDeriv_two_exp_mul f hf2
  funext x
  rw [show iteratedDeriv 3 (fun x => Real.exp (x / 2) * f x) =
      deriv (iteratedDeriv 2 (fun x => Real.exp (x / 2) * f x)) by
        simp [iteratedDeriv_succ], hF2]
  have hBdiff : Differentiable ℝ
      (fun y : ℝ => iteratedDeriv 2 f y + deriv f y + f y / 4) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using!
      (hf2diff.add hdf).add (hf.const_mul (1 / 4 : ℝ))
  rw [putnam_2015_b1_deriv_mul_exp_half
    (fun y : ℝ => iteratedDeriv 2 f y + deriv f y + f y / 4) hBdiff]
  dsimp
  have hBderiv : deriv (fun y : ℝ => iteratedDeriv 2 f y + deriv f y + f y / 4) x =
      iteratedDeriv 3 f x + iteratedDeriv 2 f x + deriv f x / 4 := by
    have h1 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
      simpa [iteratedDeriv_succ] using (hf2diff x).hasDerivAt
    have h2 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
      simpa [iteratedDeriv_succ] using (hdf x).hasDerivAt
    exact ((h1.add h2).add
      (putnam_2015_b1_hasDerivAt_div_const f (hf x) (c := 4))).deriv
  rw [hBderiv]
  ring

/--
Let $f$ be a three times differentiable function (defined on $\mathbb{R}$ and real-valued) such that $f$ has at least five distinct real zeros. Prove that $f+6f'+12f''+8f'''$ has at least two distinct real zeros.
-/
theorem putnam_2015_b1
(f : ℝ → ℝ)
(nzeros : (ℝ → ℝ) → ℕ → Prop)
(fdiff : ContDiff ℝ 2 f ∧ Differentiable ℝ (iteratedDeriv 2 f))
(hnzeros : ∀ f' : ℝ → ℝ, ∀ n : ℕ, nzeros f' n = ({x : ℝ | f' x = 0}.encard ≥ n))
(fzeros : nzeros f 5)
: nzeros (f + 6 * deriv f + 12 * iteratedDeriv 2 f + 8 * iteratedDeriv 3 f) 2 :=
by
  classical
  have hfzeros : ({x : ℝ | f x = 0}.encard ≥ (5 : ℕ)) := by
    simpa using (Eq.mp (hnzeros f 5) fzeros)
  let F : ℝ → ℝ := fun x => Real.exp (x / 2) * f x
  have hFdiff : ContDiff ℝ 2 F := by
    have hf2 : ContDiff ℝ 2 f := fdiff.1
    dsimp [F]
    fun_prop
  have hFzeros : ({x : ℝ | F x = 0}.encard ≥ (5 : ℕ)) := by
    have hsub : {x : ℝ | f x = 0} ⊆ {x : ℝ | F x = 0} := by
      intro x hx
      simp [F, hx]
    exact le_trans hfzeros (Set.encard_mono hsub)
  have hF3zeros : ({x : ℝ | iteratedDeriv 3 F x = 0}.encard ≥ (2 : ℕ)) :=
    putnam_2015_b1_rolle_three hFdiff hFzeros
  rw [hnzeros (f + 6 * deriv f + 12 * iteratedDeriv 2 f + 8 * iteratedDeriv 3 f) 2]
  have hF3formula := putnam_2015_b1_iteratedDeriv_three_exp_mul f fdiff.1 fdiff.2
  have hsub : {x : ℝ | iteratedDeriv 3 F x = 0} ⊆
      {x : ℝ | (f + 6 * deriv f + 12 * iteratedDeriv 2 f +
        8 * iteratedDeriv 3 f) x = 0} := by
    intro x hx
    have hx' : iteratedDeriv 3 (fun x => Real.exp (x / 2) * f x) x = 0 := by
      simpa [F] using hx
    rw [hF3formula] at hx'
    have hbracket : iteratedDeriv 3 f x + (3 / 2 : ℝ) * iteratedDeriv 2 f x +
        (3 / 4 : ℝ) * deriv f x + f x / 8 = 0 := by
      rcases mul_eq_zero.mp hx' with hexp | hsum
      · exact False.elim ((Real.exp_ne_zero (x / 2)) hexp)
      · exact hsum
    change f x + 6 * deriv f x + 12 * iteratedDeriv 2 f x +
      8 * iteratedDeriv 3 f x = 0
    nlinarith
  exact le_trans hF3zeros (Set.encard_mono hsub)
