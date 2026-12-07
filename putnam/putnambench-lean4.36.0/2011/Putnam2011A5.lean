import Mathlib

open Topology Filter Matrix

private lemma putnam_2011_a5_vec_ext
(vec : ℝ → ℝ → (Fin 2 → ℝ))
(hvec : ∀ x y : ℝ, (vec x y) 0 = x ∧ (vec x y) 1 = y)
(x y : ℝ) : vec x y = ![x, y] := by
  funext i
  fin_cases i
  · exact (hvec x y).1
  · exact (hvec x y).2

private lemma putnam_2011_a5_vec_prod_contDiff
(vec : ℝ → ℝ → (Fin 2 → ℝ))
(hvec : ∀ x y : ℝ, (vec x y) 0 = x ∧ (vec x y) 1 = y) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => vec p.1 p.2) := by
  have hrepr : (fun p : ℝ × ℝ => vec p.1 p.2) =
      (fun p : ℝ × ℝ => ![p.1, p.2]) := by
    funext p
    exact putnam_2011_a5_vec_ext vec hvec p.1 p.2
  rw [hrepr]
  rw [contDiff_pi]
  intro i
  fin_cases i
  · simpa using (contDiff_fst : ContDiff ℝ 2 (fun p : ℝ × ℝ => p.1))
  · simpa using (contDiff_snd : ContDiff ℝ 2 (fun p : ℝ × ℝ => p.2))

private lemma putnam_2011_a5_F_vec_contDiff
(F : (Fin 2 → ℝ) → ℝ)
(vec : ℝ → ℝ → (Fin 2 → ℝ))
(hFdiff : ContDiff ℝ 2 F)
(hvec : ∀ x y : ℝ, (vec x y) 0 = x ∧ (vec x y) 1 = y) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => F (vec p.1 p.2)) := by
  exact hFdiff.comp (putnam_2011_a5_vec_prod_contDiff vec hvec)

private lemma putnam_2011_a5_diag_zero
(F : (Fin 2 → ℝ) → ℝ)
(vec : ℝ → ℝ → (Fin 2 → ℝ))
(prop1 : ∀ uu : Fin 2 → ℝ, uu 0 = uu 1 → F uu = 0)
(hvec : ∀ x y : ℝ, (vec x y) 0 = x ∧ (vec x y) 1 = y)
(u : ℝ) : F (vec u u) = 0 := by
  exact prop1 (vec u u) ((hvec u u).1.trans (hvec u u).2.symm)

private lemma putnam_2011_a5_grad_scalar
(F : (Fin 2 → ℝ) → ℝ)
(g : ℝ → ℝ)
(vec : ℝ → ℝ → (Fin 2 → ℝ))
(Fgrad : (Fin 2 → ℝ) → (Fin 2 → ℝ))
(parallel : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop)
(hparallel : parallel = (fun u v : Fin 2 → ℝ => ∃ c : ℝ, u = c • v))
(hvec : ∀ x y : ℝ, (vec x y) 0 = x ∧ (vec x y) 1 = y)
(hFgrad : ∀ uv : Fin 2 → ℝ, Fgrad uv 0 = deriv (fun x : ℝ => F (vec x (uv 1))) (uv 0) ∧ Fgrad uv 1 = deriv (fun y : ℝ => F (vec (uv 0) y)) (uv 1))
(prop3 : ∀ uv : Fin 2 → ℝ, Fgrad uv = 0 ∨ parallel (Fgrad uv) (vec (g (uv 0)) (-g (uv 1))))
(u v : ℝ) :
    ∃ c : ℝ,
      deriv (fun x : ℝ => F (vec x v)) u = c * g u ∧
      deriv (fun y : ℝ => F (vec u y)) v = -c * g v := by
  let uv := vec u v
  have huv0 : uv 0 = u := (hvec u v).1
  have huv1 : uv 1 = v := (hvec u v).2
  have hgrad := hFgrad uv
  rcases prop3 uv with hzero | hpar
  · refine ⟨0, ?_, ?_⟩
    · calc
        deriv (fun x : ℝ => F (vec x v)) u =
            deriv (fun x : ℝ => F (vec x (uv 1))) (uv 0) := by rw [huv0, huv1]
        _ = Fgrad uv 0 := hgrad.1.symm
        _ = 0 * g u := by simp [hzero]
    · calc
        deriv (fun y : ℝ => F (vec u y)) v =
            deriv (fun y : ℝ => F (vec (uv 0) y)) (uv 1) := by rw [huv0, huv1]
        _ = Fgrad uv 1 := hgrad.2.symm
        _ = -0 * g v := by simp [hzero]
  · rw [hparallel] at hpar
    rcases hpar with ⟨c, hc⟩
    have hcomp0 : Fgrad uv 0 = c * g u := by
      calc
        Fgrad uv 0 = (c • vec (g (uv 0)) (-g (uv 1))) 0 := by rw [hc]
        _ = c * g (uv 0) := by simp [Pi.smul_apply, hvec]
        _ = c * g u := by rw [huv0]
    have hcomp1 : Fgrad uv 1 = -c * g v := by
      calc
        Fgrad uv 1 = (c • vec (g (uv 0)) (-g (uv 1))) 1 := by rw [hc]
        _ = c * (-g (uv 1)) := by simp [Pi.smul_apply, hvec]
        _ = -c * g v := by rw [huv1]; ring
    refine ⟨c, ?_, ?_⟩
    · calc
        deriv (fun x : ℝ => F (vec x v)) u =
            deriv (fun x : ℝ => F (vec x (uv 1))) (uv 0) := by rw [huv0, huv1]
        _ = Fgrad uv 0 := hgrad.1.symm
        _ = c * g u := hcomp0
    · calc
        deriv (fun y : ℝ => F (vec u y)) v =
            deriv (fun y : ℝ => F (vec (uv 0) y)) (uv 1) := by rw [huv0, huv1]
        _ = Fgrad uv 1 := hgrad.2.symm
        _ = -c * g v := hcomp1

private lemma putnam_2011_a5_fderiv_scalar
(F : (Fin 2 → ℝ) → ℝ)
(g : ℝ → ℝ)
(vec : ℝ → ℝ → (Fin 2 → ℝ))
(hFvecdiff : ContDiff ℝ 2 (fun p : ℝ × ℝ => F (vec p.1 p.2)))
(hgrad_scalar : ∀ u v : ℝ, ∃ c : ℝ,
    deriv (fun x : ℝ => F (vec x v)) u = c * g u ∧
    deriv (fun y : ℝ => F (vec u y)) v = -c * g v)
(u v : ℝ) :
    ∃ c : ℝ,
      (fderiv ℝ (fun p : ℝ × ℝ => F (vec p.1 p.2)) (u, v)) (1, 0) = c * g u ∧
      (fderiv ℝ (fun p : ℝ × ℝ => F (vec p.1 p.2)) (u, v)) (0, 1) = -c * g v := by
  let H : ℝ × ℝ → ℝ := fun p => F (vec p.1 p.2)
  have hdiff : Differentiable ℝ H := hFvecdiff.differentiable (by norm_num)
  have hxderiv : HasDerivAt (fun x : ℝ => H (x, v))
      ((fderiv ℝ H (u, v)) (1, 0)) u := by
    have hpair : HasDerivAt (fun x : ℝ => (x, v)) ((1, 0) : ℝ × ℝ) u := by
      simpa [ContinuousLinearMap.inl_apply] using
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) u v).hasDerivAt
    simpa [H, Function.comp_def] using ((hdiff (u, v)).hasFDerivAt.comp_hasDerivAt u hpair)
  have hyderiv : HasDerivAt (fun y : ℝ => H (u, y))
      ((fderiv ℝ H (u, v)) (0, 1)) v := by
    have hpair : HasDerivAt (fun y : ℝ => (u, y)) ((0, 1) : ℝ × ℝ) v := by
      simpa [ContinuousLinearMap.inr_apply] using
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) u v).hasDerivAt
    simpa [H, Function.comp_def] using ((hdiff (u, v)).hasFDerivAt.comp_hasDerivAt v hpair)
  rcases hgrad_scalar u v with ⟨c, hcx, hcy⟩
  refine ⟨c, ?_, ?_⟩
  · calc
      (fderiv ℝ H (u, v)) (1, 0) = deriv (fun x : ℝ => H (x, v)) u := hxderiv.deriv.symm
      _ = c * g u := hcx
  · calc
      (fderiv ℝ H (u, v)) (0, 1) = deriv (fun y : ℝ => H (u, y)) v := hyderiv.deriv.symm
      _ = -c * g v := hcy

private lemma putnam_2011_a5_fderiv_kernel
(F : (Fin 2 → ℝ) → ℝ)
(g : ℝ → ℝ)
(vec : ℝ → ℝ → (Fin 2 → ℝ))
(hFvecdiff : ContDiff ℝ 2 (fun p : ℝ × ℝ => F (vec p.1 p.2)))
(prop2 : ∀ x : ℝ, g x > 0 ∧ x ^ 2 * g x ≤ 1)
(hgrad_scalar : ∀ u v : ℝ, ∃ c : ℝ,
    deriv (fun x : ℝ => F (vec x v)) u = c * g u ∧
    deriv (fun y : ℝ => F (vec u y)) v = -c * g v)
(u v : ℝ) :
    (fderiv ℝ (fun p : ℝ × ℝ => F (vec p.1 p.2)) (u, v))
      ((g u)⁻¹, (g v)⁻¹) = 0 := by
  let H : ℝ × ℝ → ℝ := fun p => F (vec p.1 p.2)
  let L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ H (u, v)
  rcases putnam_2011_a5_fderiv_scalar F g vec hFvecdiff hgrad_scalar u v with
    ⟨c, hc₁, hc₂⟩
  have hgu : g u ≠ 0 := ne_of_gt (prop2 u).1
  have hgv : g v ≠ 0 := ne_of_gt (prop2 v).1
  have hdecomp : L ((g u)⁻¹, (g v)⁻¹) =
      (g u)⁻¹ * L (1, 0) + (g v)⁻¹ * L (0, 1) := by
    calc
      L ((g u)⁻¹, (g v)⁻¹) =
          L ((g u)⁻¹ • (1, 0) + (g v)⁻¹ • (0, 1)) := by
        congr 1
        ext <;> simp
      _ = L ((g u)⁻¹ • (1, 0)) + L ((g v)⁻¹ • (0, 1)) := by rw [map_add]
      _ = (g u)⁻¹ * L (1, 0) + (g v)⁻¹ * L (0, 1) := by
        rw [map_smul, map_smul]
        simp
  calc
    L ((g u)⁻¹, (g v)⁻¹) =
        (g u)⁻¹ * L (1, 0) + (g v)⁻¹ * L (0, 1) := hdecomp
    _ = 0 := by
      rw [hc₁, hc₂]
      field_simp [hgu, hgv]
      ring

private lemma putnam_2011_a5_hasDerivAt_kernel_curve
(F : (Fin 2 → ℝ) → ℝ)
(g : ℝ → ℝ)
(vec : ℝ → ℝ → (Fin 2 → ℝ))
(hFvecdiff : ContDiff ℝ 2 (fun p : ℝ × ℝ => F (vec p.1 p.2)))
(prop2 : ∀ x : ℝ, g x > 0 ∧ x ^ 2 * g x ≤ 1)
(hgrad_scalar : ∀ u v : ℝ, ∃ c : ℝ,
    deriv (fun x : ℝ => F (vec x v)) u = c * g u ∧
    deriv (fun y : ℝ => F (vec u y)) v = -c * g v)
{α β : ℝ → ℝ} {t : ℝ}
(hα : HasDerivAt α ((g (α t))⁻¹) t)
(hβ : HasDerivAt β ((g (β t))⁻¹) t) :
    HasDerivAt (fun s : ℝ => F (vec (α s) (β s))) 0 t := by
  let H : ℝ × ℝ → ℝ := fun p => F (vec p.1 p.2)
  have hdiff : Differentiable ℝ H := hFvecdiff.differentiable (by norm_num)
  have hpair : HasDerivAt (fun s : ℝ => (α s, β s))
      ((g (α t))⁻¹, (g (β t))⁻¹) t := hα.prodMk hβ
  have hcomp : HasDerivAt (fun s : ℝ => H (α s, β s))
      ((fderiv ℝ H (α t, β t)) ((g (α t))⁻¹, (g (β t))⁻¹)) t := by
    simpa [H, Function.comp_def] using
      ((hdiff (α t, β t)).hasFDerivAt.comp_hasDerivAt t hpair)
  have hzero := putnam_2011_a5_fderiv_kernel F g vec hFvecdiff prop2 hgrad_scalar (α t) (β t)
  simpa [H, hzero] using hcomp

private lemma putnam_2011_a5_inv_phi_apply
(phi : ℝ → ℝ)
(hphi_mono : StrictMono phi)
(x : ℝ) :
    Function.invFun phi (phi x) = x := by
  exact (Function.leftInverse_invFun hphi_mono.injective) x

private lemma putnam_2011_a5_inv_phi_range
(phi : ℝ → ℝ)
(hphi_mono : StrictMono phi)
{a : ℝ} (ha : a ∈ Set.range phi) :
    phi (Function.invFun phi a) = a := by
  rcases ha with ⟨x, rfl⟩
  simp [putnam_2011_a5_inv_phi_apply phi hphi_mono x]

private lemma putnam_2011_a5_inv_phi_hasDerivAt
(g phi : ℝ → ℝ)
(hg : ContDiff ℝ 2 g)
(hphi_def : phi = fun y : ℝ => ∫ t in (0 : ℝ)..y, g t)
(hphi_mono : StrictMono phi)
(prop2 : ∀ x : ℝ, g x > 0 ∧ x ^ 2 * g x ≤ 1)
(x : ℝ) :
    HasDerivAt (Function.invFun phi) (g x)⁻¹ (phi x) := by
  have hcont : Continuous g := hg.continuous
  have hstrict_int :
      HasStrictDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, g t) (g x) x := by
    exact hcont.integral_hasStrictDerivAt 0 x
  have hstrict : HasStrictDerivAt phi (g x) x := by
    simpa [hphi_def] using hstrict_int
  have hg_ne : g x ≠ 0 := ne_of_gt (prop2 x).1
  have hinv_event :
      ∀ᶠ y in 𝓝 x, Function.invFun phi (phi y) = y :=
    Filter.Eventually.of_forall fun y =>
      putnam_2011_a5_inv_phi_apply phi hphi_mono y
  exact (hstrict.to_local_left_inverse (hf' := hg_ne) hinv_event).hasDerivAt

private lemma putnam_2011_a5_inv_phi_shift_hasDerivAt
(g phi : ℝ → ℝ)
(hg : ContDiff ℝ 2 g)
(hphi_def : phi = fun y : ℝ => ∫ t in (0 : ℝ)..y, g t)
(hphi_mono : StrictMono phi)
(prop2 : ∀ x : ℝ, g x > 0 ∧ x ^ 2 * g x ≤ 1)
{a t : ℝ} (ha : a + t ∈ Set.range phi) :
    HasDerivAt (fun s : ℝ => Function.invFun phi (a + s))
      (g (Function.invFun phi (a + t)))⁻¹ t := by
  let x := Function.invFun phi (a + t)
  have hcenter : phi x = a + t := by
    exact putnam_2011_a5_inv_phi_range phi hphi_mono ha
  have hinv := putnam_2011_a5_inv_phi_hasDerivAt g phi hg hphi_def hphi_mono prop2 x
  have hinv' : HasDerivAt (Function.invFun phi)
      (g (Function.invFun phi (a + t)))⁻¹ (a + t) := by
    simpa [x, hcenter] using hinv
  have hlin : HasDerivAt (fun s : ℝ => a + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add a
  simpa [Function.comp_def] using hinv'.scomp t hlin

private lemma putnam_2011_a5_inv_phi_affine_hasDerivAt
(g phi : ℝ → ℝ)
(hg : ContDiff ℝ 2 g)
(hphi_def : phi = fun y : ℝ => ∫ t in (0 : ℝ)..y, g t)
(hphi_mono : StrictMono phi)
(prop2 : ∀ x : ℝ, g x > 0 ∧ x ^ 2 * g x ≤ 1)
{a b t : ℝ} (ha : a + b * t ∈ Set.range phi) :
    HasDerivAt (fun s : ℝ => Function.invFun phi (a + b * s))
      (b * (g (Function.invFun phi (a + b * t)))⁻¹) t := by
  let x := Function.invFun phi (a + b * t)
  have hcenter : phi x = a + b * t := by
    exact putnam_2011_a5_inv_phi_range phi hphi_mono ha
  have hinv := putnam_2011_a5_inv_phi_hasDerivAt g phi hg hphi_def hphi_mono prop2 x
  have hinv' : HasDerivAt (Function.invFun phi)
      (g (Function.invFun phi (a + b * t)))⁻¹ (a + b * t) := by
    simpa [x, hcenter] using hinv
  have hlin : HasDerivAt (fun s : ℝ => a + b * s) b t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul b).const_add a
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hinv'.scomp t hlin

private lemma putnam_2011_a5_range_mem_of_between
(phi : ℝ → ℝ)
(hphi_cont : Continuous phi)
{A C y : ℝ}
(hA : IsGLB (Set.range phi) A)
(hC : IsLUB (Set.range phi) C)
(hAy : A < y) (hyC : y < C) :
    y ∈ Set.range phi := by
  rcases hA.exists_between hAy with ⟨lo, hlo_mem, _hAlo, hloy⟩
  rcases hC.exists_between hyC with ⟨hi, hhi_mem, hyhi, _hhiC⟩
  rcases hlo_mem with ⟨xlo, rfl⟩
  rcases hhi_mem with ⟨xhi, rfl⟩
  exact intermediate_value_univ xlo xhi hphi_cont ⟨hloy.le, hyhi.le⟩

private lemma putnam_2011_a5_phi_hasDerivAt
(g : ℝ → ℝ)
(hg : ContDiff ℝ 2 g)
(x : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, g t) (g x) x := by
  have hcont : Continuous g := hg.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 x)) hcont.continuousAt

private lemma putnam_2011_a5_phi_deriv
(g : ℝ → ℝ)
(hg : ContDiff ℝ 2 g)
(x : ℝ) :
    deriv (fun y : ℝ => ∫ t in (0 : ℝ)..y, g t) x = g x := by
  exact (putnam_2011_a5_phi_hasDerivAt g hg x).deriv

private lemma putnam_2011_a5_phi_strictMono
(g : ℝ → ℝ)
(hg : ContDiff ℝ 2 g)
(prop2 : ∀ x : ℝ, g x > 0 ∧ x ^ 2 * g x ≤ 1) :
    StrictMono (fun y : ℝ => ∫ t in (0 : ℝ)..y, g t) := by
  refine strictMono_of_deriv_pos ?_
  intro x
  rw [putnam_2011_a5_phi_deriv g hg x]
  exact (prop2 x).1

private lemma putnam_2011_a5_phi_compact_bound
(g : ℝ → ℝ)
(hg : ContDiff ℝ 2 g) :
    ∃ B : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |∫ t in (0 : ℝ)..x, g t| ≤ B := by
  have hcont : Continuous g := hg.continuous
  rcases isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn) with ⟨M, hM⟩
  have hM0 : 0 ≤ M := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have := hM 0 h0mem
    exact (norm_nonneg (g 0)).trans this
  refine ⟨M, ?_⟩
  intro x hx
  have hxabs : |x| ≤ 1 := abs_le.mpr hx
  have hbound : ‖∫ t in (0 : ℝ)..x, g t‖ ≤ M * |x - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro t ht
    refine hM t ?_
    rcases (Set.mem_uIoc.mp ht) with htx | hxt
    · exact ⟨by linarith [htx.1], by linarith [htx.2, hx.2]⟩
    · exact ⟨by linarith [hxt.1, hx.1], by linarith [hxt.2]⟩
  have hmul : M * |x - 0| ≤ M := by
    have : |x - 0| ≤ 1 := by simpa using hxabs
    nlinarith [mul_le_mul_of_nonneg_left this hM0]
  simpa [Real.norm_eq_abs] using hbound.trans hmul

private lemma putnam_2011_a5_g_le_inv_sq_of_ne_zero
(g : ℝ → ℝ)
(prop2 : ∀ x : ℝ, g x > 0 ∧ x ^ 2 * g x ≤ 1)
{x : ℝ} (hx : x ≠ 0) :
    g x ≤ (x ^ 2)⁻¹ := by
  have hx2 : (0 : ℝ) < x ^ 2 := sq_pos_of_ne_zero hx
  rw [← one_div, le_div_iff₀' hx2]
  exact (prop2 x).2

private lemma putnam_2011_a5_inv_sq_right_tail_le_one
(x : ℝ) (hx : (1 : ℝ) ≤ x) :
    ∫ t in (1 : ℝ)..x, (t ^ 2)⁻¹ ≤ (1 : ℝ) := by
  have hcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc (1 : ℝ) x) := by
    refine (continuousOn_id.pow 2).inv₀ ?_
    intro t ht hzero
    have ht' : t ∈ Set.Icc (1 : ℝ) x := by simpa [Set.uIcc_of_le hx] using ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht'.1
    exact (sq_pos_of_ne_zero htpos.ne').ne' hzero
  have hint : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) MeasureTheory.volume (1 : ℝ) x :=
    hcont.intervalIntegrable
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun y : ℝ => - y⁻¹) ((t ^ 2)⁻¹) t := by
    intro t ht
    have ht' : t ∈ Set.Icc (1 : ℝ) x := by simpa [Set.uIcc_of_le hx] using ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht'.1
    simpa using (hasDerivAt_inv htpos.ne').fun_neg
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 : ℝ)) (b := x)
    (f := fun y : ℝ => - y⁻¹) (f' := fun y : ℝ => (y ^ 2)⁻¹) hderiv hint
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hxinv_nonneg : (0 : ℝ) ≤ x⁻¹ := inv_nonneg.mpr hxpos.le
  calc
    ∫ t in (1 : ℝ)..x, (t ^ 2)⁻¹ = 1 - x⁻¹ := by
      rw [hInt]
      norm_num
      ring
    _ ≤ 1 := by linarith

private lemma putnam_2011_a5_inv_sq_left_tail_le_one
(x : ℝ) (hx : x ≤ (-1 : ℝ)) :
    ∫ t in x..(-1 : ℝ), (t ^ 2)⁻¹ ≤ (1 : ℝ) := by
  have hcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc x (-1 : ℝ)) := by
    refine (continuousOn_id.pow 2).inv₀ ?_
    intro t ht hzero
    have ht' : t ∈ Set.Icc x (-1 : ℝ) := by simpa [Set.uIcc_of_le hx] using ht
    have htneg : t < (0 : ℝ) := lt_of_le_of_lt ht'.2 (by norm_num)
    exact (sq_pos_of_ne_zero htneg.ne).ne' hzero
  have hint : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) MeasureTheory.volume x (-1 : ℝ) :=
    hcont.intervalIntegrable
  have hderiv : ∀ t ∈ Set.uIcc x (-1 : ℝ),
      HasDerivAt (fun y : ℝ => - y⁻¹) ((t ^ 2)⁻¹) t := by
    intro t ht
    have ht' : t ∈ Set.Icc x (-1 : ℝ) := by simpa [Set.uIcc_of_le hx] using ht
    have htneg : t < (0 : ℝ) := lt_of_le_of_lt ht'.2 (by norm_num)
    simpa using (hasDerivAt_inv htneg.ne).fun_neg
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := (-1 : ℝ))
    (f := fun y : ℝ => - y⁻¹) (f' := fun y : ℝ => (y ^ 2)⁻¹) hderiv hint
  have hxneg : x < (0 : ℝ) := lt_of_le_of_lt hx (by norm_num)
  have hxinv_nonpos : x⁻¹ ≤ (0 : ℝ) := inv_nonpos.mpr hxneg.le
  calc
    ∫ t in x..(-1 : ℝ), (t ^ 2)⁻¹ = 1 + x⁻¹ := by
      rw [hInt]
      norm_num
    _ ≤ 1 := by linarith

private lemma putnam_2011_a5_phi_global_abs_bound
(g : ℝ → ℝ)
(hg : ContDiff ℝ 2 g)
(prop2 : ∀ x : ℝ, g x > 0 ∧ x ^ 2 * g x ≤ 1) :
    ∃ B : ℝ, ∀ x : ℝ, |∫ t in (0 : ℝ)..x, g t| ≤ B := by
  have hcont : Continuous g := hg.continuous
  rcases putnam_2011_a5_phi_compact_bound g hg with ⟨M, hM⟩
  have hM0 : 0 ≤ M := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have := hM 0 h0mem
    simpa using this
  refine ⟨M + 1, ?_⟩
  intro x
  by_cases hx_left : x ≤ (-1 : ℝ)
  · have h0x : IntervalIntegrable g MeasureTheory.volume (0 : ℝ) x :=
      hcont.intervalIntegrable 0 x
    have hxm1g : IntervalIntegrable g MeasureTheory.volume x (-1 : ℝ) :=
      hcont.intervalIntegrable x (-1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := x)
      (c := (-1 : ℝ)) h0x hxm1g
    have htail_nonneg : 0 ≤ ∫ t in x..(-1 : ℝ), g t := by
      exact intervalIntegral.integral_nonneg hx_left (fun t _ => le_of_lt (prop2 t).1)
    have htail_le_inv : ∫ t in x..(-1 : ℝ), g t ≤ ∫ t in x..(-1 : ℝ), (t ^ 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on hx_left hxm1g ?_ ?_
      · have hcont' : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc x (-1 : ℝ)) := by
          refine (continuousOn_id.pow 2).inv₀ ?_
          intro t ht hzero
          have ht' : t ∈ Set.Icc x (-1 : ℝ) := by simpa [Set.uIcc_of_le hx_left] using ht
          have htneg : t < (0 : ℝ) := lt_of_le_of_lt ht'.2 (by norm_num)
          exact (sq_pos_of_ne_zero htneg.ne).ne' hzero
        exact hcont'.intervalIntegrable
      · intro t ht
        have htneg : t < (0 : ℝ) := lt_of_le_of_lt ht.2 (by norm_num)
        exact putnam_2011_a5_g_le_inv_sq_of_ne_zero g prop2 htneg.ne
    have htail_le_one : ∫ t in x..(-1 : ℝ), g t ≤ 1 :=
      htail_le_inv.trans (putnam_2011_a5_inv_sq_left_tail_le_one x hx_left)
    have hm1mem : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hm1_abs := abs_le.mp (hM (-1) hm1mem)
    have hx_eq : (∫ t in (0 : ℝ)..x, g t) =
        (∫ t in (0 : ℝ)..(-1 : ℝ), g t) - (∫ t in x..(-1 : ℝ), g t) := by
      calc
        ∫ t in (0 : ℝ)..x, g t =
            ((∫ t in (0 : ℝ)..x, g t) + (∫ t in x..(-1 : ℝ), g t)) -
              (∫ t in x..(-1 : ℝ), g t) := by ring
        _ = (∫ t in (0 : ℝ)..(-1 : ℝ), g t) - (∫ t in x..(-1 : ℝ), g t) := by
          rw [hadd]
    rw [hx_eq, abs_le]
    constructor <;> linarith
  · by_cases hx_right : (1 : ℝ) ≤ x
    · have h01g : IntervalIntegrable g MeasureTheory.volume (0 : ℝ) 1 :=
        hcont.intervalIntegrable 0 1
      have h1xg : IntervalIntegrable g MeasureTheory.volume (1 : ℝ) x :=
        hcont.intervalIntegrable 1 x
      have hadd := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := (1 : ℝ))
        (c := x) h01g h1xg
      have htail_nonneg : 0 ≤ ∫ t in (1 : ℝ)..x, g t := by
        exact intervalIntegral.integral_nonneg hx_right (fun t _ => le_of_lt (prop2 t).1)
      have htail_le_inv : ∫ t in (1 : ℝ)..x, g t ≤ ∫ t in (1 : ℝ)..x, (t ^ 2)⁻¹ := by
        refine intervalIntegral.integral_mono_on hx_right h1xg ?_ ?_
        · have hcont' : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc (1 : ℝ) x) := by
            refine (continuousOn_id.pow 2).inv₀ ?_
            intro t ht hzero
            have ht' : t ∈ Set.Icc (1 : ℝ) x := by simpa [Set.uIcc_of_le hx_right] using ht
            have htpos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht'.1
            exact (sq_pos_of_ne_zero htpos.ne').ne' hzero
          exact hcont'.intervalIntegrable
        · intro t ht
          have htpos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht.1
          exact putnam_2011_a5_g_le_inv_sq_of_ne_zero g prop2 htpos.ne'
      have htail_le_one : ∫ t in (1 : ℝ)..x, g t ≤ 1 :=
        htail_le_inv.trans (putnam_2011_a5_inv_sq_right_tail_le_one x hx_right)
      have h1mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
      have h1_abs := abs_le.mp (hM 1 h1mem)
      have hx_eq : (∫ t in (0 : ℝ)..x, g t) =
          (∫ t in (0 : ℝ)..(1 : ℝ), g t) + (∫ t in (1 : ℝ)..x, g t) := by
        simpa using hadd.symm
      rw [hx_eq, abs_le]
      constructor <;> linarith
    · have hxmem : x ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> linarith
      exact (hM x hxmem).trans (by linarith)

private lemma putnam_2011_a5_sInf_le_pair
(F : (Fin 2 → ℝ) → ℝ)
(vec : ℝ → ℝ → (Fin 2 → ℝ))
{n : ℕ} (x : Fin (n + 1) → ℝ)
(i j : Fin (n + 1)) (hij : i ≠ j) :
    sInf {Fxx : ℝ | ∃ i j : Fin (n + 1), i ≠ j ∧
      Fxx = |F (vec (x i) (x j))|} ≤ |F (vec (x i) (x j))| := by
  refine csInf_le ?_ ?_
  · refine ⟨0, ?_⟩
    intro y hy
    rcases hy with ⟨i, j, hij, rfl⟩
    exact abs_nonneg _
  · exact ⟨i, j, hij, rfl⟩

private lemma putnam_2011_a5_sum_adjacent_sub
    {n : ℕ} (z : Fin (n + 1) → ℝ) :
    (∑ k : Fin n, (z k.succ - z k.castSucc)) = z (Fin.last n) - z 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      let z' : Fin (n + 1) → ℝ := fun i => z i.castSucc
      have hfirst : (∑ x : Fin n, (z (x.castSucc.succ) - z (x.castSucc.castSucc))) =
          z (Fin.castSucc (Fin.last n)) - z 0 := by
        simpa [z', Fin.ext] using ih z'
      rw [hfirst]
      rw [Fin.succ_last]
      ring

private lemma putnam_2011_a5_close_pair_bounds
    {n : ℕ} (hn : 1 ≤ n) (A C : ℝ) (y : Fin (n + 1) → ℝ)
    (hy : ∀ i, A ≤ y i ∧ y i ≤ C) :
    ∃ i j : Fin (n + 1), i ≠ j ∧ |y i - y j| ≤ (C - A) / (n : ℝ) := by
  classical
  let σ := Tuple.sort y
  let z : Fin (n + 1) → ℝ := fun i => y (σ i)
  have hzmono : Monotone z := by
    simpa [z, σ, Function.comp_def] using Tuple.monotone_sort y
  by_contra hnone
  push_neg at hnone
  have hgap_gt : ∀ k : Fin n, (C - A) / (n : ℝ) < z k.succ - z k.castSucc := by
    intro k
    have hdistinct_sort : σ k.castSucc ≠ σ k.succ := by
      exact (Equiv.injective σ).ne (Fin.ne_of_lt Fin.castSucc_lt_succ)
    have hnot := hnone (σ k.castSucc) (σ k.succ) hdistinct_sort
    have hzle : z k.castSucc ≤ z k.succ := hzmono (Fin.castSucc_le_succ k)
    have habs : |y (σ k.castSucc) - y (σ k.succ)| = z k.succ - z k.castSucc := by
      rw [abs_of_nonpos]
      · simp [z]
      · try dsimp only [z]
        linarith
    rwa [habs] at hnot
  have hnpos : 0 < n := Nat.lt_of_lt_of_le zero_lt_one hn
  have hsum_gt : (C - A) < ∑ k : Fin n, (z k.succ - z k.castSucc) := by
    have hconst : (∑ _ : Fin n, (C - A) / (n : ℝ)) = C - A := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
      field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hnpos.ne']
    rw [← hconst]
    refine Finset.sum_lt_sum (s := Finset.univ) ?_ ?_
    · intro k hk
      exact le_of_lt (hgap_gt k)
    · exact ⟨⟨0, hnpos⟩, by simp, hgap_gt ⟨0, hnpos⟩⟩
  have htel := putnam_2011_a5_sum_adjacent_sub z
  have hlast_le : z (Fin.last n) ≤ C := (hy (σ (Fin.last n))).2
  have hzero_ge : A ≤ z 0 := (hy (σ 0)).1
  have hrange_le : z (Fin.last n) - z 0 ≤ C - A := by linarith
  rw [htel] at hsum_gt
  linarith

private lemma putnam_2011_a5_center_path_lipschitz
    (F : (Fin 2 → ℝ) → ℝ)
    (g : ℝ → ℝ)
    (vec : ℝ → ℝ → (Fin 2 → ℝ))
    (phi : ℝ → ℝ)
    (hg : ContDiff ℝ 2 g)
    (hphi_def : phi = fun y : ℝ => ∫ t in (0 : ℝ)..y, g t)
    (hphi_mono : StrictMono phi)
    (prop2 : ∀ x : ℝ, g x > 0 ∧ x ^ 2 * g x ≤ 1)
    (hFvecdiff : ContDiff ℝ 2 (fun p : ℝ × ℝ => F (vec p.1 p.2)))
    (hdiag : ∀ u : ℝ, F (vec u u) = 0)
    (m R : ℝ)
    (hR_nonneg : 0 ≤ R)
    (hmem : ∀ s ∈ Set.Icc (0 : ℝ) R,
      m + ((-1 / 2 : ℝ) * s) ∈ Set.range phi ∧
      m + ((1 / 2 : ℝ) * s) ∈ Set.range phi) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ d ∈ Set.Icc (0 : ℝ) R,
      |F (vec (Function.invFun phi (m + ((-1 / 2 : ℝ) * d)))
        (Function.invFun phi (m + ((1 / 2 : ℝ) * d))))| ≤ L * d := by
  let H : ℝ × ℝ → ℝ := fun p => F (vec p.1 p.2)
  let α : ℝ → ℝ := fun s => Function.invFun phi (m + ((-1 / 2 : ℝ) * s))
  let β : ℝ → ℝ := fun s => Function.invFun phi (m + ((1 / 2 : ℝ) * s))
  let α' : ℝ → ℝ := fun s => (-1 / 2 : ℝ) * (g (α s))⁻¹
  let β' : ℝ → ℝ := fun s => (1 / 2 : ℝ) * (g (β s))⁻¹
  let D : ℝ → ℝ := fun s => (fderiv ℝ H (α s, β s)) (α' s, β' s)
  have hα_deriv : ∀ s ∈ Set.Icc (0 : ℝ) R, HasDerivAt α (α' s) s := by
    intro s hs
    have hs_mem := (hmem s hs).1
    simpa [α, α'] using
      putnam_2011_a5_inv_phi_affine_hasDerivAt g phi hg hphi_def hphi_mono prop2
        (a := m) (b := (-1 / 2 : ℝ)) (t := s) hs_mem
  have hβ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) R, HasDerivAt β (β' s) s := by
    intro s hs
    have hs_mem := (hmem s hs).2
    simpa [β, β'] using
      putnam_2011_a5_inv_phi_affine_hasDerivAt g phi hg hphi_def hphi_mono prop2
        (a := m) (b := (1 / 2 : ℝ)) (t := s) hs_mem
  have hpath_deriv : ∀ s ∈ Set.Icc (0 : ℝ) R,
      HasDerivWithinAt (fun t : ℝ => H (α t, β t)) (D s) (Set.Icc (0 : ℝ) R) s := by
    intro s hs
    have hdiff : Differentiable ℝ H := hFvecdiff.differentiable (by norm_num)
    have hpair : HasDerivAt (fun t : ℝ => (α t, β t)) (α' s, β' s) s :=
      (hα_deriv s hs).prodMk (hβ_deriv s hs)
    have hcomp : HasDerivAt (fun t : ℝ => H (α t, β t))
        ((fderiv ℝ H (α s, β s)) (α' s, β' s)) s := by
      simpa [H, Function.comp_def] using
        ((hdiff (α s, β s)).hasFDerivAt.comp_hasDerivAt s hpair)
    simpa [D] using hcomp.hasDerivWithinAt
  have hα_cont : ContinuousOn α (Set.Icc (0 : ℝ) R) := by
    intro s hs
    exact (hα_deriv s hs).continuousAt.continuousWithinAt
  have hβ_cont : ContinuousOn β (Set.Icc (0 : ℝ) R) := by
    intro s hs
    exact (hβ_deriv s hs).continuousAt.continuousWithinAt
  have hα'_cont : ContinuousOn α' (Set.Icc (0 : ℝ) R) := by
    have hgα : ContinuousOn (fun s : ℝ => g (α s)) (Set.Icc (0 : ℝ) R) :=
      hg.continuous.comp_continuousOn hα_cont
    have hginv : ContinuousOn (fun s : ℝ => (g (α s))⁻¹) (Set.Icc (0 : ℝ) R) :=
      hgα.inv₀ fun s hs => ne_of_gt (prop2 (α s)).1
    simpa [α'] using continuousOn_const.fun_mul hginv
  have hβ'_cont : ContinuousOn β' (Set.Icc (0 : ℝ) R) := by
    have hgβ : ContinuousOn (fun s : ℝ => g (β s)) (Set.Icc (0 : ℝ) R) :=
      hg.continuous.comp_continuousOn hβ_cont
    have hginv : ContinuousOn (fun s : ℝ => (g (β s))⁻¹) (Set.Icc (0 : ℝ) R) :=
      hgβ.inv₀ fun s hs => ne_of_gt (prop2 (β s)).1
    simpa [β'] using continuousOn_const.fun_mul hginv
  have hD_global : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      (fderiv ℝ H p.1) p.2 := by
    simpa [H] using
      (hFvecdiff.contDiff_fderiv_apply (m := 0) (by norm_num)).continuous
  have hD_cont : ContinuousOn D (Set.Icc (0 : ℝ) R) := by
    have harg : ContinuousOn
        (fun s : ℝ => ((α s, β s), (α' s, β' s)))
        (Set.Icc (0 : ℝ) R) :=
      (hα_cont.prodMk hβ_cont).prodMk (hα'_cont.prodMk hβ'_cont)
    simpa [D] using hD_global.comp_continuousOn' harg
  rcases isCompact_Icc.exists_bound_of_continuousOn hD_cont with ⟨M, hM⟩
  let L := max M 0
  refine ⟨L, le_max_right M 0, ?_⟩
  intro d hd
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) R := ⟨le_rfl, hR_nonneg⟩
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) R, ‖D s‖ ≤ L := by
    intro s hs
    exact (hM s hs).trans (le_max_left M 0)
  have hmv := (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      hpath_deriv hbound h0mem hd
  have hzero : H (α 0, β 0) = 0 := by
    have hαβ : α 0 = β 0 := by simp [α, β]
    rw [hαβ]
    exact hdiag (β 0)
  have hd_nonneg : 0 ≤ d := hd.1
  have hnorm : ‖H (α d, β d)‖ ≤ L * d := by
    calc
      ‖H (α d, β d)‖ = ‖H (α d, β d) - H (α 0, β 0)‖ := by simp [hzero]
      _ ≤ L * ‖d - 0‖ := hmv
      _ = L * d := by simp [Real.norm_eq_abs, abs_of_nonneg hd_nonneg]
  simpa [H, α, β, Real.norm_eq_abs] using hnorm

private lemma putnam_2011_a5_translate_const
    (F : (Fin 2 → ℝ) → ℝ)
    (g : ℝ → ℝ)
    (vec : ℝ → ℝ → (Fin 2 → ℝ))
    (phi : ℝ → ℝ)
    (hg : ContDiff ℝ 2 g)
    (hphi_def : phi = fun y : ℝ => ∫ t in (0 : ℝ)..y, g t)
    (hphi_mono : StrictMono phi)
    (prop2 : ∀ x : ℝ, g x > 0 ∧ x ^ 2 * g x ≤ 1)
    (hFvecdiff : ContDiff ℝ 2 (fun p : ℝ × ℝ => F (vec p.1 p.2)))
    (hgrad_scalar : ∀ u v : ℝ, ∃ c : ℝ,
      deriv (fun x : ℝ => F (vec x v)) u = c * g u ∧
      deriv (fun y : ℝ => F (vec u y)) v = -c * g v)
    {a b t0 t1 : ℝ}
    (ht01 : t0 ≤ t1)
    (hseg : ∀ t ∈ Set.Icc t0 t1,
      a + t ∈ Set.range phi ∧ b + t ∈ Set.range phi) :
    F (vec (Function.invFun phi (a + t1)) (Function.invFun phi (b + t1))) =
      F (vec (Function.invFun phi (a + t0)) (Function.invFun phi (b + t0))) := by
  let α : ℝ → ℝ := fun t => Function.invFun phi (a + t)
  let β : ℝ → ℝ := fun t => Function.invFun phi (b + t)
  let K : ℝ → ℝ := fun t => F (vec (α t) (β t))
  have hderiv : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt K 0 (Set.Icc t0 t1) t := by
    intro t ht
    have hα : HasDerivAt α ((g (α t))⁻¹) t := by
      simpa [α] using
        putnam_2011_a5_inv_phi_shift_hasDerivAt g phi hg hphi_def hphi_mono prop2
          (a := a) (t := t) (hseg t ht).1
    have hβ : HasDerivAt β ((g (β t))⁻¹) t := by
      simpa [β] using
        putnam_2011_a5_inv_phi_shift_hasDerivAt g phi hg hphi_def hphi_mono prop2
          (a := b) (t := t) (hseg t ht).2
    have hK : HasDerivAt K 0 t := by
      simpa [K, α, β] using
        putnam_2011_a5_hasDerivAt_kernel_curve F g vec hFvecdiff prop2 hgrad_scalar hα hβ
    exact hK.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc t0 t1, ‖(0 : ℝ)‖ ≤ (0 : ℝ) := by
    intro t ht
    simp
  have hmv := (convex_Icc t0 t1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound ⟨le_rfl, ht01⟩ ⟨ht01, le_rfl⟩
  have hmv0 : ‖K t1 - K t0‖ ≤ 0 := by
    simpa using hmv
  have hsub : K t1 - K t0 = 0 := by
    exact norm_eq_zero.mp (le_antisymm hmv0 (norm_nonneg _))
  exact sub_eq_zero.mp hsub

private lemma putnam_2011_a5_finish_from_ordered_gap_control
    (F : (Fin 2 → ℝ) → ℝ)
    (vec : ℝ → ℝ → (Fin 2 → ℝ))
    (phi : ℝ → ℝ)
    (A C L : ℝ)
    (hAC : A ≤ C)
    (hbounds : ∀ y : ℝ, A ≤ phi y ∧ phi y ≤ C)
    (hL_nonneg : 0 ≤ L)
    (hcontrol : ∀ u v : ℝ, 0 ≤ phi v - phi u →
      phi v - phi u ≤ (C - A) / 2 →
      |F (vec u v)| ≤ L * (phi v - phi u)) :
    ∃ C0 : ℝ, ∀ n ≥ 2, ∀ x : Fin (n + 1) → ℝ,
      sInf {Fxx : ℝ | ∃ i j : Fin (n + 1), i ≠ j ∧
        Fxx = |F (vec (x i) (x j))|} ≤ C0 / n := by
  refine ⟨(C - A) * L, ?_⟩
  intro n hn x
  have hn1 : 1 ≤ n := by omega
  have hW_nonneg : 0 ≤ C - A := sub_nonneg.mpr hAC
  rcases putnam_2011_a5_close_pair_bounds (n := n) hn1 A C
      (fun i : Fin (n + 1) => phi (x i)) (fun i => hbounds (x i)) with
    ⟨i, j, hij, hclose_abs⟩
  have hnpos_nat : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnpos_nat
  have hn_cast : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : (C - A) / (n : ℝ) ≤ (C - A) / 2 := by
    rw [div_le_div_iff₀ hnpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left hn_cast hW_nonneg]
  by_cases hij_le : phi (x i) ≤ phi (x j)
  · have hgap_abs : |phi (x i) - phi (x j)| = phi (x j) - phi (x i) := by
      rw [abs_of_nonpos (by linarith)]
      ring
    have hgap_close : phi (x j) - phi (x i) ≤ (C - A) / (n : ℝ) := by
      simpa [hgap_abs] using hclose_abs
    have hgap_half : phi (x j) - phi (x i) ≤ (C - A) / 2 :=
      hgap_close.trans hhalf
    have hgap_nonneg : 0 ≤ phi (x j) - phi (x i) := sub_nonneg.mpr hij_le
    have hpair := putnam_2011_a5_sInf_le_pair F vec x i j hij
    have hF_le : |F (vec (x i) (x j))| ≤ L * ((C - A) / (n : ℝ)) := by
      exact (hcontrol (x i) (x j) hgap_nonneg hgap_half).trans
        (mul_le_mul_of_nonneg_left hgap_close hL_nonneg)
    have hrewrite : L * ((C - A) / (n : ℝ)) = ((C - A) * L) / (n : ℝ) := by
      ring
    exact hpair.trans (hF_le.trans (by simp [hrewrite]))
  · have hji_le : phi (x j) ≤ phi (x i) := le_of_not_ge hij_le
    have hgap_abs : |phi (x i) - phi (x j)| = phi (x i) - phi (x j) := by
      rw [abs_of_nonneg (by linarith)]
    have hgap_close : phi (x i) - phi (x j) ≤ (C - A) / (n : ℝ) := by
      simpa [hgap_abs] using hclose_abs
    have hgap_half : phi (x i) - phi (x j) ≤ (C - A) / 2 :=
      hgap_close.trans hhalf
    have hgap_nonneg : 0 ≤ phi (x i) - phi (x j) := sub_nonneg.mpr hji_le
    have hpair := putnam_2011_a5_sInf_le_pair F vec x j i hij.symm
    have hF_le : |F (vec (x j) (x i))| ≤ L * ((C - A) / (n : ℝ)) := by
      exact (hcontrol (x j) (x i) hgap_nonneg hgap_half).trans
        (mul_le_mul_of_nonneg_left hgap_close hL_nonneg)
    have hrewrite : L * ((C - A) / (n : ℝ)) = ((C - A) * L) / (n : ℝ) := by
      ring
    exact hpair.trans (hF_le.trans (by simp [hrewrite]))

/--
Let $F:\mathbb{R}^2 \to \mathbb{R}$ and $g:\mathbb{R} \to \mathbb{R}$ be twice continuously differentiable functions with the following properties:
\begin{itemize}
\item $F(u,u)=0$ for every $u \in \mathbb{R}$;
\item for every $x \in \mathbb{R}$, $g(x)>0$ and $x^2g(x) \leq 1$;
\item for every $(u,v) \in \mathbb{R}^2$, the vector $\nabla F(u,v)$ is either $\mathbf{0}$ or parallel to the vector $\langle g(u),-g(v) \rangle$.
\end{itemize}
Prove that there exists a constant $C$ such that for every $n \geq 2$ and any $x_1,\dots,x_{n+1} \in \mathbb{R}$, we have $\min_{i \neq j} |F(x_i,x_j)| \leq \frac{C}{n}$.
-/
theorem putnam_2011_a5
(F : (Fin 2 → ℝ) → ℝ)
(g : ℝ → ℝ)
(vec : ℝ → ℝ → (Fin 2 → ℝ))
(Fgrad : (Fin 2 → ℝ) → (Fin 2 → ℝ))
(parallel : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop)
(hparallel : parallel = (fun u v : Fin 2 → ℝ => ∃ c : ℝ, u = c • v))
(Fgdiff : ContDiff ℝ 2 F ∧ ContDiff ℝ 2 g)
(prop1 : ∀ uu : Fin 2 → ℝ, uu 0 = uu 1 → F uu = 0)
(prop2 : ∀ x : ℝ, g x > 0 ∧ x ^ 2 * g x ≤ 1)
(hvec : ∀ x y : ℝ, (vec x y) 0 = x ∧ (vec x y) 1 = y)
(hFgrad : ∀ uv : Fin 2 → ℝ, Fgrad uv 0 = deriv (fun x : ℝ => F (vec x (uv 1))) (uv 0) ∧ Fgrad uv 1 = deriv (fun y : ℝ => F (vec (uv 0) y)) (uv 1))
(prop3 : ∀ uv : Fin 2 → ℝ, Fgrad uv = 0 ∨ parallel (Fgrad uv) (vec (g (uv 0)) (-g (uv 1))))
: ∃ C : ℝ, ∀ n ≥ 2, ∀ x : Fin (n + 1) → ℝ, sInf {Fxx : ℝ | ∃ i j : Fin (n + 1), i ≠ j ∧ Fxx = |F (vec (x i) (x j))|} ≤ C / n :=
by
  classical
  rcases Fgdiff with ⟨hFdiff, hgdiff⟩
  let phi : ℝ → ℝ := fun y : ℝ => ∫ t in (0 : ℝ)..y, g t
  have hphi_mono : StrictMono phi := by
    simpa [phi] using putnam_2011_a5_phi_strictMono g hgdiff prop2
  have hphi_bound : ∃ B : ℝ, ∀ y : ℝ, |phi y| ≤ B := by
    simpa [phi] using putnam_2011_a5_phi_global_abs_bound g hgdiff prop2
  have hFvecdiff : ContDiff ℝ 2 (fun p : ℝ × ℝ => F (vec p.1 p.2)) := by
    exact putnam_2011_a5_F_vec_contDiff F vec hFdiff hvec
  have hdiag : ∀ u : ℝ, F (vec u u) = 0 := by
    intro u
    exact putnam_2011_a5_diag_zero F vec prop1 hvec u
  have hgrad_scalar : ∀ u v : ℝ, ∃ c : ℝ,
      deriv (fun x : ℝ => F (vec x v)) u = c * g u ∧
      deriv (fun y : ℝ => F (vec u y)) v = -c * g v := by
    intro u v
    exact putnam_2011_a5_grad_scalar F g vec Fgrad parallel hparallel hvec hFgrad prop3 u v
  have hphi0 : phi 0 = 0 := by
    simp [phi]
  have hphi_cont : Continuous phi := by
    rw [continuous_iff_continuousAt]
    intro y
    simpa [phi] using (putnam_2011_a5_phi_hasDerivAt g hgdiff y).continuousAt
  rcases hphi_bound with ⟨B, hB⟩
  let S : Set ℝ := Set.range phi
  have hS_nonempty : S.Nonempty := ⟨phi 0, ⟨0, rfl⟩⟩
  have hS_bddAbove : BddAbove S := by
    refine ⟨B, ?_⟩
    rintro y ⟨x, rfl⟩
    exact (abs_le.mp (hB x)).2
  have hS_bddBelow : BddBelow S := by
    refine ⟨-B, ?_⟩
    rintro y ⟨x, rfl⟩
    exact (abs_le.mp (hB x)).1
  let A : ℝ := sInf S
  let C : ℝ := sSup S
  have hA_glb : IsGLB S A := isGLB_csInf hS_nonempty hS_bddBelow
  have hC_lub : IsLUB S C := isLUB_csSup hS_nonempty hS_bddAbove
  have hbounds : ∀ y : ℝ, A ≤ phi y ∧ phi y ≤ C := by
    intro y
    exact ⟨csInf_le hS_bddBelow ⟨y, rfl⟩, le_csSup hS_bddAbove ⟨y, rfl⟩⟩
  have hphi_gt_A : ∀ y : ℝ, A < phi y := by
    intro y
    have hlow : A ≤ phi (y - 1) := (hbounds (y - 1)).1
    have hlt : phi (y - 1) < phi y := hphi_mono (by linarith)
    exact lt_of_le_of_lt hlow hlt
  have hphi_lt_C : ∀ y : ℝ, phi y < C := by
    intro y
    have hhigh : phi (y + 1) ≤ C := (hbounds (y + 1)).2
    have hlt : phi y < phi (y + 1) := hphi_mono (by linarith)
    exact lt_of_lt_of_le hlt hhigh
  have hA_lt_zero : A < 0 := by
    simpa [hphi0] using hphi_gt_A 0
  have hzero_lt_C : 0 < C := by
    simpa [hphi0] using hphi_lt_C 0
  have hAC : A ≤ C := by linarith
  let W : ℝ := C - A
  let R : ℝ := W / 2
  let m : ℝ := (A + C) / 2
  have hW_pos : 0 < W := by
    dsimp [W]
    linarith
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    linarith
  have hmem_between : ∀ y : ℝ, A < y → y < C → y ∈ Set.range phi := by
    intro y hAy hyC
    exact putnam_2011_a5_range_mem_of_between phi hphi_cont hA_glb hC_lub hAy hyC
  have hcenter_mem : ∀ s ∈ Set.Icc (0 : ℝ) R,
      m + ((-1 / 2 : ℝ) * s) ∈ Set.range phi ∧
      m + ((1 / 2 : ℝ) * s) ∈ Set.range phi := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hsR : s ≤ R := hs.2
    have hpA : A < m + ((-1 / 2 : ℝ) * s) := by
      dsimp [m, R, W] at hsR hW_pos ⊢
      nlinarith
    have hpC : m + ((-1 / 2 : ℝ) * s) < C := by
      dsimp [m, R, W] at hs0 hW_pos ⊢
      nlinarith
    have hqA : A < m + ((1 / 2 : ℝ) * s) := by
      dsimp [m, R, W] at hs0 hW_pos ⊢
      nlinarith
    have hqC : m + ((1 / 2 : ℝ) * s) < C := by
      dsimp [m, R, W] at hsR hW_pos ⊢
      nlinarith
    exact ⟨hmem_between _ hpA hpC, hmem_between _ hqA hqC⟩
  rcases putnam_2011_a5_center_path_lipschitz F g vec phi hgdiff (by rfl) hphi_mono
      prop2 hFvecdiff hdiag m R hR_nonneg hcenter_mem with
    ⟨L, hL_nonneg, hcenter_control⟩
  have hgap_control : ∀ u v : ℝ, 0 ≤ phi v - phi u →
      phi v - phi u ≤ (C - A) / 2 →
      |F (vec u v)| ≤ L * (phi v - phi u) := by
    intro u v hgap_nonneg hgap_le
    let d : ℝ := phi v - phi u
    have hd_mem : d ∈ Set.Icc (0 : ℝ) R := by
      constructor
      · simpa [d] using hgap_nonneg
      · simpa [d, R, W] using hgap_le
    have hcenter := hcenter_control d hd_mem
    let tau : ℝ := m + ((-1 / 2 : ℝ) * d) - phi u
    have htau_u : phi u + tau = m + ((-1 / 2 : ℝ) * d) := by
      simp [tau]
    have htau_v : phi v + tau = m + ((1 / 2 : ℝ) * d) := by
      dsimp [tau, d]
      ring
    have hpA : A < m + ((-1 / 2 : ℝ) * d) := by
      have hsR := hd_mem.2
      dsimp [R, W] at hsR
      dsimp [m]
      nlinarith [hW_pos, hsR]
    have hpC : m + ((-1 / 2 : ℝ) * d) < C := by
      have hs0 := hd_mem.1
      dsimp [m]
      nlinarith [hW_pos, hs0]
    have hqA : A < m + ((1 / 2 : ℝ) * d) := by
      have hs0 := hd_mem.1
      dsimp [m]
      nlinarith [hW_pos, hs0]
    have hqC : m + ((1 / 2 : ℝ) * d) < C := by
      have hsR := hd_mem.2
      dsimp [R, W] at hsR
      dsimp [m]
      nlinarith [hW_pos, hsR]
    have hcenter_eq : F (vec (Function.invFun phi (m + ((-1 / 2 : ℝ) * d)))
          (Function.invFun phi (m + ((1 / 2 : ℝ) * d)))) = F (vec u v) := by
      by_cases htau_nonneg : 0 ≤ tau
      · have hseg : ∀ t ∈ Set.Icc (0 : ℝ) tau,
            phi u + t ∈ Set.range phi ∧ phi v + t ∈ Set.range phi := by
          intro t ht
          have ht0 : 0 ≤ t := ht.1
          have htt : t ≤ tau := ht.2
          constructor
          · refine hmem_between _ ?_ ?_
            · exact lt_of_lt_of_le (hphi_gt_A u) (by linarith)
            · have hle : phi u + t ≤ m + ((-1 / 2 : ℝ) * d) := by
                rw [← htau_u]
                linarith
              exact lt_of_le_of_lt hle hpC
          · refine hmem_between _ ?_ ?_
            · exact lt_of_lt_of_le (hphi_gt_A v) (by linarith)
            · have hle : phi v + t ≤ m + ((1 / 2 : ℝ) * d) := by
                rw [← htau_v]
                linarith
              exact lt_of_le_of_lt hle hqC
        have hconst := putnam_2011_a5_translate_const F g vec phi hgdiff (by rfl)
          hphi_mono prop2 hFvecdiff hgrad_scalar (a := phi u) (b := phi v)
          (t0 := 0) (t1 := tau) htau_nonneg hseg
        calc
          F (vec (Function.invFun phi (m + ((-1 / 2 : ℝ) * d)))
              (Function.invFun phi (m + ((1 / 2 : ℝ) * d)))) =
              F (vec (Function.invFun phi (phi u + tau))
                (Function.invFun phi (phi v + tau))) := by rw [htau_u, htau_v]
          _ = F (vec (Function.invFun phi (phi u + 0))
                (Function.invFun phi (phi v + 0))) := hconst
          _ = F (vec u v) := by
            simp [putnam_2011_a5_inv_phi_apply phi hphi_mono]
      · have htau_le : tau ≤ 0 := le_of_not_ge htau_nonneg
        have hseg : ∀ t ∈ Set.Icc tau (0 : ℝ),
            phi u + t ∈ Set.range phi ∧ phi v + t ∈ Set.range phi := by
          intro t ht
          have htt : tau ≤ t := ht.1
          have ht0 : t ≤ 0 := ht.2
          constructor
          · refine hmem_between _ ?_ ?_
            · have hle : m + ((-1 / 2 : ℝ) * d) ≤ phi u + t := by
                rw [← htau_u]
                linarith
              exact lt_of_lt_of_le hpA hle
            · exact lt_of_le_of_lt (by linarith) (hphi_lt_C u)
          · refine hmem_between _ ?_ ?_
            · have hle : m + ((1 / 2 : ℝ) * d) ≤ phi v + t := by
                rw [← htau_v]
                linarith
              exact lt_of_lt_of_le hqA hle
            · exact lt_of_le_of_lt (by linarith) (hphi_lt_C v)
        have hconst := putnam_2011_a5_translate_const F g vec phi hgdiff (by rfl)
          hphi_mono prop2 hFvecdiff hgrad_scalar (a := phi u) (b := phi v)
          (t0 := tau) (t1 := 0) htau_le hseg
        calc
          F (vec (Function.invFun phi (m + ((-1 / 2 : ℝ) * d)))
              (Function.invFun phi (m + ((1 / 2 : ℝ) * d)))) =
              F (vec (Function.invFun phi (phi u + tau))
                (Function.invFun phi (phi v + tau))) := by rw [htau_u, htau_v]
          _ = F (vec (Function.invFun phi (phi u + 0))
                (Function.invFun phi (phi v + 0))) := hconst.symm
          _ = F (vec u v) := by
            simp [putnam_2011_a5_inv_phi_apply phi hphi_mono]
    have hcenter_bound := hcenter
    rw [hcenter_eq] at hcenter_bound
    simpa [d] using hcenter_bound
  exact putnam_2011_a5_finish_from_ordered_gap_control F vec phi A C L hAC hbounds
    hL_nonneg hgap_control
