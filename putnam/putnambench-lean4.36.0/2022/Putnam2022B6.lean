import Mathlib

open scoped Topology

noncomputable section

private def putnam_2022_b6_formula (c x : ℝ) : ℝ :=
  1 / (1 + c * x)

private lemma putnam_2022_b6_formula_pos {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    0 < putnam_2022_b6_formula c x := by
  unfold putnam_2022_b6_formula
  have hcx : 0 ≤ c * x := mul_nonneg hc hx.le
  have hden : 0 < 1 + c * x := by linarith
  exact one_div_pos.mpr hden

private lemma putnam_2022_b6_formula_identity
    {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y) :
    putnam_2022_b6_formula c (x * putnam_2022_b6_formula c y) +
        putnam_2022_b6_formula c (y * putnam_2022_b6_formula c x) =
      1 + putnam_2022_b6_formula c (x + y) := by
  unfold putnam_2022_b6_formula
  have hxden_pos : 0 < 1 + c * x := by
    have hcx : 0 ≤ c * x := mul_nonneg hc hx.le
    linarith
  have hyden_pos : 0 < 1 + c * y := by
    have hcy : 0 ≤ c * y := mul_nonneg hc hy.le
    linarith
  have hxyden_pos : 0 < 1 + c * (x + y) := by
    have hcxy : 0 ≤ c * (x + y) := mul_nonneg hc (add_pos hx hy).le
    linarith
  have hxden : 1 + c * x ≠ 0 := ne_of_gt hxden_pos
  have hyden : 1 + c * y ≠ 0 := ne_of_gt hyden_pos
  have hxyden : 1 + c * (x + y) ≠ 0 := ne_of_gt hxyden_pos
  field_simp [hxden, hyden, hxyden]
  ring

private lemma putnam_2022_b6_explicit_property
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x : Set.Ioi (0 : ℝ), (f x : ℝ) = putnam_2022_b6_formula c x) :
    ∃ fr : ℝ → ℝ,
      (∀ x : Set.Ioi (0 : ℝ), fr x = f x) ∧
      (∀ x y : Set.Ioi (0 : ℝ),
        fr (x * fr y) + fr (y * fr x) = 1 + fr (x + y)) := by
  refine ⟨putnam_2022_b6_formula c, ?_, ?_⟩
  · intro x
    exact (hf x).symm
  · intro x y
    exact putnam_2022_b6_formula_identity hc x.property y.property

private lemma putnam_2022_b6_equation_of_extension
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)} {fr : ℝ → ℝ}
    (hfr : ∀ x : Set.Ioi (0 : ℝ), fr x = f x)
    (heq : ∀ x y : Set.Ioi (0 : ℝ),
      fr (x * fr y) + fr (y * fr x) = 1 + fr (x + y))
    (x y : Set.Ioi (0 : ℝ)) :
    (f ⟨(x : ℝ) * (f y : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
        (f ⟨(y : ℝ) * (f x : ℝ), by
          simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
      1 + (f ⟨(x : ℝ) + (y : ℝ), by
        simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ) := by
  have hxfr : fr x = (f x : ℝ) := hfr x
  have hyfr : fr y = (f y : ℝ) := hfr y
  have hmain := heq x y
  rw [hxfr, hyfr] at hmain
  have hleft :
      fr ((x : ℝ) * (f y : ℝ)) =
        (f ⟨(x : ℝ) * (f y : ℝ), by
          simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) :=
    hfr ⟨(x : ℝ) * (f y : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩
  have hright :
      fr ((y : ℝ) * (f x : ℝ)) =
        (f ⟨(y : ℝ) * (f x : ℝ), by
          simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) :=
    hfr ⟨(y : ℝ) * (f x : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩
  have hsum :
      fr ((x : ℝ) + (y : ℝ)) =
        (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ) :=
    hfr ⟨(x : ℝ) + (y : ℝ), by
      simpa [Set.mem_Ioi] using add_pos x.property y.property⟩
  simpa [hleft, hright, hsum] using hmain

private lemma putnam_2022_b6_equation_self
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (x : Set.Ioi (0 : ℝ)) :
    2 * (f ⟨(x : ℝ) * (f x : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos x.property (f x).property⟩ : ℝ) =
      1 + (f ⟨(x : ℝ) + (x : ℝ), by
        have hx : 0 < (x : ℝ) := x.property
        simpa [Set.mem_Ioi] using
          add_pos hx hx⟩ : ℝ) := by
  have h := hEq x x
  simpa [two_mul, add_comm, add_left_comm, add_assoc] using h

private lemma putnam_2022_b6_equation_self_half
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (x : Set.Ioi (0 : ℝ)) :
    (f ⟨(x : ℝ) * (f x : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos x.property (f x).property⟩ : ℝ) =
      (1 + (f ⟨(x : ℝ) + (x : ℝ), by
        have hx : 0 < (x : ℝ) := x.property
        simpa [Set.mem_Ioi] using add_pos hx hx⟩ : ℝ)) / 2 := by
  have h := putnam_2022_b6_equation_self hEq x
  nlinarith

private lemma putnam_2022_b6_equation_mul_right
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (x y : Set.Ioi (0 : ℝ)) :
    (f ⟨(x : ℝ) * (f ⟨(x : ℝ) * (y : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos x.property y.property⟩ : ℝ), by
        simpa [Set.mem_Ioi] using
          mul_pos x.property
            (f ⟨(x : ℝ) * (y : ℝ), by
              simpa [Set.mem_Ioi] using mul_pos x.property y.property⟩).property⟩ : ℝ) +
      (f ⟨((x : ℝ) * (y : ℝ)) * (f x : ℝ), by
        simpa [Set.mem_Ioi] using
          mul_pos (mul_pos x.property y.property) (f x).property⟩ : ℝ) =
    1 + (f ⟨(x : ℝ) + (x : ℝ) * (y : ℝ), by
      simpa [Set.mem_Ioi] using add_pos x.property (mul_pos x.property y.property)⟩ : ℝ) := by
  simpa [mul_assoc] using
    hEq x ⟨(x : ℝ) * (y : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos x.property y.property⟩

private def putnam_2022_b6_scale
    (f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) (a : ℝ) (ha : 0 < a) :
    Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) :=
  fun x => f ⟨a * (x : ℝ), by
    simpa [Set.mem_Ioi] using mul_pos ha x.property⟩

private lemma putnam_2022_b6_scale_continuous
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)} {a : ℝ} (ha : 0 < a)
    (hf : Continuous f) :
    Continuous (putnam_2022_b6_scale f a ha) := by
  unfold putnam_2022_b6_scale
  fun_prop

private lemma putnam_2022_b6_scale_equation
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)} {a : ℝ} (ha : 0 < a)
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ)) :
    ∀ x y : Set.Ioi (0 : ℝ),
      (putnam_2022_b6_scale f a ha
        ⟨(x : ℝ) * (putnam_2022_b6_scale f a ha y : ℝ), by
          simpa [Set.mem_Ioi] using
            mul_pos x.property (putnam_2022_b6_scale f a ha y).property⟩ : ℝ) +
        (putnam_2022_b6_scale f a ha
          ⟨(y : ℝ) * (putnam_2022_b6_scale f a ha x : ℝ), by
            simpa [Set.mem_Ioi] using
              mul_pos y.property (putnam_2022_b6_scale f a ha x).property⟩ : ℝ) =
      1 + (putnam_2022_b6_scale f a ha
        ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ) := by
  intro x y
  let X : Set.Ioi (0 : ℝ) := ⟨a * (x : ℝ), by
    simpa [Set.mem_Ioi] using mul_pos ha x.property⟩
  let Y : Set.Ioi (0 : ℝ) := ⟨a * (y : ℝ), by
    simpa [Set.mem_Ioi] using mul_pos ha y.property⟩
  have h := hEq X Y
  simpa [putnam_2022_b6_scale, X, Y, mul_assoc, mul_left_comm, mul_comm,
    left_distrib] using h

private lemma putnam_2022_b6_formula_unscale
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)} {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hscaled : ∀ x : Set.Ioi (0 : ℝ),
      (putnam_2022_b6_scale f a ha x : ℝ) = 1 / (1 + c * (x : ℝ))) :
    ∃ d : ℝ, 0 ≤ d ∧
      ∀ x : Set.Ioi (0 : ℝ), (f x : ℝ) = 1 / (1 + d * (x : ℝ)) := by
  refine ⟨c / a, div_nonneg hc ha.le, ?_⟩
  intro x
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hx_div_pos : 0 < (x : ℝ) / a := div_pos x.property ha
  have h := hscaled ⟨(x : ℝ) / a, by
    simpa [Set.mem_Ioi] using hx_div_pos⟩
  have harg : a * ((x : ℝ) / a) = (x : ℝ) := by field_simp [ha_ne]
  have hxarg :
      (⟨a * ((x : ℝ) / a), by
        simpa [Set.mem_Ioi] using mul_pos ha hx_div_pos⟩ : Set.Ioi (0 : ℝ)) = x := by
    exact Subtype.ext harg
  dsimp [putnam_2022_b6_scale] at h
  rw [hxarg] at h
  simpa [putnam_2022_b6_scale, div_eq_mul_inv, mul_assoc, mul_left_comm,
    mul_comm] using h

private lemma putnam_2022_b6_solution_of_constant_one
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf_one : ∀ x : Set.Ioi (0 : ℝ), (f x : ℝ) = 1) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ x : Set.Ioi (0 : ℝ), (f x : ℝ) = 1 / (1 + c * (x : ℝ)) := by
  refine ⟨0, le_rfl, ?_⟩
  intro x
  simpa using hf_one x

private lemma putnam_2022_b6_solution_of_normalized_formula
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf_formula : ∀ x : Set.Ioi (0 : ℝ),
      (f x : ℝ) = 1 / (1 + (x : ℝ))) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ x : Set.Ioi (0 : ℝ), (f x : ℝ) = 1 / (1 + c * (x : ℝ)) := by
  refine ⟨1, by norm_num, ?_⟩
  intro x
  simpa using hf_formula x

private lemma putnam_2022_b6_solution_of_scaled_normalized_formula
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)} {a : ℝ} (ha : 0 < a)
    (hscaled : ∀ x : Set.Ioi (0 : ℝ),
      (putnam_2022_b6_scale f a ha x : ℝ) = 1 / (1 + (x : ℝ))) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ x : Set.Ioi (0 : ℝ), (f x : ℝ) = 1 / (1 + c * (x : ℝ)) := by
  refine putnam_2022_b6_formula_unscale (c := 1) ha (by norm_num) ?_
  intro x
  simpa using hscaled x

private lemma putnam_2022_b6_subtype_val_tendsto_atTop :
    Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ))
      Filter.atTop (Filter.atTop : Filter ℝ) := by
  exact (Filter.tendsto_comp_val_Ioi_atTop (a := (0 : ℝ))
    (f := fun x : ℝ => x) (l := Filter.atTop)).mpr Filter.tendsto_id

private lemma putnam_2022_b6_subtype_val_tendsto_nhdsGT_zero :
    Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ))
      Filter.atBot (𝓝[>] (0 : ℝ)) := by
  exact (tendsto_comp_coe_Ioi_atBot (a := (0 : ℝ)) (f := fun x : ℝ => x)
    (l := 𝓝[>] (0 : ℝ))).mpr Filter.tendsto_id

private lemma putnam_2022_b6_two_mul_tendsto_nhdsGT_zero :
    Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) + (x : ℝ))
      Filter.atBot (𝓝[>] (0 : ℝ)) := by
  have hx0 : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ))
      Filter.atBot (𝓝 (0 : ℝ)) :=
    putnam_2022_b6_subtype_val_tendsto_nhdsGT_zero.mono_right nhdsWithin_le_nhds
  have hreal : Filter.Tendsto
      (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) + (x : ℝ))
      Filter.atBot (𝓝 ((0 : ℝ) + 0)) :=
    hx0.add hx0
  have hpos : ∀ᶠ x : Set.Ioi (0 : ℝ) in Filter.atBot,
      ((fun x : Set.Ioi (0 : ℝ) => (x : ℝ) + (x : ℝ)) x) ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards with x
    exact add_pos (show 0 < (x : ℝ) from x.property)
      (show 0 < (x : ℝ) from x.property)
  simpa using tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) + (x : ℝ)) hreal hpos

private lemma putnam_2022_b6_mul_self_tendsto_zero_of_bounded
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hbounded : Filter.IsBoundedUnder (· ≤ ·) Filter.atBot
      (fun x : Set.Ioi (0 : ℝ) => ‖(f x : ℝ)‖)) :
    Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * (f x : ℝ))
      Filter.atBot (𝓝 (0 : ℝ)) := by
  have hx0 : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ))
      Filter.atBot (𝓝 (0 : ℝ)) :=
    putnam_2022_b6_subtype_val_tendsto_nhdsGT_zero.mono_right nhdsWithin_le_nhds
  exact Filter.Tendsto.zero_mul_isBoundedUnder_le hx0 hbounded

private lemma putnam_2022_b6_locally_bounded_at_zero
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Continuous f)
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atBot
      (fun x : Set.Ioi (0 : ℝ) => ‖(f x : ℝ)‖) := by
  let y : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  let fy : ℝ := (f y : ℝ)
  have hfy_pos : 0 < fy := (f y).property
  have hfy_ne : fy ≠ 0 := ne_of_gt hfy_pos
  let arg : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x =>
    ⟨(x : ℝ) / fy + (y : ℝ), by
      have hx_div_pos : 0 < (x : ℝ) / fy := div_pos x.property hfy_pos
      simpa [Set.mem_Ioi] using add_pos hx_div_pos y.property⟩
  have harg_tendsto : Filter.Tendsto arg Filter.atBot (𝓝 y) := by
    rw [tendsto_subtype_rng]
    have hx0 : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ))
        Filter.atBot (𝓝 (0 : ℝ)) :=
      putnam_2022_b6_subtype_val_tendsto_nhdsGT_zero.mono_right nhdsWithin_le_nhds
    have hreal : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) / fy + (y : ℝ))
        Filter.atBot (𝓝 ((y : ℝ))) := by
      simpa using (hx0.div_const fy).add tendsto_const_nhds
    simpa [arg] using hreal
  have hf_real : Continuous fun x : Set.Ioi (0 : ℝ) => (f x : ℝ) :=
    continuous_subtype_val.comp hf
  have hbounded_rhs : Filter.IsBoundedUnder (· ≤ ·) Filter.atBot
      (fun x : Set.Ioi (0 : ℝ) => 1 + (f (arg x) : ℝ)) :=
    (tendsto_const_nhds.add ((hf_real.tendsto y).comp harg_tendsto)).isBoundedUnder_le
  refine hbounded_rhs.mono_le ?_
  filter_upwards with x
  have hx_div_pos : 0 < (x : ℝ) / fy := div_pos x.property hfy_pos
  let x' : Set.Ioi (0 : ℝ) := ⟨(x : ℝ) / fy, by
    simpa [Set.mem_Ioi] using hx_div_pos⟩
  have hmain := hEq x' y
  have hxarg :
      (⟨(x' : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x'.property (f y).property⟩ :
          Set.Ioi (0 : ℝ)) = x := by
    apply Subtype.ext
    dsimp [x', fy]
    calc
      (x : ℝ) / fy * (f y : ℝ) = (x : ℝ) * (fy⁻¹ * fy) := by
        rw [div_eq_mul_inv, mul_assoc]
      _ = (x : ℝ) := by
        rw [inv_mul_cancel₀ hfy_ne, mul_one]
  have hsum :
      (⟨(x' : ℝ) + (y : ℝ), by
        simpa [Set.mem_Ioi] using add_pos x'.property y.property⟩ :
          Set.Ioi (0 : ℝ)) = arg x := by
    apply Subtype.ext
    rfl
  rw [hxarg, hsum] at hmain
  have hsecond_pos :
      0 < (f ⟨(y : ℝ) * (f x' : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos y.property (f x').property⟩ : ℝ) :=
    (f ⟨(y : ℝ) * (f x' : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos y.property (f x').property⟩).property
  have hfx_nonneg : 0 ≤ (f x : ℝ) := (f x).property.le
  have hnorm : ‖(f x : ℝ)‖ = (f x : ℝ) := abs_of_nonneg hfx_nonneg
  rw [hnorm]
  linarith

private lemma putnam_2022_b6_mul_self_tendsto_zero
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Continuous f)
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ)) :
    Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * (f x : ℝ))
      Filter.atBot (𝓝 (0 : ℝ)) :=
  putnam_2022_b6_mul_self_tendsto_zero_of_bounded
    (putnam_2022_b6_locally_bounded_at_zero hf hEq)

private lemma putnam_2022_b6_mul_self_tendsto_atBot
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Continuous f)
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ)) :
    Filter.Tendsto
      (fun x : Set.Ioi (0 : ℝ) =>
        (⟨(x : ℝ) * (f x : ℝ), by
          simpa [Set.mem_Ioi] using mul_pos x.property (f x).property⟩ :
            Set.Ioi (0 : ℝ)))
      Filter.atBot Filter.atBot := by
  rw [tendsto_Ioi_atBot]
  have hpos : ∀ᶠ x : Set.Ioi (0 : ℝ) in Filter.atBot,
      (x : ℝ) * (f x : ℝ) ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards with x
    simpa [Set.mem_Ioi] using mul_pos x.property (f x).property
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * (f x : ℝ))
    (putnam_2022_b6_mul_self_tendsto_zero hf hEq) hpos

private lemma putnam_2022_b6_pow_two_div_eq (C : ℝ) (n : ℕ) :
    C / (2 : ℝ) ^ n = C * (1 / 2 : ℝ) ^ n := by
  rw [div_eq_mul_inv, one_div, inv_pow]

private lemma putnam_2022_b6_div_two_step (C t : ℝ) (n : ℕ)
    (ht : t ≤ C / (2 : ℝ) ^ n) :
    t / 2 ≤ C / (2 : ℝ) ^ (n + 1) := by
  calc
    t / 2 ≤ (C / (2 : ℝ) ^ n) / 2 := by linarith
    _ = C / (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]
      ring

private lemma putnam_2022_b6_tendsto_zero_of_eventual_contract
    {α : Type*} {l : Filter α} {u : α → ℝ}
    (hnonneg : ∀ᶠ x in l, 0 ≤ u x)
    (hbounded : ∃ B : ℝ, ∀ᶠ x in l, u x ≤ B)
    (hcontract :
      Filter.map u l =
        Filter.map (fun t : ℝ => t / 2) (Filter.map u l)) :
    Filter.Tendsto u l (𝓝 (0 : ℝ)) := by
  rcases hbounded with ⟨B, hB⟩
  let C : ℝ := max B 0
  have hC_bound_l : ∀ᶠ x in l, u x ≤ C := by
    filter_upwards [hB] with x hx
    exact hx.trans (le_max_left B 0)
  let P : Filter ℝ := Filter.map u l
  have hcontractP : P = Filter.map (fun t : ℝ => t / 2) P := by
    simpa [P] using hcontract
  have hC_bound_P : {t : ℝ | t ≤ C} ∈ P := by
    exact hC_bound_l
  have hpow_bound : ∀ n : ℕ, {t : ℝ | t ≤ C / (2 : ℝ) ^ n} ∈ P := by
    intro n
    induction n with
    | zero =>
        simpa using hC_bound_P
    | succ n ih =>
        have hmem : {t : ℝ | t ≤ C / (2 : ℝ) ^ (n + 1)} ∈
            Filter.map (fun t : ℝ => t / 2) P := by
          rw [Filter.mem_map]
          filter_upwards [ih] with t ht
          exact putnam_2022_b6_div_two_step C t n ht
        rw [hcontractP]
        exact hmem
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpow_tendsto :
      Filter.Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n)
        Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hpow_tendsto).2 ε hε).exists
  have hbound_n_l : ∀ᶠ x in l, u x ≤ C / (2 : ℝ) ^ n := by
    exact hpow_bound n
  filter_upwards [hnonneg, hbound_n_l] with x hx_nonneg hx_bound
  have hdist : dist (u x) (0 : ℝ) = u x := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx_nonneg]
  calc
    dist (u x) (0 : ℝ) = u x := hdist
    _ ≤ C / (2 : ℝ) ^ n := hx_bound
    _ = C * (1 / 2 : ℝ) ^ n := putnam_2022_b6_pow_two_div_eq C n
    _ < ε := hn

private lemma putnam_2022_b6_map_atBot_eq_of_continuous_tendsto
    {g : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)} (hg_cont : Continuous g)
    (hg0 : Filter.Tendsto g Filter.atBot Filter.atBot) :
    Filter.map g Filter.atBot = Filter.atBot := by
  refine le_antisymm hg0 ?_
  rw [Filter.le_def]
  intro s hs
  rw [Filter.mem_map] at hs
  rw [Filter.mem_atBot_sets] at hs ⊢
  rcases hs with ⟨a, ha⟩
  let b : Set.Ioi (0 : ℝ) := ⟨(g a : ℝ) / 2, by
    simpa [Set.mem_Ioi] using
      half_pos (show 0 < (g a : ℝ) from (g a).property)⟩
  refine ⟨b, ?_⟩
  intro y hyb
  let yhalf : Set.Ioi (0 : ℝ) := ⟨(y : ℝ) / 2, by
    simpa [Set.mem_Ioi] using
      half_pos (show 0 < (y : ℝ) from y.property)⟩
  have hsmall_event : ∀ᶠ x : Set.Ioi (0 : ℝ) in Filter.atBot, g x ≤ yhalf :=
    hg0.eventually (Filter.Iic_mem_atBot yhalf)
  rw [Filter.eventually_atBot] at hsmall_event
  rcases hsmall_event with ⟨c, hc⟩
  let d : Set.Ioi (0 : ℝ) := ⟨min (c : ℝ) (a : ℝ) / 2, by
    have hmin_pos : 0 < min (c : ℝ) (a : ℝ) := lt_min c.property a.property
    simpa [Set.mem_Ioi] using half_pos hmin_pos⟩
  have hd_le_c : d ≤ c := by
    change min (c : ℝ) (a : ℝ) / 2 ≤ (c : ℝ)
    have hmin_le : min (c : ℝ) (a : ℝ) ≤ c := min_le_left _ _
    have hmin_nonneg : 0 ≤ min (c : ℝ) (a : ℝ) := (lt_min c.property a.property).le
    nlinarith
  have hd_le_a : d ≤ a := by
    change min (c : ℝ) (a : ℝ) / 2 ≤ (a : ℝ)
    have hmin_le : min (c : ℝ) (a : ℝ) ≤ a := min_le_right _ _
    have hmin_nonneg : 0 ≤ min (c : ℝ) (a : ℝ) := (lt_min c.property a.property).le
    nlinarith
  have hgd_le_half : g d ≤ yhalf := hc d hd_le_c
  have hgd_lt_y : (g d : ℝ) < (y : ℝ) := by
    have hgd_real : (g d : ℝ) ≤ (y : ℝ) / 2 := hgd_le_half
    nlinarith [show 0 < (y : ℝ) from y.property]
  have hy_lt_ga : (y : ℝ) < (g a : ℝ) := by
    have hyb_real : (y : ℝ) ≤ (b : ℝ) := hyb
    dsimp [b] at hyb_real
    nlinarith [show 0 < (g a : ℝ) from (g a).property]
  let I : Set ℝ := Set.Icc (d : ℝ) (a : ℝ)
  let D : I := ⟨(d : ℝ), by exact ⟨le_rfl, hd_le_a⟩⟩
  let A : I := ⟨(a : ℝ), by exact ⟨hd_le_a, le_rfl⟩⟩
  let H : I → ℝ := fun z =>
    (g ⟨(z : ℝ), by exact lt_of_lt_of_le (Set.mem_Ioi.mp d.property) z.property.1⟩ : ℝ)
  haveI : PreconnectedSpace I := by
    exact isPreconnected_iff_preconnectedSpace.mp
      (isPreconnected_Icc (a := (d : ℝ)) (b := (a : ℝ)))
  have hH_cont : Continuous H := by
    dsimp [H]
    fun_prop
  have hy_mem : (y : ℝ) ∈ Set.Icc (H D) (H A) := by
    constructor
    · dsimp [H, D]
      exact hgd_lt_y.le
    · dsimp [H, A]
      exact hy_lt_ga.le
  have hy_range : (y : ℝ) ∈ Set.range H :=
    intermediate_value_univ D A hH_cont hy_mem
  rcases hy_range with ⟨z, hz⟩
  let x : Set.Ioi (0 : ℝ) := ⟨(z : ℝ), by
    simpa [Set.mem_Ioi] using lt_of_lt_of_le (Set.mem_Ioi.mp d.property) z.property.1⟩
  have hx_le_a : x ≤ a := by
    change (z : ℝ) ≤ (a : ℝ)
    exact z.property.2
  have hgx_eq_y : g x = y := by
    apply Subtype.ext
    dsimp [x, H] at hz ⊢
    exact hz
  simpa [hgx_eq_y] using ha x hx_le_a

private lemma putnam_2022_b6_two_mul_subtype_tendsto_atBot :
    Filter.Tendsto
      (fun x : Set.Ioi (0 : ℝ) =>
        (⟨(x : ℝ) + (x : ℝ), by
          simpa [Set.mem_Ioi] using
            add_pos (show 0 < (x : ℝ) from x.property)
              (show 0 < (x : ℝ) from x.property)⟩ :
            Set.Ioi (0 : ℝ)))
      Filter.atBot Filter.atBot := by
  rw [tendsto_Ioi_atBot]
  exact putnam_2022_b6_two_mul_tendsto_nhdsGT_zero

private lemma putnam_2022_b6_tendsto_one_at_zero
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Continuous f)
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ)) :
    Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f x : ℝ))
      Filter.atBot (𝓝 (1 : ℝ)) := by
  let g : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x =>
    ⟨(x : ℝ) * (f x : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos x.property (f x).property⟩
  let d : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x =>
    ⟨(x : ℝ) + (x : ℝ), by
      simpa [Set.mem_Ioi] using
        add_pos (show 0 < (x : ℝ) from x.property)
          (show 0 < (x : ℝ) from x.property)⟩
  let u : Set.Ioi (0 : ℝ) → ℝ := fun x => ‖(f x : ℝ) - 1‖
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have hg_tendsto : Filter.Tendsto g Filter.atBot Filter.atBot := by
    simpa [g] using putnam_2022_b6_mul_self_tendsto_atBot hf hEq
  have hg_map : Filter.map g Filter.atBot = Filter.atBot :=
    putnam_2022_b6_map_atBot_eq_of_continuous_tendsto hg_cont hg_tendsto
  have hd_cont : Continuous d := by
    dsimp [d]
    fun_prop
  have hd_tendsto : Filter.Tendsto d Filter.atBot Filter.atBot := by
    simpa [d] using putnam_2022_b6_two_mul_subtype_tendsto_atBot
  have hd_map : Filter.map d Filter.atBot = Filter.atBot :=
    putnam_2022_b6_map_atBot_eq_of_continuous_tendsto hd_cont hd_tendsto
  have hself : ∀ x : Set.Ioi (0 : ℝ), u (g x) = u (d x) / 2 := by
    intro x
    have hx := putnam_2022_b6_equation_self_half hEq x
    dsimp [u, g, d]
    calc
      ‖(f ⟨(x : ℝ) * (f x : ℝ), by
          simpa [Set.mem_Ioi] using mul_pos x.property (f x).property⟩ : ℝ) - 1‖ =
          ‖((1 + (f ⟨(x : ℝ) + (x : ℝ), by
              simpa [Set.mem_Ioi] using
                add_pos (show 0 < (x : ℝ) from x.property)
                  (show 0 < (x : ℝ) from x.property)⟩ : ℝ)) / 2) - 1‖ := by
            rw [hx]
      _ = ‖(f ⟨(x : ℝ) + (x : ℝ), by
              simpa [Set.mem_Ioi] using
                add_pos (show 0 < (x : ℝ) from x.property)
                  (show 0 < (x : ℝ) from x.property)⟩ : ℝ) - 1‖ / 2 := by
            have h :
                ((1 + (f ⟨(x : ℝ) + (x : ℝ), by
                  simpa [Set.mem_Ioi] using
                    add_pos (show 0 < (x : ℝ) from x.property)
                      (show 0 < (x : ℝ) from x.property)⟩ : ℝ)) / 2) - 1 =
                  ((f ⟨(x : ℝ) + (x : ℝ), by
                    simpa [Set.mem_Ioi] using
                      add_pos (show 0 < (x : ℝ) from x.property)
                        (show 0 < (x : ℝ) from x.property)⟩ : ℝ) - 1) / 2 := by
              ring
            rw [h, norm_div]
            norm_num
  have hbounded_norm :=
    (putnam_2022_b6_locally_bounded_at_zero hf hEq).eventually_le
  rcases hbounded_norm with ⟨B, hB⟩
  have hbounded_u : ∃ B : ℝ, ∀ᶠ x in Filter.atBot, u x ≤ B := by
    refine ⟨B + 1, ?_⟩
    filter_upwards [hB] with x hx
    dsimp [u]
    have htri : ‖(f x : ℝ) - 1‖ ≤ ‖(f x : ℝ)‖ + ‖(1 : ℝ)‖ :=
      norm_sub_le (f x : ℝ) 1
    have hone : ‖(1 : ℝ)‖ = 1 := by norm_num
    calc
      ‖(f x : ℝ) - 1‖ ≤ ‖(f x : ℝ)‖ + ‖(1 : ℝ)‖ := htri
      _ = ‖(f x : ℝ)‖ + 1 := by rw [hone]
      _ ≤ B + 1 := by linarith
  have hcontract :
      Filter.map u Filter.atBot =
        Filter.map (fun t : ℝ => t / 2) (Filter.map u Filter.atBot) := by
    calc
      Filter.map u Filter.atBot = Filter.map u (Filter.map g Filter.atBot) := by
        rw [hg_map]
      _ = Filter.map (u ∘ g) Filter.atBot := by
        rw [Filter.map_map]
      _ = Filter.map (fun x : Set.Ioi (0 : ℝ) => u (d x) / 2) Filter.atBot := by
        exact Filter.map_congr (Filter.Eventually.of_forall hself)
      _ = Filter.map (fun t : ℝ => t / 2) (Filter.map (u ∘ d) Filter.atBot) := by
        rw [Filter.map_map]
        rfl
      _ = Filter.map (fun t : ℝ => t / 2) (Filter.map u (Filter.map d Filter.atBot)) := by
        congr 1
      _ = Filter.map (fun t : ℝ => t / 2) (Filter.map u Filter.atBot) := by
        rw [hd_map]
  have hu0 : Filter.Tendsto u Filter.atBot (𝓝 (0 : ℝ)) :=
    putnam_2022_b6_tendsto_zero_of_eventual_contract
      (Filter.Eventually.of_forall fun x => norm_nonneg ((f x : ℝ) - 1))
      hbounded_u hcontract
  exact (tendsto_iff_norm_sub_tendsto_zero).2 hu0

private lemma putnam_2022_b6_tendsto_zero_atTop_of_exists_lt_one
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Continuous f)
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hlt : ∃ x : Set.Ioi (0 : ℝ), (f x : ℝ) < 1) :
    Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f x : ℝ))
      Filter.atTop (𝓝 (0 : ℝ)) := by
  let rangeF : Set ℝ := Set.range fun x : Set.Ioi (0 : ℝ) => (f x : ℝ)
  have hrange_nonempty : rangeF.Nonempty := by
    refine ⟨(f ⟨1, by norm_num⟩ : ℝ), ?_⟩
    exact ⟨⟨1, by norm_num⟩, rfl⟩
  have hrange_bddBelow : BddBelow rangeF := by
    refine ⟨0, ?_⟩
    rintro r ⟨x, rfl⟩
    exact (f x).property.le
  let I : ℝ := sInf rangeF
  have hI_le (x : Set.Ioi (0 : ℝ)) : I ≤ (f x : ℝ) := by
    exact csInf_le hrange_bddBelow ⟨x, rfl⟩
  rcases hlt with ⟨xlt, hxlt⟩
  have hI_lt_one : I < 1 := lt_of_le_of_lt (hI_le xlt) hxlt
  let ε : ℝ := (1 - I) / 4
  have hε_pos : 0 < ε := by
    dsimp [ε]
    nlinarith
  have h2ε_lt : 2 * ε < 1 - I := by
    dsimp [ε]
    nlinarith
  have hI_lt_Iε : I < I + ε := by linarith
  obtain ⟨fy, hfy_mem, hfy_lt⟩ :=
    (csInf_lt_iff hrange_bddBelow hrange_nonempty).1 hI_lt_Iε
  rcases hfy_mem with ⟨y, rfl⟩
  have hno_hit :
      ∀ x : Set.Ioi (0 : ℝ), (x : ℝ) * (f x : ℝ) ≠ (y : ℝ) := by
    intro x hx
    have hself := putnam_2022_b6_equation_self_half hEq x
    have hxarg :
        (⟨(x : ℝ) * (f x : ℝ), by
          simpa [Set.mem_Ioi] using mul_pos x.property (f x).property⟩ :
            Set.Ioi (0 : ℝ)) = y := by
      exact Subtype.ext hx
    rw [hxarg] at hself
    have hI_two :
        I ≤ (f ⟨(x : ℝ) + (x : ℝ), by
          have hxpos : 0 < (x : ℝ) := x.property
          simpa [Set.mem_Ioi] using add_pos hxpos hxpos⟩ : ℝ) :=
      hI_le ⟨(x : ℝ) + (x : ℝ), by
        have hxpos : 0 < (x : ℝ) := x.property
        simpa [Set.mem_Ioi] using add_pos hxpos hxpos⟩
    nlinarith
  have hmul_tendsto_zero :
      Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * (f x : ℝ))
        Filter.atBot (𝓝 (0 : ℝ)) :=
    putnam_2022_b6_mul_self_tendsto_zero hf hEq
  have hmul_lt_y_eventually :
      ∀ᶠ x : Set.Ioi (0 : ℝ) in Filter.atBot,
        (x : ℝ) * (f x : ℝ) < (y : ℝ) :=
    (tendsto_order.1 hmul_tendsto_zero).2 (y : ℝ) y.property
  rw [Filter.eventually_atBot] at hmul_lt_y_eventually
  rcases hmul_lt_y_eventually with ⟨a, ha⟩
  have hnot_gt :
      ∀ x : Set.Ioi (0 : ℝ), ¬ (y : ℝ) < (x : ℝ) * (f x : ℝ) := by
    intro x hx_gt
    let d : Set.Ioi (0 : ℝ) := ⟨min (a : ℝ) (x : ℝ) / 2, by
      have hmin_pos : 0 < min (a : ℝ) (x : ℝ) := lt_min a.property x.property
      simpa [Set.mem_Ioi] using half_pos hmin_pos⟩
    have hd_le_a : d ≤ a := by
      change min (a : ℝ) (x : ℝ) / 2 ≤ (a : ℝ)
      have hmin_le : min (a : ℝ) (x : ℝ) ≤ a := min_le_left _ _
      have hmin_nonneg : 0 ≤ min (a : ℝ) (x : ℝ) :=
        (lt_min a.property x.property).le
      nlinarith
    have hd_le_x : d ≤ x := by
      change min (a : ℝ) (x : ℝ) / 2 ≤ (x : ℝ)
      have hmin_le : min (a : ℝ) (x : ℝ) ≤ x := min_le_right _ _
      have hmin_nonneg : 0 ≤ min (a : ℝ) (x : ℝ) :=
        (lt_min a.property x.property).le
      nlinarith
    have hd_small : (d : ℝ) * (f d : ℝ) < (y : ℝ) := ha d hd_le_a
    let Iccdx : Set ℝ := Set.Icc (d : ℝ) (x : ℝ)
    let D : Iccdx := ⟨(d : ℝ), by exact ⟨le_rfl, hd_le_x⟩⟩
    let X : Iccdx := ⟨(x : ℝ), by exact ⟨hd_le_x, le_rfl⟩⟩
    let H : Iccdx → ℝ := fun z =>
      (z : ℝ) *
        (f ⟨(z : ℝ), by exact lt_of_lt_of_le (Set.mem_Ioi.mp d.property) z.property.1⟩ : ℝ)
    haveI : PreconnectedSpace Iccdx := by
      exact isPreconnected_iff_preconnectedSpace.mp
        (isPreconnected_Icc (a := (d : ℝ)) (b := (x : ℝ)))
    have hH_cont : Continuous H := by
      dsimp [H]
      fun_prop
    have hy_mem : (y : ℝ) ∈ Set.Icc (H D) (H X) := by
      constructor
      · dsimp [H, D]
        exact hd_small.le
      · dsimp [H, X]
        exact hx_gt.le
    have hy_range : (y : ℝ) ∈ Set.range H :=
      intermediate_value_univ D X hH_cont hy_mem
    rcases hy_range with ⟨z, hz⟩
    let w : Set.Ioi (0 : ℝ) := ⟨(z : ℝ), by
      simpa [Set.mem_Ioi] using lt_of_lt_of_le (Set.mem_Ioi.mp d.property) z.property.1⟩
    have hw_hit : (w : ℝ) * (f w : ℝ) = (y : ℝ) := by
      dsimp [w, H] at hz ⊢
      exact hz
    exact hno_hit w hw_hit
  have hmul_bound :
      ∀ x : Set.Ioi (0 : ℝ), (x : ℝ) * (f x : ℝ) ≤ (y : ℝ) := by
    intro x
    exact le_of_not_gt (hnot_gt x)
  have hf_le_div :
      ∀ x : Set.Ioi (0 : ℝ), (f x : ℝ) ≤ (y : ℝ) / (x : ℝ) := by
    intro x
    have hxpos : 0 < (x : ℝ) := x.property
    have hxne : (x : ℝ) ≠ 0 := ne_of_gt hxpos
    calc
      (f x : ℝ) = ((x : ℝ) * (f x : ℝ)) / (x : ℝ) := by
        field_simp [hxne]
      _ ≤ (y : ℝ) / (x : ℝ) :=
        div_le_div_of_nonneg_right (hmul_bound x) hxpos.le
  have hdiv_zero :
      Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (y : ℝ) / (x : ℝ))
        Filter.atTop (𝓝 (0 : ℝ)) :=
    putnam_2022_b6_subtype_val_tendsto_atTop.const_div_atTop (y : ℝ)
  exact squeeze_zero (fun x : Set.Ioi (0 : ℝ) => (f x).property.le)
    hf_le_div hdiv_zero

private lemma putnam_2022_b6_exists_half
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Continuous f)
    (hzero : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f x : ℝ))
      Filter.atBot (𝓝 (1 : ℝ)))
    (hinfty : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f x : ℝ))
      Filter.atTop (𝓝 (0 : ℝ))) :
    ∃ a : Set.Ioi (0 : ℝ), (f a : ℝ) = 1 / 2 := by
  have hnear_zero :
      ∀ᶠ x : Set.Ioi (0 : ℝ) in Filter.atBot, (1 / 2 : ℝ) < (f x : ℝ) :=
    (tendsto_order.1 hzero).1 (1 / 2 : ℝ) (by norm_num)
  have hnear_top :
      ∀ᶠ x : Set.Ioi (0 : ℝ) in Filter.atTop, (f x : ℝ) < (1 / 2 : ℝ) :=
    (tendsto_order.1 hinfty).2 (1 / 2 : ℝ) (by norm_num)
  rw [Filter.eventually_atBot] at hnear_zero
  rw [Filter.eventually_atTop] at hnear_top
  rcases hnear_zero with ⟨loBound, hloBound⟩
  rcases hnear_top with ⟨hiBound, hhiBound⟩
  let hi : Set.Ioi (0 : ℝ) := ⟨max (hiBound : ℝ) (loBound : ℝ) + 1, by
    have hmax_pos : 0 < max (hiBound : ℝ) (loBound : ℝ) :=
      lt_max_of_lt_left hiBound.property
    simpa [Set.mem_Ioi] using (show 0 < max (hiBound : ℝ) (loBound : ℝ) + 1 by
      linarith)⟩
  have hhi_ge : hiBound ≤ hi := by
    change (hiBound : ℝ) ≤ max (hiBound : ℝ) (loBound : ℝ) + 1
    have hle : (hiBound : ℝ) ≤ max (hiBound : ℝ) (loBound : ℝ) := le_max_left _ _
    linarith
  have hhi : (f hi : ℝ) < (1 / 2 : ℝ) := hhiBound hi hhi_ge
  let lo : Set.Ioi (0 : ℝ) := ⟨min (loBound : ℝ) (hi : ℝ) / 2, by
    have hmin_pos : 0 < min (loBound : ℝ) (hi : ℝ) :=
      lt_min loBound.property hi.property
    simpa [Set.mem_Ioi] using half_pos hmin_pos⟩
  have hlo_le_bound : lo ≤ loBound := by
    change min (loBound : ℝ) (hi : ℝ) / 2 ≤ (loBound : ℝ)
    have hmin_le : min (loBound : ℝ) (hi : ℝ) ≤ (loBound : ℝ) := min_le_left _ _
    have hmin_nonneg : 0 ≤ min (loBound : ℝ) (hi : ℝ) :=
      (lt_min loBound.property hi.property).le
    nlinarith
  have hlo_le_hi : lo ≤ hi := by
    change min (loBound : ℝ) (hi : ℝ) / 2 ≤ (hi : ℝ)
    have hmin_le : min (loBound : ℝ) (hi : ℝ) ≤ (hi : ℝ) := min_le_right _ _
    have hmin_nonneg : 0 ≤ min (loBound : ℝ) (hi : ℝ) :=
      (lt_min loBound.property hi.property).le
    nlinarith
  have hlo : (1 / 2 : ℝ) < (f lo : ℝ) := hloBound lo hlo_le_bound
  let I : Set ℝ := Set.Icc (lo : ℝ) (hi : ℝ)
  let L : I := ⟨(lo : ℝ), by exact ⟨le_rfl, hlo_le_hi⟩⟩
  let Hpt : I := ⟨(hi : ℝ), by exact ⟨hlo_le_hi, le_rfl⟩⟩
  let F : I → ℝ := fun z =>
    (f ⟨(z : ℝ), by exact lt_of_lt_of_le (Set.mem_Ioi.mp lo.property) z.property.1⟩ : ℝ)
  haveI : PreconnectedSpace I := by
    exact isPreconnected_iff_preconnectedSpace.mp
      (isPreconnected_Icc (a := (lo : ℝ)) (b := (hi : ℝ)))
  have hF_cont : Continuous F := by
    dsimp [F]
    fun_prop
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (F Hpt) (F L) := by
    constructor
    · dsimp [F, Hpt]
      exact hhi.le
    · dsimp [F, L]
      exact hlo.le
  have hhalf_range : (1 / 2 : ℝ) ∈ Set.range F :=
    intermediate_value_univ Hpt L hF_cont hhalf_mem
  rcases hhalf_range with ⟨z, hz⟩
  refine ⟨⟨(z : ℝ), by
    simpa [Set.mem_Ioi] using lt_of_lt_of_le (Set.mem_Ioi.mp lo.property) z.property.1⟩, ?_⟩
  dsimp [F] at hz
  exact hz

private lemma putnam_2022_b6_ne_one_of_tendsto_zero_atTop
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hinfty : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f x : ℝ))
      Filter.atTop (𝓝 (0 : ℝ))) :
    ∀ x : Set.Ioi (0 : ℝ), (f x : ℝ) ≠ 1 := by
  intro x hx_one
  let seq : ℕ → Set.Ioi (0 : ℝ) := fun n =>
    ⟨(2 : ℝ) ^ n * (x : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n) x.property⟩
  have hseq_atTop : Filter.Tendsto seq Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_Ioi_atTop]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      x.property
  have hseq_one : ∀ n : ℕ, (f (seq n) : ℝ) = 1 := by
    intro n
    induction n with
    | zero =>
        simpa [seq] using hx_one
    | succ n ih =>
        have hself := putnam_2022_b6_equation_self_half hEq (seq n)
        have harg :
            (⟨(seq n : ℝ) * (f (seq n) : ℝ), by
              simpa [Set.mem_Ioi] using mul_pos (seq n).property (f (seq n)).property⟩ :
                Set.Ioi (0 : ℝ)) = seq n := by
          apply Subtype.ext
          simp [ih]
        have htwo :
            (⟨(seq n : ℝ) + (seq n : ℝ), by
              have hpos : 0 < (seq n : ℝ) := (seq n).property
              simpa [Set.mem_Ioi] using add_pos hpos hpos⟩ :
                Set.Ioi (0 : ℝ)) = seq (n + 1) := by
          apply Subtype.ext
          dsimp [seq]
          rw [pow_succ]
          ring
        rw [harg, htwo, ih] at hself
        nlinarith
  have hcomp :
      Filter.Tendsto (fun n : ℕ => (f (seq n) : ℝ))
        Filter.atTop (𝓝 (0 : ℝ)) :=
    hinfty.comp hseq_atTop
  have hlt_half :
      ∀ᶠ n : ℕ in Filter.atTop, (f (seq n) : ℝ) < (1 / 2 : ℝ) :=
    (tendsto_order.1 hcomp).2 (1 / 2 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at hlt_half
  rcases hlt_half with ⟨N, hN⟩
  have hbad := hN N le_rfl
  rw [hseq_one N] at hbad
  norm_num at hbad

private lemma putnam_2022_b6_lt_one_of_tendsto_zero_atTop
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Continuous f)
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hinfty : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f x : ℝ))
      Filter.atTop (𝓝 (0 : ℝ))) :
    ∀ x : Set.Ioi (0 : ℝ), (f x : ℝ) < 1 := by
  have hne_one := putnam_2022_b6_ne_one_of_tendsto_zero_atTop hEq hinfty
  intro x
  by_contra hx_not_lt
  have hx_ge : 1 ≤ (f x : ℝ) := le_of_not_gt hx_not_lt
  have hx_gt : 1 < (f x : ℝ) := lt_of_le_of_ne hx_ge (Ne.symm (hne_one x))
  have hnear_top :
      ∀ᶠ z : Set.Ioi (0 : ℝ) in Filter.atTop, (f z : ℝ) < 1 :=
    (tendsto_order.1 hinfty).2 (1 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at hnear_top
  rcases hnear_top with ⟨topBound, htopBound⟩
  let hi : Set.Ioi (0 : ℝ) := ⟨max (topBound : ℝ) (x : ℝ) + 1, by
    have hmax_pos : 0 < max (topBound : ℝ) (x : ℝ) :=
      lt_max_of_lt_left topBound.property
    simpa [Set.mem_Ioi] using (show 0 < max (topBound : ℝ) (x : ℝ) + 1 by
      linarith)⟩
  have hhi_ge_top : topBound ≤ hi := by
    change (topBound : ℝ) ≤ max (topBound : ℝ) (x : ℝ) + 1
    have hle : (topBound : ℝ) ≤ max (topBound : ℝ) (x : ℝ) := le_max_left _ _
    linarith
  have hx_le_hi : x ≤ hi := by
    change (x : ℝ) ≤ max (topBound : ℝ) (x : ℝ) + 1
    have hle : (x : ℝ) ≤ max (topBound : ℝ) (x : ℝ) := le_max_right _ _
    linarith
  have hhi_lt : (f hi : ℝ) < 1 := htopBound hi hhi_ge_top
  let I : Set ℝ := Set.Icc (x : ℝ) (hi : ℝ)
  let X : I := ⟨(x : ℝ), by exact ⟨le_rfl, hx_le_hi⟩⟩
  let H : I := ⟨(hi : ℝ), by exact ⟨hx_le_hi, le_rfl⟩⟩
  let F : I → ℝ := fun z =>
    (f ⟨(z : ℝ), by exact lt_of_lt_of_le (Set.mem_Ioi.mp x.property) z.property.1⟩ : ℝ)
  haveI : PreconnectedSpace I := by
    exact isPreconnected_iff_preconnectedSpace.mp
      (isPreconnected_Icc (a := (x : ℝ)) (b := (hi : ℝ)))
  have hF_cont : Continuous F := by
    dsimp [F]
    fun_prop
  have hone_mem : (1 : ℝ) ∈ Set.Icc (F H) (F X) := by
    constructor
    · dsimp [F, H]
      exact hhi_lt.le
    · dsimp [F, X]
      exact hx_gt.le
  have hone_range : (1 : ℝ) ∈ Set.range F :=
    intermediate_value_univ H X hF_cont hone_mem
  rcases hone_range with ⟨z, hz⟩
  let w : Set.Ioi (0 : ℝ) := ⟨(z : ℝ), by
    simpa [Set.mem_Ioi] using lt_of_lt_of_le (Set.mem_Ioi.mp x.property) z.property.1⟩
  have hw_one : (f w : ℝ) = 1 := by
    dsimp [w, F] at hz ⊢
    exact hz
  exact hne_one w hw_one

private lemma putnam_2022_b6_strictAnti_of_tendsto_zero_atTop
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Continuous f)
    (hzero : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f x : ℝ))
      Filter.atBot (𝓝 (1 : ℝ)))
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hinfty : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f x : ℝ))
      Filter.atTop (𝓝 (0 : ℝ))) :
    StrictAnti fun x : Set.Ioi (0 : ℝ) => (f x : ℝ) := by
  have hlt_one := putnam_2022_b6_lt_one_of_tendsto_zero_atTop hf hEq hinfty
  intro x y hxy
  have hx_lt_y : (x : ℝ) < (y : ℝ) := hxy
  have hval0 : Filter.Tendsto (fun t : Set.Ioi (0 : ℝ) => (t : ℝ))
      Filter.atBot (𝓝 (0 : ℝ)) :=
    putnam_2022_b6_subtype_val_tendsto_nhdsGT_zero.mono_right nhdsWithin_le_nhds
  have hprod_tendsto_y :
      Filter.Tendsto
        (fun t : Set.Ioi (0 : ℝ) => ((y : ℝ) - (t : ℝ)) * (f t : ℝ))
        Filter.atBot (𝓝 (y : ℝ)) := by
    simpa using (tendsto_const_nhds.sub hval0).mul hzero
  have hnear_zero_gt :
      ∀ᶠ t : Set.Ioi (0 : ℝ) in Filter.atBot,
        (x : ℝ) < ((y : ℝ) - (t : ℝ)) * (f t : ℝ) :=
    (tendsto_order.1 hprod_tendsto_y).1 (x : ℝ) hx_lt_y
  have hnear_zero_le_y : ∀ᶠ t : Set.Ioi (0 : ℝ) in Filter.atBot, t ≤ y :=
    Filter.Iic_mem_atBot y
  have hnear := hnear_zero_gt.and hnear_zero_le_y
  rw [Filter.eventually_atBot] at hnear
  rcases hnear with ⟨nearBound, hnearBound⟩
  let t0 : Set.Ioi (0 : ℝ) := ⟨min (nearBound : ℝ) (y : ℝ) / 2, by
    have hmin_pos : 0 < min (nearBound : ℝ) (y : ℝ) :=
      lt_min nearBound.property y.property
    simpa [Set.mem_Ioi] using half_pos hmin_pos⟩
  have ht0_le_near : t0 ≤ nearBound := by
    change min (nearBound : ℝ) (y : ℝ) / 2 ≤ (nearBound : ℝ)
    have hmin_le : min (nearBound : ℝ) (y : ℝ) ≤ (nearBound : ℝ) := min_le_left _ _
    have hmin_nonneg : 0 ≤ min (nearBound : ℝ) (y : ℝ) :=
      (lt_min nearBound.property y.property).le
    nlinarith
  have ht0_gt_x :
      (x : ℝ) < ((y : ℝ) - (t0 : ℝ)) * (f t0 : ℝ) :=
    (hnearBound t0 ht0_le_near).1
  have ht0_le_y : t0 ≤ y := (hnearBound t0 ht0_le_near).2
  let I : Set ℝ := Set.Icc (t0 : ℝ) (y : ℝ)
  let T0 : I := ⟨(t0 : ℝ), by exact ⟨le_rfl, ht0_le_y⟩⟩
  let Y : I := ⟨(y : ℝ), by exact ⟨ht0_le_y, le_rfl⟩⟩
  let P : I → ℝ := fun z =>
    ((y : ℝ) - (z : ℝ)) *
      (f ⟨(z : ℝ), by exact lt_of_lt_of_le (Set.mem_Ioi.mp t0.property) z.property.1⟩ : ℝ)
  haveI : PreconnectedSpace I := by
    exact isPreconnected_iff_preconnectedSpace.mp
      (isPreconnected_Icc (a := (t0 : ℝ)) (b := (y : ℝ)))
  have hP_cont : Continuous P := by
    dsimp [P]
    fun_prop
  have hx_mem : (x : ℝ) ∈ Set.Icc (P Y) (P T0) := by
    constructor
    · dsimp [P, Y]
      have hzero_left :
          ((y : ℝ) - (y : ℝ)) *
              (f ⟨(y : ℝ), by exact lt_of_lt_of_le (Set.mem_Ioi.mp t0.property) Y.property.1⟩ : ℝ) = 0 := by
        ring
      rw [hzero_left]
      exact x.property.le
    · dsimp [P, T0]
      exact ht0_gt_x.le
  have hx_range : (x : ℝ) ∈ Set.range P :=
    intermediate_value_univ Y T0 hP_cont hx_mem
  rcases hx_range with ⟨z, hz⟩
  let t : Set.Ioi (0 : ℝ) := ⟨(z : ℝ), by
    simpa [Set.mem_Ioi] using lt_of_lt_of_le (Set.mem_Ioi.mp t0.property) z.property.1⟩
  have ht_eq : ((y : ℝ) - (t : ℝ)) * (f t : ℝ) = (x : ℝ) := by
    dsimp [t, P] at hz ⊢
    exact hz
  have ht_lt_y : (t : ℝ) < (y : ℝ) := by
    have hft_pos : 0 < (f t : ℝ) := (f t).property
    by_contra hnot
    have hyt_nonpos : (y : ℝ) - (t : ℝ) ≤ 0 := sub_nonpos.mpr (le_of_not_gt hnot)
    have hprod_nonpos : ((y : ℝ) - (t : ℝ)) * (f t : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hyt_nonpos hft_pos.le
    have hxpos : 0 < (x : ℝ) := x.property
    nlinarith [ht_eq, hprod_nonpos, hxpos]
  let u : Set.Ioi (0 : ℝ) := ⟨(y : ℝ) - (t : ℝ), by
    simpa [Set.mem_Ioi] using sub_pos.mpr ht_lt_y⟩
  have hfirst :
      (⟨(u : ℝ) * (f t : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos u.property (f t).property⟩ :
          Set.Ioi (0 : ℝ)) = x := by
    apply Subtype.ext
    dsimp [u]
    exact ht_eq
  have hsum :
      (⟨(u : ℝ) + (t : ℝ), by
        simpa [Set.mem_Ioi] using add_pos u.property t.property⟩ :
          Set.Ioi (0 : ℝ)) = y := by
    apply Subtype.ext
    dsimp [u]
    ring
  have hmain := hEq u t
  rw [hfirst, hsum] at hmain
  have hsecond_lt :
      (f ⟨(t : ℝ) * (f u : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos t.property (f u).property⟩ : ℝ) < 1 :=
    hlt_one ⟨(t : ℝ) * (f u : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos t.property (f u).property⟩
  nlinarith

private lemma putnam_2022_b6_mul_const_tendsto_atTop
    (y : Set.Ioi (0 : ℝ)) :
    Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * (y : ℝ))
      Filter.atTop (Filter.atTop : Filter ℝ) :=
  putnam_2022_b6_subtype_val_tendsto_atTop.atTop_mul_const y.property

private lemma putnam_2022_b6_add_mul_const_tendsto_atTop
    (y : Set.Ioi (0 : ℝ)) :
    Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) + (x : ℝ) * (y : ℝ))
      Filter.atTop (Filter.atTop : Filter ℝ) := by
  exact Filter.tendsto_atTop_mono (fun x => by
    have hxy : 0 ≤ (x : ℝ) * (y : ℝ) := mul_nonneg x.property.le y.property.le
    linarith) putnam_2022_b6_subtype_val_tendsto_atTop

private lemma putnam_2022_b6_equation_of_reciprocal_identity
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hrecip : ∀ z : Set.Ioi (0 : ℝ),
      (f ⟨1 / (z : ℝ), by
        have hz : 0 < (z : ℝ) := by
          change 0 < (z : ℝ)
          exact z.property
        simpa [Set.mem_Ioi] using one_div_pos.mpr hz⟩ : ℝ) + (f z : ℝ) = 1)
    (x y : Set.Ioi (0 : ℝ)) :
    (f ⟨(x : ℝ) * (f y : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) =
      (f ⟨(x : ℝ) + (y : ℝ), by
        simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ) +
        (f ⟨1 / ((y : ℝ) * (f x : ℝ)), by
          have hfx : 0 < (f x : ℝ) := by
            change 0 < (f x : ℝ)
            exact (f x).property
          simpa [Set.mem_Ioi] using
            one_div_pos.mpr (mul_pos y.property hfx)⟩ : ℝ) := by
  let z : Set.Ioi (0 : ℝ) := ⟨(y : ℝ) * (f x : ℝ), by
    simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩
  have hmain := hEq x y
  have hrec := hrecip z
  dsimp [z] at hrec
  nlinarith

private lemma putnam_2022_b6_normalized_mul_self_tendsto_one
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hinfty : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f x : ℝ))
      Filter.atTop (𝓝 (0 : ℝ)))
    (hstrict : StrictAnti fun x : Set.Ioi (0 : ℝ) => (f x : ℝ))
    (hhalf : (f ⟨1, by norm_num⟩ : ℝ) = 1 / 2) :
    Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * (f x : ℝ))
      Filter.atTop (𝓝 (1 : ℝ)) := by
  let onePos : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  let u : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x =>
    ⟨(x : ℝ) * (f x : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos x.property (f x).property⟩
  have hu_lt_one : ∀ x : Set.Ioi (0 : ℝ), (u x : ℝ) < 1 := by
    intro x
    have hself := putnam_2022_b6_equation_self_half hEq x
    have hfu_gt_half : (1 / 2 : ℝ) < (f (u x) : ℝ) := by
      dsimp [u]
      have htwo_pos :
          0 < (f ⟨(x : ℝ) + (x : ℝ), by
            have hxpos : 0 < (x : ℝ) := x.property
            simpa [Set.mem_Ioi] using add_pos hxpos hxpos⟩ : ℝ) :=
        (f ⟨(x : ℝ) + (x : ℝ), by
          have hxpos : 0 < (x : ℝ) := x.property
          simpa [Set.mem_Ioi] using add_pos hxpos hxpos⟩).property
      nlinarith
    by_contra hnot
    have hge : (onePos : ℝ) ≤ (u x : ℝ) := le_of_not_gt hnot
    by_cases heq : (u x : ℝ) = (onePos : ℝ)
    · have hux_eq : u x = onePos := Subtype.ext heq
      rw [hux_eq, hhalf] at hfu_gt_half
      norm_num at hfu_gt_half
    · have hone_lt : onePos < u x := by
        change (onePos : ℝ) < (u x : ℝ)
        exact lt_of_le_of_ne hge (Ne.symm heq)
      have hlt := hstrict hone_lt
      have hhalf_one : ((fun x : Set.Ioi (0 : ℝ) => (f x : ℝ)) onePos) = 1 / 2 := by
        simpa [onePos] using hhalf
      rw [hhalf_one] at hlt
      linarith
  let twoMap : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x =>
    ⟨(x : ℝ) + (x : ℝ), by
      have hxpos : 0 < (x : ℝ) := x.property
      simpa [Set.mem_Ioi] using add_pos hxpos hxpos⟩
  have htwo_atTop : Filter.Tendsto twoMap Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_Ioi_atTop]
    simpa [twoMap] using
      (putnam_2022_b6_add_mul_const_tendsto_atTop ⟨1, by norm_num⟩)
  have hf_two_zero :
      Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f (twoMap x) : ℝ))
        Filter.atTop (𝓝 (0 : ℝ)) :=
    hinfty.comp htwo_atTop
  have hfu_tendsto_half :
      Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f (u x) : ℝ))
        Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
    have htarget :
        Filter.Tendsto
          (fun x : Set.Ioi (0 : ℝ) => (1 + (f (twoMap x) : ℝ)) / 2)
          Filter.atTop (𝓝 ((1 + (0 : ℝ)) / 2)) :=
      (tendsto_const_nhds.add hf_two_zero).div_const 2
    have htarget' :
        Filter.Tendsto
          (fun x : Set.Ioi (0 : ℝ) => (1 + (f (twoMap x) : ℝ)) / 2)
          Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa using htarget
    refine htarget'.congr ?_
    intro x
    have hself := putnam_2022_b6_equation_self_half hEq x
    dsimp [u, twoMap]
    exact hself.symm
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha_nonpos : a ≤ 0
    · filter_upwards with x
      have hupos : 0 < (u x : ℝ) := (u x).property
      linarith
    · have ha_pos : 0 < a := lt_of_not_ge ha_nonpos
      let aPos : Set.Ioi (0 : ℝ) := ⟨a, by simpa [Set.mem_Ioi] using ha_pos⟩
      have haPos_lt_one : aPos < onePos := by
        change a < (1 : ℝ)
        exact ha
      have hfa_gt_half : (1 / 2 : ℝ) < (f aPos : ℝ) := by
        have hlt := hstrict haPos_lt_one
        have hhalf_one : ((fun x : Set.Ioi (0 : ℝ) => (f x : ℝ)) onePos) = 1 / 2 := by
          simpa [onePos] using hhalf
        rw [hhalf_one] at hlt
        exact hlt
      have hevent :
          ∀ᶠ x : Set.Ioi (0 : ℝ) in Filter.atTop, (f (u x) : ℝ) < (f aPos : ℝ) :=
        (tendsto_order.1 hfu_tendsto_half).2 (f aPos : ℝ) hfa_gt_half
      filter_upwards [hevent] with x hx
      by_contra hnot
      have hu_le_a : u x ≤ aPos := by
        change (u x : ℝ) ≤ a
        exact le_of_not_gt hnot
      have hfa_le_fu : (f aPos : ℝ) ≤ (f (u x) : ℝ) := by
        rcases lt_or_eq_of_le hu_le_a with hlt | heq
        · exact (hstrict hlt).le
        · rw [heq]
      linarith
  · intro b hb
    filter_upwards with x
    have hux_lt : (u x : ℝ) < 1 := hu_lt_one x
    linarith

private lemma putnam_2022_b6_normalized_reciprocal_identity
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Continuous f)
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hinfty : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f x : ℝ))
      Filter.atTop (𝓝 (0 : ℝ)))
    (hmul_one : Filter.Tendsto
      (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * (f x : ℝ))
      Filter.atTop (𝓝 (1 : ℝ))) :
    ∀ y : Set.Ioi (0 : ℝ),
      (f ⟨1 / (y : ℝ), by
        simpa [Set.mem_Ioi] using
          one_div_pos.mpr (show 0 < (y : ℝ) from y.property)⟩ : ℝ) +
        (f y : ℝ) = 1 := by
  intro y
  let invY : Set.Ioi (0 : ℝ) := ⟨1 / (y : ℝ), by
    simpa [Set.mem_Ioi] using
      one_div_pos.mpr (show 0 < (y : ℝ) from y.property)⟩
  let xyMap : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x =>
    ⟨(x : ℝ) * (y : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos x.property y.property⟩
  let arg₁ : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x =>
    ⟨(x : ℝ) * (f (xyMap x) : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos x.property (f (xyMap x)).property⟩
  let arg₂ : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x =>
    ⟨((x : ℝ) * (y : ℝ)) * (f x : ℝ), by
      simpa [Set.mem_Ioi] using mul_pos (mul_pos x.property y.property) (f x).property⟩
  let arg₃ : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x =>
    ⟨(x : ℝ) + (x : ℝ) * (y : ℝ), by
      simpa [Set.mem_Ioi] using add_pos x.property (mul_pos x.property y.property)⟩
  have hxy_atTop : Filter.Tendsto xyMap Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_Ioi_atTop]
    simpa [xyMap] using putnam_2022_b6_mul_const_tendsto_atTop y
  have harg₁_real :
      Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (arg₁ x : ℝ))
        Filter.atTop (𝓝 (1 / (y : ℝ))) := by
    have hxy_prod :
        Filter.Tendsto
          (fun x : Set.Ioi (0 : ℝ) => (xyMap x : ℝ) * (f (xyMap x) : ℝ))
          Filter.atTop (𝓝 (1 : ℝ)) :=
      hmul_one.comp hxy_atTop
    have hy_ne : (y : ℝ) ≠ 0 := ne_of_gt (show 0 < (y : ℝ) from y.property)
    have hdiv := hxy_prod.div_const (y : ℝ)
    refine hdiv.congr ?_
    intro x
    dsimp [xyMap, arg₁]
    field_simp [hy_ne]
  have harg₁_sub :
      Filter.Tendsto arg₁ Filter.atTop (𝓝 invY) := by
    rw [tendsto_subtype_rng]
    simpa [arg₁, invY] using harg₁_real
  have harg₂_real :
      Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (arg₂ x : ℝ))
        Filter.atTop (𝓝 (y : ℝ)) := by
    simpa [arg₂, mul_assoc, mul_left_comm, mul_comm] using
      (hmul_one.const_mul (y : ℝ))
  have harg₂_sub :
      Filter.Tendsto arg₂ Filter.atTop (𝓝 y) := by
    rw [tendsto_subtype_rng]
    simpa [arg₂] using harg₂_real
  have harg₃_atTop : Filter.Tendsto arg₃ Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_Ioi_atTop]
    simpa [arg₃] using putnam_2022_b6_add_mul_const_tendsto_atTop y
  have hf_real : Continuous fun x : Set.Ioi (0 : ℝ) => (f x : ℝ) :=
    continuous_subtype_val.comp hf
  have hleft :
      Filter.Tendsto
        (fun x : Set.Ioi (0 : ℝ) => (f (arg₁ x) : ℝ) + (f (arg₂ x) : ℝ))
        Filter.atTop (𝓝 ((f invY : ℝ) + (f y : ℝ))) :=
    ((hf_real.tendsto invY).comp harg₁_sub).add ((hf_real.tendsto y).comp harg₂_sub)
  have hright_arg :
      Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f (arg₃ x) : ℝ))
        Filter.atTop (𝓝 (0 : ℝ)) :=
    hinfty.comp harg₃_atTop
  have hright_as_left :
      Filter.Tendsto
        (fun x : Set.Ioi (0 : ℝ) => (f (arg₁ x) : ℝ) + (f (arg₂ x) : ℝ))
        Filter.atTop (𝓝 (1 + (0 : ℝ))) := by
    have hright :
        Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => 1 + (f (arg₃ x) : ℝ))
          Filter.atTop (𝓝 (1 + (0 : ℝ))) :=
      tendsto_const_nhds.add hright_arg
    refine hright.congr ?_
    intro x
    have hmain := putnam_2022_b6_equation_mul_right hEq x y
    dsimp [arg₁, arg₂, arg₃, xyMap]
    exact hmain.symm
  have hlim := tendsto_nhds_unique hleft hright_as_left
  simpa [invY] using hlim

private lemma putnam_2022_b6_normalized_formula_of_limits
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hinfty : Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (f x : ℝ))
      Filter.atTop (𝓝 (0 : ℝ)))
    (hmul_one : Filter.Tendsto
      (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * (f x : ℝ))
      Filter.atTop (𝓝 (1 : ℝ)))
    (hrecip : ∀ z : Set.Ioi (0 : ℝ),
      (f ⟨1 / (z : ℝ), by
        simpa [Set.mem_Ioi] using
          one_div_pos.mpr (show 0 < (z : ℝ) from z.property)⟩ : ℝ) + (f z : ℝ) = 1) :
    ∀ y : Set.Ioi (0 : ℝ), (f y : ℝ) = 1 / (1 + (y : ℝ)) := by
  intro y
  let fy : ℝ := (f y : ℝ)
  let argL : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x =>
    ⟨(x : ℝ) * fy, by
      simpa [fy, Set.mem_Ioi] using mul_pos x.property (f y).property⟩
  let sumArg : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x =>
    ⟨(x : ℝ) + (y : ℝ), by
      simpa [Set.mem_Ioi] using add_pos x.property y.property⟩
  let invArg : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x =>
    ⟨1 / ((y : ℝ) * (f x : ℝ)), by
      have hden_pos : 0 < (y : ℝ) * (f x : ℝ) := mul_pos y.property (f x).property
      simpa [Set.mem_Ioi] using one_div_pos.mpr hden_pos⟩
  have hargL_atTop : Filter.Tendsto argL Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_Ioi_atTop]
    simpa [argL, fy] using
      putnam_2022_b6_subtype_val_tendsto_atTop.atTop_mul_const (f y).property
  have hleft :
      Filter.Tendsto
        (fun x : Set.Ioi (0 : ℝ) => (argL x : ℝ) * (f (argL x) : ℝ))
        Filter.atTop (𝓝 (1 : ℝ)) := by
    exact hmul_one.comp hargL_atTop
  have hsum_atTop : Filter.Tendsto sumArg Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_Ioi_atTop]
    exact Filter.tendsto_atTop_mono (fun x : Set.Ioi (0 : ℝ) => by
      show (x : ℝ) ≤ (x : ℝ) + (y : ℝ)
      exact le_add_of_nonneg_right y.property.le) putnam_2022_b6_subtype_val_tendsto_atTop
  have hsum_prod :
      Filter.Tendsto
        (fun x : Set.Ioi (0 : ℝ) => (sumArg x : ℝ) * (f (sumArg x) : ℝ))
        Filter.atTop (𝓝 (1 : ℝ)) :=
    hmul_one.comp hsum_atTop
  have hden_atTop :
      Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) + (y : ℝ))
        Filter.atTop (Filter.atTop : Filter ℝ) := by
    simpa [sumArg] using (Filter.tendsto_Ioi_atTop.1 hsum_atTop)
  have hy_div_zero :
      Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (y : ℝ) / ((x : ℝ) + (y : ℝ)))
        Filter.atTop (𝓝 (0 : ℝ)) :=
    hden_atTop.const_div_atTop (y : ℝ)
  have hratio :
      Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) / ((x : ℝ) + (y : ℝ)))
        Filter.atTop (𝓝 (1 : ℝ)) := by
    have hone_minus :
        Filter.Tendsto
          (fun x : Set.Ioi (0 : ℝ) => 1 - (y : ℝ) / ((x : ℝ) + (y : ℝ)))
          Filter.atTop (𝓝 (1 - (0 : ℝ))) :=
      tendsto_const_nhds.sub hy_div_zero
    have hone_minus' :
        Filter.Tendsto
          (fun x : Set.Ioi (0 : ℝ) => 1 - (y : ℝ) / ((x : ℝ) + (y : ℝ)))
          Filter.atTop (𝓝 (1 : ℝ)) := by
      simpa using hone_minus
    refine hone_minus'.congr ?_
    intro x
    have hden_ne : (x : ℝ) + (y : ℝ) ≠ 0 := ne_of_gt (add_pos x.property y.property)
    field_simp [hden_ne]
    ring
  have hfirst :
      Filter.Tendsto
        (fun x : Set.Ioi (0 : ℝ) => ((x : ℝ) * fy) * (f (sumArg x) : ℝ))
        Filter.atTop (𝓝 fy) := by
    have hprod :
        Filter.Tendsto
          (fun x : Set.Ioi (0 : ℝ) =>
            fy * ((x : ℝ) / ((x : ℝ) + (y : ℝ))) *
              ((sumArg x : ℝ) * (f (sumArg x) : ℝ)))
          Filter.atTop (𝓝 (fy * 1 * 1)) :=
      ((tendsto_const_nhds.mul hratio).mul hsum_prod)
    have hprod' :
        Filter.Tendsto
          (fun x : Set.Ioi (0 : ℝ) =>
            fy * ((x : ℝ) / ((x : ℝ) + (y : ℝ))) *
              ((sumArg x : ℝ) * (f (sumArg x) : ℝ)))
          Filter.atTop (𝓝 fy) := by
      simpa using hprod
    refine hprod'.congr ?_
    intro x
    have hden_ne : (x : ℝ) + (y : ℝ) ≠ 0 := ne_of_gt (add_pos x.property y.property)
    dsimp [sumArg]
    field_simp [hden_ne]
  have hyf_nhdsWithin :
      Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (y : ℝ) * (f x : ℝ))
        Filter.atTop (𝓝[>] (0 : ℝ)) := by
    have hnhds :
        Filter.Tendsto (fun x : Set.Ioi (0 : ℝ) => (y : ℝ) * (f x : ℝ))
          Filter.atTop (𝓝 ((y : ℝ) * 0)) :=
      tendsto_const_nhds.mul hinfty
    have hpos : ∀ᶠ x : Set.Ioi (0 : ℝ) in Filter.atTop,
        (y : ℝ) * (f x : ℝ) ∈ Set.Ioi (0 : ℝ) := by
      filter_upwards with x
      simpa [Set.mem_Ioi] using mul_pos y.property (f x).property
    simpa using tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun x : Set.Ioi (0 : ℝ) => (y : ℝ) * (f x : ℝ)) hnhds hpos
  have hinvArg_atTop : Filter.Tendsto invArg Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_Ioi_atTop]
    have hreal :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero hyf_nhdsWithin
    refine hreal.congr ?_
    intro x
    dsimp [invArg]
    rw [one_div]
  have hinv_prod :
      Filter.Tendsto
        (fun x : Set.Ioi (0 : ℝ) => (invArg x : ℝ) * (f (invArg x) : ℝ))
        Filter.atTop (𝓝 (1 : ℝ)) :=
    hmul_one.comp hinvArg_atTop
  have hsecond :
      Filter.Tendsto
        (fun x : Set.Ioi (0 : ℝ) => ((x : ℝ) * fy) * (f (invArg x) : ℝ))
        Filter.atTop (𝓝 ((y : ℝ) * fy)) := by
    have hprod :
        Filter.Tendsto
          (fun x : Set.Ioi (0 : ℝ) =>
            ((y : ℝ) * fy) * (((x : ℝ) * (f x : ℝ)) *
              ((invArg x : ℝ) * (f (invArg x) : ℝ))))
          Filter.atTop (𝓝 (((y : ℝ) * fy) * (1 * 1))) :=
      tendsto_const_nhds.mul (hmul_one.mul hinv_prod)
    have hprod' :
        Filter.Tendsto
          (fun x : Set.Ioi (0 : ℝ) =>
            ((y : ℝ) * fy) * (((x : ℝ) * (f x : ℝ)) *
              ((invArg x : ℝ) * (f (invArg x) : ℝ))))
          Filter.atTop (𝓝 ((y : ℝ) * fy)) := by
      simpa using hprod
    refine hprod'.congr ?_
    intro x
    have hy_ne : (y : ℝ) ≠ 0 := ne_of_gt (show 0 < (y : ℝ) from y.property)
    have hfx_ne : (f x : ℝ) ≠ 0 := ne_of_gt (f x).property
    dsimp [invArg]
    field_simp [hy_ne, hfx_ne]
  have hright :
      Filter.Tendsto
        (fun x : Set.Ioi (0 : ℝ) =>
          ((x : ℝ) * fy) * (f (sumArg x) : ℝ) +
            ((x : ℝ) * fy) * (f (invArg x) : ℝ))
        Filter.atTop (𝓝 (fy + (y : ℝ) * fy)) :=
    hfirst.add hsecond
  have hright_as_left :
      Filter.Tendsto
        (fun x : Set.Ioi (0 : ℝ) => (argL x : ℝ) * (f (argL x) : ℝ))
        Filter.atTop (𝓝 (fy + (y : ℝ) * fy)) := by
    refine hright.congr ?_
    intro x
    have hstep := putnam_2022_b6_equation_of_reciprocal_identity hEq hrecip x y
    dsimp [argL, sumArg, invArg, fy]
    rw [hstep]
    ring
  have hlim : (1 : ℝ) = fy + (y : ℝ) * fy :=
    tendsto_nhds_unique hleft hright_as_left
  have hden_ne : 1 + (y : ℝ) ≠ 0 := by
    have hypos : 0 < (y : ℝ) := y.property
    exact ne_of_gt (by nlinarith : 0 < 1 + (y : ℝ))
  dsimp [fy] at hlim ⊢
  field_simp [hden_ne]
  nlinarith

private lemma putnam_2022_b6_solution_of_exists_lt_one
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Continuous f)
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hlt : ∃ x : Set.Ioi (0 : ℝ), (f x : ℝ) < 1) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ x : Set.Ioi (0 : ℝ), (f x : ℝ) = 1 / (1 + c * (x : ℝ)) := by
  have hzero := putnam_2022_b6_tendsto_one_at_zero hf hEq
  have hinfty := putnam_2022_b6_tendsto_zero_atTop_of_exists_lt_one hf hEq hlt
  obtain ⟨a, ha_half⟩ := putnam_2022_b6_exists_half hf hzero hinfty
  let g := putnam_2022_b6_scale f (a : ℝ) a.property
  have hg_cont : Continuous g := putnam_2022_b6_scale_continuous a.property hf
  have hgEq :
      ∀ x y : Set.Ioi (0 : ℝ),
        (g ⟨(x : ℝ) * (g y : ℝ), by
          simpa [Set.mem_Ioi] using mul_pos x.property (g y).property⟩ : ℝ) +
            (g ⟨(y : ℝ) * (g x : ℝ), by
              simpa [Set.mem_Ioi] using mul_pos y.property (g x).property⟩ : ℝ) =
          1 + (g ⟨(x : ℝ) + (y : ℝ), by
            simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ) := by
    simpa [g] using putnam_2022_b6_scale_equation a.property hEq
  have hg_lt : ∃ x : Set.Ioi (0 : ℝ), (g x : ℝ) < 1 := by
    refine ⟨⟨1, by norm_num⟩, ?_⟩
    dsimp [g, putnam_2022_b6_scale]
    simpa using ha_half.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hg_infty :=
    putnam_2022_b6_tendsto_zero_atTop_of_exists_lt_one hg_cont hgEq hg_lt
  have hg_zero := putnam_2022_b6_tendsto_one_at_zero hg_cont hgEq
  have hg_strict := putnam_2022_b6_strictAnti_of_tendsto_zero_atTop
    hg_cont hg_zero hgEq hg_infty
  have hg_half : (g ⟨1, by norm_num⟩ : ℝ) = 1 / 2 := by
    dsimp [g, putnam_2022_b6_scale]
    simpa using ha_half
  have hg_mul := putnam_2022_b6_normalized_mul_self_tendsto_one
    hgEq hg_infty hg_strict hg_half
  have hg_recip := putnam_2022_b6_normalized_reciprocal_identity
    hg_cont hgEq hg_infty hg_mul
  have hg_formula := putnam_2022_b6_normalized_formula_of_limits
    hgEq hg_infty hg_mul hg_recip
  exact putnam_2022_b6_solution_of_scaled_normalized_formula a.property (by
    intro x
    exact hg_formula x)

private lemma putnam_2022_b6_iterate_affine_closed_form
    {r y x : ℝ} (hr_ne : r ≠ 1) :
    ∀ n : ℕ,
      (fun z : ℝ => r * z + y)^[n] x =
        (y / (1 - r)) + r ^ n * (x - y / (1 - r)) := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hden : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr_ne)
      simp [Function.iterate_succ_apply', ih, pow_succ]
      field_simp [hden]
      ring

private lemma putnam_2022_b6_tendsto_iterate_affine
    {r y x : ℝ} (hr_nonneg : 0 ≤ r) (hr_lt : r < 1) :
    Filter.Tendsto (fun n : ℕ => (fun z : ℝ => r * z + y)^[n] x)
      Filter.atTop (𝓝 (y / (1 - r))) := by
  have hr_ne : r ≠ 1 := ne_of_lt hr_lt
  have hpow_zero :
      Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  have htarget :
      Filter.Tendsto
        (fun n : ℕ => y / (1 - r) + r ^ n * (x - y / (1 - r)))
        Filter.atTop (𝓝 (y / (1 - r) + 0 * (x - y / (1 - r)))) :=
    tendsto_const_nhds.add (hpow_zero.mul tendsto_const_nhds)
  have htarget' :
      Filter.Tendsto
        (fun n : ℕ => y / (1 - r) + r ^ n * (x - y / (1 - r)))
        Filter.atTop (𝓝 (y / (1 - r))) := by
    simpa using htarget
  exact htarget'.congr fun n =>
    (putnam_2022_b6_iterate_affine_closed_form (x := x) (y := y) hr_ne n).symm

private lemma putnam_2022_b6_global_bound_of_exists_gt_one
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Continuous f)
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hge : ∀ x : Set.Ioi (0 : ℝ), 1 ≤ (f x : ℝ))
    (y : Set.Ioi (0 : ℝ)) (hy_gt : 1 < (f y : ℝ)) :
    ∃ M : ℝ, ∀ z : Set.Ioi (0 : ℝ), (f z : ℝ) ≤ M := by
  let fy : ℝ := (f y : ℝ)
  let r : ℝ := 1 / fy
  have hfy_pos : 0 < fy := (f y).property
  have hfy_ne : fy ≠ 0 := ne_of_gt hfy_pos
  have hr_pos : 0 < r := one_div_pos.mpr hfy_pos
  have hr_nonneg : 0 ≤ r := hr_pos.le
  have hr_lt_one : r < 1 := by
    dsimp [r]
    rw [div_lt_iff₀ hfy_pos]
    simpa [fy] using hy_gt
  let fixed : ℝ := (y : ℝ) / (1 - r)
  have hfixed_pos : 0 < fixed := by
    have hden_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
    exact div_pos y.property hden_pos
  let w : Set.Ioi (0 : ℝ) := ⟨fixed, by
    simpa [fixed, Set.mem_Ioi] using hfixed_pos⟩
  let stepReal : ℝ → ℝ := fun t => r * t + (y : ℝ)
  let step : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun z =>
    ⟨stepReal (z : ℝ), by
      dsimp [stepReal, r]
      have hterm_pos : 0 < (1 / fy) * (z : ℝ) := mul_pos hr_pos z.property
      simpa [Set.mem_Ioi] using add_pos hterm_pos y.property⟩
  have hstep_real (z : Set.Ioi (0 : ℝ)) :
      (step z : ℝ) = r * (z : ℝ) + (y : ℝ) := rfl
  have hstep_bound : ∀ z : Set.Ioi (0 : ℝ), (f z : ℝ) ≤ (f (step z) : ℝ) := by
    intro z
    let x : Set.Ioi (0 : ℝ) := ⟨(z : ℝ) / fy, by
      simpa [Set.mem_Ioi] using div_pos z.property hfy_pos⟩
    have hmain := hEq x y
    have hxarg :
        (⟨(x : ℝ) * (f y : ℝ), by
          simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ :
            Set.Ioi (0 : ℝ)) = z := by
      apply Subtype.ext
      dsimp [x, fy]
      field_simp [hfy_ne]
    have hsum :
        (⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ :
            Set.Ioi (0 : ℝ)) = step z := by
      apply Subtype.ext
      dsimp [x, step, stepReal, r, fy]
      ring
    rw [hxarg, hsum] at hmain
    have hsecond_ge :
        1 ≤ (f ⟨(y : ℝ) * (f x : ℝ), by
          simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) :=
      hge ⟨(y : ℝ) * (f x : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩
    linarith
  have hiter_bound :
      ∀ z : Set.Ioi (0 : ℝ), ∀ n : ℕ, (f z : ℝ) ≤ (f (step^[n] z) : ℝ) := by
    intro z n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        calc
          (f z : ℝ) ≤ (f (step^[n] z) : ℝ) := ih
          _ ≤ (f (step (step^[n] z)) : ℝ) := hstep_bound (step^[n] z)
          _ = (f (step^[n.succ] z) : ℝ) := by
            rw [Function.iterate_succ_apply']
  have hstep_iter_real :
      ∀ z : Set.Ioi (0 : ℝ), ∀ n : ℕ,
        ((step^[n] z : Set.Ioi (0 : ℝ)) : ℝ) =
          stepReal^[n] (z : ℝ) := by
    intro z n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep_real, ih]
  have hf_real : Continuous fun x : Set.Ioi (0 : ℝ) => (f x : ℝ) :=
    continuous_subtype_val.comp hf
  refine ⟨(f w : ℝ), ?_⟩
  intro z
  have hstep_tendsto_real :
      Filter.Tendsto (fun n : ℕ => ((step^[n] z : Set.Ioi (0 : ℝ)) : ℝ))
        Filter.atTop (𝓝 fixed) := by
    have hreal := putnam_2022_b6_tendsto_iterate_affine
      (x := (z : ℝ)) (y := (y : ℝ)) hr_nonneg hr_lt_one
    exact hreal.congr fun n => (hstep_iter_real z n).symm
  have hstep_tendsto :
      Filter.Tendsto (fun n : ℕ => step^[n] z) Filter.atTop (𝓝 w) := by
    rw [tendsto_subtype_rng]
    simpa [w, fixed] using hstep_tendsto_real
  have hlim :
      Filter.Tendsto (fun n : ℕ => (f (step^[n] z) : ℝ))
        Filter.atTop (𝓝 (f w : ℝ)) :=
    (hf_real.tendsto w).comp hstep_tendsto
  exact ge_of_tendsto' hlim (hiter_bound z)

private lemma putnam_2022_b6_surj_mul_self_of_global_bound
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Continuous f)
    (hge : ∀ x : Set.Ioi (0 : ℝ), 1 ≤ (f x : ℝ))
    (hbound : ∃ M : ℝ, ∀ z : Set.Ioi (0 : ℝ), (f z : ℝ) ≤ M) :
    ∀ y : Set.Ioi (0 : ℝ),
      ∃ x : Set.Ioi (0 : ℝ), (x : ℝ) * (f x : ℝ) = (y : ℝ) := by
  rcases hbound with ⟨M, hM⟩
  have hM_ge_one : 1 ≤ M := by
    have h1 := hge ⟨1, by norm_num⟩
    have hM1 := hM ⟨1, by norm_num⟩
    linarith
  intro y
  let hi : Set.Ioi (0 : ℝ) := ⟨(y : ℝ) + 1, by
    simpa [Set.mem_Ioi] using add_pos y.property (by norm_num : (0 : ℝ) < 1)⟩
  let lo : Set.Ioi (0 : ℝ) := ⟨(y : ℝ) / (2 * M), by
    have hden_pos : 0 < 2 * M := by nlinarith [hM_ge_one]
    simpa [Set.mem_Ioi] using div_pos y.property hden_pos⟩
  have hlo_le_hi : lo ≤ hi := by
    change (y : ℝ) / (2 * M) ≤ (y : ℝ) + 1
    have hden_pos : 0 < 2 * M := by nlinarith [hM_ge_one]
    have hypos : 0 < (y : ℝ) := y.property
    have hdiv_le_y : (y : ℝ) / (2 * M) ≤ (y : ℝ) := by
      rw [div_le_iff₀ hden_pos]
      nlinarith [hM_ge_one, hypos]
    linarith
  have hlo_prod_le : (lo : ℝ) * (f lo : ℝ) ≤ (y : ℝ) := by
    have hden_pos : 0 < 2 * M := by nlinarith [hM_ge_one]
    have hM_pos : 0 < M := by nlinarith [hM_ge_one]
    have hflo_le : (f lo : ℝ) ≤ M := hM lo
    calc
      (lo : ℝ) * (f lo : ℝ) ≤ (lo : ℝ) * M :=
        mul_le_mul_of_nonneg_left hflo_le lo.property.le
      _ = (y : ℝ) / 2 := by
        dsimp [lo]
        field_simp [ne_of_gt hM_pos]
      _ ≤ (y : ℝ) := by
        have hy_nonneg : 0 ≤ (y : ℝ) := y.property.le
        nlinarith
  have hhi_prod_ge : (y : ℝ) ≤ (hi : ℝ) * (f hi : ℝ) := by
    have hge_hi : 1 ≤ (f hi : ℝ) := hge hi
    have hhi_pos : 0 < (hi : ℝ) := hi.property
    calc
      (y : ℝ) ≤ (hi : ℝ) := by dsimp [hi]; linarith
      _ = (hi : ℝ) * 1 := by ring
      _ ≤ (hi : ℝ) * (f hi : ℝ) :=
        mul_le_mul_of_nonneg_left hge_hi hhi_pos.le
  let I : Set ℝ := Set.Icc (lo : ℝ) (hi : ℝ)
  let L : I := ⟨(lo : ℝ), by exact ⟨le_rfl, hlo_le_hi⟩⟩
  let H : I := ⟨(hi : ℝ), by exact ⟨hlo_le_hi, le_rfl⟩⟩
  let P : I → ℝ := fun z =>
    (z : ℝ) *
      (f ⟨(z : ℝ), by exact lt_of_lt_of_le (Set.mem_Ioi.mp lo.property) z.property.1⟩ : ℝ)
  haveI : PreconnectedSpace I := by
    exact isPreconnected_iff_preconnectedSpace.mp
      (isPreconnected_Icc (a := (lo : ℝ)) (b := (hi : ℝ)))
  have hP_cont : Continuous P := by
    dsimp [P]
    fun_prop
  have hy_mem : (y : ℝ) ∈ Set.Icc (P L) (P H) := by
    constructor
    · dsimp [P, L]
      exact hlo_prod_le
    · dsimp [P, H]
      exact hhi_prod_ge
  have hy_range : (y : ℝ) ∈ Set.range P :=
    intermediate_value_univ L H hP_cont hy_mem
  rcases hy_range with ⟨z, hz⟩
  refine ⟨⟨(z : ℝ), by
    simpa [Set.mem_Ioi] using lt_of_lt_of_le (Set.mem_Ioi.mp lo.property) z.property.1⟩, ?_⟩
  dsimp [P] at hz ⊢
  exact hz

private lemma putnam_2022_b6_bound_improvement
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hsurj : ∀ y : Set.Ioi (0 : ℝ),
      ∃ x : Set.Ioi (0 : ℝ), (x : ℝ) * (f x : ℝ) = (y : ℝ))
    {M : ℝ} (hM : ∀ z : Set.Ioi (0 : ℝ), (f z : ℝ) ≤ M) :
    ∀ z : Set.Ioi (0 : ℝ), (f z : ℝ) ≤ (1 + M) / 2 := by
  intro z
  rcases hsurj z with ⟨x, hx⟩
  have hself := putnam_2022_b6_equation_self_half hEq x
  have hxarg :
      (⟨(x : ℝ) * (f x : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f x).property⟩ :
          Set.Ioi (0 : ℝ)) = z := by
    exact Subtype.ext hx
  rw [hxarg] at hself
  have htwo_le :
      (f ⟨(x : ℝ) + (x : ℝ), by
        have hxpos : 0 < (x : ℝ) := x.property
        simpa [Set.mem_Ioi] using add_pos hxpos hxpos⟩ : ℝ) ≤ M :=
    hM ⟨(x : ℝ) + (x : ℝ), by
      have hxpos : 0 < (x : ℝ) := x.property
      simpa [Set.mem_Ioi] using add_pos hxpos hxpos⟩
  nlinarith

private lemma putnam_2022_b6_iterated_bound
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hsurj : ∀ y : Set.Ioi (0 : ℝ),
      ∃ x : Set.Ioi (0 : ℝ), (x : ℝ) * (f x : ℝ) = (y : ℝ))
    {M : ℝ} (hM : ∀ z : Set.Ioi (0 : ℝ), (f z : ℝ) ≤ M) :
    ∀ n : ℕ, ∀ z : Set.Ioi (0 : ℝ),
      (f z : ℝ) ≤ 1 + (M - 1) / (2 : ℝ) ^ n := by
  intro n
  induction n with
  | zero =>
      intro z
      simpa using hM z
  | succ n ih =>
      have himprove := putnam_2022_b6_bound_improvement hEq hsurj ih
      intro z
      have hz := himprove z
      calc
        (f z : ℝ) ≤ (1 + (1 + (M - 1) / (2 : ℝ) ^ n)) / 2 := hz
        _ = 1 + (M - 1) / (2 : ℝ) ^ (n + 1) := by
          field_simp [pow_succ]
          ring

private lemma putnam_2022_b6_le_one_of_global_bound
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hsurj : ∀ y : Set.Ioi (0 : ℝ),
      ∃ x : Set.Ioi (0 : ℝ), (x : ℝ) * (f x : ℝ) = (y : ℝ))
    {M : ℝ} (hM : ∀ z : Set.Ioi (0 : ℝ), (f z : ℝ) ≤ M) :
    ∀ z : Set.Ioi (0 : ℝ), (f z : ℝ) ≤ 1 := by
  have hiter := putnam_2022_b6_iterated_bound hEq hsurj hM
  intro z
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro a ha
  have hpow_tendsto :
      Filter.Tendsto (fun n : ℕ => (M - 1) * (1 / 2 : ℝ) ^ n)
        Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)))
  have htail :
      ∀ᶠ n : ℕ in Filter.atTop,
        (M - 1) * (1 / 2 : ℝ) ^ n < a - 1 :=
    (tendsto_order.1 hpow_tendsto).2 (a - 1) (by linarith)
  rcases htail.exists with ⟨n, hn⟩
  have hz := hiter n z
  have hpow_eq : (M - 1) / (2 : ℝ) ^ n = (M - 1) * (1 / 2 : ℝ) ^ n := by
    rw [div_eq_mul_inv, one_div, inv_pow]
  rw [hpow_eq] at hz
  linarith

private lemma putnam_2022_b6_constant_one_of_ge_one
    {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Continuous f)
    (hEq : ∀ x y : Set.Ioi (0 : ℝ),
      (f ⟨(x : ℝ) * (f y : ℝ), by
        simpa [Set.mem_Ioi] using mul_pos x.property (f y).property⟩ : ℝ) +
          (f ⟨(y : ℝ) * (f x : ℝ), by
            simpa [Set.mem_Ioi] using mul_pos y.property (f x).property⟩ : ℝ) =
        1 + (f ⟨(x : ℝ) + (y : ℝ), by
          simpa [Set.mem_Ioi] using add_pos x.property y.property⟩ : ℝ))
    (hge : ∀ x : Set.Ioi (0 : ℝ), 1 ≤ (f x : ℝ)) :
    ∀ x : Set.Ioi (0 : ℝ), (f x : ℝ) = 1 := by
  by_cases hgt : ∃ y : Set.Ioi (0 : ℝ), 1 < (f y : ℝ)
  · rcases hgt with ⟨y, hy⟩
    have hbound := putnam_2022_b6_global_bound_of_exists_gt_one hf hEq hge y hy
    have hsurj := putnam_2022_b6_surj_mul_self_of_global_bound hf hge hbound
    rcases hbound with ⟨M, hM⟩
    have hle_one := putnam_2022_b6_le_one_of_global_bound hEq hsurj hM
    have hy_le : (f y : ℝ) ≤ 1 := hle_one y
    linarith
  · intro x
    have hx_le : (f x : ℝ) ≤ 1 := le_of_not_gt (by
      intro hx
      exact hgt ⟨x, hx⟩)
    exact le_antisymm hx_le (hge x)

-- Note: uses (ℝ → ℝ) instead of (Rpos → Rpos) to check the equality property
abbrev putnam_2022_b6_solution : Set (Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) :=
  {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) |
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ x : Set.Ioi (0 : ℝ), (f x : ℝ) = 1 / (1 + c * (x : ℝ))}
-- {f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) | ∃ c : ℝ, c ≥ 0 ∧ ∀ x : Set.Ioi (0 : ℝ), f x = 1 / (1 + c * x)}
/--
Find all continuous functions $f:\mathbb{R}^+ \to \mathbb{R}^+$ such that $f(xf(y))+f(yf(x))=1+f(x+y)$ for all $x,y>0$.
-/
theorem putnam_2022_b6
  (f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ))
  (hf : Continuous f) :
  (∃ fr : ℝ → ℝ, (∀ x : Set.Ioi (0 : ℝ), fr x = f x) ∧ (∀ x y : Set.Ioi (0 : ℝ), fr (x * fr y) + fr (y * fr x) = 1 + fr (x + y)))
  ↔ f ∈ putnam_2022_b6_solution :=
by
  constructor
  · intro h
    rcases h with ⟨fr, hfr, heq⟩
    have hEq := putnam_2022_b6_equation_of_extension hfr heq
    by_cases hlt : ∃ x : Set.Ioi (0 : ℝ), (f x : ℝ) < 1
    · exact putnam_2022_b6_solution_of_exists_lt_one hf hEq hlt
    · have hge : ∀ x : Set.Ioi (0 : ℝ), 1 ≤ (f x : ℝ) := by
        intro x
        exact le_of_not_gt (by
          intro hx
          exact hlt ⟨x, hx⟩)
      exact putnam_2022_b6_solution_of_constant_one (by
        exact putnam_2022_b6_constant_one_of_ge_one hf hEq hge)
  · intro h
    rcases h with ⟨c, hc, hformula⟩
    exact putnam_2022_b6_explicit_property hc hformula
