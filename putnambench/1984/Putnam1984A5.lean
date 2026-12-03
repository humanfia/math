import Mathlib

open Topology Filter Nat MeasureTheory intervalIntegral Set
open scoped BigOperators

private lemma setIntegral_region_between_cc
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) {s : Set α}
    (hs : MeasurableSet s) {H : α × ℝ → ℝ}
    (hH : IntegrableOn H {p : α × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)}
      (μ.prod volume)) :
    ∫ p in {p : α × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)}, H p
        ∂(μ.prod volume) =
      ∫ x in s, ∫ y in Icc (f x) (g x), H (x, y) ∂volume ∂μ := by
  let A : Set (α × ℝ) := {p : α × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)}
  have hA : MeasurableSet A := by
    simpa [A] using measurableSet_region_between_cc hf hg hs
  rw [← MeasureTheory.integral_indicator hA]
  have hInt : Integrable (indicator A H) (μ.prod volume) := by
    simpa [A] using hH.integrable_indicator hA
  rw [integral_prod (f := fun p : α × ℝ => indicator A H p) hInt]
  rw [← MeasureTheory.integral_indicator hs]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    rw [← MeasureTheory.integral_indicator
      (measurableSet_Icc : MeasurableSet (Icc (f x) (g x)))]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with y
    by_cases hle1 : f x ≤ y
    · by_cases hle2 : y ≤ g x
      · simp [A, hx, hle1, hle2, Set.mem_Icc]
      · simp [A, hx, hle1, hle2, Set.mem_Icc]
    · simp [A, hx, hle1, Set.mem_Icc]
  · rw [indicator_of_notMem hx]
    have hzero : (fun y : ℝ => indicator A H (x, y)) = fun _ => (0 : ℝ) := by
      funext y
      simp [A, hx]
    simp [hzero]

private lemma beta_8_4_interval (A : ℝ) :
    ∫ z in (0 : ℝ)..A, z ^ 8 * (A - z) ^ 4 =
      A ^ 13 * (((Nat.factorial 8) * (Nat.factorial 4) : ℝ) / Nat.factorial 13) := by
  have hpoly : (fun z : ℝ => z ^ 8 * (A - z) ^ 4) =
      fun z : ℝ => ∑ k ∈ Finset.range 5,
        (((Nat.choose 4 k : ℝ) * (-1 : ℝ) ^ k * A ^ (4 - k)) * z ^ (8 + k)) := by
    funext z
    norm_num [Nat.choose, Finset.sum_range_succ]
    ring_nf
  rw [hpoly]
  rw [intervalIntegral.integral_finset_sum]
  · simp [intervalIntegral.integral_const_mul, integral_pow]
    norm_num [Nat.choose, Finset.sum_range_succ]
    ring_nf
  · intro k hk
    apply Continuous.intervalIntegrable
    fun_prop

private lemma beta_8_4_set (A : ℝ) (hA : 0 ≤ A) :
    ∫ z in Icc (0 : ℝ) A, z ^ 8 * (A - z) ^ 4 =
      A ^ 13 * (((Nat.factorial 8) * (Nat.factorial 4) : ℝ) / Nat.factorial 13) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hA]
  exact beta_8_4_interval A

private lemma beta_9_13_interval (A : ℝ) :
    ∫ y in (0 : ℝ)..A, y ^ 9 * (A - y) ^ 13 =
      A ^ 23 * (((Nat.factorial 9) * (Nat.factorial 13) : ℝ) / Nat.factorial 23) := by
  have hpoly : (fun y : ℝ => y ^ 9 * (A - y) ^ 13) =
      fun y : ℝ => ∑ k ∈ Finset.range 14,
        (((Nat.choose 13 k : ℝ) * (-1 : ℝ) ^ k * A ^ (13 - k)) * y ^ (9 + k)) := by
    funext y
    norm_num [Nat.choose, Finset.sum_range_succ]
    ring_nf
  rw [hpoly]
  rw [intervalIntegral.integral_finset_sum]
  · simp [intervalIntegral.integral_const_mul, integral_pow]
    norm_num [Nat.choose, Finset.sum_range_succ]
    ring_nf
  · intro k hk
    apply Continuous.intervalIntegrable
    fun_prop

private lemma beta_9_13_set (A : ℝ) (hA : 0 ≤ A) :
    ∫ y in Icc (0 : ℝ) A, y ^ 9 * (A - y) ^ 13 =
      A ^ 23 * (((Nat.factorial 9) * (Nat.factorial 13) : ℝ) / Nat.factorial 23) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hA]
  exact beta_9_13_interval A

private lemma beta_1_23_interval :
    ∫ x in (0 : ℝ)..(1 : ℝ), x ^ 1 * (1 - x) ^ 23 =
      (1 : ℝ) ^ 25 *
        (((Nat.factorial 1) * (Nat.factorial 23) : ℝ) / Nat.factorial 25) := by
  have hpoly : (fun x : ℝ => x ^ 1 * (1 - x) ^ 23) =
      fun x : ℝ => ∑ k ∈ Finset.range 24,
        (((Nat.choose 23 k : ℝ) * (-1 : ℝ) ^ k * (1 : ℝ) ^ (23 - k)) *
          x ^ (1 + k)) := by
    funext x
    norm_num [Nat.choose, Finset.sum_range_succ]
    ring_nf
  rw [hpoly]
  rw [intervalIntegral.integral_finset_sum]
  · simp [intervalIntegral.integral_const_mul, integral_pow]
    norm_num [Nat.choose, Finset.sum_range_succ]
  · intro k hk
    apply Continuous.intervalIntegrable
    fun_prop

private lemma beta_1_23_set :
    ∫ x in Icc (0 : ℝ) 1, x ^ 1 * (1 - x) ^ 23 =
      ((Nat.factorial 1) * (Nat.factorial 23) : ℝ) / Nat.factorial 25 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simpa using beta_1_23_interval

private def Sxy : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) (1 - q.1)}

private def Sxyz : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1 ∈ Sxy ∧ p.2 ∈ Icc (0 : ℝ) (1 - p.1.1 - p.1.2)}

private def Fxyz (p : (ℝ × ℝ) × ℝ) : ℝ :=
  p.1.1 ^ 1 * p.1.2 ^ 9 * p.2 ^ 8 * (1 - p.1.1 - p.1.2 - p.2) ^ 4

private lemma Sxy_measurable : MeasurableSet Sxy := by
  simpa [Sxy] using measurableSet_region_between_cc (f := fun _ : ℝ => (0 : ℝ))
    (g := fun x : ℝ => 1 - x) (s := Icc (0 : ℝ) 1)
    measurable_const (by fun_prop : Measurable fun x : ℝ => 1 - x) measurableSet_Icc

private lemma Sxy_subset_box : Sxy ⊆ Icc ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) := by
  intro q hq
  rcases hq with ⟨hx, hy⟩
  constructor
  · constructor
    · exact hx.1
    · exact hy.1
  · constructor
    · exact hx.2
    · have hx_nonneg : 0 ≤ q.1 := hx.1
      have hy_le : q.2 ≤ 1 - q.1 := hy.2
      linarith

private lemma Sxyz_measurable : MeasurableSet Sxyz := by
  simpa [Sxyz] using measurableSet_region_between_cc
    (f := fun _ : ℝ × ℝ => (0 : ℝ))
    (g := fun q : ℝ × ℝ => 1 - q.1 - q.2) (s := Sxy)
    measurable_const (by fun_prop : Measurable fun q : ℝ × ℝ => 1 - q.1 - q.2)
    Sxy_measurable

private lemma Sxyz_subset_box :
    Sxyz ⊆ Icc (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((1 : ℝ), (1 : ℝ)), (1 : ℝ)) := by
  intro p hp
  rcases hp with ⟨hxy, hz⟩
  rcases hxy with ⟨hx, hy⟩
  constructor
  · constructor
    · constructor
      · exact hx.1
      · exact hy.1
    · exact hz.1
  · constructor
    · constructor
      · exact hx.2
      · have hy_le : p.1.2 ≤ 1 - p.1.1 := hy.2
        have hx_nonneg : 0 ≤ p.1.1 := hx.1
        linarith
    · have hx_nonneg : 0 ≤ p.1.1 := hx.1
      have hy_nonneg : 0 ≤ p.1.2 := hy.1
      have hz_le : p.2 ≤ 1 - p.1.1 - p.1.2 := hz.2
      linarith

private lemma Fxyz_integrable_on_Sxyz : IntegrableOn Fxyz Sxyz := by
  have hbox : IntegrableOn Fxyz
      (Icc (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) (((1 : ℝ), (1 : ℝ)), (1 : ℝ))) := by
    exact ContinuousOn.integrableOn_compact isCompact_Icc
      (Continuous.continuousOn (by unfold Fxyz; fun_prop : Continuous Fxyz))
  exact hbox.mono_set Sxyz_subset_box

private lemma product_simplex_integral :
    ∫ p in Sxyz, Fxyz p =
      ((Nat.factorial 1) * (Nat.factorial 9) * (Nat.factorial 8) *
          (Nat.factorial 4) : ℝ) / Nat.factorial 25 := by
  have hstep1 := setIntegral_region_between_cc
      (α := ℝ × ℝ) (μ := volume.prod volume)
      (f := fun _ : ℝ × ℝ => (0 : ℝ))
      (g := fun q : ℝ × ℝ => 1 - q.1 - q.2)
      (s := Sxy)
      (H := Fxyz)
      measurable_const (by fun_prop : Measurable fun q : ℝ × ℝ => 1 - q.1 - q.2)
      Sxy_measurable Fxyz_integrable_on_Sxyz
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.volume_eq_prod]
  change ∫ p in
      {p : (ℝ × ℝ) × ℝ | p.1 ∈ Sxy ∧ p.2 ∈ Icc (0 : ℝ) (1 - p.1.1 - p.1.2)},
        Fxyz p ∂((volume.prod volume).prod volume) = _
  rw [hstep1]
  have hinner : ∀ q ∈ Sxy,
      ∫ z in Icc (0 : ℝ) (1 - q.1 - q.2), Fxyz (q, z) =
        q.1 ^ 1 * q.2 ^ 9 * (1 - q.1 - q.2) ^ 13 *
          (((Nat.factorial 8) * (Nat.factorial 4) : ℝ) / Nat.factorial 13) := by
    intro q hq
    have hA : 0 ≤ 1 - q.1 - q.2 := by
      rcases hq with ⟨_, hy⟩
      linarith [hy.2]
    calc
      ∫ z in Icc (0 : ℝ) (1 - q.1 - q.2), Fxyz (q, z)
          = q.1 ^ 1 * q.2 ^ 9 *
              ∫ z in Icc (0 : ℝ) (1 - q.1 - q.2),
                z ^ 8 * ((1 - q.1 - q.2) - z) ^ 4 := by
            simp [Fxyz]
            rw [← MeasureTheory.integral_const_mul]
            congr 1
            funext z
            ring
      _ = q.1 ^ 1 * q.2 ^ 9 *
          ((1 - q.1 - q.2) ^ 13 *
            (((Nat.factorial 8) * (Nat.factorial 4) : ℝ) / Nat.factorial 13)) := by
            rw [beta_8_4_set (1 - q.1 - q.2) hA]
      _ = q.1 ^ 1 * q.2 ^ 9 * (1 - q.1 - q.2) ^ 13 *
          (((Nat.factorial 8) * (Nat.factorial 4) : ℝ) / Nat.factorial 13) := by
            ring
  let C84 : ℝ := ((Nat.factorial 8) * (Nat.factorial 4) : ℝ) / Nat.factorial 13
  let C913 : ℝ := ((Nat.factorial 9) * (Nat.factorial 13) : ℝ) / Nat.factorial 23
  have hreduce_z :
      ∫ q in Sxy, ∫ z in Icc (0 : ℝ) (1 - q.1 - q.2), Fxyz (q, z)
          ∂volume ∂(volume.prod volume) =
        ∫ q in Sxy, q.1 ^ 1 * q.2 ^ 9 * (1 - q.1 - q.2) ^ 13 * C84
          ∂(volume.prod volume) := by
    apply MeasureTheory.setIntegral_congr_fun Sxy_measurable
    intro q hq
    simpa [C84] using hinner q hq
  rw [hreduce_z]
  have hGint :
      IntegrableOn
        (fun q : ℝ × ℝ => q.1 ^ 1 * q.2 ^ 9 * (1 - q.1 - q.2) ^ 13 * C84)
        Sxy := by
    have hbox :
        IntegrableOn
          (fun q : ℝ × ℝ => q.1 ^ 1 * q.2 ^ 9 * (1 - q.1 - q.2) ^ 13 * C84)
          (Icc ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ))) := by
      exact ContinuousOn.integrableOn_compact isCompact_Icc
        (Continuous.continuousOn
          (by
            fun_prop :
            Continuous
              (fun q : ℝ × ℝ =>
                q.1 ^ 1 * q.2 ^ 9 * (1 - q.1 - q.2) ^ 13 * C84)))
    exact hbox.mono_set Sxy_subset_box
  have hstep2 := setIntegral_region_between_cc
      (α := ℝ) (μ := volume)
      (f := fun _ : ℝ => (0 : ℝ))
      (g := fun x : ℝ => 1 - x)
      (s := Icc (0 : ℝ) 1)
      (H := fun q : ℝ × ℝ => q.1 ^ 1 * q.2 ^ 9 * (1 - q.1 - q.2) ^ 13 * C84)
      measurable_const (by fun_prop : Measurable fun x : ℝ => 1 - x)
      measurableSet_Icc hGint
  change ∫ q in {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧
      q.2 ∈ Icc (0 : ℝ) (1 - q.1)},
      q.1 ^ 1 * q.2 ^ 9 * (1 - q.1 - q.2) ^ 13 * C84 ∂(volume.prod volume) = _
  rw [hstep2]
  have hinner_y : ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ y in Icc (0 : ℝ) (1 - x), x ^ 1 * y ^ 9 * (1 - x - y) ^ 13 * C84 =
        x ^ 1 * (1 - x) ^ 23 * C913 * C84 := by
    intro x hx
    have hA : 0 ≤ 1 - x := by linarith [hx.2]
    calc
      ∫ y in Icc (0 : ℝ) (1 - x), x ^ 1 * y ^ 9 * (1 - x - y) ^ 13 * C84
          = x ^ 1 *
              (∫ y in Icc (0 : ℝ) (1 - x), y ^ 9 * ((1 - x) - y) ^ 13) *
                C84 := by
            rw [← MeasureTheory.integral_const_mul]
            rw [MeasureTheory.integral_mul_const]
            congr 2
            funext y
            ring
      _ = x ^ 1 * ((1 - x) ^ 23 * C913) * C84 := by
            rw [beta_9_13_set (1 - x) hA]
      _ = x ^ 1 * (1 - x) ^ 23 * C913 * C84 := by
            ring
  have hreduce_y :
      ∫ x in Icc (0 : ℝ) 1,
          ∫ y in Icc (0 : ℝ) (1 - x), x ^ 1 * y ^ 9 * (1 - x - y) ^ 13 * C84
            ∂volume =
        ∫ x in Icc (0 : ℝ) 1, x ^ 1 * (1 - x) ^ 23 * C913 * C84 := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact hinner_y x hx
  rw [hreduce_y]
  calc
    ∫ x in Icc (0 : ℝ) 1, x ^ 1 * (1 - x) ^ 23 * C913 * C84
        = (∫ x in Icc (0 : ℝ) 1, x ^ 1 * (1 - x) ^ 23) * C913 * C84 := by
          rw [MeasureTheory.integral_mul_const]
          rw [MeasureTheory.integral_mul_const]
    _ = (((Nat.factorial 1) * (Nat.factorial 23) : ℝ) / Nat.factorial 25) *
        C913 * C84 := by
          rw [beta_1_23_set]
    _ = ((Nat.factorial 1) * (Nat.factorial 9) * (Nat.factorial 8) *
          (Nat.factorial 4) : ℝ) / Nat.factorial 25 := by
          norm_num [C84, C913, Nat.factorial]

private def fin3ToProd : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)).trans
    (MeasurableEquiv.prodAssoc.symm)

private lemma fin3ToProd_apply (p : Fin 3 → ℝ) :
    fin3ToProd p = ((p 0, p 1), p 2) := by
  ext <;> simp [fin3ToProd, MeasurableEquiv.prodAssoc, MeasurableEquiv.prodCongr,
    MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.refl,
    Fin.insertNthEquiv] <;> rfl

private lemma fin3ToProd_symm_apply (q : (ℝ × ℝ) × ℝ) :
    fin3ToProd.symm q = fun i : Fin 3 => ![q.1.1, q.1.2, q.2] i := by
  apply fin3ToProd.injective
  rw [MeasurableEquiv.apply_symm_apply]
  rw [fin3ToProd_apply]
  ext <;> simp

private lemma fin3ToProd_measurePreserving : MeasurePreserving fin3ToProd := by
  have h0 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h1 :
      MeasurePreserving
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)
        (volume : Measure (ℝ × (Fin 2 → ℝ))) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have h2 :
      MeasurePreserving (MeasurableEquiv.prodAssoc.symm : ℝ × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ)
        (volume : Measure (ℝ × (ℝ × ℝ))) (volume : Measure ((ℝ × ℝ) × ℝ)) :=
    (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).symm _
  exact h2.comp (h1.comp h0)

abbrev putnam_1984_a5_solution : ℕ × ℕ × ℕ × ℕ × ℕ := (1, 9, 8, 4, 25)

/--
Let $R$ be the region consisting of all triples $(x,y,z)$ of nonnegative real numbers satisfying $x+y+z \leq 1$. Let $w=1-x-y-z$. Express the value of the triple integral $\iiint_R x^1y^9z^8w^4\,dx\,dy\,dz$ in the form $a!b!c!d!/n!$, where $a$, $b$, $c$, $d$, and $n$ are positive integers.
-/
theorem putnam_1984_a5
    (R : Set (Fin 3 → ℝ))
    (w : (Fin 3 → ℝ) → ℝ)
    (hR : R = {p | (∀ i : Fin 3, p i ≥ 0) ∧ p 0 + p 1 + p 2 ≤ 1})
    (hw : ∀ p, w p = 1 - p 0 - p 1 - p 2) :
      let (a, b, c, d, n) := putnam_1984_a5_solution;
      a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧ n > 0 ∧
      (∫ p in R, (p 0) ^ 1 * (p 1) ^ 9 * (p 2) ^ 8 * (w p) ^ 4 =
        ((a)! * (b)! * (c)! * (d)! : ℝ) / (n)!) := by
  simp
  have hpre : fin3ToProd.symm ⁻¹' R = Sxyz := by
    ext q
    rw [hR]
    simp [fin3ToProd_symm_apply, Sxyz, Sxy, Set.mem_Icc]
    constructor
    · intro h
      rcases h with ⟨hnonneg, hsum⟩
      have hx0 : 0 ≤ q.1.1 := by simpa using hnonneg 0
      have hy0 : 0 ≤ q.1.2 := by simpa using hnonneg 1
      have hz0 : 0 ≤ q.2 := by simpa using hnonneg 2
      constructor
      · constructor
        · constructor
          · exact hx0
          · linarith
        · constructor
          · exact hy0
          · linarith
      · constructor
        · exact hz0
        · linarith
    · intro h
      rcases h with ⟨⟨⟨hx0, hx1⟩, hy0, hy1⟩, hz0, hz1⟩
      constructor
      · intro i
        fin_cases i <;> simp [hx0, hy0, hz0]
      · linarith
  have hintegrand : ∀ q,
      (fin3ToProd.symm q 0) * (fin3ToProd.symm q 1) ^ 9 *
        (fin3ToProd.symm q 2) ^ 8 * (w (fin3ToProd.symm q)) ^ 4 = Fxyz q := by
    intro q
    simp [fin3ToProd_symm_apply, Fxyz, hw]
  let e : (ℝ × ℝ) × ℝ ≃ᵐ (Fin 3 → ℝ) := fin3ToProd.symm
  have he : MeasurePreserving e := fin3ToProd_measurePreserving.symm fin3ToProd
  calc
    ∫ p in R, (p 0) * (p 1) ^ 9 * (p 2) ^ 8 * (w p) ^ 4
        = ∫ q in e ⁻¹' R, (e q 0) * (e q 1) ^ 9 * (e q 2) ^ 8 * (w (e q)) ^ 4 := by
          rw [← he.map_eq]
          exact MeasureTheory.setIntegral_map_equiv e
            (fun p : Fin 3 → ℝ => (p 0) * (p 1) ^ 9 * (p 2) ^ 8 * (w p) ^ 4) R
    _ = ∫ q in Sxyz, Fxyz q := by
          rw [hpre]
          apply MeasureTheory.setIntegral_congr_fun Sxyz_measurable
          intro q hq
          exact hintegrand q
    _ = ((Nat.factorial 1) * (Nat.factorial 9) * (Nat.factorial 8) *
          (Nat.factorial 4) : ℝ) / Nat.factorial 25 := product_simplex_integral
    _ = ((Nat.factorial 9) * (Nat.factorial 8) * (Nat.factorial 4) : ℝ) /
          Nat.factorial 25 := by
          norm_num [Nat.factorial]
