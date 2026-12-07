import Mathlib

open Topology Filter MeasureTheory

noncomputable section

private lemma putnam_2017_a3_g_mul_ratio_pow (F G : ℝ) (hG : G ≠ 0) (n : ℕ) :
    G * (F / G) ^ (n + 1) = F ^ (n + 1) / G ^ n := by
  rw [div_pow]
  field_simp [hG]
  ring

private lemma putnam_2017_a3_pow_sub_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ (u - 1) * (u ^ n - 1) := by
  by_cases h1 : 1 ≤ u
  · exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (one_le_pow₀ h1))
  · have hu1 : u ≤ 1 := le_of_not_ge h1
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu1)
      (sub_nonpos.mpr (pow_le_one₀ hu hu1))

private lemma putnam_2017_a3_pow_sub_pos {u : ℝ} {n : ℕ}
    (hn : 0 < n) (hu1 : 1 < u) :
    0 < (u - 1) * (u ^ n - 1) := by
  exact mul_pos (sub_pos.mpr hu1) (sub_pos.mpr (one_lt_pow₀ hu1 hn.ne'))

-- Note: uses (ℝ → ℝ) instead of (Set.Icc a b → Set.Ioi (0 : ℝ))
/--
Let $a$ and $b$ be real numbers with $a< b$, and let $f$ and $g$ be continuous functions from $[a,b]$ to $(0,\infty)$ such that $\int_a^b f(x)\,dx=\int_a^b g(x)\,dx$ but $f \neq g$. For every positive integer $n$, define $I_n=\int_a^b \frac{(f(x))^{n+1}}{(g(x))^n}\,dx$. Show that $I_1,I_2,I_3,\dots$ is an increasing sequence with $\lim_{n \to \infty} I_n=\infty$.
-/
theorem putnam_2017_a3
(a b : ℝ)
(f g : ℝ → ℝ)
(I : ℕ → ℝ)
(altb : a < b)
(fgcont : ContinuousOn f (Set.Icc a b) ∧ ContinuousOn g (Set.Icc a b))
(fgimg : f '' (Set.Icc a b) ⊆ Set.Ioi 0 ∧ g '' (Set.Icc a b) ⊆ Set.Ioi 0)
(fgint : ∫ x in Set.Ioo a b, f x = ∫ x in Set.Ioo a b, g x)
(fneg : ∃ x : Set.Icc a b, f x ≠ g x)
(hI : ∀ n > 0, I n = ∫ x in Set.Ioo a b, ((f x) ^ (n + 1)) / ((g x) ^ n))
: (∀ n > 0, I (n + 1) > I n) ∧ Tendsto I atTop atTop :=
by
  classical
  let S : Set ℝ := Set.Ioo a b
  let K : Set ℝ := Set.Icc a b
  let u : ℝ → ℝ := fun x => f x / g x
  have hS_meas : MeasurableSet S := by
    simp [S]
  have hSK : S ⊆ K := by
    simpa [S, K] using (Set.Ioo_subset_Icc_self (a := a) (b := b))
  have hfcontK : ContinuousOn f K := by simpa [K] using fgcont.1
  have hgcontK : ContinuousOn g K := by simpa [K] using fgcont.2
  have hfposK : ∀ x ∈ K, 0 < f x := by
    intro x hx
    exact fgimg.1 ⟨x, by simpa [K] using hx, rfl⟩
  have hgposK : ∀ x ∈ K, 0 < g x := by
    intro x hx
    exact fgimg.2 ⟨x, by simpa [K] using hx, rfl⟩
  have hucontK : ContinuousOn u K := by
    exact hfcontK.div hgcontK (fun x hx => (hgposK x hx).ne')
  have huposK : ∀ x ∈ K, 0 < u x := by
    intro x hx
    exact div_pos (hfposK x hx) (hgposK x hx)
  have hfintS : IntegrableOn f S := by
    exact (hfcontK.integrableOn_Icc (μ := volume)).mono_set hSK
  have hgintS : IntegrableOn g S := by
    exact (hgcontK.integrableOn_Icc (μ := volume)).mono_set hSK
  have hmoment_contK :
      ∀ m : ℕ, ContinuousOn (fun x => g x * u x ^ m) K := by
    intro m
    exact hgcontK.mul (hucontK.pow m)
  have hmoment_intS :
      ∀ m : ℕ, IntegrableOn (fun x => g x * u x ^ m) S := by
    intro m
    exact ((hmoment_contK m).integrableOn_Icc (μ := volume)).mono_set hSK
  have hgu_intS : IntegrableOn (fun x => g x * u x) S := by
    simpa using hmoment_intS 1
  have hgu_eq_f : Set.EqOn (fun x => g x * u x) f S := by
    intro x hx
    have hxK : x ∈ K := hSK hx
    have hgx : g x ≠ 0 := (hgposK x hxK).ne'
    dsimp [u]
    field_simp [hgx]
  have hmean_zero : ∫ x in S, (g x * u x - g x) = 0 := by
    rw [MeasureTheory.integral_sub hgu_intS.integrable hgintS.integrable]
    have hcong : ∫ x in S, g x * u x = ∫ x in S, f x :=
      MeasureTheory.setIntegral_congr_fun hS_meas hgu_eq_f
    rw [hcong]
    simpa [S] using sub_eq_zero.mpr fgint
  have hd_intS : IntegrableOn (fun x => g x - f x) S := by
    exact (((hgcontK.sub hfcontK).integrableOn_Icc (μ := volume)).mono_set hSK)
  have h_exists_gt : ∃ x ∈ S, g x < f x := by
    by_contra hnot
    have hle : ∀ x ∈ S, f x ≤ g x := by
      intro x hx
      exact le_of_not_gt (fun hxgt => hnot ⟨x, hx, hxgt⟩)
    have hd_nonneg : 0 ≤ᵐ[volume.restrict S] fun x => g x - f x := by
      filter_upwards [ae_restrict_mem hS_meas] with x hx
      exact sub_nonneg.mpr (hle x hx)
    have hd_zero : ∫ x in S, (g x - f x) = 0 := by
      rw [MeasureTheory.integral_sub hgintS.integrable hfintS.integrable]
      simpa [S] using sub_eq_zero.mpr fgint.symm
    have hd_ae_zero : (fun x => g x - f x) =ᵐ[volume.restrict S] 0 :=
      (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae hd_nonneg hd_intS).mp hd_zero
    have hfg_ae : f =ᵐ[volume.restrict S] g := by
      filter_upwards [hd_ae_zero] with x hx
      dsimp at hx
      linarith
    have hfg_eqS : Set.EqOn f g S := by
      simpa [S] using
        (MeasureTheory.Measure.eqOn_Ioo_of_ae_eq volume (a := a) (b := b) hfg_ae
          (by simpa [S] using hfcontK.mono hSK)
          (by simpa [S] using hgcontK.mono hSK))
    have hfg_eqK : Set.EqOn f g K := by
      refine hfg_eqS.of_subset_closure hfcontK hgcontK hSK ?_
      intro x hx
      simpa [S, K, closure_Ioo altb.ne] using hx
    rcases fneg with ⟨x, hxne⟩
    exact hxne (hfg_eqK x.property)
  have hIu : ∀ n : ℕ, 0 < n → I n = ∫ x in S, g x * u x ^ (n + 1) := by
    intro n hn
    have hcong :
        ∫ x in S, g x * u x ^ (n + 1) =
          ∫ x in S, (f x) ^ (n + 1) / (g x) ^ n := by
      refine MeasureTheory.setIntegral_congr_fun hS_meas ?_
      intro x hx
      have hxK : x ∈ K := hSK hx
      have hgx : g x ≠ 0 := (hgposK x hxK).ne'
      dsimp [u]
      exact putnam_2017_a3_g_mul_ratio_pow (f x) (g x) hgx n
    rw [hI n hn]
    exact hcong.symm
  have hpos_growth :
      ∀ m : ℕ, 0 < m →
        0 < ∫ x in S, g x * ((u x - 1) * (u x ^ m - 1)) := by
    intro m hm
    let H : ℝ → ℝ := fun x => g x * ((u x - 1) * (u x ^ m - 1))
    have hH_contK : ContinuousOn H K := by
      dsimp [H]
      exact hgcontK.mul ((hucontK.sub continuousOn_const).mul ((hucontK.pow m).sub continuousOn_const))
    have hH_intS : IntegrableOn H S := by
      exact (hH_contK.integrableOn_Icc (μ := volume)).mono_set hSK
    have hH_nonneg : 0 ≤ᵐ[volume.restrict S] H := by
      filter_upwards [ae_restrict_mem hS_meas] with x hx
      have hxK : x ∈ K := hSK hx
      exact mul_nonneg (le_of_lt (hgposK x hxK))
        (putnam_2017_a3_pow_sub_nonneg (le_of_lt (huposK x hxK)) m)
    have hsupport_pos : 0 < volume (Function.support H ∩ S) := by
      rcases h_exists_gt with ⟨x0, hx0S, hx0gt⟩
      have hx0K : x0 ∈ K := hSK hx0S
      have hux0 : 1 < u x0 := by
        dsimp [u]
        exact (one_lt_div (hgposK x0 hx0K)).mpr hx0gt
      have hHx0_pos : 0 < H x0 := by
        dsimp [H]
        exact mul_pos (hgposK x0 hx0K)
          (putnam_2017_a3_pow_sub_pos hm hux0)
      have hK_nhds : K ∈ 𝓝 x0 :=
        Filter.mem_of_superset ((isOpen_Ioo).mem_nhds (by simpa [S] using hx0S)) hSK
      have hH_contAt : ContinuousAt H x0 := hH_contK.continuousAt hK_nhds
      have hsupp_nhds : Function.support H ∈ 𝓝 x0 := by
        have hopen : IsOpen {y : ℝ | y ≠ 0} := isOpen_ne
        have hpre := hH_contAt.preimage_mem_nhds (hopen.mem_nhds (ne_of_gt hHx0_pos))
        simpa [Function.support] using hpre
      have hS_nhds : S ∈ 𝓝 x0 := (isOpen_Ioo).mem_nhds (by simpa [S] using hx0S)
      exact Measure.measure_pos_of_mem_nhds volume (Filter.inter_mem hsupp_nhds hS_nhds)
    exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hH_nonneg hH_intS).2
      hsupport_pos
  constructor
  · intro n hn
    have hn1 : 0 < n + 1 := Nat.succ_pos n
    have hdiff :
        I (n + 1) - I n =
          ∫ x in S, g x * ((u x - 1) * (u x ^ (n + 1) - 1)) := by
      rw [hIu (n + 1) hn1, hIu n hn]
      have hleft_int : IntegrableOn (fun x => g x * u x ^ (n + 2)) S := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmoment_intS (n + 2)
      have hright_int : IntegrableOn (fun x => g x * u x ^ (n + 1)) S := hmoment_intS (n + 1)
      calc
        (∫ x in S, g x * u x ^ (n + 2)) - ∫ x in S, g x * u x ^ (n + 1)
            = ∫ x in S, (g x * u x ^ (n + 2) - g x * u x ^ (n + 1)) := by
                rw [← MeasureTheory.integral_sub hleft_int.integrable hright_int.integrable]
        _ = ∫ x in S,
              (g x * ((u x - 1) * (u x ^ (n + 1) - 1)) + (g x * u x - g x)) := by
                refine MeasureTheory.setIntegral_congr_fun hS_meas ?_
                intro x hx
                ring
        _ = (∫ x in S, g x * ((u x - 1) * (u x ^ (n + 1) - 1))) +
              (∫ x in S, (g x * u x - g x)) := by
                have hA : IntegrableOn
                    (fun x => g x * ((u x - 1) * (u x ^ (n + 1) - 1))) S := by
                  exact (((hgcontK.mul
                    ((hucontK.sub continuousOn_const).mul
                      ((hucontK.pow (n + 1)).sub continuousOn_const))).integrableOn_Icc
                        (μ := volume)).mono_set hSK)
                have hB : IntegrableOn (fun x => g x * u x - g x) S := by
                  simpa [pow_one, Pi.sub_def] using
                    ((((hmoment_contK 1).sub hgcontK).integrableOn_Icc
                      (μ := volume)).mono_set hSK)
                rw [MeasureTheory.integral_add hA.integrable hB.integrable]
        _ = ∫ x in S, g x * ((u x - 1) * (u x ^ (n + 1) - 1)) := by
                simp [hmean_zero]
    have hpos := hpos_growth (n + 1) (Nat.succ_pos n)
    linarith
  · rcases h_exists_gt with ⟨x0, hx0S, hx0gt⟩
    have hx0K : x0 ∈ K := hSK hx0S
    have hux0 : 1 < u x0 := by
      dsimp [u]
      exact (one_lt_div (hgposK x0 hx0K)).mpr hx0gt
    let c : ℝ := (1 + u x0) / 2
    have hc_gt_one : 1 < c := by
      dsimp [c]
      linarith
    have hc_pos : 0 < c := lt_trans zero_lt_one hc_gt_one
    have hc_lt_u : c < u x0 := by
      dsimp [c]
      linarith
    let d : ℝ := g x0 / 2
    have hd_pos : 0 < d := by
      dsimp [d]
      exact half_pos (hgposK x0 hx0K)
    have hd_lt_g : d < g x0 := by
      dsimp [d]
      linarith [hgposK x0 hx0K]
    have hK_nhds : K ∈ 𝓝 x0 :=
      Filter.mem_of_superset ((isOpen_Ioo).mem_nhds (by simpa [S] using hx0S)) hSK
    have hu_contAt : ContinuousAt u x0 := hucontK.continuousAt hK_nhds
    have hg_contAt : ContinuousAt g x0 := hgcontK.continuousAt hK_nhds
    have hcu_nhds : u ⁻¹' Set.Ici c ∈ 𝓝 x0 :=
      hu_contAt.preimage_mem_nhds (Ici_mem_nhds hc_lt_u)
    have hdg_nhds : g ⁻¹' Set.Ici d ∈ 𝓝 x0 :=
      hg_contAt.preimage_mem_nhds (Ici_mem_nhds hd_lt_g)
    have htarget_nhds : S ∩ (u ⁻¹' Set.Ici c ∩ g ⁻¹' Set.Ici d) ∈ 𝓝 x0 :=
      Filter.inter_mem ((isOpen_Ioo).mem_nhds (by simpa [S] using hx0S))
        (Filter.inter_mem hcu_nhds hdg_nhds)
    rcases mem_nhds_iff.mp htarget_nhds with ⟨V, hVsub, hVopen, hx0V⟩
    have hVS : V ⊆ S := fun x hx => (hVsub hx).1
    have hVK : V ⊆ K := fun x hx => hSK (hVS hx)
    have hVc : ∀ x ∈ V, c ≤ u x := fun x hx => (hVsub hx).2.1
    have hVd : ∀ x ∈ V, d ≤ g x := fun x hx => (hVsub hx).2.2
    have hVpos : 0 < volume V := Measure.measure_pos_of_mem_nhds volume (hVopen.mem_nhds hx0V)
    have hVlt_top : volume V < ⊤ :=
      lt_of_le_of_lt (measure_mono hVK) (isCompact_Icc.measure_lt_top (μ := volume))
    have hVreal_pos : 0 < volume.real V :=
      ENNReal.toReal_pos (ne_of_gt hVpos) hVlt_top.ne
    let C0 : ℝ := volume.real V * d * c
    have hC0_pos : 0 < C0 := by
      dsimp [C0]
      exact mul_pos (mul_pos hVreal_pos hd_pos) hc_pos
    have hlow_tendsto : Tendsto (fun n : ℕ => C0 * c ^ n) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hC0_pos
        (tendsto_pow_atTop_atTop_of_one_lt hc_gt_one)
    have hbound : (fun n : ℕ => C0 * c ^ n) ≤ᶠ[atTop] I := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hnpos : 0 < n := Nat.succ_le_iff.mp hn
      have hIun := hIu n hnpos
      have hnonnegS :
          0 ≤ᵐ[volume.restrict S] fun x => g x * u x ^ (n + 1) := by
        filter_upwards [ae_restrict_mem hS_meas] with x hx
        have hxK : x ∈ K := hSK hx
        exact mul_nonneg (le_of_lt (hgposK x hxK))
          (pow_nonneg (le_of_lt (huposK x hxK)) (n + 1))
      have hconst_intV : IntegrableOn (fun _ : ℝ => d * c ^ (n + 1)) V :=
        MeasureTheory.integrableOn_const (μ := volume) hVlt_top.ne
      have hmoment_intV : IntegrableOn (fun x => g x * u x ^ (n + 1)) V :=
        (hmoment_intS (n + 1)).mono_set hVS
      have hconst_le_V :
          volume.real V * (d * c ^ (n + 1)) ≤
            ∫ x in V, g x * u x ^ (n + 1) := by
        calc
          volume.real V * (d * c ^ (n + 1))
              = ∫ _x in V, d * c ^ (n + 1) := by
                  rw [MeasureTheory.setIntegral_const]
                  simp [smul_eq_mul, mul_comm, mul_assoc]
          _ ≤ ∫ x in V, g x * u x ^ (n + 1) := by
                  refine MeasureTheory.setIntegral_mono_on hconst_intV hmoment_intV
                    hVopen.measurableSet ?_
                  intro x hx
                  have hcpow : c ^ (n + 1) ≤ u x ^ (n + 1) :=
                    pow_le_pow_left₀ (le_of_lt hc_pos) (hVc x hx) (n + 1)
                  exact mul_le_mul (hVd x hx) hcpow (pow_nonneg (le_of_lt hc_pos) (n + 1))
                    (le_trans (le_of_lt hd_pos) (hVd x hx))
      have hV_le_S :
          ∫ x in V, g x * u x ^ (n + 1) ≤ ∫ x in S, g x * u x ^ (n + 1) :=
        MeasureTheory.setIntegral_mono_set (hmoment_intS (n + 1)) hnonnegS
          (Filter.Eventually.of_forall hVS)
      calc
        C0 * c ^ n = volume.real V * (d * c ^ (n + 1)) := by
          dsimp [C0]
          rw [pow_succ]
          ring
        _ ≤ ∫ x in V, g x * u x ^ (n + 1) := hconst_le_V
        _ ≤ ∫ x in S, g x * u x ^ (n + 1) := hV_le_S
        _ = I n := hIun.symm
    exact Filter.tendsto_atTop_mono' atTop hbound hlow_tendsto
