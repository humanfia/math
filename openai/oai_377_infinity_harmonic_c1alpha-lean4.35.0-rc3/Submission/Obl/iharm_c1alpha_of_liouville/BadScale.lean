import Mathlib

namespace Submission.Obl.iharm_c1alpha_of_liouville

/-- The approximate running maximum used in Lemma 3.4. No continuity of the
modulus is required. Failure of a power bound forces the selected scale below
any prescribed positive cutoff. -/
theorem exists_running_maximum {b : ℝ → ℝ} {γ S δ : ℝ}
    (hγ : 0 < γ) (_hS : 0 < S) (hδ : 0 < δ) (_hδS : δ ≤ S)
    (hb : ∀ s, 0 < s → s ≤ S → b s ≤ 1)
    (hunbdd : ∀ C : ℝ, ∃ s : ℝ, 0 < s ∧ s ≤ S ∧ C * s ^ γ < b s) :
    ∃ s : ℝ, 0 < s ∧ s < δ ∧ s ≤ S ∧ 0 < b s ∧
      ∀ t : ℝ, s ≤ t → t ≤ S → b t / t ^ γ ≤ 2 * (b s / s ^ γ) := by
  let A := max (1 / δ ^ γ) 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨h, hh, hhS, hbh⟩ := hunbdd (2 * A)
  have hhpow : 0 < h ^ γ := Real.rpow_pos_of_pos hh _
  have hhratio : 2 * A < b h / h ^ γ := (lt_div_iff₀ hhpow).2 hbh
  let V : Set ℝ := {v | ∃ t : ℝ, h ≤ t ∧ t ≤ S ∧ v = b t / t ^ γ}
  have hmem : b h / h ^ γ ∈ V := ⟨h, le_rfl, hhS, rfl⟩
  have hne : V.Nonempty := ⟨_, hmem⟩
  have hbound : BddAbove V := by
    refine ⟨1 / h ^ γ, ?_⟩
    rintro v ⟨t, hht, htS, rfl⟩
    have ht : 0 < t := hh.trans_le hht
    have htpow : 0 < t ^ γ := Real.rpow_pos_of_pos ht _
    have hp : h ^ γ ≤ t ^ γ := Real.rpow_le_rpow hh.le hht hγ.le
    calc
      b t / t ^ γ ≤ 1 / t ^ γ := div_le_div_of_nonneg_right (hb t ht htS) htpow.le
      _ ≤ 1 / h ^ γ := one_div_le_one_div_of_le hhpow hp
  have hsup : 2 * A < sSup V := hhratio.trans_le (le_csSup hbound hmem)
  have hhalf : sSup V / 2 < sSup V := by linarith
  obtain ⟨v, hv, hvlarge⟩ := exists_lt_of_lt_csSup hne hhalf
  obtain ⟨s, hhs, hsS, rfl⟩ := hv
  have hs : 0 < s := hh.trans_le hhs
  have hspow : 0 < s ^ γ := Real.rpow_pos_of_pos hs _
  have hratioA : A < b s / s ^ γ := by linarith
  have hbs : 0 < b s := by
    have hratio : 0 < b s / s ^ γ := hA.trans hratioA
    exact (div_pos_iff_of_pos_right hspow).mp hratio
  have hsδ : s < δ := by
    by_contra! hδs
    have hp : δ ^ γ ≤ s ^ γ := Real.rpow_le_rpow hδ.le hδs hγ.le
    have hδpow : 0 < δ ^ γ := Real.rpow_pos_of_pos hδ _
    have hle : b s / s ^ γ ≤ A := by
      calc
        b s / s ^ γ ≤ 1 / s ^ γ := div_le_div_of_nonneg_right (hb s hs hsS) hspow.le
        _ ≤ 1 / δ ^ γ := one_div_le_one_div_of_le hδpow hp
        _ ≤ A := le_max_left _ _
    linarith
  refine ⟨s, hs, hsδ, hsS, hbs, ?_⟩
  intro t hst htS
  have htmem : b t / t ^ γ ∈ V := ⟨t, hhs.trans hst, htS, rfl⟩
  have hle := le_csSup hbound htmem
  linarith

open Filter
open scoped Topology

/-- Select running maxima at scales tending to zero while the tested
exponents also tend to zero. This is the scalar selection in Lemma 3.4. -/
theorem exists_running_maximum_sequence {b : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hb : ∀ s, 0 < s → s ≤ S → b s ≤ 1)
    (hunbdd : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ C : ℝ,
      ∃ s : ℝ, 0 < s ∧ s ≤ S ∧ C * s ^ γ < b s) :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n ∧ s n ≤ S ∧ 0 < b (s n)) ∧
      Tendsto s atTop (𝓝 0) ∧
      ∀ n : ℕ, ∀ t : ℝ, s n ≤ t → t ≤ S →
        b t / t ^ (1 / ((n : ℝ) + 1)) ≤
          2 * (b (s n) / (s n) ^ (1 / ((n : ℝ) + 1))) := by
  classical
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := by intro n; positivity
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := by
    intro n
    apply (div_le_one (by positivity)).2
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hδ : ∀ n : ℕ, 0 < min S (1 / ((n : ℝ) + 1)) := by intro n; positivity
  choose s hs using fun n : ℕ => exists_running_maximum (hpos n) hS (hδ n)
    (min_le_left _ _) hb (hunbdd _ (hpos n) (hle n))
  refine ⟨s, fun n => ⟨(hs n).1, (hs n).2.2.1, (hs n).2.2.2.1⟩, ?_, ?_⟩
  · apply squeeze_zero (fun n => (hs n).1.le)
      (fun n => (hs n).2.1.le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    exact (hs n).2.2.2.2

/-- The running-maximum ratio becomes a scale-invariant bound at a fixed
multiplicative enlargement. -/
theorem running_maximum_mul_bound {b : ℝ → ℝ} {γ s S T : ℝ}
    (hs : 0 < s) (hT : 1 ≤ T) (hTS : T * s ≤ S)
    (hmax : ∀ t : ℝ, s ≤ t → t ≤ S → b t / t ^ γ ≤ 2 * (b s / s ^ γ)) :
    b (T * s) ≤ 2 * b s * T ^ γ := by
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hst : s ≤ T * s := by nlinarith
  have h := hmax (T * s) hst hTS
  have hp : 0 < (T * s) ^ γ := Real.rpow_pos_of_pos (mul_pos hTpos hs) _
  calc
    b (T * s) ≤ (2 * (b s / s ^ γ)) * (T * s) ^ γ := (div_le_iff₀ hp).mp h
    _ = 2 * b s * T ^ γ := by
      rw [Real.mul_rpow hTpos.le hs.le]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hs γ)]

/-- The enlargement factor `32` in Lemma 3.4 is uniform over every fixed
multiple of a selected scale. Only the eventual threshold depends on `T`. -/
theorem eventually_enlarged_modulus_lt {b : ℝ → ℝ} {s γ l : ℕ → ℝ} {S T : ℝ}
    (hS : 0 < S) (hT : 1 ≤ T) (hs : ∀ n, 0 < s n) (hbs : ∀ n, 0 ≤ b (s n))
    (hslim : Tendsto s atTop (𝓝 0)) (hγlim : Tendsto γ atTop (𝓝 0))
    (hl : ∀ n, b (s n) / 4 < l n)
    (hmax : ∀ n : ℕ, ∀ t : ℝ, s n ≤ t → t ≤ S →
      b t / t ^ (γ n) ≤ 2 * (b (s n) / (s n) ^ (γ n))) :
    ∀ᶠ n in atTop, b (T * s n) < 32 * l n := by
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hpowlim : Tendsto (fun n => T ^ (γ n)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := T)).rpow hγlim (Or.inl hTpos.ne')
  have hTslim : Tendsto (fun n => T * s n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := T)).mul hslim
  filter_upwards [hpowlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 4)),
    hTslim.eventually (gt_mem_nhds hS)] with n hpow hTs
  have hb := running_maximum_mul_bound (hs n) hT hTs.le (hmax n)
  have hmul : 2 * b (s n) * T ^ (γ n) ≤ 8 * b (s n) := by
    have hnonneg : 0 ≤ 2 * b (s n) := mul_nonneg (by norm_num) (hbs n)
    calc
      2 * b (s n) * T ^ (γ n) ≤ (2 * b (s n)) * 4 :=
        mul_le_mul_of_nonneg_left hpow.le hnonneg
      _ = 8 * b (s n) := by ring
  have hlast : 8 * b (s n) < 32 * l n := by linarith only [hl n]
  exact (hb.trans hmul).trans_lt hlast

/-- Uniform qualitative flatness forces every sequence of bad parameters at
vanishing relative scales to tend to zero. This is the use of (3.5) in L3.4. -/
theorem bad_parameters_tendsto_zero {I E : Type*} {G : Set E} {D : E → ℝ}
    {good : I → E → ℝ → ℝ → Prop}
    (hD : ∀ z ∈ G, 0 ≤ D z)
    (hflat : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 0 < s₀ ∧
      ∀ (i : I) (z : E), z ∈ G → ∀ r : ℝ, 0 < r → r ≤ s₀ * D z →
        ∀ l : ℝ, δ < l → l < 1 → good i z r l)
    {i : ℕ → I} {z : ℕ → E} {r s l : ℕ → ℝ}
    (hz : ∀ n, z n ∈ G) (hr : ∀ n, 0 < r n)
    (hrs : ∀ n, r n ≤ s n * D (z n))
    (hslim : Tendsto s atTop (𝓝 0)) (hl : ∀ n, 0 < l n ∧ l n < 1)
    (hbad : ∀ n, ¬good (i n) (z n) (r n) (l n)) :
    Tendsto l atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => ha.trans (hl n).1)
  · intro b hb
    obtain ⟨s₀, hs₀, hgood⟩ := hflat (b / 2) (by positivity)
    filter_upwards [hslim.eventually (gt_mem_nhds hs₀)] with n hn
    have hrdom : r n ≤ s₀ * D (z n) :=
      (hrs n).trans (mul_le_mul_of_nonneg_right hn.le (hD (z n) (hz n)))
    have hle : l n ≤ b / 2 := by
      by_contra! hlarge
      exact hbad n (hgood (i n) (z n) (hz n) (r n) (hr n) hrdom (l n) hlarge (hl n).2)
    linarith only [hle, hb]

/-- Nearby centers keep at least half their original distance from the
boundary, and nearby radii have relative size at most `2*M*s`. -/
theorem nearby_center_relative_radius {E : Type*} [NormedAddCommGroup E]
    {z z₀ : E} {R M s r₀ : ℝ} (hz₀ : ‖z₀‖ < R) (hM : 0 ≤ M) (hs : 0 ≤ s)
    (hr₀ : r₀ ≤ s * (R - ‖z₀‖)) (hsmall : M * s ≤ 1 / 2)
    (hz : ‖z - z₀‖ ≤ M * r₀) :
    ‖z‖ < R ∧ (R - ‖z₀‖) / 2 ≤ R - ‖z‖ ∧
      ∀ r : ℝ, r ≤ M * r₀ → r / (R - ‖z‖) ≤ 2 * M * s := by
  have hD₀ : 0 < R - ‖z₀‖ := sub_pos.mpr hz₀
  have hnorm : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
    calc
      ‖z‖ = ‖z₀ + (z - z₀)‖ := by congr 1; abel
      _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
  have hMr : M * r₀ ≤ (M * s) * (R - ‖z₀‖) := by
    have h := mul_le_mul_of_nonneg_left hr₀ hM
    simpa only [mul_assoc] using h
  have hhalf : (M * s) * (R - ‖z₀‖) ≤ (R - ‖z₀‖) / 2 := by
    have h := mul_le_mul_of_nonneg_right hsmall hD₀.le
    linarith only [h]
  have hD : (R - ‖z₀‖) / 2 ≤ R - ‖z‖ := by linarith only [hnorm, hz, hMr, hhalf]
  have hDpos : 0 < R - ‖z‖ := by linarith only [hD, hD₀]
  refine ⟨by linarith only [hDpos], hD, ?_⟩
  intro r hr
  apply (div_le_iff₀ hDpos).2
  have hmul := mul_le_mul_of_nonneg_left (show R - ‖z₀‖ ≤ 2 * (R - ‖z‖) by linarith only [hD])
    (mul_nonneg hM hs)
  nlinarith only [hr, hMr, hmul]

end Submission.Obl.iharm_c1alpha_of_liouville



namespace Submission.Obl.iharm_c1alpha_of_liouville

open Filter
open scoped Topology

variable {I E : Type*}

/-- Bad parameters realized at relative radius at most `s`. Taking one
supremum avoids introducing a separate per-center modulus. -/
def badParameterSet (good : I → E → ℝ → ℝ → Prop) (G : Set E) (D : E → ℝ)
    (s : ℝ) : Set ℝ :=
  {l | 0 < l ∧ l < 1 ∧ ∃ (i : I) (z : E) (r : ℝ),
    z ∈ G ∧ 0 < r ∧ r ≤ s * D z ∧ ¬good i z r l}

noncomputable def badModulus (good : I → E → ℝ → ℝ → Prop) (G : Set E)
    (D : E → ℝ) (s : ℝ) : ℝ := sSup (badParameterSet good G D s)

theorem badParameterSet_bddAbove (good : I → E → ℝ → ℝ → Prop) (G : Set E)
    (D : E → ℝ) (s : ℝ) : BddAbove (badParameterSet good G D s) :=
  ⟨1, fun _ hl => hl.2.1.le⟩

theorem le_badModulus {good : I → E → ℝ → ℝ → Prop} {G : Set E} {D : E → ℝ}
    {s l : ℝ} (hl : l ∈ badParameterSet good G D s) : l ≤ badModulus good G D s :=
  le_csSup (badParameterSet_bddAbove good G D s) hl

theorem badModulus_nonneg (good : I → E → ℝ → ℝ → Prop) (G : Set E)
    (D : E → ℝ) (s : ℝ) : 0 ≤ badModulus good G D s := by
  classical
  by_cases hne : (badParameterSet good G D s).Nonempty
  · obtain ⟨l, hl⟩ := hne
    exact hl.1.le.trans (le_badModulus hl)
  · simp [badModulus, Set.not_nonempty_iff_eq_empty.mp hne]

theorem badModulus_le {good : I → E → ℝ → ℝ → Prop} {G : Set E} {D : E → ℝ}
    {s a : ℝ} (ha : 0 ≤ a) (hbound : ∀ l ∈ badParameterSet good G D s, l ≤ a) :
    badModulus good G D s ≤ a := by
  classical
  by_cases hne : (badParameterSet good G D s).Nonempty
  · exact csSup_le hne hbound
  · simp [badModulus, Set.not_nonempty_iff_eq_empty.mp hne, ha]

theorem badModulus_le_one (good : I → E → ℝ → ℝ → Prop) (G : Set E)
    (D : E → ℝ) (s : ℝ) : badModulus good G D s ≤ 1 :=
  badModulus_le zero_le_one (fun _ hl => hl.2.1.le)

theorem good_of_badModulus_lt {good : I → E → ℝ → ℝ → Prop} {G : Set E} {D : E → ℝ}
    {i : I} {z : E} {s r l : ℝ} (hz : z ∈ G) (hr : 0 < r) (hrs : r ≤ s * D z)
    (hl : 0 < l) (hl1 : l < 1) (hmod : badModulus good G D s < l) : good i z r l := by
  by_contra hbad
  have hle := le_badModulus (good := good) (G := G) (D := D)
    (s := s) ⟨hl, hl1, i, z, r, hz, hr, hrs, hbad⟩
  exact (not_le_of_gt hmod) hle

theorem exists_bad_parameter_of_badModulus_pos {good : I → E → ℝ → ℝ → Prop}
    {G : Set E} {D : E → ℝ} {s : ℝ} (hpos : 0 < badModulus good G D s) :
    ∃ l ∈ badParameterSet good G D s, badModulus good G D s / 4 < l := by
  classical
  have hne : (badParameterSet good G D s).Nonempty := by
    by_contra h
    simp [badModulus, Set.not_nonempty_iff_eq_empty.mp h] at hpos
  apply exists_lt_of_lt_csSup hne
  change badModulus good G D s / 4 < badModulus good G D s
  linarith only [hpos]

theorem badModulus_tendsto_zero {good : I → E → ℝ → ℝ → Prop} {G : Set E} {D : E → ℝ}
    (hD : ∀ z ∈ G, 0 ≤ D z)
    (hflat : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 0 < s₀ ∧
      ∀ (i : I) (z : E), z ∈ G → ∀ r : ℝ, 0 < r → r ≤ s₀ * D z →
        ∀ l : ℝ, δ < l → l < 1 → good i z r l) :
    Tendsto (badModulus good G D) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun s => ha.trans_le (badModulus_nonneg good G D s))
  · intro b hb
    obtain ⟨s₀, hs₀, hgood⟩ := hflat (b / 2) (by positivity)
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (gt_mem_nhds hs₀)] with s hs
    have hle : badModulus good G D s ≤ b / 2 := by
      apply badModulus_le (by positivity)
      rintro l ⟨hl, hl1, i, z, r, hz, hr, hrs, hbad⟩
      by_contra! hlarge
      have hrdom : r ≤ s₀ * D z :=
        hrs.trans (mul_le_mul_of_nonneg_right hs.le (hD z hz))
      exact hbad (hgood i z hz r hr hrdom l hlarge hl1)
    linarith only [hle, hb]

end Submission.Obl.iharm_c1alpha_of_liouville

namespace Submission.Obl.iharm_c1alpha_of_liouville

open Filter
open scoped Topology

/-- Lemma 3.4 for an arbitrary goodness predicate. Qualitative flatness and
failure of every power rate produce bad scales whose fixed neighborhoods have
the common good parameter `32*l_n`. -/
theorem select_bad_scales {I E : Type*} [NormedAddCommGroup E]
    {good : I → E → ℝ → ℝ → Prop} {R : ℝ}
    (hflat : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 0 < s₀ ∧
      ∀ (i : I) (z : E), ‖z‖ < R → ∀ r : ℝ, 0 < r → r ≤ s₀ * (R - ‖z‖) →
        ∀ l : ℝ, δ < l → l < 1 → good i z r l)
    (hfail : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ B : ℝ, 0 < B → ∀ s₀ : ℝ, 0 < s₀ →
      ∃ (i : I) (z : E) (r l : ℝ), ‖z‖ < R ∧ 0 < r ∧ r ≤ s₀ * (R - ‖z‖) ∧
        B * (r / (R - ‖z‖)) ^ γ < l ∧ l < 1 ∧ ¬good i z r l) :
    ∃ (i : ℕ → I) (z : ℕ → E) (r l s : ℕ → ℝ),
      (∀ n, 0 < s n ∧ s n ≤ 1 / 8 ∧ ‖z n‖ < R ∧ 0 < r n ∧
        r n ≤ s n * (R - ‖z n‖) ∧ 0 < l n ∧ l n < 1 ∧ ¬good (i n) (z n) (r n) (l n)) ∧
      Tendsto s atTop (𝓝 0) ∧ Tendsto l atTop (𝓝 0) ∧
      ∀ M : ℝ, 2 ≤ M → ∀ᶠ n in atTop, ∀ z' : E, ‖z' - z n‖ ≤ M * r n →
        ‖z'‖ < R ∧ ∀ r' : ℝ, 0 < r' → r' ≤ M * r n →
          r' ≤ (R - ‖z'‖) / 8 ∧ good (i n) z' r' (32 * l n) := by
  classical
  let G : Set E := {z | ‖z‖ < R}
  let D : E → ℝ := fun z => R - ‖z‖
  let b := badModulus good G D
  have hD : ∀ z ∈ G, 0 ≤ D z := fun z hz => (sub_pos.mpr hz).le
  have hb : ∀ s : ℝ, 0 < s → s ≤ 1 / 8 → b s ≤ 1 := by
    intro s _ _
    exact badModulus_le_one good G D s
  have hunbdd : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ C : ℝ,
      ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 8 ∧ C * s ^ γ < b s := by
    intro γ hγ hγ1 C
    let B := max C 1
    have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
    obtain ⟨i, z, r, l, hz, hr, hrs, hrate, hl1, hbad⟩ :=
      hfail γ hγ hγ1 B hB (1 / 8) (by norm_num)
    have hDz : 0 < D z := sub_pos.mpr hz
    let s := r / D z
    have hs : 0 < s := div_pos hr hDz
    have hsS : s ≤ 1 / 8 := (div_le_iff₀ hDz).2 hrs
    have hrdom : r ≤ s * D z := by dsimp [s]; rw [div_mul_cancel₀ _ hDz.ne']
    have hl : 0 < l := (mul_pos hB (Real.rpow_pos_of_pos hs γ)).trans hrate
    have hlmem : l ∈ badParameterSet good G D s := ⟨hl, hl1, i, z, r, hz, hr, hrdom, hbad⟩
    refine ⟨s, hs, hsS, ?_⟩
    calc
      C * s ^ γ ≤ B * s ^ γ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.le _)
      _ < l := hrate
      _ ≤ b s := le_badModulus hlmem
  obtain ⟨s, hsdata, hslim, hmax⟩ := exists_running_maximum_sequence
    (by norm_num : 0 < (1 / 8 : ℝ)) hb hunbdd
  choose l hlmem hlgap using fun n => exists_bad_parameter_of_badModulus_pos (hsdata n).2.2
  choose i z r hz hr hrs hbad using fun n => (hlmem n).2.2
  have hl : ∀ n, 0 < l n ∧ l n < 1 := fun n => ⟨(hlmem n).1, (hlmem n).2.1⟩
  have hllim : Tendsto l atTop (𝓝 0) :=
    bad_parameters_tendsto_zero hD hflat hz hr hrs hslim hl hbad
  refine ⟨i, z, r, l, s, ?_, hslim, hllim, ?_⟩
  · intro n
    exact ⟨(hsdata n).1, (hsdata n).2.1, hz n, hr n, hrs n, (hl n).1, (hl n).2, hbad n⟩
  · intro M hM
    have hMpos : 0 < M := by linarith only [hM]
    have hMs : Tendsto (fun n => M * s n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := M)).mul hslim
    have h32l : Tendsto (fun n => 32 * l n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (32 : ℝ))).mul hllim
    have hgrowth : ∀ᶠ n in atTop, b ((2 * M) * s n) < 32 * l n :=
      eventually_enlarged_modulus_lt (by norm_num) (by linarith only [hM])
        (fun n => (hsdata n).1) (fun n => (hsdata n).2.2.le) hslim
        tendsto_one_div_add_atTop_nhds_zero_nat hlgap hmax
    filter_upwards [hgrowth, h32l.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hMs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with n hbn hln hsn
    intro z' hz'
    obtain ⟨hzR, hdist, hrelative⟩ := nearby_center_relative_radius (hz n) hMpos.le
      (hsdata n).1.le (hrs n) (by linarith only [hsn]) hz'
    refine ⟨hzR, ?_⟩
    intro r' hr' hr'n
    have hDz' : 0 < R - ‖z'‖ := sub_pos.mpr hzR
    have hrel := hrelative r' hr'n
    have hrdom : r' ≤ ((2 * M) * s n) * D z' := by
      have h := (div_le_iff₀ hDz').mp hrel
      simpa only [D, mul_assoc] using h
    have hadmiss : r' ≤ (R - ‖z'‖) / 8 := by
      have ht : (2 * M) * s n ≤ 1 / 8 := by linarith only [hsn]
      have hm := mul_le_mul_of_nonneg_right ht hDz'.le
      dsimp [D] at hrdom
      linarith only [hrdom, hm]
    refine ⟨hadmiss, ?_⟩
    exact good_of_badModulus_lt hzR hr' hrdom (mul_pos (by norm_num) (hl n).1) hln hbn

end Submission.Obl.iharm_c1alpha_of_liouville
