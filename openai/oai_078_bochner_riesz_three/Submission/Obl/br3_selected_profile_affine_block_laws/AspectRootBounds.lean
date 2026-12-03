/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AspectRootBounds.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FixedObservations
import Submission.Obl.br3_selected_profile_affine_block_laws.RootAdapters
import Submission.Obl.br3_finite_cap_regularization

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel
open Submission.Lib.BR3RootSupremum Submission.Lib.BR3CapRoot

/-- A reweight-stable family of aperture estimates, before root
regularization. This retains a compact aspect restriction. -/
def UniformApertureEstimateOn (P : ∀ ρ t L : ℝ, ApertureData ρ t L → Prop)
    (γ β K τ : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
    ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ F : ApertureData ρ t L,
    P ρ t L F → ∀ h : ℝ, CapMassBound ρ γ L F.μ F.V F.A₀ h → F.score γ ≤ h + β * t + κ

/-- Generalize the accepted BR3RootSupremum.ApertureRegularization argument
by retaining an arbitrary reweight-stable condition. The accepted full
estimate cannot by itself retain an aspect restriction. -/
theorem uniform_aperture_root_estimate_on
    (P : ∀ ρ t L : ℝ, ApertureData ρ t L → Prop)
    (hstable : ∀ ρ t L (F : ApertureData ρ t L) (q : Fin F.n → Fin F.m → ℝ)
      (hq : ∀ i j, 0 ≤ q i j) (hprob : (∑ i, ∑ j, q i j) = 1)
      (hsupport : ∀ i j, 0 < q i j → 0 < F.p i j),
      P ρ t L F → P ρ t L (F.reweight q hq hprob hsupport))
    {γ β K τ κ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ : 0 < τ) (hτK : τ ≤ K)
    (hκ : 0 < κ) (Hcap : UniformApertureEstimateOn P γ β K τ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ F : ApertureData ρ t L,
      P ρ t L F → ∀ h : ℝ, RootBound ρ γ L F.μ F.V F.A₀ h → F.score γ ≤ h + β * t + κ := by
  classical
  obtain ⟨ρ₁, hρ₁, Hρ₁⟩ := Hcap (κ / 2) (by positivity)
  obtain ⟨ρ₂, hρ₂, Hρ₂⟩ := Submission.br3_finite_cap_regularization
    (κ / 2) (2 * K) (by positivity) (by linarith) 16 (by norm_num)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  intro ρ hρ hsmall t L hτt htL hLK F hPF h Hroot
  have hρsmall₁ : ρ < min ρ₁ 1 := hsmall.trans_le (min_le_min_right 1 (min_le_left _ _))
  have hρsmall₂ : ρ < min ρ₂ 1 := hsmall.trans_le (min_le_min_right 1 (min_le_right _ _))
  have hL : 0 ≤ L := by linarith
  let R : Finset (Fin F.n) → ℝ → Prop := CapRelation ρ γ L F.V F.A₀
  have hweight (S : Finset (Fin F.n)) (v : ℝ) (hv : R S v) : 0 ≤ v ∧ v ≤ 2 * K := by
    have hh := capRelation_weight hγ hγ1 hv
    exact ⟨hh.1, hh.2.trans (by linarith)⟩
  have hdown (S T : Finset (Fin F.n)) (v : ℝ) (hTS : T ⊆ S) (hv : R S v) : R T v :=
    capRelation_down hTS hv
  have hcover : ∃ d : Fin 16 → Finset (Fin F.n),
      (∀ j, R (d j) 0) ∧ ∀ i, ∃ j, i ∈ d j := capRelation_zero_cover hL F.V F.A₀ F.norm
  obtain ⟨k, π, q, H, hπ, hπsum, hq, hqsum, hmix, hcaps, hH, hscore⟩ :=
    Hρ₂ ρ hρ hρsmall₂ F.n F.m F.p F.μ (fun j => apertureWeight γ (F.b j) (F.a j))
      F.c h R (apertureTableScore γ ρ F.b F.a F.c) F.nonneg F.prob F.row
      hweight hdown hcover (capRelation_root_test F.μ F.V F.A₀ Hroot) (fun _ => rfl)
  have hsupport (l : Fin k) (i : Fin F.n) (j : Fin F.m) (hij : 0 < q l i j) : 0 < F.p i j := by
    have hterm : 0 < π l * q l i j := mul_pos (hπ l) hij
    have hle := single_le_sum (s := univ) (f := fun v => π v * q v i j)
      (fun v _ => mul_nonneg (hπ v).le (hq v i j)) (mem_univ l)
    rw [← hmix] at hle
    exact hterm.trans_le hle
  let G (l : Fin k) := F.reweight (q l) (hq l) (hqsum l) (hsupport l)
  have hcap (l : Fin k) : CapMassBound ρ γ L (G l).μ F.V F.A₀ (H l) := by
    intro B A r Z W hB hBA hAL hr
    exact hcaps l (univ.filter (fun i =>
      |((F.V i - Z) * r).re| ≤ ρ ^ B ∧ |((F.V i - Z) * r).im| ≤ ρ ^ A ∧
      |((F.A₀ i - W) * r).re| ≤ ρ ^ B ∧ |((F.A₀ i - W) * r).im| ≤ ρ ^ A))
      (apertureWeight γ B A)
      ⟨B, A, r, Z, W, hB, hBA, hAL, hr, rfl, fun i hi => by
        simpa only [InRectangle, and_assoc] using (mem_filter.mp hi).2⟩
  have hlocal (l : Fin k) : apertureTableScore γ ρ F.b F.a F.c (q l) ≤ H l + β * t + κ / 2 :=
    Hρ₁ ρ hρ hρsmall₁ t L hτt htL hLK (G l)
      (hstable ρ t L F (q l) (hq l) (hqsum l) (hsupport l) hPF) (H l) (hcap l)
  have havg := sum_le_sum (s := univ) (fun l _ => mul_le_mul_of_nonneg_left (hlocal l) (hπ l).le)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hπsum, one_mul] at havg
  exact hscore.trans (by linarith only [havg, hH])

def FixedApertureAspect (E ρ t L : ℝ) (F : ApertureData ρ t L) : Prop :=
  ∃ b a : ℝ, (∀ j, F.b j = b) ∧ (∀ j, F.a j = a) ∧
    0 ≤ b ∧ b ≤ a ∧ a + t ≤ L ∧ (a - b) / t ≤ E

/-- Retain the fixed-shape aperture at an arbitrary supplied cap level. -/
def ApertureData.toConstantTable {γ ρ t L b a h : ℝ} (F : ApertureData ρ t L)
    (hb : ∀ j, F.b j = b) (ha : ∀ j, F.a j = a)
    (Hcap : CapMassBound ρ γ L F.μ F.V F.A₀ h) : ApertureTable γ ρ t L b a where
  n := F.n
  m := F.m
  p := F.p
  μ := F.μ
  ν := F.ν
  V := F.V
  A₀ := F.A₀
  c := F.c
  r := F.r
  z := F.z
  w := F.w
  level := h
  nonneg := F.nonneg
  prob := F.prob
  row := F.row
  col := F.col
  time := fun j => (F.shape j).2.2.2
  sep := F.sep
  width := by
    intro i j hij
    simpa only [hb, ha] using F.compat i j hij
  cap := Hcap

theorem ApertureData.toConstantTable_score {γ ρ t L b a h : ℝ} (F : ApertureData ρ t L)
    (hb : ∀ j, F.b j = b) (ha : ∀ j, F.a j = a)
    (Hcap : CapMassBound ρ γ L F.μ F.V F.A₀ h) :
    (ApertureData.toConstantTable F hb ha Hcap).score = F.score γ :=
  (fixedApertureData_score F γ b a hb ha).symm

theorem finiteBound_uniform_fixed_aspect {γ β E K τ : ℝ}
    (hτ : 0 < τ) (hτK : τ ≤ K) (H : FiniteBound γ β E) :
    UniformApertureEstimateOn (FixedApertureAspect E) γ β K τ := by
  intro κ hκ
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := aperture_bound_on_aspect hκ hτ hτK H
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L hτt htL hLK F hF h Hcap
  obtain ⟨b, a, hb, ha, hb₀, hba, haL, haspect⟩ := hF
  have hh := Hρ ρ hρ hsmall t L b a hτt htL hLK hb₀ hba haL haspect
    (ApertureData.toConstantTable F hb ha Hcap)
  rw [ApertureData.toConstantTable_score F hb ha Hcap] at hh
  exact hh

/-- An improved compact-aspect estimate remains valid against the ACTUAL
stochastic root benchmark, without introducing a replacement cap level. -/
theorem finiteBound_uniform_fixed_aspect_root {γ β E K τ κ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (H : FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ F : ApertureData ρ t L,
      FixedApertureAspect E ρ t L F → ∀ h : ℝ,
        RootBound ρ γ L F.μ F.V F.A₀ h → F.score γ ≤ h + β * t + κ := by
  apply uniform_aperture_root_estimate_on (FixedApertureAspect E) _ hγ hγ1 hτ hτK hκ
    (finiteBound_uniform_fixed_aspect hτ hτK H)
  intro ρ t L F q hq hprob hsupport hF
  exact hF

/-- Least-aspect minimality for actual root-saturated systems, allowing
both the duration and the horizon to vary with precision. -/
theorem root_aperture_aspect_ge_of_lower_limit {γ β m t b a K : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (ht : 0 < t)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m →
      ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (ρ T B A Hor : ℕ → ℝ) (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0))
    (hT : Tendsto T atTop (𝓝 t)) (hB : Tendsto B atTop (𝓝 b))
    (hA : Tendsto A atTop (𝓝 a)) (hHor : ∀ l, Hor l ≤ K)
    (F : ∀ l, ApertureData (ρ l) (T l) (Hor l))
    (hfixedB : ∀ l j, (F l).b j = B l) (hfixedA : ∀ l j, (F l).a j = A l)
    (hshape : ∀ l, 0 ≤ B l ∧ B l ≤ A l ∧ A l + T l ≤ Hor l)
    (g : ℕ → ℝ) (hglim : Tendsto g atTop (𝓝 (β * t)))
    (hlower : ∀ᶠ l in atTop, g l ≤ (F l).score γ -
      rootSupremum (ρ l) γ (Hor l) (F l).μ (F l).V (F l).A₀) : m * t ≤ a - b := by
  have hba : b ≤ a := le_of_tendsto_of_tendsto hB hA
    (Eventually.of_forall fun l => (hshape l).2.1)
  have hTK (l : ℕ) : T l ≤ K := by linarith [(hshape l).1, (hshape l).2.1, (hshape l).2.2, hHor l]
  have htK : t ≤ K := le_of_tendsto hT (Eventually.of_forall hTK)
  by_contra! hsmall
  have hratio : (a - b) / t < m := (div_lt_iff₀ ht).mpr hsmall
  let E : ℝ := ((a - b) / t + m) / 2
  have hratioE : (a - b) / t < E := by dsimp [E]; linarith
  have hE : 0 ≤ E := (div_nonneg (sub_nonneg.mpr hba) ht.le).trans hratioE.le
  have hEm : E < m := by dsimp [E]; linarith
  obtain ⟨δ, hδ, Hδ⟩ := Hbelow E hE hEm
  let κ : ℝ := δ * t / 2
  have hκ : 0 < κ := div_pos (mul_pos hδ ht) (by norm_num)
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_fixed_aspect_root hγ hγ1
    (show 0 < t / 2 by linarith) (show t / 2 ≤ K by linarith) hκ Hδ
  have hratioLim : Tendsto (fun l => (A l - B l) / T l) atTop (𝓝 ((a - b) / t)) :=
    (hA.sub hB).div hT ht.ne'
  have hratioSmall := (hratioLim.eventually (gt_mem_nhds hratioE)).mono fun l hl => hl.le
  have hprecision := hρlim.eventually (gt_mem_nhds (lt_min hρ₀ zero_lt_one))
  have htime := (hT.eventually (lt_mem_nhds (show t / 2 < t by linarith))).mono fun l hl => hl.le
  have hbound : ∀ᶠ l in atTop, (F l).score γ -
      rootSupremum (ρ l) γ (Hor l) (F l).μ (F l).V (F l).A₀ ≤ (β - δ) * T l + κ := by
    filter_upwards [hratioSmall, hprecision, htime] with l hl hpl htl
    have hμ (i : Fin (F l).n) : 0 ≤ (F l).μ i := by
      rw [(F l).row]
      exact sum_nonneg (fun j _ => (F l).nonneg i j)
    have hμ1 : ∑ i, (F l).μ i = 1 := by
      simp_rw [(F l).row]
      exact (F l).prob
    have Hroot := rootBound_twice_horizon (L := Hor l) (hρ l) (hρ1 l) hγ hγ1
      (F l).μ (F l).V (F l).A₀ hμ hμ1
    have hPF : FixedApertureAspect E (ρ l) (T l) (Hor l) (F l) :=
      ⟨B l, A l, hfixedB l, hfixedA l, (hshape l).1, (hshape l).2.1, (hshape l).2.2, hl⟩
    have hh := Hρ (ρ l) (hρ l) hpl (T l) (Hor l) htl
      (by linarith [(hshape l).1, (hshape l).2.1, (hshape l).2.2])
      (hHor l) (F l) hPF _ (rootBound_rootSupremum Hroot)
    exact (sub_le_iff_le_add.mpr (by simpa only [add_comm, add_left_comm, add_assoc] using hh))
  have hrhs : Tendsto (fun l => (β - δ) * T l + κ) atTop (𝓝 ((β - δ) * t + κ)) :=
    (tendsto_const_nhds.mul hT).add tendsto_const_nhds
  have hcompare : ∀ᶠ l in atTop, g l ≤ (β - δ) * T l + κ := by
    filter_upwards [hlower, hbound] with l hl hb
    exact hl.trans hb
  have hh := le_of_tendsto_of_tendsto hglim hrhs hcompare
  dsimp only [κ] at hh
  nlinarith [mul_pos hδ ht]

theorem saturated_root_aperture_aspect_ge {γ β m t b a K : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (ht : 0 < t)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m →
      ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (ρ T B A Hor : ℕ → ℝ) (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0)) (hT : Tendsto T atTop (𝓝 t))
    (hB : Tendsto B atTop (𝓝 b)) (hA : Tendsto A atTop (𝓝 a))
    (hHor : ∀ l, Hor l ≤ K) (F : ∀ l, ApertureData (ρ l) (T l) (Hor l))
    (hfixedB : ∀ l j, (F l).b j = B l) (hfixedA : ∀ l j, (F l).a j = A l)
    (hshape : ∀ l, 0 ≤ B l ∧ B l ≤ A l ∧ A l + T l ≤ Hor l)
    (hsat : Tendsto (fun l => (F l).score γ -
      rootSupremum (ρ l) γ (Hor l) (F l).μ (F l).V (F l).A₀)
      atTop (𝓝 (β * t))) : m * t ≤ a - b :=
  root_aperture_aspect_ge_of_lower_limit hγ hγ1 ht Hbelow ρ T B A Hor hρ hρ1
    hρlim hT hB hA hHor F hfixedB hfixedA hshape _ hsat (Eventually.of_forall fun _ => le_rfl)

/-- A vanishing lower score deficit suffices; a limit of the root
benchmarks themselves is neither assumed nor needed. -/
theorem root_aperture_aspect_ge_of_vanishing_deficit {γ β m t b a K : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (ht : 0 < t)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m →
      ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    (ρ T B A Hor err : ℕ → ℝ) (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0)) (hT : Tendsto T atTop (𝓝 t))
    (hB : Tendsto B atTop (𝓝 b)) (hA : Tendsto A atTop (𝓝 a))
    (herr : Tendsto err atTop (𝓝 0)) (hHor : ∀ l, Hor l ≤ K)
    (F : ∀ l, ApertureData (ρ l) (T l) (Hor l))
    (hfixedB : ∀ l j, (F l).b j = B l) (hfixedA : ∀ l j, (F l).a j = A l)
    (hshape : ∀ l, 0 ≤ B l ∧ B l ≤ A l ∧ A l + T l ≤ Hor l)
    (hsat : ∀ᶠ l in atTop, β * T l - err l ≤ (F l).score γ -
      rootSupremum (ρ l) γ (Hor l) (F l).μ (F l).V (F l).A₀) : m * t ≤ a - b := by
  apply root_aperture_aspect_ge_of_lower_limit hγ hγ1 ht Hbelow ρ T B A Hor hρ hρ1
    hρlim hT hB hA hHor F hfixedB hfixedA hshape (fun l => β * T l - err l) _ hsat
  simpa only [sub_zero] using (tendsto_const_nhds.mul hT).sub herr

end Submission.Obl.br3_selected_profile_affine_block_laws
