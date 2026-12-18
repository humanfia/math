import Mathlib
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordStripTrials
import Submission.Lib.CliffordTriangle
import Submission.Lib.CliffordWindow
import Submission.Obl.Clifford__stripSelection
import Submission.Obl.Clifford__stripCompactness.Extension
import Submission.Obl.Clifford__stripCompactness.Limit
import Submission.Obl.Clifford__stripCompactness.Cutoff

/-! # One converging family from a priori bounds on the triangle

For a smooth even solution `A` put `glue c₀ δ A = c₀ + chi δ * (Ext A - c₀)`.
It agrees with `A` on the triangle, so it keeps the margins, the window and the
equation there, it has `Triangle.Data` on the whole plane, and its derivatives
of every order are bounded on the plane by those of `A` on the triangle. The
difference of two such functions is `chi δ * Ext (A - A')`, which is controlled
on the plane by the difference on the triangle.

Along any ultrafilter the glued functions converge with all derivatives to a
smooth function with `Data`, `Window` and `Equation 0`. By the coincidence
hypothesis two such limits agree on the triangle, hence on the plane, so the
whole sequence converges.
-/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 dt dr jet)
open Submission.Lib.CliffordTriangle.Triangle (Data Equation time shape op)
open Submission.Lib.CliffordWindow (Window)
open Submission.Lib.CliffordStripTrials (domain Margins Low)
open Submission.Lib.CliffordProfile (scale)
open Submission.Obl.Clifford__stripSelection

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__stripCompactness

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by simp

theorem tlu_tendsto_at {ι α β : Type*} [TopologicalSpace α] [UniformSpace β] {F : ι → α → β}
    {f : α → β} {p : Filter ι} (h : TendstoLocallyUniformly F f p) (a : α) :
    Tendsto (fun i => F i a) p (𝓝 (f a)) :=
  (tendstoLocallyUniformlyOn_univ.mpr h).tendsto_at (mem_univ a)

/-! ### Transfer along agreement on the triangle -/

theorem two_const {A B : Function2} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (h : EqOn B A domain) {y : ℝ × ℝ} (hy : y ∈ domain) :
    TwoLimit (atTop : Filter ℕ) (fun _ => B) A (fun _ => y) y := by
  refine ⟨Eventually.of_forall fun _ => (hB.of_le two_le_infty).contDiffAt,
    (hA.of_le two_le_infty).contDiffAt, fun j _ => ?_⟩
  rw [← eqOn_iteratedFDeriv hB hA h j hy]
  exact tendsto_const_nhds

theorem equation_congr {A B : Function2} {l : ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (h : EqOn B A domain) (he : Equation l A) : Equation l B := by
  intro r z hr hr1 hz
  have ht := tendsto_op (L := (atTop : Filter ℕ)) (P := fun _ => B) (A := A) (s := fun _ => l)
    (p := fun _ => (r,z)) tendsto_const_nhds tendsto_const_nhds hr
    (two_const hA hB h (strip_mem hr hr1 hz))
  have e := tendsto_nhds_unique ht tendsto_const_nhds
  rw [← e]
  exact he r z hr hr1 hz

theorem margins_congr {A B : Function2} {c : ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hBe : ∀ r q : ℝ, B (r,-q) = B (r,q)) (h : EqOn B A domain) (hm : Margins c A) :
    Margins c B := by
  refine ⟨hBe, fun p hp => by rw [h hp]; exact hm.lower p hp, fun p hp => ?_,
    fun p hp => by rw [h hp]; exact hm.upper p hp, ?_⟩
  · have ht := ((TwoLimit.fixed (A := Prod.snd) (L := (atTop : Filter ℕ)) (x := p)
      tendsto_const_nhds contDiffAt_snd).mul (two_const hA hB h hp)).first (0,1)
    have e : fderiv ℝ (fun y : ℝ × ℝ => y.2 * A y) p (0,1) =
        fderiv ℝ (fun y : ℝ × ℝ => y.2 * B y) p (0,1) :=
      tendsto_nhds_unique ht tendsto_const_nhds
    change c ≤ fderiv ℝ (fun y : ℝ × ℝ => y.2 * B y) p (0,1)
    rw [← e]
    exact hm.slope p hp
  · intro r z hr hr1 hz
    have hs := TwoLimit.to_shape (L := (atTop : Filter ℕ)) (P := fun _ => B) (A := A)
      (p := fun _ => (r,z)) (x := (r,z)) tendsto_const_nhds hr
      (two_const hA hB h (strip_mem hr hr1 hz))
    have e0 : shape A (r,z) = shape B (r,z) := tendsto_nhds_unique hs.value tendsto_const_nhds
    have e1 : dr (shape A) (r,z) = dr (shape B) (r,z) :=
      tendsto_nhds_unique (hs.first (1,0)) tendsto_const_nhds
    have e2 : dt (shape A) (r,z) = dt (shape B) (r,z) :=
      tendsto_nhds_unique (hs.first (0,1)) tendsto_const_nhds
    rw [← e0, ← e1, ← e2]
    exact hm.window r z hr hr1 hz

/-! ### The glued function -/

/-- Extension from the triangle, cut off towards the constant `c₀`. -/
def glue (c₀ δ : ℝ) (f : Function2) : Function2 := fun p => c₀ + chi δ p * (Ext f p - c₀)

variable {c₀ δ : ℝ} {f f₁ f₂ : Function2}

theorem glue_eqOn (hδ : 0 < δ) (hfe : ∀ r q : ℝ, f (r,-q) = f (r,q)) :
    EqOn (glue c₀ δ f) f domain := by
  intro p hp
  simp only [glue, chi_one hδ hp, Ext_eq hfe hp]
  ring

theorem glue_sub (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) (p : ℝ × ℝ) :
    glue c₀ δ f₁ p - glue c₀ δ f₂ p = chi δ p * Ext (f₁ - f₂) p := by
  simp only [glue, Ext_sub hf₁ hf₂]
  ring

theorem norm_iteratedFDeriv_const_le (c : ℝ) (i : ℕ) (x : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun _ : ℝ × ℝ => c) x‖ ≤ |c| := by
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  | succ i =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]
    simp

theorem glue_bound (hδ : 0 < δ) (c₀ : ℝ) (j : ℕ) :
    ∃ C₁ C₂ : ℝ, ∀ f : Function2, ContDiff ℝ ∞ f → ∀ B : ℝ,
      (∀ i ≤ j, ∀ p ∈ domain, ‖iteratedFDeriv ℝ i f p‖ ≤ B) →
      ∀ x, ‖iteratedFDeriv ℝ j (glue c₀ δ f) x‖ ≤ C₁ * B + C₂ := by
  obtain ⟨CE, hCE0, hCE⟩ := Ext_bound j
  choose a ha using fun i : ℕ => chi_bound hδ i
  let Aχ : ℝ := ∑ i ∈ Finset.range (j+1), |a i|
  have hAχ : 0 ≤ Aχ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha' : ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i (chi δ) x‖ ≤ Aχ := fun i hi x =>
    ((ha i x).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  refine ⟨2^j * Aχ * CE, 2^j * Aχ * |c₀| + |c₀|, fun f hf B hB x => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le j) (0,0) origin_mem)
  have hE := Ext_smooth hf
  let v : Function2 := fun p => Ext f p - c₀
  have hv : ContDiff ℝ ∞ v := hE.sub contDiff_const
  have hvb : ∀ i ≤ j, ‖iteratedFDeriv ℝ i v x‖ ≤ CE * B + |c₀| := by
    intro i hi
    have hi' : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have e : v = Ext f - fun _ => c₀ := rfl
    rw [e, iteratedFDeriv_sub_apply (hE.contDiffAt.of_le hi') contDiff_const.contDiffAt]
    exact (norm_sub_le _ _).trans
      (add_le_add (hCE f hf B hB i hi x) (norm_iteratedFDeriv_const_le c₀ i x))
  have hg : glue c₀ δ f = (fun _ => c₀) + fun p => chi δ p * v p := rfl
  have hj' : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hprod : ContDiff ℝ ∞ (fun p => chi δ p * v p) := (chi_smooth δ).mul hv
  rw [hg, iteratedFDeriv_add_apply contDiff_const.contDiffAt (hprod.contDiffAt.of_le hj')]
  have hmul := norm_iteratedFDeriv_mul_le (n := j) (chi_smooth δ) hv x hj'
  have hterm : ∀ i ∈ Finset.range (j+1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (chi δ) x‖ * ‖iteratedFDeriv ℝ (j - i) v x‖
        ≤ (j.choose i : ℝ) * (Aχ * (CE * B + |c₀|)) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul (ha' i hij x) (hvb (j - i) (Nat.sub_le j i)) (norm_nonneg _) hAχ
  have hsum := hmul.trans (Finset.sum_le_sum hterm)
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose] at hsum
  have h1 := norm_iteratedFDeriv_const_le c₀ j x
  calc ‖iteratedFDeriv ℝ j (fun _ : ℝ × ℝ => c₀) x +
        iteratedFDeriv ℝ j (fun p => chi δ p * v p) x‖
      ≤ |c₀| + ((2^j : ℕ) : ℝ) * (Aχ * (CE * B + |c₀|)) :=
        (norm_add_le _ _).trans (add_le_add h1 hsum)
    _ = 2^j * Aχ * CE * B + (2^j * Aχ * |c₀| + |c₀|) := by push_cast; ring

/-- A smooth solution with the margins on the triangle gives a glued function
with `Data` and explicit lower bounds for the value and the slope. -/
theorem glue_data {c M CE : ℝ} (hc : 0 < c) (hM : 0 < M) (hCE0 : 0 ≤ CE)
    (hCE : ∀ f : Function2, ContDiff ℝ ∞ f → ∀ B : ℝ,
      (∀ i ≤ 2, ∀ p ∈ domain, ‖iteratedFDeriv ℝ i f p‖ ≤ B) →
      ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i (Ext f) p‖ ≤ CE * B)
    (hc₀ : c₀ = CE*M+1) (hδ : δ = c/(12*(CE*M)+1))
    {A : Function2} {l : ℝ} (hA : ContDiff ℝ ∞ A) (hL : Low c M l A) :
    Data (glue c₀ δ A) ∧ (∀ p, min (c/2) c₀ ≤ glue c₀ δ A p) ∧
      (∀ p, min (c/2) c₀ ≤ dt (time (glue c₀ δ A)) p) := by
  have hCM : 0 ≤ CE*M := mul_nonneg hCE0 hM.le
  have hc₀p : 0 < c₀ := by rw [hc₀]; positivity
  have hden : 0 < 12*(CE*M)+1 := by positivity
  have hδp : 0 < δ := by rw [hδ]; positivity
  have hE := Ext_smooth hA
  have hb := hCE A hA M (fun i hi p hp => hL.bounds i (by omega) p hp)
  have hEq : EqOn (Ext A) A domain := fun p hp => Ext_eq hL.margins.even hp
  have hfd := eqOn_fderiv hE hA hEq
  have h1 : ∀ p, ‖fderiv ℝ (Ext A) p‖ ≤ CE*M := fun p => by
    rw [← norm_iteratedFDeriv_one]
    exact hb 1 (by norm_num) p
  have h2 : ∀ p, ‖fderiv ℝ (fderiv ℝ (Ext A)) p‖ ≤ CE*M := fun p => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb 2 le_rfl p
  have hle : ∀ p, Ext A p ≤ c₀ := fun p => by
    have h := hb 0 (by norm_num) p
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    have := (le_abs_self _).trans h
    rw [hc₀]
    linarith
  have hlowD : ∀ p ∈ domain, c ≤ Ext A p := fun p hp => by
    rw [hEq hp]
    exact hL.margins.lower p hp
  have hslopeD : ∀ p ∈ domain, c ≤ dt (time (Ext A)) p := fun p hp => by
    have e : dt (Ext A) p = dt A p := by
      unfold dt
      rw [hfd hp]
    rw [dt_time (hE.differentiable (by simp) p), hEq hp, e,
      ← dt_time (hA.differentiable (by simp) p)]
    exact hL.margins.slope p hp
  have hsmall : (2*(CE*M) + CE*M) * (2*δ) ≤ c/2 := by
    have e : (2*(CE*M) + CE*M) * (2*δ) = (6*(CE*M)) * c / (12*(CE*M)+1) := by
      rw [hδ]
      ring
    rw [e, div_le_iff₀ hden]
    nlinarith
  have hnear : ∀ p, chi δ p ≠ 0 → c/2 ≤ Ext A p ∧ c/2 ≤ dt (time (Ext A)) p := fun p hp =>
    margins_near hE h1 h2 hlowD hslopeD hδp hsmall hp
  have hup : ∀ p ∈ domain, |p.2| * Ext A p^2 < 1 := fun p hp => by
    rw [hEq hp]
    have := hL.margins.upper p hp
    linarith
  exact ⟨cutoff_data (by linarith) hc₀p hE (chi_smooth δ) (Ext_even A) (chi_even δ)
      (chi_le_one δ) (chi_nonneg δ) (fun p hp => chi_one hδp hp) (chi_q δ) hle
      (fun p hp => (hnear p hp).1) (fun p hp => (hnear p hp).2) hup,
    cutoff_lower (chi_le_one δ) hle (fun p hp => (hnear p hp).1),
    cutoff_slope (hE.differentiable (by simp)) ((chi_smooth δ).differentiable (by simp))
      (chi_le_one δ) (chi_nonneg δ) (chi_q δ) hle (fun p hp => (hnear p hp).2)⟩

theorem scale_tendsto : Tendsto scale atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (k:ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h

/-! ### The theorem -/

theorem compactness
    (hco : ∀ A B : Function2, Data A → Window A → Equation 0 A → Data B → Window B →
      Equation 0 B → EqOn A B domain)
    (c M : ℝ) (hc : 0 < c) (hM : 0 < M) (A : ℕ → Function2)
    (hA : ∀ᶠ k : ℕ in atTop, ContDiff ℝ ∞ (A k) ∧ Low c M (scale k) (A k))
    (hJ : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ p ∈ domain,
      ‖iteratedFDeriv ℝ j (A k) p‖ ≤ C) :
    ∃ (G : Function2) (B : ℕ → Function2), Data G ∧ Equation 0 G ∧ (∀ k : ℕ, Data (B k)) ∧
      (∀ᶠ k : ℕ in atTop, Equation (scale k) (B k)) ∧
      ∀ (j : ℕ) (K : Set (ℝ × ℝ)), IsCompact K →
        TendstoUniformlyOn (fun k => iteratedFDeriv ℝ j (B k)) (iteratedFDeriv ℝ j G) atTop K := by
  classical
  obtain ⟨CE, hCE0, hCE⟩ := Ext_bound 2
  obtain ⟨C0, hC00, hC0⟩ := Ext_bound 0
  let c₀ : ℝ := CE*M+1
  let δ : ℝ := c/(12*(CE*M)+1)
  let m : ℝ := min (c/2) c₀
  have hCM : 0 ≤ CE*M := mul_nonneg hCE0 hM.le
  have hc₀ : 0 < c₀ := by positivity
  have hδ : 0 < δ := by positivity
  have hm : 0 < m := lt_min (by linarith) hc₀
  let good : ℕ → Prop := fun k => ContDiff ℝ ∞ (A k) ∧ Low c M (scale k) (A k)
  let B : ℕ → Function2 := fun k => if good k then glue c₀ δ (A k) else fun _ => 1/2
  have hBg : ∀ k, good k → B k = glue c₀ δ (A k) := fun k hk => by
    simp only [B, hk, ↓reduceIte]
  have hBn : ∀ k, ¬ good k → B k = fun _ => 1/2 := fun k hk => by
    simp only [B, hk, ↓reduceIte]
  have hgd : ∀ k, good k → Data (glue c₀ δ (A k)) ∧ (∀ p, m ≤ glue c₀ δ (A k) p) ∧
      (∀ p, m ≤ dt (time (glue c₀ δ (A k))) p) := fun k hk =>
    glue_data hc hM hCE0 hCE rfl rfl hk.1 hk.2
  have hBdata : ∀ k, Data (B k) := by
    intro k
    by_cases hk : good k
    · rw [hBg k hk]
      exact (hgd k hk).1
    · rw [hBn k hk]
      exact data_const
  have hBs : ∀ k, ContDiff ℝ ∞ (B k) := fun k => (hBdata k).smooth
  have hBeq : ∀ k, good k → EqOn (B k) (A k) domain := fun k hk => by
    rw [hBg k hk]
    exact glue_eqOn hδ hk.2.margins.even
  have hBmarg : ∀ᶠ k in atTop, Margins c (B k) := hA.mono fun k hk =>
    margins_congr hk.1 (hBs k) (hBdata k).even (hBeq k hk) hk.2.margins
  have hBeqn : ∀ᶠ k in atTop, Equation (scale k) (B k) := hA.mono fun k hk =>
    equation_congr hk.1 (hBs k) (hBeq k hk) hk.2.equation
  have hBlow : ∀ᶠ k in atTop, (∀ p, m ≤ B k p) ∧ (∀ p, m ≤ dt (time (B k)) p) :=
    hA.mono fun k hk => by
      rw [hBg k hk]
      exact (hgd k hk).2
  have hBbound : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x, ‖iteratedFDeriv ℝ j (B k) x‖ ≤ C := by
    intro j
    obtain ⟨C₁, C₂, hC⟩ := glue_bound hδ c₀ j
    choose Cj hCj using hJ
    let Bj : ℝ := ∑ i ∈ Finset.range (j+1), |Cj i|
    have hall : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (j+1), ∀ p ∈ domain,
        ‖iteratedFDeriv ℝ i (A k) p‖ ≤ Cj i :=
      (Filter.eventually_all_finset _).mpr fun i _ => hCj i
    refine ⟨C₁ * Bj + C₂, ?_⟩
    filter_upwards [hA, hall] with k hk hb x
    rw [hBg k hk]
    refine hC (A k) hk.1 Bj (fun i hi p hp => ?_) x
    have hi' : i ∈ Finset.range (j+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    exact ((hb i hi' p hp).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |Cj i|) (fun _ _ => abs_nonneg _) hi')
  -- limits along ultrafilters
  have key : ∀ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop →
      ∃ G : Function2, Data G ∧ Window G ∧ Equation 0 G ∧ ∀ j : ℕ,
        TendstoLocallyUniformly (fun k => iteratedFDeriv ℝ j (B k)) (iteratedFDeriv ℝ j G) u := by
    intro u hu
    obtain ⟨G, hG, hconv⟩ := smooth_limit u hBs
      (fun j => (hBbound j).imp fun C h => h.filter_mono hu)
    have two : ∀ y, TwoLimit (u : Filter ℕ) B G (fun _ => y) y := fun y =>
      ⟨Eventually.of_forall fun k => ((hBs k).of_le two_le_infty).contDiffAt,
        (hG.of_le two_le_infty).contDiffAt, fun j _ => tlu_tendsto_at (hconv j) y⟩
    have hmarg : Margins c G := limit_margins (hBmarg.filter_mono hu) two
    have hval : ∀ z, m ≤ G z := fun z =>
      ge_of_tendsto (two z).value ((hBlow.filter_mono hu).mono fun k hk => hk.1 z)
    have hsl : ∀ z, m ≤ dt (time G) z := fun z => by
      have ht := ((TwoLimit.fixed (A := Prod.snd) (L := (u : Filter ℕ)) (x := z)
        tendsto_const_nhds contDiffAt_snd).mul (two z)).first (0,1)
      exact ge_of_tendsto ht ((hBlow.filter_mono hu).mono fun k hk => hk.2 z)
    refine ⟨G, ⟨hG, hmarg.even, ⟨m, hm, hval⟩, fun z => hm.trans_le (hsl z),
      fun r q hq hr => ?_⟩, hmarg.window, ?_, hconv⟩
    · have := hmarg.upper (r,q) ⟨hq, hr⟩
      linarith
    · intro r z hr hr1 hz
      have ht := tendsto_op (L := (u : Filter ℕ)) (P := B) (A := G) (s := scale)
        (p := fun _ => (r,z)) (scale_tendsto.mono_left hu) tendsto_const_nhds hr (two (r, r*z))
      have h0 : ∀ᶠ k in (u : Filter ℕ), op (scale k) r z (jet (shape (B k)) (r,z)) = 0 :=
        (hBeqn.filter_mono hu).mono fun k hk => hk r z hr hr1 hz
      exact tendsto_nhds_unique (ht.congr' h0) tendsto_const_nhds
  -- two limits agree
  have uniq : ∀ (u u' : Ultrafilter ℕ), (u : Filter ℕ) ≤ atTop → (u' : Filter ℕ) ≤ atTop →
      ∀ G G' : Function2, Data G → Window G → Equation 0 G → Data G' → Window G' →
      Equation 0 G' →
      TendstoLocallyUniformly (fun k => iteratedFDeriv ℝ 0 (B k)) (iteratedFDeriv ℝ 0 G) u →
      TendstoLocallyUniformly (fun k => iteratedFDeriv ℝ 0 (B k)) (iteratedFDeriv ℝ 0 G') u' →
      G = G' := by
    intro u u' hu hu' G G' hD hW hE hD' hW' hE' hc0 hc0'
    have hDD : EqOn G G' domain := hco G G' hD hW hE hD' hW' hE'
    funext x
    by_contra hne
    have hε : 0 < |G x - G' x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let η : ℝ := |G x - G' x| / (4*(1+C0))
    have hη : 0 < η := by positivity
    have ev : ∀ (v : Ultrafilter ℕ) (H : Function2), (v : Filter ℕ) ≤ atTop →
        TendstoLocallyUniformly (fun k => iteratedFDeriv ℝ 0 (B k)) (iteratedFDeriv ℝ 0 H) v →
        ∀ᶠ k in (v : Filter ℕ), good k ∧ (∀ p ∈ domain, |H p - B k p| < η) ∧
          |H x - B k x| < η := by
      intro v H hv hcv
      have hun := Metric.tendstoUniformlyOn_iff.mp
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact domain_compact).mp
          hcv.tendstoLocallyUniformlyOn) η hη
      have hpt := Metric.tendsto_nhds.mp (tlu_tendsto_at hcv x) η hη
      filter_upwards [hA.filter_mono hv, hun, hpt] with k hk h1 h2
      refine ⟨hk, fun p hp => ?_, ?_⟩
      · have h := h1 p hp
        rwa [dist_iteratedFDeriv_zero, Real.dist_eq] at h
      · rw [dist_iteratedFDeriv_zero, Real.dist_eq, abs_sub_comm] at h2
        exact h2
    obtain ⟨k, hk, hkD, hkx⟩ := (ev u G hu hc0).exists
    obtain ⟨k', hk', hkD', hkx'⟩ := (ev u' G' hu' hc0').exists
    have hdiff : ContDiff ℝ ∞ (A k - A k') := hk.1.sub hk'.1
    have hDb : ∀ i ≤ 0, ∀ p ∈ domain, ‖iteratedFDeriv ℝ i (A k - A k') p‖ ≤ 2*η := by
      intro i hi p hp
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Pi.sub_apply, ← hBeq k hk hp,
        ← hBeq k' hk' hp]
      have h1 := abs_lt.mp (hkD p hp)
      have h2 := abs_lt.mp (hkD' p hp)
      rw [hDD hp] at h1
      rw [abs_le]
      constructor <;> linarith
    have hext := hC0 (A k - A k') hdiff (2*η) hDb 0 le_rfl x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hext
    have hBB : |B k x - B k' x| ≤ C0 * (2*η) := by
      rw [hBg k hk, hBg k' hk', glue_sub hk.1 hk'.1, abs_mul, abs_of_nonneg (chi_nonneg δ x)]
      calc chi δ x * |Ext (A k - A k') x| ≤ 1 * (C0 * (2*η)) :=
            mul_le_mul (chi_le_one δ x) hext (abs_nonneg _) zero_le_one
        _ = C0 * (2*η) := one_mul _
    have a1 := abs_lt.mp hkx
    have a2 := abs_le.mp hBB
    have a3 := abs_lt.mp hkx'
    have hfin : |G x - G' x| ≤ η + C0*(2*η) + η := by
      rw [abs_le]
      constructor <;> linarith
    have e : η + C0*(2*η) + η = |G x - G' x| / 2 := by
      simp only [η]
      field_simp
      ring
    linarith
  -- the limit and the convergence of the whole sequence
  let u₀ : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu₀ : (u₀ : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨G, hGD, hGW, hGE, hGc⟩ := key u₀ hu₀
  refine ⟨G, B, hGD, hGE, hBdata, hBeqn, fun j K hK => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hcon
  let S : Set ℕ :=
    {k | ¬ ∀ x ∈ K, dist (iteratedFDeriv ℝ j G x) (iteratedFDeriv ℝ j (B k) x) < ε}
  have hfreq : ∃ᶠ k in atTop, k ∈ S := Filter.not_eventually.mp hcon
  have : (atTop ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.mp hfreq
  let u : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 S)
  have hu : (u : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hS : ∀ᶠ k in (u : Filter ℕ), k ∈ S :=
    le_principal_iff.mp ((Ultrafilter.of_le _).trans inf_le_right)
  obtain ⟨G', hGD', hGW', hGE', hGc'⟩ := key u hu
  have hGG : G' = G := uniq u u₀ hu hu₀ G' G hGD' hGW' hGE' hGD hGW hGE (hGc' 0) (hGc 0)
  rw [hGG] at hGc'
  have hun := Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      (hGc' j).tendstoLocallyUniformlyOn) ε hε
  obtain ⟨k, hk1, hk2⟩ := (hun.and hS).exists
  exact hk2 hk1

end Submission.Obl.Clifford__stripCompactness
