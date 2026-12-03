/-
Adapted from: here:o080
Written by session x0291 from the supplied finite rate statement and Mathlib.
-/

import Mathlib

namespace Submission.Lib.BR3DepthProfiles

open Set Filter Topology

section Envelope

variable {X : Type*} [PseudoMetricSpace X] [Nonempty X]

/-- Remove the additive grid error from a real depth profile. -/
noncomputable def profileEnvelope (K : NNReal) (f : X → ℝ) (x : X) : ℝ :=
  ⨅ y, f y + (K : ℝ) * dist x y

theorem profileEnvelope_bounds {K : NNReal} {f : X → ℝ} {e : ℝ}
    (hf : ∀ x y, f x ≤ f y + (K : ℝ) * dist x y + e) (x : X) :
    f x - e ≤ profileEnvelope K f x ∧ profileEnvelope K f x ≤ f x := by
  have hb : BddBelow (range (fun y => f y + (K : ℝ) * dist x y)) := by
    refine ⟨f x - e, ?_⟩
    rintro _ ⟨y, rfl⟩
    linarith [hf x y]
  constructor
  · exact le_ciInf (fun y => by linarith [hf x y])
  · simpa [profileEnvelope] using ciInf_le hb x

theorem profileEnvelope_lipschitz {K : NNReal} {f : X → ℝ} {e : ℝ}
    (hf : ∀ x y, f x ≤ f y + (K : ℝ) * dist x y + e) :
    LipschitzWith K (profileEnvelope K f) := by
  have hb (x : X) : BddBelow (range (fun y => f y + (K : ℝ) * dist x y)) := by
    refine ⟨f x - e, ?_⟩
    rintro _ ⟨y, rfl⟩
    linarith [hf x y]
  apply LipschitzWith.of_le_add_mul K
  intro x y
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro z
  rw [sub_le_iff_le_add]
  calc
    profileEnvelope K f x ≤ f z + (K : ℝ) * dist x z := ciInf_le (hb x) z
    _ ≤ f z + (K : ℝ) * dist y z + (K : ℝ) * dist x y := by
      have hd := mul_le_mul_of_nonneg_left (dist_triangle x y z) K.coe_nonneg
      linarith

end Envelope

section EnvelopeOn

variable {X : Type*} [PseudoMetricSpace X]

/-- A real-valued extension of an approximate profile on its admissible cone. -/
noncomputable def profileEnvelopeOn (S : Set X) (K : NNReal) (f : X → ℝ) (x : X) : ℝ :=
  ⨅ y : S, f y + (K : ℝ) * dist x y

theorem profileEnvelopeOn_spec {S : Set X} (hS : S.Nonempty)
    {K : NNReal} {f : X → ℝ} {e : ℝ}
    (hf : ∀ x ∈ S, ∀ y ∈ S, f x ≤ f y + (K : ℝ) * dist x y + e) :
    LipschitzWith K (profileEnvelopeOn S K f) ∧
      ∀ x ∈ S, f x - e ≤ profileEnvelopeOn S K f x ∧ profileEnvelopeOn S K f x ≤ f x := by
  obtain ⟨o, ho⟩ := hS
  let : Nonempty S := ⟨⟨o, ho⟩⟩
  have hb (x : X) : BddBelow (range (fun y : S => f y + (K : ℝ) * dist x y)) := by
    refine ⟨f o - e - (K : ℝ) * dist o x, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hd := mul_le_mul_of_nonneg_left (dist_triangle o x (y : X)) K.coe_nonneg
    linarith [hf o ho y y.property]
  constructor
  · apply LipschitzWith.of_le_add_mul K
    intro x y
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro z
    rw [sub_le_iff_le_add]
    calc
      profileEnvelopeOn S K f x ≤ f z + (K : ℝ) * dist x z := ciInf_le (hb x) z
      _ ≤ f z + (K : ℝ) * dist y z + (K : ℝ) * dist x y := by
        have hd := mul_le_mul_of_nonneg_left (dist_triangle x y (z : X)) K.coe_nonneg
        linarith
  · intro x hx
    constructor
    · exact le_ciInf (fun y : S => by linarith [hf x hx y y.property])
    · simpa [profileEnvelopeOn] using ciInf_le (hb x) (⟨x, hx⟩ : S)

end EnvelopeOn

section Compactness

variable {X : Type*} [MetricSpace X]

/-- The pointwise compact set of anchored profiles is also compact for
convergence on compact subsets, by Mathlib's Arzelà--Ascoli theorem. -/
theorem isCompact_anchored_profiles (o : X) (K : NNReal) (B : ℝ) :
    IsCompact {f : C(X, ℝ) | LipschitzWith K f ∧ |f o| ≤ B} := by
  let A : Set (X → ℝ) := {f | LipschitzWith K f ∧ |f o| ≤ B}
  have hAclosed : IsClosed A :=
    (isClosed_setOfPred_lipschitzWith K).inter
      (isClosed_le (continuous_apply o |>.abs) continuous_const)
  have hAcompact : IsCompact A := by
    apply (isCompact_pi_infinite (fun x =>
      isCompact_Icc (a := -(B + (K : ℝ) * dist x o))
        (b := B + (K : ℝ) * dist x o))).of_isClosed_subset hAclosed
    intro f hf x
    have h : |f x| ≤ B + (K : ℝ) * dist x o := by
      have hdist := hf.1.dist_le_mul x o
      rw [Real.dist_eq] at hdist
      have habs := abs_add_le (f x - f o) (f o)
      rw [sub_add_cancel] at habs
      linarith [hf.2]
    exact abs_le.mp h
  let S : Set C(X, ℝ) := {f | LipschitzWith K f ∧ |f o| ≤ B}
  have himage : ContinuousMap.toFun '' S = A := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      exact ⟨⟨f, hf.1.continuous⟩, hf, rfl⟩
  apply ArzelaAscoli.isCompact_of_equicontinuous S (himage.symm ▸ hAcompact)
  apply Metric.equicontinuous_of_continuity_modulus (fun r => (K : ℝ) * r)
  · simpa using (tendsto_const_nhds (x := (K : ℝ))).mul (tendsto_id :
      Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0))
  · intro x y g
    exact g.property.1.dist_le_mul x y

/-- Extract a single locally uniform limit from exactly Lipschitz profiles. -/
theorem exists_lipschitz_profile_limit [ProperSpace X]
    (o : X) (K : NNReal) (f : ℕ → X → ℝ) (B : ℝ)
    (hf : ∀ l, LipschitzWith K (f l)) (hB : ∀ l, |f l o| ≤ B) :
    ∃ g : X → ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧ LipschitzWith K g ∧
      |g o| ≤ B ∧ TendstoLocallyUniformly (fun l => f (s l)) g atTop := by
  let F (l : ℕ) : C(X, ℝ) := ⟨f l, (hf l).continuous⟩
  obtain ⟨g, hg, s, hs, hlim⟩ := (isCompact_anchored_profiles o K B).tendsto_subseq
    (fun l => show F l ∈ {g : C(X, ℝ) | LipschitzWith K g ∧ |g o| ≤ B}
      from ⟨hf l, hB l⟩)
  exact ⟨g, s, hs, hg.1, hg.2,
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim⟩

/-- Grid profiles with a uniform vanishing additive error have a common
locally uniform limit. No continuity of the finite profiles is assumed. -/
theorem exists_approximate_profile_limit [ProperSpace X]
    (o : X) (K : NNReal) (f : ℕ → X → ℝ) (e : ℕ → ℝ) (A B : ℝ)
    (he : ∀ l, 0 ≤ e l) (heA : ∀ l, e l ≤ A)
    (helim : Tendsto e atTop (𝓝 0))
    (hf : ∀ l x y, f l x ≤ f l y + (K : ℝ) * dist x y + e l)
    (hB : ∀ l, |f l o| ≤ B) :
    ∃ g : X → ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧ LipschitzWith K g ∧
      |g o| ≤ B ∧ TendstoLocallyUniformly (fun l => f (s l)) g atTop := by
  let : Nonempty X := ⟨o⟩
  let F (l : ℕ) := profileEnvelope K (f l)
  have hF (l : ℕ) : LipschitzWith K (F l) := profileEnvelope_lipschitz (hf l)
  have hbound (l : ℕ) (x : X) : f l x - e l ≤ F l x ∧ F l x ≤ f l x :=
    profileEnvelope_bounds (hf l) x
  have hFo (l : ℕ) : |F l o| ≤ B + A := by
    have hflo := abs_le.mp (hB l)
    have henv := hbound l o
    exact abs_le.mpr ⟨by linarith [heA l], by linarith [heA l, he l]⟩
  obtain ⟨g, s, hs, hg, _, hlim⟩ := exists_lipschitz_profile_limit o K F (B + A) hF hFo
  have helim' : Tendsto (fun l => e (s l)) atTop (𝓝 0) := helim.comp hs.tendsto_atTop
  have hflim : TendstoLocallyUniformly (fun l => f (s l)) g atTop := by
    apply Metric.tendstoLocallyUniformly_iff.mpr
    intro ε hε x
    obtain ⟨t, ht, Ht⟩ := Metric.tendstoLocallyUniformly_iff.mp hlim
      (ε / 2) (by positivity) x
    refine ⟨t, ht, ?_⟩
    filter_upwards [Ht, helim'.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))]
      with l hl hel y hy
    have hd : dist (F (s l) y) (f (s l) y) ≤ e (s l) := by
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [(hbound (s l) y).1],
        by linarith [(hbound (s l) y).2, he (s l)]⟩
    calc
      dist (g y) (f (s l) y) ≤ dist (g y) (F (s l) y) +
          dist (F (s l) y) (f (s l) y) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hl y hy) (hd.trans_lt hel)
      _ = ε := add_halves _
  refine ⟨g, s, hs, hg, ?_, hflim⟩
  exact le_of_tendsto ((hflim.tendstoLocallyUniformlyOn.tendsto_at
    (Set.mem_univ o)).abs) (Eventually.of_forall fun l => hB (s l))

/-- Compactness on the admissible depth domain, with a global Lipschitz
extension of the limiting profile for the characteristic-plane hypothesis. -/
theorem exists_approximate_profile_limit_on [ProperSpace X]
    (S : Set X) (o : X) (ho : o ∈ S) (K : NNReal)
    (f : ℕ → X → ℝ) (e : ℕ → ℝ) (A B : ℝ)
    (he : ∀ l, 0 ≤ e l) (heA : ∀ l, e l ≤ A)
    (helim : Tendsto e atTop (𝓝 0))
    (hf : ∀ l, ∀ x ∈ S, ∀ y ∈ S, f l x ≤ f l y + (K : ℝ) * dist x y + e l)
    (hB : ∀ l, |f l o| ≤ B) :
    ∃ g : X → ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧ LipschitzWith K g ∧
      |g o| ≤ B ∧ TendstoLocallyUniformlyOn (fun l => f (s l)) g atTop S := by
  let F (l : ℕ) := profileEnvelopeOn S K (f l)
  have hF (l : ℕ) := profileEnvelopeOn_spec ⟨o, ho⟩ (hf l)
  have hFo (l : ℕ) : |F l o| ≤ B + A := by
    have hflo := abs_le.mp (hB l)
    have henv := (hF l).2 o ho
    exact abs_le.mpr ⟨by linarith [heA l], by linarith [heA l, he l]⟩
  obtain ⟨g, s, hs, hg, _, hlim⟩ := exists_lipschitz_profile_limit o K F (B + A)
    (fun l => (hF l).1) hFo
  have helim' : Tendsto (fun l => e (s l)) atTop (𝓝 0) := helim.comp hs.tendsto_atTop
  have hflim : TendstoLocallyUniformlyOn (fun l => f (s l)) g atTop S := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε x hx
    obtain ⟨t, ht, Ht⟩ := Metric.tendstoLocallyUniformly_iff.mp hlim
      (ε / 2) (by positivity) x
    refine ⟨t ∩ S, inter_mem (nhdsWithin_le_nhds ht) self_mem_nhdsWithin, ?_⟩
    filter_upwards [Ht, helim'.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))]
      with l hl hel y hy
    have hd : dist (F (s l) y) (f (s l) y) ≤ e (s l) := by
      rw [Real.dist_eq]
      have henv := (hF (s l)).2 y hy.2
      exact abs_le.mpr ⟨by linarith [henv.1], by linarith [henv.2, he (s l)]⟩
    calc
      dist (g y) (f (s l) y) ≤ dist (g y) (F (s l) y) +
          dist (F (s l) y) (f (s l) y) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hl y hy.1) (hd.trans_lt hel)
      _ = ε := add_halves _
  refine ⟨g, s, hs, hg, ?_, hflim⟩
  exact le_of_tendsto ((hflim.tendsto_at ho).abs)
    (Eventually.of_forall fun l => hB (s l))

end Compactness

end Submission.Lib.BR3DepthProfiles
