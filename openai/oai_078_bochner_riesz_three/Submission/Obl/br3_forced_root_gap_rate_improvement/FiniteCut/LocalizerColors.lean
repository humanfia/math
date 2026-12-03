-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/LocalizerColors.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/LocalizerColors.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.RootPacking
import Submission.Obl.br3_kt_critical_incidence.MetricColoring

/-!
Fixed separation colors for the union of the earlier packet populations.
Each localizer has a bounded physical enlargement, and the localizer centers
are separated at their own coarser scales. The number of colors depends on
the enlargement and the two original color counts, before any precision,
localizer count, or packet count is chosen.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

/-- Enlarge a colored separation distance in normalized phase space.

Adapted from this LOT tree, o084, session x0308, branch x0308 at cc31c83,
`Submission/Obl/br3_gevrey_unit_population_moment/Packet/ShearColors.lean`,
`recolor_phase_space`. The packing input is the existing owned
`colored_phase_space_count`, and the coloring theorem is imported from o097. -/
theorem recolor_normalized_phase_space {I : Type*} [Fintype I] {J : ℕ}
    (col : I → Fin J) (V X : I → E2) {R : ℝ} (hR : 0 ≤ R)
    (hsep : ∀ i j, i ≠ j → col i = col j →
      1 ≤ ‖V i - V j‖ ∨ 1 ≤ ‖X i - X j‖) :
    ∃ f : I → Fin (⌈(J : ℝ) * (8 * R + 2) ^ 4⌉₊ + 1),
      ∀ i j, i ≠ j → f i = f j →
        R ≤ ‖V i - V j‖ ∨ R ≤ ‖X i - X j‖ := by
  classical
  letI : PseudoMetricSpace I :=
    PseudoMetricSpace.induced (fun i => (V i, X i)) inferInstance
  have hd (i j : I) : dist i j = max ‖V i - V j‖ ‖X i - X j‖ := by
    change dist (V i, X i) (V j, X j) = _
    simp only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  have hlocal (i : I) (_hi : i ∈ (Finset.univ : Finset I)) :
      ((Finset.univ : Finset I).filter (fun j => dist j i ≤ R)).card ≤
        ⌈(J : ℝ) * (8 * R + 2) ^ 4⌉₊ + 1 := by
    have hc := colored_phase_space_count
      (Finset.univ.filter (fun j => dist j i ≤ R)) V X col
      (by norm_num : (0 : ℝ) < 1) hR
      (fun j _ k _ hjk hcol => hsep j k hjk hcol) (V i) (X i)
      (fun j hj => by
        simpa only [mul_one] using
          (max_le_iff.mp (hd j i ▸ (Finset.mem_filter.mp hj).2)).1)
      (fun j hj => by
        simpa only [mul_one] using
          (max_le_iff.mp (hd j i ▸ (Finset.mem_filter.mp hj).2)).2)
    have hc' : ((Finset.univ : Finset I).filter (fun j => dist j i ≤ R)).card ≤
        ⌈(J : ℝ) * (8 * R + 2) ^ 4⌉₊ := by
      exact_mod_cast hc.trans (Nat.le_ceil _)
    exact hc'.trans (Nat.le_succ _)
  obtain ⟨f, hf⟩ :=
    Submission.Obl.br3_kt_critical_incidence.metric_coloring_of_local_card
      Finset.univ hR (Nat.succ_pos _) hlocal
  refine ⟨f, ?_⟩
  intro i j hij hcol
  have hh := hf i (Finset.mem_univ _) j (Finset.mem_univ _) hij hcol
  rw [hd] at hh
  exact (lt_max_iff.mp hh).imp le_of_lt le_of_lt

noncomputable def localizerColorCount (J : ℕ) (D : ℝ) : ℕ :=
  ⌈(J : ℝ) * (8 * (2 * D + 1) + 2) ^ 4⌉₊ + 1

/-- The full disjoint union of finite packet families is separated with a
fixed number of colors. Both physical scales are retained exactly. -/
theorem localizer_union_separation
    {I : Type*} [Fintype I] {K : I → Type*} [∀ j, Fintype (K j)]
    {J₀ J₁ : ℕ} (coarseCol : I → Fin J₀)
    (fineCol : ∀ j, K j → Fin J₁) (V₀ X₀ : I → E2)
    (V X : ∀ j, K j → E2) {sv sp ρ σ D : ℝ}
    (hsv : 0 < sv) (hsp : 0 < sp) (hρ : ρ ≤ sv) (hσ : σ ≤ sp)
    (hD : 0 ≤ D)
    (hcoarse : ∀ j k, j ≠ k → coarseCol j = coarseCol k →
      sv ≤ ‖V₀ j - V₀ k‖ ∨ sp ≤ ‖X₀ j - X₀ k‖)
    (hfine : ∀ j, ∀ i l : K j, i ≠ l → fineCol j i = fineCol j l →
      ρ ≤ ‖V j i - V j l‖ ∨ σ ≤ ‖X j i - X j l‖)
    (hV : ∀ j i, ‖V j i - V₀ j‖ ≤ D * sv)
    (hX : ∀ j i, ‖X j i - X₀ j‖ ≤ D * sp) :
    ∃ col : (Σ j, K j) → Fin (localizerColorCount J₀ D * J₁),
      ∀ p q, p ≠ q → col p = col q →
        ρ ≤ ‖V p.1 p.2 - V q.1 q.2‖ ∨ σ ≤ ‖X p.1 p.2 - X q.1 q.2‖ := by
  classical
  have hn {a : ℝ} (ha : 0 < a) (v w : E2) :
      ‖a⁻¹ • v - a⁻¹ • w‖ = ‖v - w‖ / a := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha]
    ring
  obtain ⟨f, hf⟩ := recolor_normalized_phase_space coarseCol
    (fun j => sv⁻¹ • V₀ j) (fun j => sp⁻¹ • X₀ j)
    (by positivity : 0 ≤ 2 * D + 1) (fun j k hjk hcol => by
      rw [hn hsv, hn hsp]
      exact (hcoarse j k hjk hcol).imp
        ((one_le_div hsv).mpr) ((one_le_div hsp).mpr))
  let col : (Σ j, K j) → Fin (localizerColorCount J₀ D * J₁) :=
    fun p => finProdFinEquiv (f p.1, fineCol p.1 p.2)
  refine ⟨col, ?_⟩
  rintro ⟨j, i⟩ ⟨k, l⟩ hne hcol
  have hpair := finProdFinEquiv.injective hcol
  have hcoarseCol : f j = f k := congrArg Prod.fst hpair
  have htriangle (p q a b : E2) :
      ‖p - q‖ ≤ ‖a - p‖ + ‖a - b‖ + ‖b - q‖ := by
    have heq : p - q = -(a - p) + (a - b) + (b - q) := by abel
    rw [heq]
    calc
      _ ≤ ‖-(a - p) + (a - b)‖ + ‖b - q‖ := norm_add_le _ _
      _ ≤ (‖-(a - p)‖ + ‖a - b‖) + ‖b - q‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by rw [norm_neg]
  by_cases hjk : j = k
  · subst k
    have hil : i ≠ l := by
      intro hil
      subst l
      exact hne rfl
    exact hfine j i l hil (congrArg Prod.snd hpair)
  · rcases hf j k hjk hcoarseCol with hv | hx
    · left
      rw [hn hsv] at hv
      have hv' := (le_div_iff₀ hsv).mp hv
      have htri := htriangle (V₀ j) (V₀ k) (V j i) (V k l)
      have hji := hV j i
      have hkl := hV k l
      nlinarith only [hv', htri, hji, hkl, hρ]
    · right
      rw [hn hsp] at hx
      have hx' := (le_div_iff₀ hsp).mp hx
      have htri := htriangle (X₀ j) (X₀ k) (X j i) (X k l)
      have hji := hX j i
      have hkl := hX k l
      nlinarith only [hx', htri, hji, hkl, hσ]

/-- The same colors may be reused in every time box. In particular, the
number of boxes is not included in the separation color count. -/
theorem localizer_union_separation_on_fibers
    {I T : Type*} [Fintype I] {K : I → Type*} [∀ j, Fintype (K j)]
    {J₀ J₁ : ℕ} (box : I → T) (coarseCol : I → Fin J₀)
    (fineCol : ∀ j, K j → Fin J₁) (V₀ X₀ : I → E2)
    (V X : ∀ j, K j → E2) {sv sp ρ σ D : ℝ}
    (hsv : 0 < sv) (hsp : 0 < sp) (hρ : ρ ≤ sv) (hσ : σ ≤ sp)
    (hD : 0 ≤ D)
    (hcoarse : ∀ j k, j ≠ k → box j = box k → coarseCol j = coarseCol k →
      sv ≤ ‖V₀ j - V₀ k‖ ∨ sp ≤ ‖X₀ j - X₀ k‖)
    (hfine : ∀ j, ∀ i l : K j, i ≠ l → fineCol j i = fineCol j l →
      ρ ≤ ‖V j i - V j l‖ ∨ σ ≤ ‖X j i - X j l‖)
    (hV : ∀ j i, ‖V j i - V₀ j‖ ≤ D * sv)
    (hX : ∀ j i, ‖X j i - X₀ j‖ ≤ D * sp) :
    ∃ col : (Σ j, K j) → Fin (localizerColorCount J₀ D * J₁),
      ∀ p q, p ≠ q → box p.1 = box q.1 → col p = col q →
        ρ ≤ ‖V p.1 p.2 - V q.1 q.2‖ ∨ σ ≤ ‖X p.1 p.2 - X q.1 q.2‖ := by
  classical
  let L (t : T) := {j : I // box j = t}
  have hex (t : T) : ∃ col : (Σ j : L t, K j.val) →
      Fin (localizerColorCount J₀ D * J₁),
      ∀ p q, p ≠ q → col p = col q →
        ρ ≤ ‖V p.1.val p.2 - V q.1.val q.2‖ ∨
          σ ≤ ‖X p.1.val p.2 - X q.1.val q.2‖ := by
    apply localizer_union_separation
      (fun j : L t => coarseCol j.val) (fun j : L t => fineCol j.val)
      (fun j : L t => V₀ j.val) (fun j : L t => X₀ j.val)
      (fun j : L t => V j.val) (fun j : L t => X j.val) hsv hsp hρ hσ hD
    · intro j k hjk hc
      exact hcoarse j.val k.val (fun h => hjk (Subtype.ext h))
        (j.property.trans k.property.symm) hc
    · exact fun j => hfine j.val
    · exact fun j => hV j.val
    · exact fun j => hX j.val
  choose f hf using hex
  let extended (t : T) (p : Σ j, K j) : Fin (localizerColorCount J₀ D * J₁) :=
    if h : box p.1 = t then f t ⟨⟨p.1, h⟩, p.2⟩
    else finProdFinEquiv (⟨0, Nat.succ_pos _⟩, fineCol p.1 p.2)
  let col (p : Σ j, K j) := extended (box p.1) p
  refine ⟨col, ?_⟩
  rintro ⟨j, i⟩ ⟨k, l⟩ hne hbox hcol
  have hc : extended (box j) ⟨j, i⟩ = extended (box j) ⟨k, l⟩ := by
    change extended (box j) ⟨j, i⟩ = extended (box k) ⟨k, l⟩ at hcol
    simpa only [← hbox] using hcol
  have hc' : f (box j) ⟨⟨j, rfl⟩, i⟩ = f (box j) ⟨⟨k, hbox.symm⟩, l⟩ := by
    simpa only [extended, dif_pos rfl, dif_pos hbox.symm] using hc
  exact hf (box j) ⟨⟨j, rfl⟩, i⟩ ⟨⟨k, hbox.symm⟩, l⟩
    (fun h => hne (congrArg (fun p : Σ j : L (box j), K j.val =>
      (⟨p.1.val, p.2⟩ : Σ j, K j)) h)) hc'

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
