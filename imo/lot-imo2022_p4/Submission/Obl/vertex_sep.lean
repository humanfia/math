import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.vertex_sep`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.vertex_sep`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/vertex_sep/`
belong to this obligation.
-/

namespace Submission.Obl.vertex_sep

/-- Auxiliary separation lemma at one vertex: if `T` and `E` are strictly on the same side of
the line `AB`, and `T` and `B` are strictly on the same side of the line `AE`, then the line
`AT` strictly separates `B` and `E`.  (Equivalently, if `T` lies strictly inside the angle
`BAE`, then the ray `AT` crosses the open segment `BE`.)

The proof works in the affine span of `A, B, E, T` only, so no dimension hypothesis is
needed.  Writing `b = B -ᵥ A`, `e = E -ᵥ A`, `t = T -ᵥ A`, the two same-side hypotheses give
`e - c • b = r • t` and `b - c' • e = s • t` with `r > 0` and `s > 0`.  Eliminating `t` and
using that `b` and `t` are linearly independent yields `c = -r / s < 0`, which exhibits `E` as
`c • (B -ᵥ A)` plus a point of the line `AT`, with a negative coefficient. -/
lemma sep {V Pt : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V Pt]
    {A B E T : Pt}
    (h1 : (line[ℝ, A, B]).SSameSide T E)
    (h2 : (line[ℝ, A, E]).SSameSide T B) :
    (line[ℝ, A, T]).SOppSide B E := by
  set b : V := B -ᵥ A with hb_def
  set e : V := E -ᵥ A with he_def
  set t : V := T -ᵥ A with ht_def
  have hT_not : T ∉ line[ℝ, A, B] := h1.left_notMem
  have hE_not : E ∉ line[ℝ, A, B] := h1.right_notMem
  have hB_not : B ∉ line[ℝ, A, E] := h2.right_notMem
  -- `B` and `A` are distinct.
  have hb_ne : b ≠ 0 := by
    intro hb0
    apply hB_not
    have hBA : B = A := by
      have h0 : B -ᵥ A = 0 := by rw [← hb_def]; exact hb0
      exact vsub_eq_zero_iff_eq.1 h0
    rw [hBA]
    exact left_mem_affineSpan_pair ℝ A E
  -- `t` is not a multiple of `b`.
  have ht_not_span : t ∉ Submodule.span ℝ ({b} : Set V) := by
    intro ht
    rw [Submodule.mem_span_singleton] at ht
    obtain ⟨q, hq⟩ := ht
    apply hT_not
    have hT : T = q • b +ᵥ A := by
      rw [show T = t +ᵥ A from by rw [ht_def]; exact (vsub_vadd T A).symm]
      rw [← hq]
    rw [hT, hb_def]
    exact (vadd_left_mem_affineSpan_pair (p₁ := A) (p₂ := B)).2 ⟨q, rfl⟩
  -- First same-side hypothesis: `T` and `E` on the same side of `line AB`.
  obtain ⟨-, -, p, hp, hray⟩ :=
    (AffineSubspace.sSameSide_iff_exists_left (p₁ := A) (left_mem_affineSpan_pair ℝ A B)).1 h1
  have hp' : (p -ᵥ A) +ᵥ A ∈ line[ℝ, A, B] := by rwa [vsub_vadd]
  obtain ⟨c, hc⟩ := (vadd_left_mem_affineSpan_pair (p₁ := A) (p₂ := B)).1 hp'
  rw [← hb_def] at hc
  have hp_eq : p = c • b +ᵥ A := by
    rw [← vsub_vadd p A, ← hc]
  have hray' : SameRay ℝ t (e - c • b) := by
    have hEp : E -ᵥ p = e - c • b := by
      rw [hp_eq, vsub_vadd_eq_vsub_sub, ← he_def]
    rw [ht_def, ← hEp]
    exact hray
  have hec_ne : e - c • b ≠ 0 := by
    intro h0
    apply hE_not
    have he_eq : e = c • b := sub_eq_zero.1 h0
    have hE : E = c • b +ᵥ A := by
      rw [← vsub_vadd E A, ← he_def, he_eq]
    rw [hE, hb_def]
    exact (vadd_left_mem_affineSpan_pair (p₁ := A) (p₂ := B)).2 ⟨c, rfl⟩
  have ht_ne : t ≠ 0 := by
    intro h0
    apply hT_not
    have hT : T = A := by
      rw [show T = t +ᵥ A from by rw [ht_def]; exact (vsub_vadd T A).symm]
      rw [h0, zero_vadd]
    rw [hT]
    exact left_mem_affineSpan_pair ℝ A B
  obtain ⟨r, hr_pos, hr_eq⟩ := hray'.exists_pos_left ht_ne hec_ne
  -- `e = c • b + r • t` with `r > 0`.
  have heq1 : e = c • b + r • t := by
    have h : r • t + c • b = e := eq_sub_iff_add_eq.1 hr_eq
    rw [add_comm] at h
    exact h.symm
  -- Second same-side hypothesis: `T` and `B` on the same side of `line AE`.
  have h2' : (line[ℝ, A, E]).SSameSide T B := by
    simpa [Set.pair_comm] using h2
  obtain ⟨-, -, p₂, hp₂, hray₂⟩ :=
    (AffineSubspace.sSameSide_iff_exists_left (p₁ := A) (left_mem_affineSpan_pair ℝ A E)).1 h2'
  have hp₂' : (p₂ -ᵥ A) +ᵥ A ∈ line[ℝ, A, E] := by rwa [vsub_vadd]
  obtain ⟨c', hc'⟩ := (vadd_left_mem_affineSpan_pair (p₁ := A) (p₂ := E)).1 hp₂'
  rw [← he_def] at hc'
  have hp₂_eq : p₂ = c' • e +ᵥ A := by
    rw [← vsub_vadd p₂ A, ← hc']
  have hbp_ne : B -ᵥ p₂ ≠ 0 := by
    intro h0
    apply hB_not
    have hBp : B = p₂ := vsub_eq_zero_iff_eq.1 h0
    rw [hBp]
    exact hp₂
  obtain ⟨s, hs_pos, hs_eq⟩ := hray₂.exists_pos_left ht_ne hbp_ne
  have hBp2 : B -ᵥ p₂ = b - c' • e := by
    rw [← vsub_sub_vsub_cancel_right B p₂ A, ← hb_def, ← hc']
  -- `s • t = b - c' • e` with `s > 0`.
  have hs_eq' : s • t = b - c' • e := by
    have h1 : s • t = B -ᵥ p₂ := by rw [ht_def]; exact hs_eq
    rw [h1, hBp2]
  -- Eliminate `t`: `(s + c' * r) • t = (1 - c' * c) • b`.
  have hkey : (s + c' * r) • t = (1 - c' * c) • b := by
    rw [heq1] at hs_eq'
    rw [smul_add, smul_smul, smul_smul] at hs_eq'
    rw [show b - ((c' * c) • b + (c' * r) • t) = (1 - c' * c) • b - (c' * r) • t from by
      rw [sub_add_eq_sub_sub, sub_smul, one_smul]] at hs_eq'
    rw [eq_sub_iff_add_eq, ← add_smul] at hs_eq'
    exact hs_eq'
  -- Since `t` is not a multiple of `b`, the coefficient of `t` must vanish.
  have hsc : s + c' * r = 0 := by
    by_contra hne
    apply ht_not_span
    rw [Submodule.mem_span_singleton]
    refine ⟨(s + c' * r)⁻¹ * (1 - c' * c), ?_⟩
    rw [mul_smul, ← hkey, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hc'c : c' * c = 1 := by
    have h0 : (1 - c' * c) • b = 0 := by
      rw [← hkey, hsc, zero_smul]
    have h1' : 1 - c' * c = 0 := (smul_eq_zero.1 h0).resolve_right hb_ne
    linarith
  have hc'_ne : c' ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc'c
    exact zero_ne_one hc'c
  have hc'_neg : c' < 0 := by
    have hs_eq'' : s = -(c' * r) := by linarith
    nlinarith [hs_pos, hr_pos]
  -- The desired negative coefficient.
  have hc_neg : c < 0 := by
    nlinarith [hc'_neg, hc'c]
  have hb_not_span_t : b ∉ Submodule.span ℝ ({t} : Set V) := by
    intro hbmem
    rw [Submodule.mem_span_singleton] at hbmem
    obtain ⟨q, hq⟩ := hbmem
    rcases eq_or_ne q 0 with hq0 | hq0
    · rw [hq0, zero_smul] at hq
      exact hb_ne hq.symm
    · apply ht_not_span
      rw [Submodule.mem_span_singleton]
      refine ⟨q⁻¹, ?_⟩
      rw [← hq, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  have hB_not_T : B ∉ line[ℝ, A, T] := by
    intro hBmem
    apply hb_not_span_t
    rw [Submodule.mem_span_singleton]
    have hmem : (B -ᵥ A) +ᵥ A ∈ line[ℝ, A, T] := by rwa [vsub_vadd]
    obtain ⟨q, hq⟩ := (vadd_left_mem_affineSpan_pair (p₁ := A) (p₂ := T)).1 hmem
    exact ⟨q, by rw [ht_def, hb_def]; exact hq⟩
  have hE_not_T : E ∉ line[ℝ, A, T] := by
    intro hEmem
    apply hb_not_span_t
    rw [Submodule.mem_span_singleton]
    have hmem : (E -ᵥ A) +ᵥ A ∈ line[ℝ, A, T] := by rwa [vsub_vadd]
    obtain ⟨q, hq⟩ := (vadd_left_mem_affineSpan_pair (p₁ := A) (p₂ := T)).1 hmem
    have hq' : q • t = e := by rw [ht_def, he_def]; exact hq
    have hcb : c • b = (q - r) • t := by
      have hq'' : q • t = c • b + r • t := by rw [← heq1, hq']
      calc c • b = (c • b + r • t) - r • t := by abel
        _ = q • t - r • t := by rw [← hq'']
        _ = (q - r) • t := by rw [sub_smul]
    have hc_ne : c ≠ 0 := ne_of_lt hc_neg
    refine ⟨c⁻¹ * (q - r), ?_⟩
    rw [mul_smul, ← hcb, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have hmem : E ∈ { y | (line[ℝ, A, T]).SOppSide B y } := by
    rw [AffineSubspace.setOfPred_sOppSide_eq_image2 hB_not_T (left_mem_affineSpan_pair ℝ A T)]
    rw [Set.mem_image2]
    refine ⟨c, hc_neg, r • t +ᵥ A, ?_, ?_⟩
    · exact (vadd_left_mem_affineSpan_pair (p₁ := A) (p₂ := T)).2 ⟨r, by rw [ht_def]⟩
    · rw [← hb_def, ← vadd_assoc, vadd_eq_add, ← heq1, he_def, vsub_vadd]
  simpa using hmem

end Submission.Obl.vertex_sep

theorem Submission.vertex_sep : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] {A B C D E T : Pt}, ((line[ℝ, A, B]).SSameSide C D ∧ (line[ℝ, A, B]).SSameSide D E) → ((line[ℝ, B, C]).SSameSide D E ∧ (line[ℝ, B, C]).SSameSide E A) → ((line[ℝ, C, D]).SSameSide E A ∧ (line[ℝ, C, D]).SSameSide A B) → ((line[ℝ, D, E]).SSameSide A B ∧ (line[ℝ, D, E]).SSameSide B C) → ((line[ℝ, E, A]).SSameSide B C ∧ (line[ℝ, E, A]).SSameSide C D) → ((line[ℝ, A, B]).SSameSide T C ∧ (line[ℝ, B, C]).SSameSide T D ∧ (line[ℝ, C, D]).SSameSide T E ∧ (line[ℝ, D, E]).SSameSide T A ∧ (line[ℝ, E, A]).SSameSide T B) → (line[ℝ, A, T]).SOppSide B E ∧ (line[ℝ, C, T]).SOppSide B D ∧ (line[ℝ, D, T]).SOppSide C E := by
  intro V Pt _ _ _ _ _ A B C D E T h1 h2 h3 h4 h5 h6
  obtain ⟨hAB_CD, hAB_DE⟩ := h1
  obtain ⟨hBC_DE, hBC_EA⟩ := h2
  obtain ⟨hCD_EA, hCD_AB⟩ := h3
  obtain ⟨hDE_AB, hDE_BC⟩ := h4
  obtain ⟨hEA_BC, hEA_CD⟩ := h5
  obtain ⟨hAB_T, hBC_T, hCD_T, hDE_T, hEA_T⟩ := h6
  -- At `A`: the segment `BE` crosses `line AT`.
  have hAB_TE : (line[ℝ, A, B]).SSameSide T E := (hAB_T.trans hAB_CD).trans hAB_DE
  have hAE_TB : (line[ℝ, A, E]).SSameSide T B := by simpa [Set.pair_comm] using hEA_T
  -- At `C`: the segment `BD` crosses `line CT`.
  have hCB_TD : (line[ℝ, C, B]).SSameSide T D := by simpa [Set.pair_comm] using hBC_T
  have hCD_TB : (line[ℝ, C, D]).SSameSide T B := (hCD_T.trans hCD_EA).trans hCD_AB
  -- At `D`: the segment `CE` crosses `line DT`.
  have hDC_TE : (line[ℝ, D, C]).SSameSide T E := by simpa [Set.pair_comm] using hCD_T
  have hDE_TC : (line[ℝ, D, E]).SSameSide T C := (hDE_T.trans hDE_AB).trans hDE_BC
  exact ⟨Submission.Obl.vertex_sep.sep hAB_TE hAE_TB,
    Submission.Obl.vertex_sep.sep hCB_TD hCD_TB,
    Submission.Obl.vertex_sep.sep hDC_TE hDE_TC⟩
