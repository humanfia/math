-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part5.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part4

/-! Furstenberg bush estimate: dependency-ordered adaptation of accepted LOT code.
Each declaration keeps its exact returned provenance. The namespaces are owned
by this obligation. Simp registrations are local; decidability helpers are
transparent abbreviations. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

noncomputable section WZAdaptation
attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_zero
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.triple_sel_nf_of_between, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Triples.lean:42-47, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem triple_sel_nf_of_between (u v w : ℝ) (h1 : min u w ≤ v) (h2 : v ≤ max u w) :
    (min u w ≤ v ∧ v ≤ max u w ∧ |v - u| ≤ |v - w|) ∨
      (min w u ≤ v ∧ v ≤ max w u ∧ |v - w| ≤ |v - u|) := by
  rcases le_total |v - u| |v - w| with h | h
  · exact Or.inl ⟨h1, h2, h⟩
  · exact Or.inr ⟨by rwa [min_comm], by rwa [max_comm], h⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.triple_sel_six, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Triples.lean:49-63, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Among the six orderings of three points, one is a `NearFirst` pattern. -/
theorem triple_sel_six {α : Type*} (x : α → ℝ) (a p b : α) :
    NearFirst x a p b ∨ NearFirst x b p a ∨ NearFirst x p a b ∨ NearFirst x b a p ∨
      NearFirst x a b p ∨ NearFirst x p b a := by
  unfold NearFirst
  rcases triple_sel_median (x a) (x p) (x b) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases triple_sel_nf_of_between (x p) (x a) (x b) h1 h2 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases triple_sel_nf_of_between (x a) (x p) (x b) h1 h2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases triple_sel_nf_of_between (x a) (x b) (x p) h1 h2 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.triple_selection, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Triples.lean:289-380, lib da2150fe199f.
-- The hypotheses `hx` (distinct positions) and `hbig` are not needed by this proof: the count of
-- patterns includes degenerate triples, which gives `m ^ 3 / 6` patterns per `q` directly.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

set_option linter.unusedVariables false in
/-- **Selection of a popular pattern triple.** -/
theorem triple_selection {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (Q₀ : Finset β) (x : α → ℝ) (N : α → β → Prop)
    [∀ p q, Decidable (N p q)] {τ c : ℝ} (hτ : 0 < τ) (hA : A.Nonempty)
    (hx : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → x a ≠ x b)
    (hdeg : ∀ p ∈ A, τ ≤ ((Q₀.filter (fun q => N p q)).card : ℝ))
    (hbig : 4 * (Q₀.card : ℝ) ≤ A.card * τ)
    (hclose : (((A ×ˢ A).filter (fun ab => |x ab.1 - x ab.2| < c)).card : ℝ) ≤
        (τ / Q₀.card) ^ 3 / 96 * (A.card : ℝ) ^ 2) :
    ∃ p₁ ∈ A, ∃ p₂ ∈ A, ∃ Q ⊆ Q₀, ∃ H ⊆ A,
      c ≤ |x p₂ - x p₁| ∧
      (∀ q ∈ Q, N p₁ q ∧ N p₂ q) ∧
      (τ / Q₀.card) ^ 3 / 384 * (Q₀.card : ℝ) ≤ Q.card ∧
      (τ / Q₀.card) ^ 3 / 384 * (A.card : ℝ) ≤ H.card ∧
      ∀ p ∈ H, NearFirst x p₁ p p₂ ∧
        (τ / Q₀.card) ^ 3 / 384 * (Q.card : ℝ) ≤ ((Q.filter (fun q => N p q)).card : ℝ) := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hnpos : (0 : ℝ) < (Q₀.card : ℝ) := by
    have h1 := hdeg a₀ ha₀
    have h2 : ((Q₀.filter (fun q => N a₀ q)).card : ℝ) ≤ Q₀.card := by
      exact_mod_cast Finset.card_filter_le _ _
    linarith
  have hmpos : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨a₀, ha₀⟩
  have hlow := triple_sel_lower A Q₀ (fun q a => if N a q then (1 : ℝ) else 0)
    (fun a p b => if NearFirst x a p b then (1 : ℝ) else 0)
    (fun q a => by split_ifs <;> norm_num)
    (fun a p b => triple_sel_ite_six _ _ _ _ _ _ (triple_sel_six x a p b)) hτ.le
    (fun a ha => by
      have h := hdeg a ha
      rwa [Finset.natCast_card_filter] at h)
  obtain ⟨θ, hθ_def⟩ : ∃ θ : ℝ, θ = τ / (Q₀.card : ℝ) := ⟨_, rfl⟩
  rw [← hθ_def] at hclose ⊢
  have hθpos : 0 < θ := hθ_def ▸ div_pos hτ hnpos
  have hτθ : τ = θ * Q₀.card := by rw [hθ_def]; field_simp
  have hT : (A.card : ℝ) ^ 3 * θ ^ 3 * Q₀.card ≤ 6 * ∑ a ∈ A, ∑ b ∈ A,
      ∑ p ∈ A.filter (fun p => NearFirst x a p b),
        (((Q₀.filter (fun q => N a q ∧ N b q)).filter (fun q => N p q)).card : ℝ) := by
    have hsum_eq : ∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ A.filter (fun p => NearFirst x a p b),
        (((Q₀.filter (fun q => N a q ∧ N b q)).filter (fun q => N p q)).card : ℝ) =
        ∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ A, ∑ q ∈ Q₀, (if N a q then (1 : ℝ) else 0) *
          (if N p q then 1 else 0) * (if N b q then 1 else 0) *
          (if NearFirst x a p b then 1 else 0) :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
        triple_sel_phi_eq A Q₀ x N a b))
    rw [hsum_eq]
    have h1 : (Q₀.card : ℝ) ^ 2 * ((A.card : ℝ) ^ 3 * θ ^ 3 * Q₀.card) ≤
        (Q₀.card : ℝ) ^ 2 * (6 * ∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ A, ∑ q ∈ Q₀,
          (if N a q then (1 : ℝ) else 0) * (if N p q then 1 else 0) *
          (if N b q then 1 else 0) * (if NearFirst x a p b then 1 else 0)) := by
      calc _ = ((A.card : ℝ) * τ) ^ 3 := by rw [hτθ]; ring
        _ ≤ _ := hlow
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 (pow_pos hnpos 2)
  obtain ⟨a, ha, b, hb, hfar, hQbig, hΦbig⟩ :=
    triple_sel_key A Q₀ x N hθpos hmpos hnpos hT hclose
  set Q := Q₀.filter (fun q => N a q ∧ N b q) with hQ_def
  have hκpos : 0 < θ ^ 3 / 384 := div_pos (pow_pos hθpos 3) (by norm_num)
  have hQpos : (0 : ℝ) < (Q.card : ℝ) := lt_of_lt_of_le (mul_pos hκpos hnpos) hQbig
  have hsplit := Finset.sum_filter_add_sum_filter_not (A.filter (fun p => NearFirst x a p b))
    (fun p => θ ^ 3 / 384 * (Q.card : ℝ) ≤ ((Q.filter (fun q => N p q)).card : ℝ))
    (fun p => ((Q.filter (fun q => N p q)).card : ℝ))
  have h2 : ∑ p ∈ (A.filter (fun p => NearFirst x a p b)).filter
      (fun p => ¬ (θ ^ 3 / 384 * (Q.card : ℝ) ≤ ((Q.filter (fun q => N p q)).card : ℝ))),
      ((Q.filter (fun q => N p q)).card : ℝ) ≤ (A.card : ℝ) * (θ ^ 3 / 384 * Q.card) := by
    calc _ ≤ ∑ p ∈ (A.filter (fun p => NearFirst x a p b)).filter
          (fun p => ¬ (θ ^ 3 / 384 * (Q.card : ℝ) ≤ ((Q.filter (fun q => N p q)).card : ℝ))),
          θ ^ 3 / 384 * (Q.card : ℝ) :=
          Finset.sum_le_sum (fun p hp => (not_le.mp (Finset.mem_filter.mp hp).2).le)
      _ = (((A.filter (fun p => NearFirst x a p b)).filter
          (fun p => ¬ (θ ^ 3 / 384 * (Q.card : ℝ) ≤
            ((Q.filter (fun q => N p q)).card : ℝ)))).card : ℝ) *
          (θ ^ 3 / 384 * Q.card) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * (θ ^ 3 / 384 * Q.card) := by
          apply mul_le_mul_of_nonneg_right _ (mul_pos hκpos hQpos).le
          exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
  set H := (A.filter (fun p => NearFirst x a p b)).filter
    (fun p => θ ^ 3 / 384 * (Q.card : ℝ) ≤ ((Q.filter (fun q => N p q)).card : ℝ)) with hH_def
  have h1 : ∑ p ∈ H, ((Q.filter (fun q => N p q)).card : ℝ) ≤ (H.card : ℝ) * Q.card := by
    calc _ ≤ ∑ p ∈ H, (Q.card : ℝ) :=
          Finset.sum_le_sum (fun p _ => by exact_mod_cast Finset.card_filter_le _ _)
      _ = (H.card : ℝ) * Q.card := by rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : θ ^ 3 / 384 * (A.card : ℝ) * Q.card ≤ (H.card : ℝ) * Q.card := by
    linarith
  refine ⟨a, ha, b, hb, Q, Finset.filter_subset _ _, H,
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), hfar, ?_, hQbig,
    le_of_mul_le_mul_right h3 hQpos, ?_⟩
  · intro q hq
    exact (Finset.mem_filter.mp hq).2
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp hp1).2, hp2⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_core, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:390-498, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- From a rich, separated, Frostman family `A₁` on the line, each point joined to many points
on the side `s`, the `HalfConfig` with `K = r ^ (-1000 κ)` and `c = r ^ (1000 κ)`. -/
theorem asm_core {r ε₀ η κ : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) (hηκ : η ≤ κ) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 1000)
    (hr1 : r ≤ 1) (hu : 10 ^ 12 * r ^ κ ≤ 1)
    {s p₀ : E2} {A₀ A₁ : Finset E2} {N : E2 → E2 → Prop} [∀ p q, Decidable (N p q)]
    (hs : ‖s‖ = 1) (hp₀ : ‖p₀‖ ≤ 4) (hA₁P : A₁ ⊆ P)
    (hacross : ∀ p ∈ A₁, |SP.acrossCoord s p₀ p| ≤ 9 * r)
    (hsep : ∀ p ∈ A₁, ∀ p' ∈ A₁, p ≠ p' →
      r ≤ |SP.alongCoord s p₀ p - SP.alongCoord s p₀ p'|)
    (hfrost : ∀ x ρ : ℝ, r ≤ ρ →
      ((A₁.filter (fun p => |SP.alongCoord s p₀ p - x| ≤ ρ)).card : ℝ) ≤
        r ^ (-(100 * κ)) * ρ ^ (1 / 2 : ℝ) * (A₀.card : ℝ))
    (hA₀card : r ^ (-(1 / 2) + 100 * κ) ≤ (A₀.card : ℝ))
    (hA₀A₁ : (A₀.card : ℝ) ≤ 2 * (A₁.card : ℝ))
    (hN : ∀ p q, N p q → (∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r) ∧
      r ^ (900 * κ) ≤ inner ℝ (q - p₀) s)
    (hdeg : ∀ p ∈ A₁, r ^ (-1 + 100 * κ) / 4 ≤ ((P.filter (fun q => N p q)).card : ℝ)) :
    ∃ (p₁ p₂ : E2) (H Q : Finset E2) (Qh : E2 → Finset E2),
      SP.HalfConfig r (r ^ (-(1000 * κ))) (r ^ (1000 * κ)) s p₀ p₁ p₂ H Q (bushOf D) Qh := by
  have hr := h.r_pos
  -- the size of `P`
  have hPle : (P.card : ℝ) ≤ r ^ (-η) * (8 / r) := asm_P_card_le h (by linarith)
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr h.P_ne
  -- the degree `τ`
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = r ^ (-1 + 100 * κ) / 4 := ⟨_, rfl⟩
  rw [← hτ] at hdeg
  have hτpos : 0 < τ := by rw [hτ]; positivity
  -- `A₁` is large
  have hA₀pos : (0 : ℝ) < A₀.card := lt_of_lt_of_le (Real.rpow_pos_of_pos hr _) hA₀card
  have hA₁pos : (0 : ℝ) < A₁.card := by linarith
  have hA₁ne : A₁.Nonempty := Finset.card_pos.mp (by exact_mod_cast hA₁pos)
  -- Frostman relative to `A₁`
  have hfrost₁ : ∀ x ρ : ℝ, r ≤ ρ →
      ((A₁.filter (fun p => |SP.alongCoord s p₀ p - x| ≤ ρ)).card : ℝ) ≤
        (2 * r ^ (-(100 * κ))) * ρ ^ (1 / 2 : ℝ) * (A₁.card : ℝ) := by
    intro x ρ hρ
    have h1 := hfrost x ρ hρ
    have h2 : 0 ≤ r ^ (-(100 * κ)) * ρ ^ (1 / 2 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (hr.le.trans hρ) _)
    calc _ ≤ _ := h1
      _ ≤ r ^ (-(100 * κ)) * ρ ^ (1 / 2 : ℝ) * (2 * (A₁.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hA₀A₁ h2
      _ = _ := by ring
  -- the separation `c`
  have hc64 : 64 * r ≤ r ^ (900 * κ) := asm_num_c hr hr1 hκ1 hu
  -- `hbig`
  have hbig : 4 * (P.card : ℝ) ≤ A₁.card * τ := by
    have h1 := asm_num_big hr hr1 hκ1 hηκ hu
    have h2 : r ^ (-(1 / 2) + 100 * κ) / 2 ≤ A₁.card := by linarith
    calc 4 * (P.card : ℝ) ≤ 4 * (r ^ (-η) * (8 / r)) := by linarith
      _ ≤ r ^ (-(1 / 2) + 100 * κ) / 2 * (r ^ (-1 + 100 * κ) / 4) := h1
      _ ≤ A₁.card * τ := by rw [hτ]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  -- the density `θ = τ / #P`
  have hθ₀ : r ^ (101 * κ) / 32 ≤ τ / P.card := by
    rw [le_div_iff₀ hPpos]
    have h1 := asm_num_theta hr hr1 hηκ
    have h2 : 0 ≤ r ^ (101 * κ) / 32 := by positivity
    calc r ^ (101 * κ) / 32 * P.card ≤ r ^ (101 * κ) / 32 * (r ^ (-η) * (8 / r)) :=
          mul_le_mul_of_nonneg_left hPle h2
      _ ≤ r ^ (-1 + 100 * κ) / 4 := h1
      _ = τ := hτ.symm
  have hθ₀3 : (r ^ (101 * κ) / 32) ^ 3 / 384 ≤ (τ / P.card) ^ 3 / 384 := by
    have := pow_le_pow_left₀ (by positivity) hθ₀ 3
    linarith
  -- `hclose`
  have hclose : (((A₁ ×ˢ A₁).filter (fun ab => |SP.alongCoord s p₀ ab.1 -
      SP.alongCoord s p₀ ab.2| < r ^ (900 * κ))).card : ℝ) ≤
        (τ / P.card) ^ 3 / 96 * (A₁.card : ℝ) ^ 2 := by
    have h1 := asm_close_pairs (SP.alongCoord s p₀)
      (fun a _ => hfrost₁ (SP.alongCoord s p₀ a) (r ^ (900 * κ)) (by linarith))
    have h2 := asm_num_close hr hr1 hκ hu
    have h3 : (r ^ (101 * κ) / 32) ^ 3 / 96 ≤ (τ / P.card) ^ 3 / 96 := by
      have := pow_le_pow_left₀ (by positivity) hθ₀ 3
      linarith
    have hA2 : (0 : ℝ) ≤ (A₁.card : ℝ) ^ 2 := by positivity
    calc _ ≤ _ := h1
      _ = (2 * r ^ (-(100 * κ)) * (r ^ (900 * κ)) ^ (1 / 2 : ℝ)) * (A₁.card : ℝ) ^ 2 := by ring
      _ ≤ (τ / P.card) ^ 3 / 96 * (A₁.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (h2.trans h3) hA2
  -- distinct positions
  have hx : ∀ a ∈ A₁, ∀ b ∈ A₁, a ≠ b → SP.alongCoord s p₀ a ≠ SP.alongCoord s p₀ b := by
    intro a ha b hb hne heq
    have := hsep a ha b hb hne
    rw [heq, sub_self, abs_zero] at this
    linarith
  obtain ⟨p₁, hp₁, p₂, hp₂, Q, hQP, H, hHA, hgap, hQN, hQcard, hHcard, hH⟩ :=
    triple_selection A₁ P (SP.alongCoord s p₀) N hτpos hA₁ne hx hdeg hbig hclose
  -- the numerical side conditions
  have hθpos : 0 < τ / P.card := div_pos hτpos hPpos
  have hKη : r ^ (-η) ≤ r ^ (-(1000 * κ)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hcc : r ^ (1000 * κ) ≤ r ^ (900 * κ) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hfrostK : 2 * r ^ (-(100 * κ)) ≤ r ^ (-(1000 * κ)) * ((τ / P.card) ^ 3 / 384) :=
    (asm_num_frost hr hr1 hκ hu).trans
      (mul_le_mul_of_nonneg_left hθ₀3 (Real.rpow_nonneg hr.le _))
  have hmany : (r ^ (-(1000 * κ)))⁻¹ * r⁻¹ ≤ (τ / P.card) ^ 3 / 384 * (P.card : ℝ) := by
    have h1 := asm_num_many hr hr1 hκ hηκ hu
    have h2 : 0 ≤ r ^ (η - 1) := Real.rpow_nonneg hr.le _
    have h3 : 0 ≤ (τ / P.card) ^ 3 / 384 := by positivity
    calc _ ≤ (r ^ (101 * κ) / 32) ^ 3 / 384 * r ^ (η - 1) := h1
      _ ≤ (τ / P.card) ^ 3 / 384 * r ^ (η - 1) := mul_le_mul_of_nonneg_right hθ₀3 h2
      _ ≤ (τ / P.card) ^ 3 / 384 * (P.card : ℝ) := mul_le_mul_of_nonneg_left h.P_card h3
  have hdense : (r ^ (-(1000 * κ)))⁻¹ ≤ (τ / P.card) ^ 3 / 384 :=
    (asm_num_dense hr hr1 hκ hu).trans hθ₀3
  exact ⟨p₁, p₂, H, Q, fun p => Q.filter (fun q => N p q),
    asm_config h hs hp₀ hA₁P hp₁ hp₂ hQP hHA hacross hsep hfrost₁ hN hgap hQN hQcard hHcard hH
      hKη hcc hθpos hA₁ne hfrostK hmany hdense⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_side, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:502-565, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The side `s ∈ {n, -n}`: the data along `n` transfer to `s`. -/
theorem asm_side {r ε₀ η κ : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) (hηκ : η ≤ κ) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 1000)
    (hr1 : r ≤ 1) (hu : 10 ^ 12 * r ^ κ ≤ 1)
    {n s p₀ : E2} {A₀ A₁ : Finset E2} (hsn : s = n ∨ s = -n)
    (hn : ‖n‖ = 1) (hp₀ : ‖p₀‖ ≤ 4) (hA₀P : A₀ ⊆ P) (hA₁ : A₁ ⊆ A₀)
    (hacross : ∀ p ∈ A₀, |SP.acrossCoord n p₀ p| ≤ 9 * r)
    (hsep : ∀ p ∈ A₀, ∀ p' ∈ A₀, p ≠ p' →
      r ≤ |SP.alongCoord n p₀ p - SP.alongCoord n p₀ p'|)
    (hfrost : ∀ x ρ : ℝ, r ≤ ρ →
      ((A₀.filter (fun p => |SP.alongCoord n p₀ p - x| ≤ ρ)).card : ℝ) ≤
        r ^ (-(100 * κ)) * ρ ^ (1 / 2 : ℝ) * (A₀.card : ℝ))
    (hA₀card : r ^ (-(1 / 2) + 100 * κ) ≤ (A₀.card : ℝ))
    (hA₀A₁ : (A₀.card : ℝ) ≤ 2 * (A₁.card : ℝ))
    (hdeg : ∀ p ∈ A₁, r ^ (-1 + 100 * κ) / 4 ≤
      ((P.filter (asm_N D r (r ^ (20 * κ)) (r ^ (900 * κ)) p₀ s p)).card : ℝ)) :
    ∃ (p₁ p₂ : E2) (H Q : Finset E2) (Qh : E2 → Finset E2),
      SP.HalfConfig r (r ^ (-(1000 * κ))) (r ^ (1000 * κ)) s p₀ p₁ p₂ H Q (bushOf D) Qh := by
  have hs : ‖s‖ = 1 := by
    rcases hsn with hsn | hsn
    · rw [hsn]; exact hn
    · rw [hsn, norm_neg]; exact hn
  have hacr : ∀ q, |SP.acrossCoord s p₀ q| = |SP.acrossCoord n p₀ q| := by
    intro q
    rcases hsn with hsn | hsn
    · rw [hsn]
    · rw [hsn, asm_across_neg, abs_neg]
  have hal : ∀ q q', |SP.alongCoord s p₀ q - SP.alongCoord s p₀ q'| =
      |SP.alongCoord n p₀ q - SP.alongCoord n p₀ q'| := by
    intro q q'
    rcases hsn with hsn | hsn
    · rw [hsn]
    · rw [hsn, asm_along_neg, asm_along_neg, ← abs_neg]
      congr 1
      ring
  have hwin : ∀ x : ℝ, ∃ x' : ℝ, ∀ q,
      |SP.alongCoord s p₀ q - x| = |SP.alongCoord n p₀ q - x'| := by
    intro x
    rcases hsn with hsn | hsn
    · exact ⟨x, fun q => by rw [hsn]⟩
    · refine ⟨-x, fun q => ?_⟩
      rw [hsn, asm_along_neg, ← abs_neg]
      congr 1
      ring
  refine asm_core h hηκ hκ hκ1 hr1 hu (A₀ := A₀)
    (N := asm_N D r (r ^ (20 * κ)) (r ^ (900 * κ)) p₀ s) hs hp₀ (hA₁.trans hA₀P) ?_ ?_ ?_
    hA₀card hA₀A₁ ?_ hdeg
  · intro p hp
    rw [hacr]
    exact hacross p (hA₁ hp)
  · intro p hp p' hp' hne
    rw [hal]
    exact hsep p (hA₁ hp) p' (hA₁ hp') hne
  · intro x ρ hρ
    obtain ⟨x', hx'⟩ := hwin x
    have hsub : A₁.filter (fun p => |SP.alongCoord s p₀ p - x| ≤ ρ) ⊆
        A₀.filter (fun p => |SP.alongCoord n p₀ p - x'| ≤ ρ) := by
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hA₁ hq.1, by rw [← hx']; exact hq.2⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hfrost x' ρ hρ)
  · intro p q hpq
    obtain ⟨-, h2, h3⟩ := asm_N_iff.mp hpq
    exact ⟨h2, h3⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.asm_main, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:622-685, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The `HalfConfig` from the output of the rich-class step. -/
theorem asm_main {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) (hε₀ : 0 < ε₀) (hη : 0 < η) (hκ1 : ε₀ + η ≤ 1 / 1000)
    (hr100 : r ≤ 1 / 100) (hu : 10 ^ 12 * r ^ (ε₀ + η) ≤ 1)
    {p₀ n : E2} {A₀ : Finset E2} (hn : ‖n‖ = 1) (hp₀ : ‖p₀‖ ≤ 4) (hA₀P : A₀ ⊆ P)
    (hacross : ∀ p ∈ A₀, |SP.acrossCoord n p₀ p| ≤ 9 * r)
    (hsep : ∀ p ∈ A₀, ∀ p' ∈ A₀, p ≠ p' →
      r ≤ |SP.alongCoord n p₀ p - SP.alongCoord n p₀ p'|)
    (hfrost : ∀ x ρ : ℝ, r ≤ ρ →
      ((A₀.filter (fun p => |SP.alongCoord n p₀ p - x| ≤ ρ)).card : ℝ) ≤
        r ^ (-(100 * (ε₀ + η))) * ρ ^ (1 / 2 : ℝ) * (A₀.card : ℝ))
    (hA₀card : r ^ (-(1 / 2) + 100 * (ε₀ + η)) ≤ (A₀.card : ℝ))
    (hdeg : ∀ p ∈ A₀, r ^ (-1 + 100 * (ε₀ + η)) ≤
      ((P.filter (fun q => r ^ (20 * (ε₀ + η)) ≤ dist q p ∧
        ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r)).card : ℝ)) :
    ∃ (n' p₀' p₁ p₂ : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (H Q : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (D' Qh : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane),
      SP.HalfConfig r (r ^ (-(1000 * (ε₀ + η)))) (r ^ (1000 * (ε₀ + η))) n' p₀' p₁ p₂ H Q D'
        Qh := by
  have hr := h.r_pos
  have hr1 : r ≤ 1 := by linarith
  have hκ : 0 < ε₀ + η := by linarith
  have hηκ : η ≤ ε₀ + η := by linarith
  have hd₀ : 0 < r ^ (20 * (ε₀ + η)) := Real.rpow_pos_of_pos hr _
  have hc64 : 64 * r ≤ r ^ (900 * (ε₀ + η)) := asm_num_c hr hr1 hκ1 hu
  have hnear := asm_num_near hr hr1 hκ hu (ε₀ := ε₀) (η := η) (by linarith)
  -- every point of `A₀` has many joined points on the two sides together
  have hsplit : ∀ p ∈ A₀, r ^ (-1 + 100 * (ε₀ + η)) / 2 ≤
      ((P.filter (asm_N D r (r ^ (20 * (ε₀ + η))) (r ^ (900 * (ε₀ + η))) p₀ n p)).card : ℝ) +
        ((P.filter (asm_N D r (r ^ (20 * (ε₀ + η))) (r ^ (900 * (ε₀ + η))) p₀ (-n) p)).card :
          ℝ) := by
    intro p hp
    have hpl : |inner ℝ (p - p₀) n| ≤ 64 * r := (hacross p hp).trans (by linarith)
    have h1 := hdeg p hp
    have h2 := asm_degree_split h hr100 hη (by linarith) (hA₀P hp) hn hpl hd₀ hc64
    linarith
  -- one of the two sides carries half of `A₀`
  obtain ⟨Ap, hAp⟩ : ∃ Ap : Finset E2, Ap = A₀.filter (fun p => r ^ (-1 + 100 * (ε₀ + η)) / 4 ≤
      ((P.filter (asm_N D r (r ^ (20 * (ε₀ + η))) (r ^ (900 * (ε₀ + η))) p₀ n p)).card : ℝ)) :=
    ⟨_, rfl⟩
  obtain ⟨Am, hAm⟩ : ∃ Am : Finset E2, Am = A₀.filter (fun p => r ^ (-1 + 100 * (ε₀ + η)) / 4 ≤
      ((P.filter (asm_N D r (r ^ (20 * (ε₀ + η))) (r ^ (900 * (ε₀ + η))) p₀ (-n) p)).card :
        ℝ)) := ⟨_, rfl⟩
  have hcover : (A₀.card : ℝ) ≤ Ap.card + Am.card := by
    have hsub : A₀ ⊆ Ap ∪ Am := by
      intro p hp
      rw [Finset.mem_union, hAp, hAm, Finset.mem_filter, Finset.mem_filter]
      by_contra hcon
      push Not at hcon
      have h1 := hsplit p hp
      linarith [hcon.1 hp, hcon.2 hp]
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hApA : Ap ⊆ A₀ := by rw [hAp]; exact Finset.filter_subset _ _
  have hAmA : Am ⊆ A₀ := by rw [hAm]; exact Finset.filter_subset _ _
  rcases le_total (Am.card : ℝ) (Ap.card : ℝ) with hle | hle
  · obtain ⟨p₁, p₂, H, Q, Qh, hcfg⟩ := asm_side h hηκ hκ hκ1 hr1 hu (Or.inl rfl) hn hp₀ hA₀P
      hApA hacross hsep hfrost hA₀card (by linarith) (fun p hp => by
        rw [hAp, Finset.mem_filter] at hp
        exact hp.2)
    exact ⟨n, p₀, p₁, p₂, H, Q, bushOf D, Qh, hcfg⟩
  · obtain ⟨p₁, p₂, H, Q, Qh, hcfg⟩ := asm_side h hηκ hκ hκ1 hr1 hu (Or.inr rfl) hn hp₀ hA₀P
      hAmA hacross hsep hfrost hA₀card (by linarith) (fun p hp => by
        rw [hAm, Finset.mem_filter] at hp
        exact hp.2)
    exact ⟨-n, p₀, p₁, p₂, H, Q, bushOf D, Qh, hcfg⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.bushOf_filter_eq, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Defs.lean:52-57, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem bushOf_filter_eq {D : Finset (E2 × E2)} {p u : E2} {ρ : ℝ} :
    (((bushOf D p).filter (fun e => dist e u ≤ ρ)) : Set E2) =
      {e | (p, e) ∈ D ∧ dist e u ≤ ρ} := by
  classical
  ext e
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_bushOf]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.halfData_of_not, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Defs.lean:59-103, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The failure of `KatzTaoFurstenbergAt r (1/2) ε₀ η` gives `HalfData`. -/
theorem halfData_of_not {r ε₀ η : ℝ} (hr : 0 < r)
    (h : ¬ KatzTaoFurstenbergAt r (1 / 2) ε₀ η) :
    ∃ (P : Finset E2) (D : Finset (E2 × E2)), HalfData r ε₀ η P D := by
  classical
  unfold KatzTaoFurstenbergAt at h
  push Not at h
  obtain ⟨P, D, hPfin, hPne, hDfin, hP4, hPsep, hPcard, hPkt, hDmem, hDcard, hDsep, hDkt,
    hfail⟩ := h
  refine ⟨hPfin.toFinset, hDfin.toFinset, ?_⟩
  have hbush : ∀ p : E2, ((bushOf hDfin.toFinset p : Finset E2) : Set E2) = {e | (p, e) ∈ D} := by
    intro p
    ext e
    simp [mem_bushOf]
  refine ⟨hr, by simpa using hPne, fun p hp => hP4 p (by simpa using hp),
    fun p hp p' hp' hne => hPsep p (by simpa using hp) p' (by simpa using hp') hne, ?_, ?_,
    fun q hq => by simpa using hDmem q (by simpa using hq), ?_, ?_, ?_, ?_⟩
  · rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hPcard
  · intro x ρ hρ
    have h1 := hPkt x ρ hρ
    have heq : ((hPfin.toFinset.filter (fun p => dist p x ≤ ρ)) : Set E2) =
        P ∩ Metric.closedBall x ρ := by
      ext y; simp [Metric.mem_closedBall]
    rw [← Set.ncard_coe_finset, heq]
    exact h1
  · intro p hp
    have h1 := hDcard p (by simpa using hp)
    rw [← Set.ncard_coe_finset, hbush]
    exact h1
  · intro p e e' he he' hne
    exact hDsep p e e' (by simpa using he) (by simpa using he') hne
  · intro p hp u hu ρ hρ
    have h1 := hDkt p (by simpa using hp) u hu ρ hρ
    rw [← Set.ncard_coe_finset, bushOf_filter_eq]
    simpa using h1
  · intro J hJ hsep
    have hJsub : (↑J : Set (E2 × E2)) ⊆ D := fun q hq => by simpa using hJ hq
    have hJsep : ∀ q ∈ (↑J : Set (E2 × E2)), ∀ q' ∈ (↑J : Set (E2 × E2)), q ≠ q' →
        (r ≤ dist q.2 q'.2 ∧ r ≤ dist q.2 (-q'.2)) ∨ r ≤ |inner ℝ (q.1 - q'.1) q.2| :=
      fun q hq q' hq' hne => hsep q hq q' hq' hne
    have h1 := hfail _ hJsub hJsep
    rw [Set.ncard_coe_finset] at h1
    have : -(2 * (1 / 2 : ℝ)) - ε₀ = -1 - ε₀ := by ring
    rwa [this] at h1

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.halfExtractionSmall_of_richClass, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Assembly.lean:689-705, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem halfExtractionSmall_of_richClass (hR : RichClassStep) : HalfExtractionSmall := by
  refine ⟨1000, 1 / 2000, by norm_num, by norm_num, ?_⟩
  intro ε₀ η hε₀ hη hε₀a hηa
  obtain ⟨r₁, hr₁, hrich⟩ := hR ε₀ η hε₀ hη (by linarith) (by linarith)
  have hκ : 0 < ε₀ + η := by linarith
  obtain ⟨δ₀, hδ₀, -, hδ⟩ := SP.exists_monomial_bound (10 ^ 12) (a := ε₀ + η) (b := 0) hκ
  refine ⟨min (min r₁ (1 / 100)) δ₀, by positivity, ?_⟩
  intro r hr hrr hnot
  have hrr₁ : r ≤ r₁ := hrr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr100 : r ≤ 1 / 100 := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu : 10 ^ 12 * r ^ (ε₀ + η) ≤ 1 := by
    have := hδ r hr (hrr.trans (min_le_right _ _))
    rwa [Real.rpow_zero] at this
  obtain ⟨P, D, h⟩ := halfData_of_not hr hnot
  obtain ⟨p₀, n, A₀, hn, hp₀, hA₀P, hacross, hsep, hfrost, hA₀card, hdeg⟩ :=
    hrich r hr hrr₁ P D h
  exact asm_main h hε₀ hη (by linarith) hr100 hu hn hp₀ hA₀P hacross hsep hfrost hA₀card hdeg

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.halfExtraction_of_richClass, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Final.lean:14-15, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem halfExtraction_of_richClass (hR : RichClassStep) : HalfExtraction :=
  halfExtractionSmall_of_richClass hR

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.HalfEndgame, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfBridge.lean:49-53, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The endgame: `HalfConfig`s with small losses do not exist at small scales. -/
def HalfEndgame : Prop :=
  ∃ κ r₀ : ℝ, 0 < κ ∧ 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ (n p₀ p₁ p₂ : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (H Q : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (D Qh : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane),
      ¬ SP.HalfConfig r (r ^ (-κ)) (r ^ κ) n p₀ p₁ p₂ H Q D Qh

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.HalfConfig.mono, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfBridge.lean:17-39, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Larger loss `K` and smaller separation `c` weaken a `HalfConfig`. -/
theorem SP.HalfConfig.mono {r K K' c c' : ℝ} {n p₀ p₁ p₂ : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {H Q : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane}
    {D Qh : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane}
    (h : SP.HalfConfig r K c n p₀ p₁ p₂ H Q D Qh) (hr : 0 ≤ r) (hK : 0 < K) (hKK : K ≤ K')
    (hc : c' ≤ c) : SP.HalfConfig r K' c' n p₀ p₁ p₂ H Q D Qh := by
  have hinv : K'⁻¹ ≤ K⁻¹ := inv_anti₀ hK hKK
  refine ⟨h.unit_normal, ?_, h.base_on_line, hc.trans h.base_gap, h.line_pins, h.line_sep, ?_,
    h.line_nonempty, h.line_bounded, h.pins_sep, h.pins_bounded, ?_, ?_, h.join₁, h.join₂, ?_⟩
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := h.bush p hp
    refine ⟨h1, h2, fun u hu ρ hρ => (h3 u hu ρ hρ).trans ?_⟩
    exact mul_le_mul_of_nonneg_right hKK (Real.rpow_nonneg (div_nonneg (hr.trans hρ) hr) _)
  · intro x ρ hρ
    refine (h.line_frostman x ρ hρ).trans ?_
    have hρ0 : 0 ≤ ρ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (hr.trans hρ) _
    gcongr
  · intro q hq
    exact hc.trans (h.pins_far q hq)
  · refine le_trans ?_ h.pins_many
    gcongr
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := h.line_dense p hp
    exact ⟨h1, le_trans (by gcongr) h2, h3⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.half_core, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfBridge.lean:55-87, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The fixed-exponent bush estimate at `s = 1/2` from the extraction and the endgame. -/
theorem half_core (hE : HalfExtraction) (hG : HalfEndgame) :
    ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → KatzTaoFurstenbergAt r (1 / 2) ε₀ η := by
  obtain ⟨A, a, hA, ha, hext⟩ := hE
  obtain ⟨κ, r₁, hκ, hr₁, hend⟩ := hG
  set κ₂ := min κ (2 * A * a) with hκ₂
  have hκ₂p : 0 < κ₂ := lt_min hκ (by positivity)
  set ε₀ := κ₂ / (2 * A) with hε₀
  have hε₀p : 0 < ε₀ := by positivity
  have hε₀a : ε₀ ≤ a := by
    rw [hε₀, div_le_iff₀ (by positivity)]
    have := min_le_right κ (2 * A * a)
    linarith
  obtain ⟨r₂, hr₂, hext'⟩ := hext ε₀ ε₀ hε₀p hε₀p hε₀a hε₀a
  refine ⟨ε₀, ε₀, min (min r₁ r₂) 1, hε₀p, hε₀p, by positivity, ?_⟩
  intro r hr hrr
  have hr1 : r ≤ 1 := hrr.trans (min_le_right _ _)
  by_contra hfail
  obtain ⟨n, p₀, p₁, p₂, H, Q, D, Qh, hcfg⟩ :=
    hext' r hr (hrr.trans ((min_le_left _ _).trans (min_le_right _ _))) hfail
  have hAe : A * (ε₀ + ε₀) = κ₂ := by
    rw [hε₀]
    field_simp
    ring
  rw [hAe] at hcfg
  have hκle : κ₂ ≤ κ := min_le_left _ _
  have hcfg' : SP.HalfConfig r (r ^ (-κ)) (r ^ κ) n p₀ p₁ p₂ H Q D Qh :=
    hcfg.mono hr.le (Real.rpow_pos_of_pos hr _)
    (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith))
    (Real.rpow_le_rpow_of_exponent_ge hr hr1 hκle)
  exact hend r hr (hrr.trans ((min_le_left _ _).trans (min_le_left _ _))) n p₀ p₁ p₂ H Q D Qh
    hcfg'

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Covers, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/Basic.lean:12-15, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev Covers := @Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.CoverLower, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/Basic.lean:17-19, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev CoverLower := @Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealFiniteFrostman, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CartesianFrostman.lean:26-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev RealFiniteFrostman := @Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.FamilyExpansionAt, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameCore.lean:16-31, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The body of `dense_family_expansion` for fixed parameters. -/
def FamilyExpansionAt (ε κ δ₀ : ℝ) : Prop :=
  ∀ δ σ C : ℝ, 0 < δ → δ ≤ δ₀ → 1 / 2 ≤ σ → σ ≤ 1 - ε →
    1 ≤ C → C ≤ δ ^ (-κ) →
    ∀ A B S : Finset ℝ, A.Nonempty → B.Nonempty → S.Nonempty →
      (∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1) →
      Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ A → Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ B →
      Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ S →
      (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a') →
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → δ ≤ dist b b') →
      (A.card : ℝ) ≤ δ ^ (-σ - κ) → (B.card : ℝ) ≤ δ ^ (-σ - κ) →
      ∀ G : ℝ → Finset (ℝ × ℝ), (∀ t ∈ S, G t ⊆ A ×ˢ B) →
        (∀ t ∈ S, δ ^ κ * (A.card : ℝ) * (B.card : ℝ) ≤ ((G t).card : ℝ)) →
        ∃ t ∈ S, Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower δ
          ((fun p : ℝ × ℝ => p.1 + t * p.2) '' (↑(G t) : Set (ℝ × ℝ)))
          (δ ^ (-κ) * (A.card : ℝ))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cf_sq4, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfNumerics.lean:79-90, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section ClosedForms
variable {u κ : ℝ} (hu : 0 < u)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

include hu

theorem cf_sq4 : (4 / (u ^ κ / 64 * u)) ^ (1 / 2 : ℝ) = 16 * u ^ (-(κ + 1) / 2) := by
  have e : 4 / (u ^ κ / 64 * u) = 256 * u ^ (-(κ + 1)) := by
    rw [Real.rpow_neg hu.le, Real.rpow_add_one hu.ne']
    field_simp
    ring
  rw [e, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le]
  have h256 : (256 : ℝ) ^ (1 / 2 : ℝ) = 16 := by
    rw [show (256 : ℝ) = 16 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h256]
  congr 2
  ring

end ClosedForms
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cf_CA, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfNumerics.lean:92-104, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section ClosedForms
variable {u κ : ℝ} (hu : 0 < u)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

include hu

theorem cf_CA : 2 * u ^ (-κ) * (4 / (u ^ κ / 64 * u)) ^ (1 / 2 : ℝ) /
    (u ^ (11 * κ - 1 / 2) / (225 * (6600 * 16384) ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ))) =
      32 * (225 * (6600 * 16384) ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ)) * u ^ (-(25 / 2 * κ)) := by
  rw [cf_sq4 hu]
  have e : u ^ (-(25 / 2 * κ)) = u ^ (-κ) * u ^ (-(κ + 1) / 2) / u ^ (11 * κ - 1 / 2) := by
    rw [← Real.rpow_add hu, ← Real.rpow_sub hu]
    congr 1
    ring
  rw [e]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hp : 0 < u ^ (11 * κ - 1 / 2) := Real.rpow_pos_of_pos hu _
  field_simp
  ring

end ClosedForms
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cf_sqrt_div, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfNumerics.lean:40-41, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section ClosedForms
variable {u κ : ℝ} (hu : 0 < u)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

include hu

theorem cf_sqrt_div : (2 / u) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) := by
  rw [Real.div_rpow (by norm_num) hu.le, Real.rpow_neg hu.le, div_eq_mul_inv]

end ClosedForms
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cf_Kb, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfNumerics.lean:43-50, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section ClosedForms
variable {u κ : ℝ} (hu : 0 < u)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

include hu

theorem cf_Kb : u ^ (-κ) * (2 / u) ^ (1 / 2 : ℝ) =
    (2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-κ - 1 / 2) := by
  rw [cf_sqrt_div hu]
  have e : u ^ (-κ - 1 / 2) = u ^ (-κ) * u ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hu]
    congr 1
  rw [e]
  ring

end ClosedForms
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cf_La, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfNumerics.lean:67-77, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section ClosedForms
variable {u κ : ℝ} (hu : 0 < u)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

include hu

theorem cf_La : u ^ (10 * κ - 1) / (225 * (6600 * 16384) ^ 2) /
    ((2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-κ - 1 / 2)) =
      u ^ (11 * κ - 1 / 2) / (225 * (6600 * 16384) ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ)) := by
  have e : u ^ (11 * κ - 1 / 2) = u ^ (10 * κ - 1) / u ^ (-κ - 1 / 2) := by
    rw [← Real.rpow_sub hu]
    congr 1
    ring
  rw [e]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hp : 0 < u ^ (-κ - 1 / 2) := Real.rpow_pos_of_pos hu _
  field_simp

end ClosedForms
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cf_Lg, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfNumerics.lean:52-65, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section ClosedForms
variable {u κ : ℝ} (hu : 0 < u)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

include hu

theorem cf_Lg : (u ^ (-κ) * u ^ (-κ) * u * (225 * (6600 * 16384) ^ 2 * u ^ (-(8 * κ))))⁻¹ =
    u ^ (10 * κ - 1) / (225 * (6600 * 16384) ^ 2) := by
  have e : u ^ (-κ) * u ^ (-κ) * u * u ^ (-(8 * κ)) = u ^ (1 - 10 * κ) := by
    rw [← Real.rpow_add hu, ← Real.rpow_add_one hu.ne', ← Real.rpow_add hu]
    congr 1
    ring
  have e2 : u ^ (10 * κ - 1) = (u ^ (1 - 10 * κ))⁻¹ := by
    rw [← Real.rpow_neg hu.le]
    congr 1
    ring
  rw [e2]
  have e3 : u ^ (-κ) * u ^ (-κ) * u * (225 * (6600 * 16384) ^ 2 * u ^ (-(8 * κ))) =
      225 * (6600 * 16384) ^ 2 * (u ^ (-κ) * u ^ (-κ) * u * u ^ (-(8 * κ))) := by ring
  rw [e3, e, mul_inv, div_eq_mul_inv, mul_comm]

end ClosedForms
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cf_csq, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfNumerics.lean:15-19, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section ClosedForms
variable {u κ : ℝ} (hu : 0 < u)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

include hu

theorem cf_csq : (u ^ κ) ^ 2 = u ^ (2 * κ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
  congr 1
  push_cast
  ring

end ClosedForms
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cf_delta, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfNumerics.lean:21-22, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section ClosedForms
variable {u κ : ℝ} (hu : 0 < u)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

include hu

theorem cf_delta : 16384 * u / (u ^ κ) ^ 2 = 16384 * u ^ (1 - 2 * κ) := by
  rw [cf_csq hu, mul_div_assoc, Real.rpow_sub hu, Real.rpow_one]

end ClosedForms
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cf_ratio, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfNumerics.lean:24-32, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section ClosedForms
variable {u κ : ℝ} (hu : 0 < u)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

include hu

theorem cf_ratio : 6600 * (16384 * u / (u ^ κ) ^ 2) / ((u ^ κ) ^ 2 * u) =
    6600 * 16384 * u ^ (-(4 * κ)) := by
  rw [cf_delta hu, cf_csq hu]
  have e : u ^ (-(4 * κ)) = u ^ (1 - 2 * κ) / (u ^ (2 * κ) * u) := by
    rw [← Real.rpow_add_one hu.ne', ← Real.rpow_sub hu]
    congr 1
    ring
  rw [e]
  ring

end ClosedForms
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cf_M, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfNumerics.lean:34-38, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section ClosedForms
variable {u κ : ℝ} (hu : 0 < u)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

include hu

theorem cf_M : 225 * (6600 * (16384 * u / (u ^ κ) ^ 2) / ((u ^ κ) ^ 2 * u)) ^ 2 =
    225 * (6600 * 16384) ^ 2 * u ^ (-(8 * κ)) := by
  rw [cf_ratio hu, mul_pow, ← Real.rpow_natCast (u ^ (-(4 * κ))), ← Real.rpow_mul hu.le]
  push_cast
  ring_nf

end ClosedForms
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cf_delta_rpow, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfNumerics.lean:106-107, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section ClosedForms
variable {u κ : ℝ} (hu : 0 < u)
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

include hu

theorem cf_delta_rpow (a : ℝ) : (16384 * u ^ (1 - 2 * κ)) ^ a = 16384 ^ a * u ^ ((1 - 2 * κ) * a) := by
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le]

end ClosedForms
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealCoverBound, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealCoverAlgebra.lean:8-10, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev RealCoverBound := @Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Covers.mono_set, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/Basic.lean:26-27, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias Covers.mono_set := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers.mono_set

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealCoverBound.mono, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealCoverAlgebra.lean:16-19, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias RealCoverBound.mono := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound.mono

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.card_le_cover_mul_fiber_bound, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CoverCounting.lean:9-24, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias card_le_cover_mul_fiber_bound := Submission.Lib.BR3ScalarExpansion.wz_separated_projection_dichotomy.card_le_cover_mul_fiber_bound

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.realGridIndex, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/GridQuantization.lean:8-8, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev realGridIndex := @Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.realGridIndex_error, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/GridQuantization.lean:10-16, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias realGridIndex_error := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex_error

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealFiniteFrostman.grid_card_lower, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/GridFrostmanLower.lean:8-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias RealFiniteFrostman.grid_card_lower := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.grid_card_lower

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealFiniteFrostman.subset, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealFrostmanTruncation.lean:6-24, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias RealFiniteFrostman.subset := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.subset

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealFiniteFrostman.trim_zero, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealFrostmanTruncation.lean:26-61, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias RealFiniteFrostman.trim_zero := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.trim_zero

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

end WZAdaptation
