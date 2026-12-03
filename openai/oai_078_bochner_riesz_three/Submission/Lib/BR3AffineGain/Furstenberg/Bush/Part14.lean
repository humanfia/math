-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part14.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part13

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
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_cell, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:408-456, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
section Upper
variable {r ε₀ η d : ℝ} {P : Finset E2} {D : Finset (E2 × E2)} {G : Finset ((E2 × E2) × (E2 × E2))}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pairs of a fixed pair of points `(p, p')`. -/
theorem cls_cell (h : HalfData r ε₀ η P D)
    (hG : ∀ qq ∈ G, qq.1 ∈ D ∧ qq.2 ∈ D ∧ dist qq.1.1 qq.2.1 < d ∧
      |inner ℝ (qq.2.1 - qq.1.1) qq.1.2| < 26 * r ∧
      (dist qq.2.2 qq.1.2 ≤ 2 * r ∨ dist qq.2.2 (-qq.1.2) ≤ 2 * r))
    {p p' : E2} (hp' : p' ∈ P) :
    (((G.filter (fun qq => qq.1.1 = p)).filter (fun qq => qq.2.1 = p')).card : ℝ) ≤
      3 * r ^ (-η) * (((bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r)).card : ℝ) := by
  have h1 : (((G.filter (fun qq => qq.1.1 = p)).filter (fun qq => qq.2.1 = p')).card : ℝ) ≤
      ∑ _e ∈ (bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r), 3 * r ^ (-η) := by
    apply cls_card_le_sum (g := fun qq => qq.1.2)
    · intro qq hqq
      simp only [Finset.mem_filter] at hqq
      obtain ⟨⟨hqG, hqp⟩, hqp'⟩ := hqq
      obtain ⟨hq1, -, -, hin, -⟩ := hG qq hqG
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [mem_bushOf, ← hqp]
        exact hq1
      · rw [← hqp, ← hqp']
        exact hin
    · intro e he
      have he1 : ‖e‖ = 1 := (h.D_mem _ (mem_bushOf.mp (Finset.mem_filter.mp he).1)).2
      refine le_trans ?_ (cls_card_B h hp' he1)
      have hcard : ((((G.filter (fun qq => qq.1.1 = p)).filter
            (fun qq => qq.2.1 = p')).filter (fun qq => qq.1.2 = e)).card) ≤
          ((bushOf D p').filter
            (fun e' => dist e' e ≤ 2 * r ∨ dist e' (-e) ≤ 2 * r)).card := by
        apply Finset.card_le_card_of_injOn (fun qq => qq.2.2)
        · intro qq hqq
          rw [Finset.mem_coe] at hqq
          simp only [Finset.mem_filter] at hqq
          obtain ⟨⟨⟨hqG, hqp⟩, hqp'⟩, hqe⟩ := hqq
          obtain ⟨-, hq2, -, -, hcl⟩ := hG qq hqG
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [mem_bushOf, ← hqp']
            exact hq2
          · rw [← hqe]
            exact hcl
        · intro qq hqq qq' hqq' heq
          rw [Finset.mem_coe] at hqq hqq'
          simp only [Finset.mem_filter] at hqq hqq'
          obtain ⟨⟨⟨-, hqp⟩, hqp'⟩, hqe⟩ := hqq
          obtain ⟨⟨⟨-, hqp2⟩, hqp2'⟩, hqe2⟩ := hqq'
          exact Prod.ext (Prod.ext (hqp.trans hqp2.symm) (hqe.trans hqe2.symm))
            (Prod.ext (hqp'.trans hqp2'.symm) heq)
      exact_mod_cast hcard
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

end Upper
end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_energy_numeric, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:326-349, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_energy_numeric {A d : ℝ} (hA : 0 ≤ A) (hd : 0 < d) :
    A * d * (d / 2) ^ (-(1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 - 1 / 2 : ℝ)) ≤
      10 * A * d ^ (1 / 2 : ℝ) := by
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12, Real.rpow_neg (by positivity), Real.div_rpow hd.le (by norm_num)]
  have hs0 : 0 < d ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hd _
  have hs2 := cls_rpow_half_sq hd.le
  have ht2 := cls_rpow_half_sq (x := 2) (by norm_num)
  have hq2 := cls_rpow_half_sq (x := 1 / 2) (by norm_num)
  have ht0 : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hq0 : 0 ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  set s := d ^ (1 / 2 : ℝ) with hs
  set t := (2 : ℝ) ^ (1 / 2 : ℝ) with ht
  set q := (1 / 2 : ℝ) ^ (1 / 2 : ℝ) with hq
  have hq1 : q ≤ 3 / 4 := by nlinarith
  have ht1 : t ≤ 3 / 2 := by nlinarith
  have hden : 0 < 1 - q := by linarith
  rw [div_le_iff₀ hden]
  have hrew : A * d * (s / t)⁻¹ = A * s * t := by
    rw [← hs2]
    field_simp
  rw [hrew]
  have hAs : 0 ≤ A * s := by positivity
  nlinarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_energy, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:351-399, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_energy {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) {p : E2} (hp : p ∈ P) {d : ℝ} (hd : r ≤ d) :
    ∑ p' ∈ (P.filter (fun p' => dist p p' < d)).erase p, (dist p' p) ^ (-(1 / 2 : ℝ)) ≤
      10 * (r ^ (-η) / r) * d ^ (1 / 2 : ℝ) := by
  have hr := h.r_pos
  set S := (P.filter (fun p' => dist p p' < d)).erase p with hS
  have hd0 : 0 < d := lt_of_lt_of_le hr hd
  have hA : 0 ≤ r ^ (-η) / r := by positivity
  have hmemS : ∀ x ∈ S, x ≠ p ∧ x ∈ P ∧ dist p x < d := by
    intro x hx
    rw [hS, Finset.mem_erase, Finset.mem_filter] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2⟩
  have key := SP.sum_rpow_neg_le_of_count (X := S) (fun x => dist x.1 p)
    (A := r ^ (-η) / r) (R := d) (γ := 1 / 2) hA hd0 (by norm_num) (by norm_num) ?_ ?_
  · have hsum : ∑ x : S, dist x.1 p ^ (-(1 / 2 : ℝ)) =
        ∑ x ∈ S, dist x p ^ (-(1 / 2 : ℝ)) :=
      Finset.sum_coe_sort S (fun x => dist x p ^ (-(1 / 2 : ℝ)))
    rw [hsum] at key
    exact key.trans (cls_energy_numeric hA hd0)
  · intro x
    obtain ⟨hx1, -, hx3⟩ := hmemS x.1 x.2
    refine ⟨dist_pos.mpr hx1, ?_⟩
    rw [dist_comm]
    exact hx3.le
  · intro t ht
    by_cases htr : r ≤ t
    · have hkt := h.P_kt p t htr
      have hcard : (Finset.univ.filter (fun x : S => dist x.1 p ≤ t)).card ≤
          (P.filter (fun p' => dist p' p ≤ t)).card := by
        apply Finset.card_le_card_of_injOn (fun x : S => (x : E2))
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨(hmemS x.1 x.2).2.1, hx.2⟩
        · intro x _ y _ hxy
          exact Subtype.ext hxy
      calc ((Finset.univ.filter (fun x : S => dist x.1 p ≤ t)).card : ℝ)
          ≤ ((P.filter (fun p' => dist p' p ≤ t)).card : ℝ) := by exact_mod_cast hcard
        _ ≤ r ^ (-η) * (t / r) := hkt
        _ = r ^ (-η) / r * t := by ring
    · have hempty : Finset.univ.filter (fun x : S => dist x.1 p ≤ t) = ∅ := by
        apply Finset.filter_false_of_mem
        intro x _
        obtain ⟨hx1, hx2, -⟩ := hmemS x.1 x.2
        have hsep := h.P_sep x.1 hx2 p hp hx1
        intro hle
        exact htr (hsep.trans hle)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_row, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:458-508, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
section Upper
variable {r ε₀ η d : ℝ} {P : Finset E2} {D : Finset (E2 × E2)} {G : Finset ((E2 × E2) × (E2 × E2))}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pairs whose first point is `p`. -/
theorem cls_row (h : HalfData r ε₀ η P D) (hr : r ≤ 1 / 100) (hd : r ≤ d)
    (hG : ∀ qq ∈ G, qq.1 ∈ D ∧ qq.2 ∈ D ∧ dist qq.1.1 qq.2.1 < d ∧
      |inner ℝ (qq.2.1 - qq.1.1) qq.1.2| < 26 * r ∧
      (dist qq.2.2 qq.1.2 ≤ 2 * r ∨ dist qq.2.2 (-qq.1.2) ≤ 2 * r))
    {p : E2} (hp : p ∈ P) :
    ((G.filter (fun qq => qq.1.1 = p)).card : ℝ) ≤
      3 * r ^ (-η) * (r ^ (-η) * (2 / r) ^ (1 / 2 : ℝ) +
        2 * r ^ (-η) * ((52 : ℝ) ^ (1 / 2 : ℝ) * (10 * (r ^ (-η) / r) * d ^ (1 / 2 : ℝ)))) := by
  have hr0 := h.r_pos
  have hX : 0 ≤ r ^ (-η) := Real.rpow_nonneg hr0.le _
  have hb : 0 ≤ (52 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  set N := P.filter (fun p' => dist p p' < d) with hN
  have hpN : p ∈ N := Finset.mem_filter.mpr ⟨hp, by rw [dist_self]; linarith⟩
  have h1 : ((G.filter (fun qq => qq.1.1 = p)).card : ℝ) ≤
      ∑ p' ∈ N, 3 * r ^ (-η) *
        (((bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r)).card : ℝ) := by
    apply cls_card_le_sum (g := fun qq => qq.2.1)
    · intro qq hqq
      rw [Finset.mem_filter] at hqq
      obtain ⟨-, hq2, hdist, -, -⟩ := hG qq hqq.1
      refine Finset.mem_filter.mpr ⟨(h.D_mem _ hq2).1, ?_⟩
      rw [← hqq.2]
      exact hdist
    · intro p' hp'
      exact cls_cell h hG (Finset.mem_filter.mp hp').1
  rw [← Finset.add_sum_erase N _ hpN] at h1
  have hdiag : 3 * r ^ (-η) *
      (((bushOf D p).filter (fun e => |inner ℝ (p - p) e| < 26 * r)).card : ℝ) ≤
      3 * r ^ (-η) * (r ^ (-η) * (2 / r) ^ (1 / 2 : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (cls_card_bush h hr hp)
  have hoff : ∑ p' ∈ N.erase p, 3 * r ^ (-η) *
        (((bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r)).card : ℝ) ≤
      3 * r ^ (-η) * (2 * r ^ (-η) * ((52 : ℝ) ^ (1 / 2 : ℝ) *
        ∑ p' ∈ N.erase p, (dist p' p) ^ (-(1 / 2 : ℝ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p' hp'
    have hp'P : p' ∈ P := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp')).1
    exact mul_le_mul_of_nonneg_left (cls_card_strip h hp hp'P (Finset.ne_of_mem_erase hp'))
      (by positivity)
  have hen := cls_energy h hp hd
  have hen' : 3 * r ^ (-η) * (2 * r ^ (-η) * ((52 : ℝ) ^ (1 / 2 : ℝ) *
        ∑ p' ∈ N.erase p, (dist p' p) ^ (-(1 / 2 : ℝ)))) ≤
      3 * r ^ (-η) * (2 * r ^ (-η) * ((52 : ℝ) ^ (1 / 2 : ℝ) *
        (10 * (r ^ (-η) / r) * d ^ (1 / 2 : ℝ)))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hen hb
  linarith

end Upper
end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_rpow_split, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:46-48, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_rpow_split {r η : ℝ} (hr : 0 < r) : r ^ (-2 - 4 * η) = (r ^ (-η)) ^ 4 / r ^ 2 := by
  have h1 : (-2 - 4 * η) = (-η) * ((4 : ℕ) : ℝ) - 2 := by push_cast; ring
  rw [h1, Real.rpow_sub hr, Real.rpow_mul hr.le, Real.rpow_natCast, Real.rpow_two]

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_upper, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:557-580, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
section Upper
variable {r ε₀ η d : ℝ} {P : Finset E2} {D : Finset (E2 × E2)} {G : Finset ((E2 × E2) × (E2 × E2))}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_upper (h : HalfData r ε₀ η P D) (hr : r ≤ 1 / 100) (hη : 0 < η) (hd : r ≤ d)
    (hG : ∀ qq ∈ G, qq.1 ∈ D ∧ qq.2 ∈ D ∧ dist qq.1.1 qq.2.1 < d ∧
      |inner ℝ (qq.2.1 - qq.1.1) qq.1.2| < 26 * r ∧
      (dist qq.2.2 qq.1.2 ≤ 2 * r ∨ dist qq.2.2 (-qq.1.2) ≤ 2 * r)) :
    (G.card : ℝ) ≤ 10 ^ 6 * r ^ (-2 - 4 * η) * d ^ (1 / 2 : ℝ) := by
  have hr0 := h.r_pos
  have hd0 : 0 < d := lt_of_lt_of_le hr0 hd
  have hX1 : 1 ≤ r ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 (by linarith) (by linarith)
  have hX0 : 0 ≤ r ^ (-η) := by linarith
  have hb : 0 ≤ (52 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  set K := 3 * r ^ (-η) * (r ^ (-η) * (2 / r) ^ (1 / 2 : ℝ) +
    2 * r ^ (-η) * ((52 : ℝ) ^ (1 / 2 : ℝ) * (10 * (r ^ (-η) / r) * d ^ (1 / 2 : ℝ)))) with hK
  have h1 : (G.card : ℝ) ≤ ∑ _p ∈ P, K := by
    apply cls_card_le_sum (g := fun qq => qq.1.1) (fun qq hqq => (h.D_mem _ (hG qq hqq).1).1)
    intro p hp
    exact cls_row h hr hd hG hp
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hP := cls_card_P h (by linarith)
  have hK0 : 0 ≤ K := by positivity
  rw [cls_rpow_split hr0]
  calc (G.card : ℝ) ≤ (P.card : ℝ) * K := h1
    _ ≤ r ^ (-η) * (8 / r) * K := mul_le_mul_of_nonneg_right hP hK0
    _ ≤ 10 ^ 6 * ((r ^ (-η)) ^ 4 / r ^ 2) * d ^ (1 / 2 : ℝ) := cls_numeric hr0 hd hX1

end Upper
end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.HalfData.classes, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:586-602, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem HalfData.classes {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) (hr : r ≤ 1 / 100) (hη : 0 < η) :
    ∃ (J₀ : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2),
      J₀ ⊆ D ∧ (J₀.card : ℝ) < r ^ (-1 - ε₀) ∧
      (∀ q ∈ D, cls q ∈ J₀) ∧
      (∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
        (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r)) ∧
      r ^ (4 * η + ε₀ - 2) ≤ ((sameClass D cls).card : ℝ) ∧
      ∀ d : ℝ, r ≤ d →
        (((sameClass D cls).filter (fun qq => dist qq.1.1 qq.2.1 < d)).card : ℝ) ≤
          10 ^ 6 * r ^ (-2 - 4 * η) * d ^ (1 / 2 : ℝ) := by
  obtain ⟨J₀, cls, hJD, hJcard, hcls, hgeo⟩ := cls_exists h
  refine ⟨J₀, cls, hJD, hJcard, hcls, hgeo, cls_lower h J₀ cls hJcard hcls, ?_⟩
  intro d hd
  apply cls_upper h hr hη hd
  intro qq hqq
  exact cls_mem_pairs (fun q hq => h.P_norm _ (h.D_mem q hq).1) hgeo hqq

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.farCount, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/GoodPoints.lean:22-26, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Number of same-class far label pairs whose first label sits at `p`. -/
noncomputable def farCount (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (d₀ : ℝ)
    (p : E2) : ℕ :=
  ((D ×ˢ D).filter (fun qq => cls qq.1 = cls qq.2 ∧ d₀ ≤ dist qq.1.1 qq.2.1 ∧
    qq.1.1 = p)).card

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.good_close, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/GoodPoints.lean:28-78, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Two labels of the same class: the second base point lies in the `26 r`-strip through the
first with normal the first direction, and the two directions are `2 r`-close up to sign. -/
theorem good_close {r : ℝ} {D : Finset (E2 × E2)} (cls : E2 × E2 → E2 × E2)
    (hcls : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
        (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {q q' : E2 × E2} (hq : q ∈ D) (hq' : q' ∈ D) (hc : cls q = cls q')
    (h8 : ‖q'.1 - q.1‖ ≤ 8) :
    |inner ℝ (q'.1 - q.1) q.2| < 26 * r ∧
      (dist q'.2 q.2 < 2 * r ∨ dist q'.2 (-q.2) < 2 * r) := by
  obtain ⟨h1, h2⟩ := hcls q hq
  obtain ⟨h1', h2'⟩ := hcls q' hq'
  rw [← hc] at h1' h2'
  set j := cls q with hj
  have hin : |inner ℝ (q'.1 - q.1) j.2| < 18 * r := by
    have e1 : inner ℝ (q'.1 - q.1) j.2 =
        inner ℝ (q'.1 - j.1) j.2 - inner ℝ (q.1 - j.1) j.2 := by
      rw [← inner_sub_left]; congr 1; abel
    rw [e1]
    calc |inner ℝ (q'.1 - j.1) j.2 - inner ℝ (q.1 - j.1) j.2|
        ≤ |inner ℝ (q'.1 - j.1) j.2| + |inner ℝ (q.1 - j.1) j.2| := abs_sub _ _
      _ < 9 * r + 9 * r := add_lt_add h1' h1
      _ = 18 * r := by ring
  constructor
  · rcases h2 with h2 | h2
    · have := inner_lt_of_close (v := q'.1 - q.1) (e := j.2) (e' := q.2) (w := 18 * r)
        (ρ := r) h8 hin (by rw [← dist_eq_norm, dist_comm]; exact h2.le)
      linarith
    · have hin' : |inner ℝ (q'.1 - q.1) (-j.2)| < 18 * r := by
        rw [inner_neg_right, abs_neg]; exact hin
      have := inner_lt_of_close (v := q'.1 - q.1) (e := -j.2) (e' := q.2) (w := 18 * r)
        (ρ := r) h8 hin' (by rw [← dist_eq_norm, dist_comm]; exact h2.le)
      linarith
  · rcases h2 with h2 | h2 <;> rcases h2' with h2' | h2'
    · left
      calc dist q'.2 q.2 ≤ dist q'.2 j.2 + dist j.2 q.2 := dist_triangle _ _ _
        _ < r + r := by rw [dist_comm j.2]; exact add_lt_add h2' h2
        _ = 2 * r := by ring
    · right
      calc dist q'.2 (-q.2) ≤ dist q'.2 (-j.2) + dist (-j.2) (-q.2) := dist_triangle _ _ _
        _ < r + r := by rw [dist_neg_neg, dist_comm j.2]; exact add_lt_add h2' h2
        _ = 2 * r := by ring
    · right
      have e2 : dist j.2 (-q.2) = dist q.2 (-j.2) := by
        rw [dist_eq_norm, dist_eq_norm, sub_neg_eq_add, sub_neg_eq_add, add_comm]
      calc dist q'.2 (-q.2) ≤ dist q'.2 j.2 + dist j.2 (-q.2) := dist_triangle _ _ _
        _ < r + r := by rw [e2]; exact add_lt_add h2' h2
        _ = 2 * r := by ring
    · left
      calc dist q'.2 q.2 ≤ dist q'.2 (-j.2) + dist (-j.2) q.2 := dist_triangle _ _ _
        _ < r + r := by rw [dist_comm (-j.2)]; exact add_lt_add h2' h2
        _ = 2 * r := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.good_pair_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/GoodPoints.lean:80-105, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Directions of the bush of `p'` that are `2 r`-close to `±e` are few. -/
theorem good_pair_count {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) {p' : E2} (hp' : p' ∈ P) {e : E2} (he : ‖e‖ = 1) :
    (((bushOf D p').filter (fun e' => dist e' e < 2 * r ∨ dist e' (-e) < 2 * r)).card : ℝ) ≤
      2 * 2 ^ (1 / 2 : ℝ) * r ^ (-η) := by
  have hr0 := h.r_pos
  have hsub : (bushOf D p').filter (fun e' => dist e' e < 2 * r ∨ dist e' (-e) < 2 * r) ⊆
      (bushOf D p').filter (fun e' => dist e' e ≤ 2 * r) ∪
        (bushOf D p').filter (fun e' => dist e' (-e) ≤ 2 * r) := by
    intro e' he'
    rw [Finset.mem_filter] at he'
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases he'.2 with h1 | h1
    · exact Or.inl ⟨he'.1, h1.le⟩
    · exact Or.inr ⟨he'.1, h1.le⟩
  have h1 := h.D_kt p' hp' e he (2 * r) (by linarith)
  have h2 := h.D_kt p' hp' (-e) (by rw [norm_neg, he]) (2 * r) (by linarith)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc' :
      (((bushOf D p').filter (fun e' => dist e' e < 2 * r ∨ dist e' (-e) < 2 * r)).card : ℝ) ≤
        (((bushOf D p').filter (fun e' => dist e' e ≤ 2 * r)).card : ℝ) +
          (((bushOf D p').filter (fun e' => dist e' (-e) ≤ 2 * r)).card : ℝ) := by
    exact_mod_cast hc
  have h2r : 2 * r / r = 2 := by field_simp
  rw [h2r] at h1 h2
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.good_strip_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/GoodPoints.lean:107-150, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Directions of the bush of `p` in the `26 r`-strip normal to `v`, `d₀ ≤ ‖v‖ ≤ 8`,
are few. -/
theorem good_strip_count {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) {p : E2} (hp : p ∈ P) {v : E2} {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hv : d₀ ≤ ‖v‖) (hv8 : ‖v‖ ≤ 8) :
    (((bushOf D p).filter (fun e => |inner ℝ v e| < 26 * r)).card : ℝ) ≤
      2 * r ^ (-η) * (52 ^ (1 / 2 : ℝ) * d₀ ^ (-(1 / 2) : ℝ)) := by
  have hr0 := h.r_pos
  have hvpos : 0 < ‖v‖ := lt_of_lt_of_le hd₀ hv
  have hv0 : v ≠ 0 := norm_pos_iff.mp hvpos
  obtain ⟨e₀, he₀, hball⟩ := SP.unit_circle_strip_two_balls hv0 (s := 26 * r)
  set ρ : ℝ := 2 * (26 * r) / ‖v‖ with hρ
  have hρr : r ≤ ρ := by
    rw [hρ, le_div_iff₀ hvpos]
    nlinarith
  have hsub : (bushOf D p).filter (fun e => |inner ℝ v e| < 26 * r) ⊆
      (bushOf D p).filter (fun e => dist e e₀ ≤ ρ) ∪
        (bushOf D p).filter (fun e => dist e (-e₀) ≤ ρ) := by
    intro e he
    rw [Finset.mem_filter] at he
    have he1 : ‖e‖ = 1 := (h.D_mem _ (mem_bushOf.mp he.1)).2
    have hle : |inner ℝ e v| ≤ 26 * r := by rw [real_inner_comm]; exact he.2.le
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hball e he1 hle with h1 | h1
    · exact Or.inl ⟨he.1, h1⟩
    · exact Or.inr ⟨he.1, h1⟩
  have h1 := h.D_kt p hp e₀ he₀ ρ hρr
  have h2 := h.D_kt p hp (-e₀) (by rw [norm_neg, he₀]) ρ hρr
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc' : (((bushOf D p).filter (fun e => |inner ℝ v e| < 26 * r)).card : ℝ) ≤
      (((bushOf D p).filter (fun e => dist e e₀ ≤ ρ)).card : ℝ) +
        (((bushOf D p).filter (fun e => dist e (-e₀) ≤ ρ)).card : ℝ) := by
    exact_mod_cast hc
  have hρr' : ρ / r = 52 / ‖v‖ := by rw [hρ]; field_simp; ring
  have hpow : (ρ / r) ^ (1 / 2 : ℝ) ≤ 52 ^ (1 / 2 : ℝ) * d₀ ^ (-(1 / 2) : ℝ) := by
    rw [hρr']
    calc (52 / ‖v‖) ^ (1 / 2 : ℝ) ≤ (52 / d₀) ^ (1 / 2 : ℝ) := by
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          exact div_le_div_of_nonneg_left (by norm_num) hd₀ hv
      _ = 52 ^ (1 / 2 : ℝ) * d₀ ^ (-(1 / 2) : ℝ) := by
          rw [Real.div_rpow (by norm_num) hd₀.le, Real.rpow_neg hd₀.le, div_eq_mul_inv]
  have hrη : 0 ≤ r ^ (-η) := Real.rpow_nonneg hr0.le _
  have := mul_le_mul_of_nonneg_left hpow hrη
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.HalfData.good_degree, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/GoodPoints.lean:152-266, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem HalfData.good_degree {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) (hr : r ≤ 1 / 100) (hη : 0 < η)
    (cls : E2 × E2 → E2 × E2)
    (hcls : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
        (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    (hcls4 : ∀ q ∈ D, ‖(cls q).1‖ ≤ 4 ∧ ‖(cls q).2‖ = 1)
    {d₀ : ℝ} (hd₀ : 52 * r ≤ d₀) (p : E2) (hp : p ∈ P) :
    (farCount D cls d₀ p : ℝ) ≤
      12 * 52 ^ (1 / 2 : ℝ) * r ^ (-2 * η) * d₀ ^ (-(1 / 2) : ℝ) *
        ((P.filter (fun q => d₀ ≤ dist q p ∧
          ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r)).card : ℝ) := by
  -- (`hη` and `hcls4` are not needed for this bound.)
  have hr0 : 0 < r := h.r_pos
  have hd0 : 0 < d₀ := by linarith
  set K : ℝ := 12 * 52 ^ (1 / 2 : ℝ) * r ^ (-2 * η) * d₀ ^ (-(1 / 2) : ℝ) with hK
  set T := P.filter (fun q => d₀ ≤ dist q p ∧
    ∃ e ∈ bushOf D p, |inner ℝ (q - p) e| < 26 * r) with hT
  unfold farCount
  set S := (D ×ˢ D).filter (fun qq => cls qq.1 = cls qq.2 ∧ d₀ ≤ dist qq.1.1 qq.2.1 ∧
    qq.1.1 = p) with hS
  have hmemS : ∀ qq ∈ S, qq.1 ∈ D ∧ qq.2 ∈ D ∧ cls qq.1 = cls qq.2 ∧
      d₀ ≤ dist qq.1.1 qq.2.1 ∧ qq.1.1 = p := by
    intro qq hqq
    rw [hS, Finset.mem_filter, Finset.mem_product] at hqq
    exact ⟨hqq.1.1, hqq.1.2, hqq.2⟩
  have hgeom : ∀ qq ∈ S, |inner ℝ (qq.2.1 - p) qq.1.2| < 26 * r ∧
      (dist qq.2.2 qq.1.2 < 2 * r ∨ dist qq.2.2 (-qq.1.2) < 2 * r) := by
    intro qq hqq
    obtain ⟨h1, h2, hc, -, hp1⟩ := hmemS qq hqq
    have h8 : ‖qq.2.1 - qq.1.1‖ ≤ 8 :=
      norm_le_eight_of_norm_le_four (h.P_norm _ (h.D_mem _ h2).1) (h.P_norm _ (h.D_mem _ h1).1)
    have := good_close cls hcls h1 h2 hc h8
    rw [hp1] at this
    exact this
  have hmaps : Set.MapsTo (fun qq : (E2 × E2) × (E2 × E2) => qq.2.1) S T := by
    intro qq hqq
    obtain ⟨h1, h2, -, hd, hp1⟩ := hmemS qq hqq
    rw [Finset.mem_coe, hT, Finset.mem_filter]
    refine ⟨(h.D_mem _ h2).1, ?_, qq.1.2, ?_, (hgeom qq hqq).1⟩
    · rw [dist_comm, ← hp1]; exact hd
    · rw [mem_bushOf, ← hp1]; exact h1
  have hfib : ∀ p' ∈ T, ((S.filter (fun qq => qq.2.1 = p')).card : ℝ) ≤ K := by
    intro p' hp'T
    rw [hT, Finset.mem_filter] at hp'T
    obtain ⟨hp'P, hdp', -⟩ := hp'T
    set A := (bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r) with hA
    set Sp := S.filter (fun qq => qq.2.1 = p') with hSp
    have hmapsA : Set.MapsTo (fun qq : (E2 × E2) × (E2 × E2) => qq.1.2) Sp A := by
      intro qq hqq
      rw [Finset.mem_coe, hSp, Finset.mem_filter] at hqq
      obtain ⟨hqqS, hq2⟩ := hqq
      obtain ⟨h1, -, -, -, hp1⟩ := hmemS qq hqqS
      rw [Finset.mem_coe, hA, Finset.mem_filter, mem_bushOf]
      refine ⟨?_, ?_⟩
      · rw [← hp1]; exact h1
      · rw [← hq2]; exact (hgeom qq hqqS).1
    have hfibA : ∀ e ∈ A, ((Sp.filter (fun qq => qq.1.2 = e)).card : ℝ) ≤
        2 * 2 ^ (1 / 2 : ℝ) * r ^ (-η) := by
      intro e heA
      have he1 : ‖e‖ = 1 := by
        rw [hA, Finset.mem_filter, mem_bushOf] at heA
        exact (h.D_mem _ heA.1).2
      refine le_trans ?_ (good_pair_count h hp'P he1)
      have hinj := Finset.card_le_card_of_injOn (s := Sp.filter (fun qq => qq.1.2 = e))
        (t := (bushOf D p').filter (fun e' => dist e' e < 2 * r ∨ dist e' (-e) < 2 * r))
        (fun qq => qq.2.2) ?_ ?_
      · exact_mod_cast hinj
      · intro qq hqq
        rw [Finset.mem_coe, Finset.mem_filter, hSp, Finset.mem_filter] at hqq
        obtain ⟨⟨hqqS, hq2⟩, hq12⟩ := hqq
        obtain ⟨-, h2, -, -, -⟩ := hmemS qq hqqS
        rw [Finset.mem_coe, Finset.mem_filter, mem_bushOf]
        refine ⟨?_, ?_⟩
        · rw [← hq2]; exact h2
        · rw [← hq12]; exact (hgeom qq hqqS).2
      · intro qq hqq qq' hqq' heq
        rw [Finset.mem_coe, Finset.mem_filter, hSp, Finset.mem_filter] at hqq hqq'
        obtain ⟨⟨hqqS, hq2⟩, hq12⟩ := hqq
        obtain ⟨⟨hqqS', hq2'⟩, hq12'⟩ := hqq'
        obtain ⟨-, -, -, -, hp1⟩ := hmemS qq hqqS
        obtain ⟨-, -, -, -, hp1'⟩ := hmemS qq' hqqS'
        exact Prod.ext (Prod.ext (hp1.trans hp1'.symm) (hq12.trans hq12'.symm))
          (Prod.ext (hq2.trans hq2'.symm) heq)
    have hv8 : ‖p' - p‖ ≤ 8 := norm_le_eight_of_norm_le_four (h.P_norm p' hp'P) (h.P_norm p hp)
    have hvd : d₀ ≤ ‖p' - p‖ := by rw [← dist_eq_norm]; exact hdp'
    have hcardA := good_strip_count h hp hd0 hvd hv8
    have hs2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hs0 : 0 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have ha0 : 0 ≤ r ^ (-η) := Real.rpow_nonneg hr0.le _
    have hb0 : 0 ≤ (52 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hc0 : 0 ≤ d₀ ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hd0.le _
    have hr2 : r ^ (-2 * η) = r ^ (-η) * r ^ (-η) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    rw [Finset.card_eq_sum_card_fiberwise hmapsA]
    push_cast
    calc ∑ e ∈ A, ((Sp.filter (fun qq => qq.1.2 = e)).card : ℝ)
        ≤ ∑ e ∈ A, (2 * 2 ^ (1 / 2 : ℝ) * r ^ (-η)) := Finset.sum_le_sum hfibA
      _ = (A.card : ℝ) * (2 * 2 ^ (1 / 2 : ℝ) * r ^ (-η)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * r ^ (-η) * (52 ^ (1 / 2 : ℝ) * d₀ ^ (-(1 / 2) : ℝ))) *
            (2 * 2 ^ (1 / 2 : ℝ) * r ^ (-η)) :=
          mul_le_mul_of_nonneg_right hcardA (by positivity)
      _ = (4 * 2 ^ (1 / 2 : ℝ)) *
            (52 ^ (1 / 2 : ℝ) * (r ^ (-η) * r ^ (-η)) * d₀ ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ 12 * (52 ^ (1 / 2 : ℝ) * (r ^ (-η) * r ^ (-η)) * d₀ ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = K := by rw [hK, hr2]; ring
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  calc ∑ p' ∈ T, ((S.filter (fun qq => qq.2.1 = p')).card : ℝ)
      ≤ ∑ p' ∈ T, K := Finset.sum_le_sum hfib
    _ = K * (T.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.along_separated_prune, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/RichClassParts.lean:204-258, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- An along-`r`-separated subset of a set of pins near a line. -/
theorem along_separated_prune {r η : ℝ} (hr : 0 < r) {P : Finset E2}
    (hPkt : ∀ (x : E2) (ρ : ℝ), r ≤ ρ →
      ((P.filter (fun p => dist p x ≤ ρ)).card : ℝ) ≤ r ^ (-η) * (ρ / r))
    {n p₀ : E2} (hn : ‖n‖ = 1) {H : Finset E2} (hHP : H ⊆ P)
    (hnear : ∀ p ∈ H, |acrossCoord n p₀ p| ≤ 9 * r) :
    ∃ A ⊆ H, (∀ p ∈ A, ∀ p' ∈ A, p ≠ p' → r ≤ |alongCoord n p₀ p - alongCoord n p₀ p'|) ∧
      (H.card : ℝ) ≤ 19 * r ^ (-η) * (A.card : ℝ) := by
  classical
  obtain ⟨A, hAH, hApair, hAmax⟩ := exists_maximal_pairwise H
    (fun p p' => r ≤ |alongCoord n p₀ p - alongCoord n p₀ p'|)
  refine ⟨A, hAH, fun p hp p' hp' hne => hApair p hp p' hp' hne, ?_⟩
  -- every point of `H` is near some point of `A`
  have hcov : H ⊆ A.biUnion (fun a => P.filter (fun p => dist p a ≤ 19 * r)) := by
    intro p hp
    have hclose : ∃ a ∈ A, |alongCoord n p₀ p - alongCoord n p₀ a| < r := by
      by_cases hpA : p ∈ A
      · exact ⟨p, hpA, by simp; exact hr⟩
      · obtain ⟨a, ha, hR⟩ := hAmax p hp hpA
        refine ⟨a, ha, ?_⟩
        rcases hR with h | h
        · exact not_le.mp h
        · rw [abs_sub_comm]; exact not_le.mp h
    obtain ⟨a, ha, hpa⟩ := hclose
    refine Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hHP hp, ?_⟩⟩
    have ha' := hnear a (hAH ha)
    have hp' := hnear p hp
    have hframe := inner_frame hn (p - a) (p - a)
    rw [real_inner_self_eq_norm_sq] at hframe
    have halong : |inner ℝ (p - a) (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)| < r := by rwa [← alongCoord_sub]
    have hacross : |inner ℝ (p - a) n| ≤ 18 * r := by
      rw [← acrossCoord_sub]
      calc |acrossCoord n p₀ p - acrossCoord n p₀ a| ≤ |acrossCoord n p₀ p| + |acrossCoord n p₀ a| :=
            abs_sub _ _
        _ ≤ 18 * r := by linarith
    have hsq : ‖p - a‖ ^ 2 ≤ (19 * r) ^ 2 := by
      rw [hframe]
      have h1 : inner ℝ (p - a) (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n) ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) halong.le 2
      have h2 : inner ℝ (p - a) n ^ 2 ≤ (18 * r) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hacross 2
      nlinarith
    rw [dist_eq_norm]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp hsq
  have hball : ∀ a ∈ A, ((P.filter (fun p => dist p a ≤ 19 * r)).card : ℝ) ≤ 19 * r ^ (-η) := by
    intro a _
    have h := hPkt a (19 * r) (by linarith)
    rw [show 19 * r / r = 19 by field_simp] at h
    linarith
  calc (H.card : ℝ) ≤ ((A.biUnion (fun a => P.filter (fun p => dist p a ≤ 19 * r))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hcov
    _ ≤ ∑ a ∈ A, ((P.filter (fun p => dist p a ≤ 19 * r)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, 19 * r ^ (-η) := Finset.sum_le_sum hball
    _ = 19 * r ^ (-η) * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.class_pin_labels_le, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/RichClassParts.lean:140-177, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A pin carries at most `2 r ^ (-η)` labels of one class. -/
theorem class_pin_labels_le {r η : ℝ} (hr : 0 < r) {P : Finset E2} {D : Finset (E2 × E2)}
    {cls : E2 × E2 → E2 × E2}
    (hDkt : ∀ p ∈ P, ∀ u : E2, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
      (((bushOf D p).filter (fun e => dist e u ≤ ρ)).card : ℝ) ≤ r ^ (-η) * (ρ / r) ^ (1 / 2 : ℝ))
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
        (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {j : E2 × E2} (hju : ‖j.2‖ = 1) {p : E2} (hp : p ∈ P) :
    (((D.filter (fun q => cls q = j ∧ q.1 = p))).card : ℝ) ≤ 2 * r ^ (-η) := by
  classical
  have hmju : ‖-j.2‖ = 1 := by rw [norm_neg, hju]
  have hsub : (D.filter (fun q => cls q = j ∧ q.1 = p)) ⊆
      (((bushOf D p).filter (fun e => dist e j.2 ≤ r)) ∪
        ((bushOf D p).filter (fun e => dist e (-j.2) ≤ r))).image (fun e => (p, e)) := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    refine Finset.mem_image.mpr ⟨q.2, ?_, Prod.ext hq'.2.2.symm rfl⟩
    have hb : q.2 ∈ bushOf D p := by
      rw [mem_bushOf, ← hq'.2.2]; exact hq'.1
    have h := (hgeo q hq'.1).2
    rw [hq'.2.1] at h
    rcases h with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, h.le⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h.le⟩)
  have h1 := hDkt p hp j.2 hju r le_rfl
  have h2 := hDkt p hp (-j.2) hmju r le_rfl
  rw [div_self hr.ne', Real.one_rpow, mul_one] at h1 h2
  calc ((D.filter (fun q => cls q = j ∧ q.1 = p)).card : ℝ)
      ≤ (((((bushOf D p).filter (fun e => dist e j.2 ≤ r)) ∪
          ((bushOf D p).filter (fun e => dist e (-j.2) ≤ r))).image (fun e => (p, e))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((((bushOf D p).filter (fun e => dist e j.2 ≤ r)) ∪
          ((bushOf D p).filter (fun e => dist e (-j.2) ≤ r))).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
    _ ≤ (((bushOf D p).filter (fun e => dist e j.2 ≤ r)).card : ℝ) +
          (((bushOf D p).filter (fun e => dist e (-j.2) ≤ r)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ 2 * r ^ (-η) := by linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.class_labels_at_le, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/RichClassParts.lean:179-202, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Labels of one class at the pins of a set. -/
theorem class_labels_at_le {r η : ℝ} (hr : 0 < r) {P : Finset E2} {D : Finset (E2 × E2)}
    {cls : E2 × E2 → E2 × E2}
    (hDkt : ∀ p ∈ P, ∀ u : E2, ‖u‖ = 1 → ∀ ρ : ℝ, r ≤ ρ →
      (((bushOf D p).filter (fun e => dist e u ≤ ρ)).card : ℝ) ≤ r ^ (-η) * (ρ / r) ^ (1 / 2 : ℝ))
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
        (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {j : E2 × E2} (hju : ‖j.2‖ = 1) {H : Finset E2} (hHP : H ⊆ P) :
    (((D.filter (fun q => cls q = j ∧ q.1 ∈ H))).card : ℝ) ≤ 2 * r ^ (-η) * (H.card : ℝ) := by
  classical
  have hsub : D.filter (fun q => cls q = j ∧ q.1 ∈ H) =
      H.biUnion (fun p => D.filter (fun q => cls q = j ∧ q.1 = p)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hq, hc, hp⟩; exact ⟨q.1, hp, hq, hc, rfl⟩
    · rintro ⟨p, hp, hq, hc, rfl⟩; exact ⟨hq, hc, hp⟩
  rw [hsub]
  calc ((H.biUnion (fun p => D.filter (fun q => cls q = j ∧ q.1 = p))).card : ℝ)
      ≤ ∑ p ∈ H, ((D.filter (fun q => cls q = j ∧ q.1 = p)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p ∈ H, 2 * r ^ (-η) :=
        Finset.sum_le_sum (fun p hp => class_pin_labels_le hr hDkt hgeo hju (hHP hp))
    _ = 2 * r ^ (-η) * (H.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.class_selection, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/ClassSelect.lean:18-100, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem class_selection {ι : Type*} [DecidableEq ι] (J : Finset ι) (w n2 : ι → ℝ)
    (cl : ι → ℕ → ℝ) (X : ℕ → ℝ) (L : ℕ) {ρ W : ℝ}
    (hw : ∀ j ∈ J, 0 ≤ w j) (hcl : ∀ j ∈ J, ∀ k, 0 ≤ cl j k)
    (hW : W = ∑ j ∈ J, w j) (hWpos : 0 < W)
    (hX : ∀ k ≤ L, ∑ j ∈ J, cl j k ≤ X k)
    (hρ : 0 ≤ ρ) (hn2nn : ∀ j ∈ J, 0 ≤ n2 j) (hn2 : ρ * ∑ j ∈ J, n2 j ≤ W / 4) :
    ∃ j ∈ J, 0 < w j ∧ ρ * n2 j ≤ w j ∧
      ∀ k ≤ L, cl j k ≤ 4 * (L + 1) * (w j / W) * X k := by
  by_contra hcon
  push Not at hcon
  set a : ℝ := 4 * ((L : ℝ) + 1) with ha
  have ha_pos : 0 < a := by positivity
  set g : ι → ℕ → ℝ := fun j k => if 0 < X k then W * cl j k / (a * X k) else 0 with hg
  set f : ι → ℝ := fun j => ρ * n2 j + ∑ k ∈ Finset.range (L + 1), g j k with hf
  have hg_nn : ∀ j ∈ J, ∀ k, 0 ≤ g j k := by
    intro j hj k
    simp only [hg]
    split_ifs with h
    · exact div_nonneg (mul_nonneg hWpos.le (hcl j hj k)) (mul_nonneg ha_pos.le h.le)
    · exact le_refl 0
  have hgsum_nn : ∀ j ∈ J, 0 ≤ ∑ k ∈ Finset.range (L + 1), g j k :=
    fun j hj => Finset.sum_nonneg fun k _ => hg_nn j hj k
  have hf_nn : ∀ j ∈ J, 0 ≤ f j := fun j hj =>
    add_nonneg (mul_nonneg hρ (hn2nn j hj)) (hgsum_nn j hj)
  have hpt : ∀ j ∈ J, w j ≤ f j := by
    intro j hj
    rcases (hw j hj).eq_or_lt with h0 | hpos
    · rw [← h0]; exact hf_nn j hj
    · by_cases hn : ρ * n2 j ≤ w j
      · obtain ⟨k, hkL, hk⟩ := hcon j hj hpos hn
        have hXk : 0 < X k := by
          by_contra hXk
          push Not at hXk
          have hsum := hX k hkL
          have hle : cl j k ≤ ∑ i ∈ J, cl i k :=
            Finset.single_le_sum (fun i hi => hcl i hi k) hj
          have hnn : 0 ≤ ∑ i ∈ J, cl i k := Finset.sum_nonneg fun i hi => hcl i hi k
          have hX0 : X k = 0 := le_antisymm hXk (hnn.trans hsum)
          rw [hX0, mul_zero] at hk
          linarith
        have hwk : w j < g j k := by
          simp only [hg, ite_eq_left hXk]
          rw [lt_div_iff₀ (by positivity)]
          have hk' : a * (w j / W) * X k < cl j k := by rw [ha]; exact hk
          have e1 : a * (w j / W) * X k = w j * (a * X k) / W := by
            field_simp
          rw [e1, div_lt_iff₀ hWpos] at hk'
          linarith
        have hgk : g j k ≤ ∑ k' ∈ Finset.range (L + 1), g j k' :=
          Finset.single_le_sum (fun k' _ => hg_nn j hj k') (Finset.mem_range.mpr (by omega))
        have : 0 ≤ ρ * n2 j := mul_nonneg hρ (hn2nn j hj)
        simp only [hf]
        linarith
      · push Not at hn
        have := hgsum_nn j hj
        simp only [hf]
        linarith
  have hsum : ∑ j ∈ J, f j ≤ W / 2 := by
    have h1 : ∑ j ∈ J, f j =
        ρ * ∑ j ∈ J, n2 j + ∑ k ∈ Finset.range (L + 1), ∑ j ∈ J, g j k := by
      simp only [hf, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h2 : ∀ k ∈ Finset.range (L + 1), ∑ j ∈ J, g j k ≤ W / a := by
      intro k hk
      have hkL : k ≤ L := by rw [Finset.mem_range] at hk; omega
      by_cases hXk : 0 < X k
      · simp only [hg, ite_eq_left hXk]
        rw [← Finset.sum_div, ← Finset.mul_sum, div_le_div_iff₀ (by positivity) ha_pos]
        have := hX k hkL
        have : W * (∑ i ∈ J, cl i k) ≤ W * X k := mul_le_mul_of_nonneg_left this hWpos.le
        nlinarith
      · simp only [hg, ite_eq_right hXk, Finset.sum_const_zero]
        positivity
    have h3 : ∑ k ∈ Finset.range (L + 1), ∑ j ∈ J, g j k ≤ ((L : ℝ) + 1) * (W / a) := by
      calc ∑ k ∈ Finset.range (L + 1), ∑ j ∈ J, g j k
          ≤ ∑ k ∈ Finset.range (L + 1), W / a := Finset.sum_le_sum h2
        _ = ((L : ℝ) + 1) * (W / a) := by simp
    have h4 : ((L : ℝ) + 1) * (W / a) = W / 4 := by
      rw [ha]; field_simp
    linarith
  have hle := Finset.sum_le_sum hpt
  rw [← hW] at hle
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.farPairs, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/RichClassParts.lean:27-30, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Far same-class pairs. -/
noncomputable def farPairs (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (d₀ : ℝ) :
    Finset ((E2 × E2) × (E2 × E2)) :=
  (sameClass D cls).filter (fun qq => d₀ ≤ dist qq.1.1 qq.2.1)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.farPairs_mem, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/RichClass.lean:25-30, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem farPairs_mem {D : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {d₀ : ℝ}
    {qq : (E2 × E2) × (E2 × E2)} (h : qq ∈ farPairs D cls d₀) :
    qq.1 ∈ D ∧ qq.2 ∈ D ∧ cls qq.1 = cls qq.2 ∧ d₀ ≤ dist qq.1.1 qq.2.1 := by
  unfold farPairs sameClass at h
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.farCount_eq, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/RichClassParts.lean:32-39, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem farCount_eq (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (d₀ : ℝ) (p : E2) :
    farCount D cls d₀ p = ((farPairs D cls d₀).filter (fun qq => qq.1.1 = p)).card := by
  classical
  unfold farCount farPairs sameClass
  congr 1
  ext qq
  simp only [Finset.mem_filter]
  tauto

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.far_good_pairs, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/RichClassParts.lean:41-138, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- At least half of the far pairs have both points good. -/
theorem far_good_pairs (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (d₀ : ℝ)
    (P : Finset E2) (hDP : ∀ q ∈ D, q.1 ∈ P) (hP : P.Nonempty) :
    let τ := ((farPairs D cls d₀).card : ℝ) / (4 * (P.card : ℝ))
    let Good := P.filter (fun p => τ ≤ (farCount D cls d₀ p : ℝ))
    ((farPairs D cls d₀).card : ℝ) / 2 ≤
      (((farPairs D cls d₀).filter (fun qq => qq.1.1 ∈ Good ∧ qq.2.1 ∈ Good)).card : ℝ) := by
  classical
  intro τ Good
  set F := farPairs D cls d₀ with hF
  have hPpos : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hP
  have hmemF : ∀ qq ∈ F, qq.1 ∈ D ∧ qq.2 ∈ D ∧ cls qq.1 = cls qq.2 ∧ d₀ ≤ dist qq.1.1 qq.2.1 := by
    intro qq hqq
    rw [hF, farPairs, sameClass, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hqq
    exact ⟨hqq.1.1.1, hqq.1.1.2, hqq.1.2, hqq.2⟩
  -- pairs whose first point is bad
  have hbad1 : ((F.filter (fun qq => qq.1.1 ∉ Good)).card : ℝ) ≤ (F.card : ℝ) / 4 := by
    have hsplit : (F.filter (fun qq => qq.1.1 ∉ Good)).card =
        ∑ p ∈ P.filter (fun p => p ∉ Good), (F.filter (fun qq => qq.1.1 = p)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun qq => qq.1.1)
        (t := P.filter (fun p => p ∉ Good))]
      · apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.filter_filter]
        congr 1
        ext qq
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          refine ⟨h1, ?_, h3⟩
          rw [h3]; exact (Finset.mem_filter.mp hp).2
      · intro qq hqq
        have hqq' := Finset.mem_filter.mp hqq
        exact Finset.mem_filter.mpr ⟨hDP _ (hmemF _ hqq'.1).1, hqq'.2⟩
    have hle : ∀ p ∈ P.filter (fun p => p ∉ Good),
        ((F.filter (fun qq => qq.1.1 = p)).card : ℝ) ≤ τ := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hng : ¬ (τ ≤ (farCount D cls d₀ p : ℝ)) := by
        intro h
        exact hp'.2 (Finset.mem_filter.mpr ⟨hp'.1, h⟩)
      push Not at hng
      rw [farCount_eq] at hng
      exact hng.le
    have h1 : ((F.filter (fun qq => qq.1.1 ∉ Good)).card : ℝ) ≤
        ∑ p ∈ P.filter (fun p => p ∉ Good), τ := by
      rw [hsplit]; push_cast; exact Finset.sum_le_sum hle
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ((P.filter (fun p => p ∉ Good)).card : ℝ) ≤ P.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have hτ0 : 0 ≤ τ := by positivity
    calc ((F.filter (fun qq => qq.1.1 ∉ Good)).card : ℝ)
        ≤ ((P.filter (fun p => p ∉ Good)).card : ℝ) * τ := h1
      _ ≤ (P.card : ℝ) * τ := mul_le_mul_of_nonneg_right h2 hτ0
      _ = (F.card : ℝ) / 4 := by
          show (P.card : ℝ) * ((F.card : ℝ) / (4 * (P.card : ℝ))) = _
          field_simp
  -- pairs whose second point is bad: swap
  have hbad2 : ((F.filter (fun qq => qq.2.1 ∉ Good)).card : ℝ) ≤ (F.card : ℝ) / 4 := by
    have hswap : (F.filter (fun qq => qq.2.1 ∉ Good)) =
        (F.filter (fun qq => qq.1.1 ∉ Good)).image (fun qq => (qq.2, qq.1)) := by
      ext qq
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hq, hb⟩
        refine ⟨(qq.2, qq.1), ⟨?_, hb⟩, rfl⟩
        have h := hmemF _ hq
        rw [hF, farPairs, sameClass, Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨h.2.1, h.1⟩, h.2.2.1.symm⟩, by rw [dist_comm]; exact h.2.2.2⟩
      · rintro ⟨qq', ⟨hq', hb⟩, rfl⟩
        refine ⟨?_, hb⟩
        have h := hmemF _ hq'
        rw [hF, farPairs, sameClass, Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨h.2.1, h.1⟩, h.2.2.1.symm⟩, by rw [dist_comm]; exact h.2.2.2⟩
    rw [hswap]
    have hci : ((((F.filter (fun qq => qq.1.1 ∉ Good)).image (fun qq => (qq.2, qq.1))).card : ℕ) : ℝ) ≤
        ((F.filter (fun qq => qq.1.1 ∉ Good)).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    exact hci.trans hbad1
  have hcover : F ⊆ F.filter (fun qq => qq.1.1 ∈ Good ∧ qq.2.1 ∈ Good) ∪
      (F.filter (fun qq => qq.1.1 ∉ Good) ∪ F.filter (fun qq => qq.2.1 ∉ Good)) := by
    intro qq hq
    by_cases h1 : qq.1.1 ∈ Good
    · by_cases h2 : qq.2.1 ∈ Good
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1⟩))
  set G1 := F.filter (fun qq => qq.1.1 ∈ Good ∧ qq.2.1 ∈ Good) with hG1
  set B1 := F.filter (fun qq => qq.1.1 ∉ Good) with hB1
  set B2 := F.filter (fun qq => qq.2.1 ∉ Good) with hB2
  have hc : (F.card : ℝ) ≤ ((G1 ∪ (B1 ∪ B2)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hcover
  have hu1 : ((G1 ∪ (B1 ∪ B2)).card : ℝ) ≤ (G1.card : ℝ) + ((B1 ∪ B2).card : ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  have hu2 : ((B1 ∪ B2).card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.pinsOf, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/ClassPairs.lean:24-27, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pins of the class `j`. -/
noncomputable def pinsOf (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (j : E2 × E2) :
    Finset E2 :=
  (D.filter (fun q => cls q = j)).image Prod.fst

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.mem_pinsOf, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/ClassPairs.lean:29-38, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem mem_pinsOf {D : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {j : E2 × E2} {p : E2} :
    p ∈ pinsOf D cls j ↔ ∃ e, (p, e) ∈ D ∧ cls (p, e) = j := by
  classical
  unfold pinsOf
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    exact ⟨q.2, by simpa using (Finset.mem_filter.mp hq).1, by simpa using (Finset.mem_filter.mp hq).2⟩
  · rintro ⟨e, he, hc⟩
    exact Finset.mem_image.mpr ⟨(p, e), Finset.mem_filter.mpr ⟨he, hc⟩, rfl⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.mul_rpow_le_of_bound, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/RichNumerics.lean:50-55, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `C ≤ r ^ (-s)` from a power bound, in the form `C * r ^ a ≤ r ^ b` with `a - b = s`. -/
theorem mul_rpow_le_of_bound {r C a b s : ℝ} (hr : 0 < r) (hC : C ≤ r ^ (-s)) (hab : b = a - s) :
    C * r ^ a ≤ r ^ b := by
  have hra : 0 < r ^ a := Real.rpow_pos_of_pos hr a
  calc C * r ^ a ≤ r ^ (-s) * r ^ a := mul_le_mul_of_nonneg_right hC hra.le
    _ = r ^ b := by rw [← Real.rpow_add hr, hab]; congr 1; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.scales_le_rpow, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/RichNumerics.lean:18-48, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem scales_le_rpow {c : ℝ} (hc : 0 < c) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ r : ℝ, 0 < r → r ≤ r₂ → ∀ L : ℕ, (2 : ℝ) ^ L ≤ 128 / r →
      ((L : ℝ) + 1) ≤ r ^ (-(2 * c)) := by
  set a : ℝ := (2 : ℝ) ^ c - 1 with ha
  have ha0 : 0 < a := by
    have : (1 : ℝ) < 2 ^ c := Real.one_lt_rpow (by norm_num) hc
    linarith
  obtain ⟨r₂, hr₂, hr₂1, hbound⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.exists_power_bound ((128 : ℝ) ^ c * (1 / a + 1)) hc
  refine ⟨r₂, hr₂, ?_⟩
  intro r hr hrr L hL
  have hbern : 1 + (L : ℝ) * a ≤ (1 + a) ^ L := one_add_mul_le_pow (by linarith) L
  have h1a : 1 + a = (2 : ℝ) ^ c := by rw [ha]; ring
  rw [h1a] at hbern
  have hpow : ((2 : ℝ) ^ c) ^ L = ((2 : ℝ) ^ L) ^ c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ),
      ← Real.rpow_mul (by norm_num), mul_comm]
  rw [hpow] at hbern
  have h128 : ((2 : ℝ) ^ L) ^ c ≤ (128 / r) ^ c :=
    Real.rpow_le_rpow (by positivity) hL hc.le
  have hge1 : (1 : ℝ) ≤ (128 / r) ^ c := by
    have : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    exact Real.one_le_rpow (by linarith) hc.le
  have hL1 : (L : ℝ) ≤ (128 / r) ^ c / a := by
    rw [le_div_iff₀ ha0]; linarith
  have hsplit : (128 / r) ^ c = (128 : ℝ) ^ c * r ^ (-c) := by
    rw [Real.div_rpow (by norm_num) hr.le, Real.rpow_neg hr.le, div_eq_mul_inv]
  have hC := hbound r hr hrr
  calc ((L : ℝ) + 1) ≤ (128 / r) ^ c / a + (128 / r) ^ c := by linarith
    _ = (128 : ℝ) ^ c * (1 / a + 1) * r ^ (-c) := by rw [hsplit]; field_simp
    _ ≤ r ^ (-c) * r ^ (-c) := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr.le _)
    _ = r ^ (-(2 * c)) := by rw [← Real.rpow_add hr]; congr 1; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half

end WZAdaptation
