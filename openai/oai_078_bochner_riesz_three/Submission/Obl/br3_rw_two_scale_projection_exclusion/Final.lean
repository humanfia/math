import Mathlib
import Submission.Obl.br3_rw_two_scale_projection_exclusion.Core
import Submission.Obl.br3_rw_two_scale_projection_exclusion.Selection

/-!
# From a selected strip to the contradiction (o124)

`SelectedStrip.false` feeds the selection of x0452 (`Selection.lean`) into the
ABC-model core `core_contradiction` (`Core.lean`), and the small numerical
lemmas used to choose the final parameters. Own code (x0454).
-/

set_option linter.unusedVariables false

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset

/-- For a positive exponent, `K * t ^ γ ≤ 1` for all small `t > 0`. -/
theorem exists_small_rpow (K γ : ℝ) (hγ : 0 < γ) :
    ∃ D > 0, ∀ t : ℝ, 0 < t → t < D → K * t ^ γ ≤ 1 := by
  rcases le_or_gt K 0 with hK | hK
  · refine ⟨1, one_pos, fun t ht _ => ?_⟩
    have : 0 ≤ t ^ γ := Real.rpow_nonneg ht.le γ
    nlinarith
  · refine ⟨(1 / K) ^ γ⁻¹, Real.rpow_pos_of_pos (by positivity) _, fun t ht htD => ?_⟩
    have h1 : t ^ γ < ((1 / K) ^ γ⁻¹) ^ γ := Real.rpow_lt_rpow ht.le htD hγ
    rw [Real.rpow_inv_rpow (by positivity) hγ.ne'] at h1
    have h2 : K * t ^ γ < K * (1 / K) := mul_lt_mul_of_pos_left h1 hK
    rw [mul_one_div_cancel hK.ne'] at h2
    exact h2.le

/-- Absorb a small factor: `K * r ^ (x + γ) ≤ r ^ x` once `K * r ^ γ ≤ 1`. -/
theorem mul_rpow_add_le {r K x γ : ℝ} (hr : 0 < r) (h : K * r ^ γ ≤ 1) :
    K * r ^ (x + γ) ≤ r ^ x := by
  rw [Real.rpow_add hr]
  have hx : 0 < r ^ x := Real.rpow_pos_of_pos hr x
  calc K * (r ^ x * r ^ γ) = (K * r ^ γ) * r ^ x := by ring
    _ ≤ 1 * r ^ x := mul_le_mul_of_nonneg_right h hx.le
    _ = r ^ x := one_mul _

/-- Powers of `δ = r * r`. -/
theorem mul_self_rpow {r x : ℝ} (hr : 0 < r) : (r * r) ^ x = r ^ (2 * x) := by
  rw [Real.mul_rpow hr.le hr.le, ← Real.rpow_add hr]
  ring_nf

/-- The selected strip contradicts the weighted ABC conclusion at scale `r / 5`,
under explicit numerical budgets. -/
theorem SelectedStrip.false {a b g h ζ ε r δ T θ a' e hW : ℝ}
    {sys : ProjectionSystem a b g h ζ ε r δ} (sel : SelectedStrip sys T θ)
    (hABC : WABCAt a' b g e hW (r / 5))
    (hr0 : 0 < r) (hr1 : r < 1) (hδ : δ = r * r)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hh : 0 ≤ h)
    (hA : 10 * T ≤ (r / 5) ^ (-a'))
    (hKB' : 5 * δ ^ (-h) ≤ (r / 5) ^ (-hW))
    (hKC' : 5 * (δ ^ (-h) / θ) ≤ (r / 5) ^ (-hW))
    (hmass : (r / 5) ^ e * (10 * T) ≤ θ * (r ^ (-a + h) / 2))
    (hfinal : 45 * T < (r / 5) ^ (-e) * (r ^ (-a + h) / 2)) : False := by
  classical
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ]
    calc r * r ≤ 1 * 1 := mul_le_mul hr1.le hr1.le hr0.le zero_le_one
      _ = 1 := one_mul 1
  have hkC := sel.base_mem
  have hωk := sel.base_pos
  have hPX : ∀ k ∈ sys.C, sel.P k ⊆ sys.X := fun k hk =>
    (sel.P_subset k).trans (sys.direction_support k hk).2.2
  -- the strip population is the full original strip
  have hYF : (sel.P sel.base).filter
      (fun x => ⌊(x 1 - sys.w sel.base * x 0) / r⌋ = sel.strip) =
      (sys.F sel.base).filter
      (fun x => ⌊(x 1 - sys.w sel.base * x 0) / r⌋ = sel.strip) := by
    apply Subset.antisymm
    · exact filter_subset_filter _ (sel.P_subset sel.base)
    · intro y hy
      obtain ⟨hyF, hys⟩ := mem_filter.mp hy
      obtain ⟨x, hx⟩ : ((sel.P sel.base).filter
          (fun x => ⌊(x 1 - sys.w sel.base * x 0) / r⌋ = sel.strip)).Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        have := sel.strip_pos
        rw [hne, sum_empty] at this
        exact lt_irrefl 0 this
      obtain ⟨hxP, hxs⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨sel.P_full sel.base hkC hωk x hxP y hyF (hys.trans hxs.symm), hys⟩
  -- the selected directions
  have hKpos : 0 < ∑ l ∈ sel.K, sys.ω l := by
    have := sel.K_mass
    have := mul_pos hθ sel.angular_mass_pos
    linarith
  have hC : ∀ l ∈ sel.K, 0 ≤ sys.ω l ∧ sys.w l ≤ sys.w sel.base ∧
      sys.w sel.base - r < sys.w l := by
    intro l hl
    obtain ⟨hlC, hωl, hcell, hle⟩ := sel.K_support l hl
    have hclose : |sys.w l - sys.w sel.base| < r :=
      abs_sub_lt_of_floor_div_eq hr0 (hcell.trans sel.base_cell.symm)
    rw [abs_lt] at hclose
    exact ⟨hωl.le, hle, by linarith⟩
  have hCfrost : ∀ z R : ℝ, δ ≤ R → R ≤ r →
      ∑ l ∈ sel.K.filter (fun l => |sys.w l - z| ≤ R), sys.ω l ≤
        δ ^ (-h) / θ * (R / r) ^ g * ∑ l ∈ sel.K, sys.ω l := by
    intro z R hR1 hR2
    have hsub : sel.K.filter (fun l => |sys.w l - z| ≤ R) ⊆
        sys.C.filter (fun k => ⌊sys.w k / r⌋ = sel.angularCell ∧ |sys.w k - z| ≤ R) := by
      intro l hl
      obtain ⟨hlK, hlz⟩ := mem_filter.mp hl
      obtain ⟨hlC, _, hcell, _⟩ := sel.K_support l hlK
      exact mem_filter.mpr ⟨hlC, hcell, hlz⟩
    have h1 : ∑ l ∈ sel.K.filter (fun l => |sys.w l - z| ≤ R), sys.ω l ≤
        ∑ k ∈ sys.C.filter (fun k => ⌊sys.w k / r⌋ = sel.angularCell ∧ |sys.w k - z| ≤ R),
          sys.ω k :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun k hk _ => (sys.direction_support k (mem_filter.mp hk).1).1)
    have h2 := sys.angular sel.angularCell z R hR1 hR2
    rw [← sel.angular_mass_eq] at h2
    have h3 : sel.angularMass ≤ (∑ l ∈ sel.K, sys.ω l) / θ := by
      rw [le_div_iff₀ hθ, mul_comm]; exact sel.K_mass
    have hR0 : 0 < R := lt_of_lt_of_le hδ0 hR1
    have h4 : 0 ≤ δ ^ (-h) * (R / r) ^ g :=
      mul_nonneg (Real.rpow_nonneg hδ0.le _) (Real.rpow_nonneg (by positivity) _)
    calc ∑ l ∈ sel.K.filter (fun l => |sys.w l - z| ≤ R), sys.ω l
        ≤ δ ^ (-h) * (R / r) ^ g * sel.angularMass := h1.trans h2
      _ ≤ δ ^ (-h) * (R / r) ^ g * ((∑ l ∈ sel.K, sys.ω l) / θ) :=
          mul_le_mul_of_nonneg_left h3 h4
      _ = δ ^ (-h) / θ * (R / r) ^ g * ∑ l ∈ sel.K, sys.ω l := by
          field_simp
  have hKC : 1 ≤ δ ^ (-h) / θ := by
    rw [le_div_iff₀ hθ, one_mul]
    exact hθ1.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by linarith))
  have hgood : ∀ l ∈ sel.K, 0 < sys.ω l →
      θ * ∑ y ∈ (sel.P sel.base).filter
        (fun x => ⌊(x 1 - sys.w sel.base * x 0) / r⌋ = sel.strip), sys.μ y ≤
      ∑ y ∈ ((sel.P sel.base).filter
        (fun x => ⌊(x 1 - sys.w sel.base * x 0) / r⌋ = sel.strip)).filter
        (fun y => r ^ (-a + h) ≤ ((((sel.P sel.base ∩ sel.P l).filter
          (fun x => (fun j : Fin 2 => ⌊x j / r⌋) = (fun j : Fin 2 => ⌊y j / r⌋))).image
            (fun x => ⌊(x 1 - sys.w sel.base * x 0) / δ⌋)).card : ℝ)), sys.μ y := by
    intro l hl _
    have h1 := sel.good l hl
    convert h1 using 3
    exact Iff.rfl
  exact core_contradiction (L := r ^ (-a + h)) (KB := δ ^ (-h)) (KC := δ ^ (-h) / θ)
    hABC hr0 hr1 hδ hb0 hb1 hg0 hg1 (sys.direction_support sel.base hkC).2.1 sys.μ
    (sel.P sel.base) (sel.P_fine sel.base hkC hωk)
    ((sel.P sel.base).filter (fun x => ⌊(x 1 - sys.w sel.base * x 0) / r⌋ = sel.strip))
    (fun y hy => (sys.point_support y (hPX _ hkC (mem_filter.mp hy).1)).1)
    (fun y hy => (sys.point_support y (hPX _ hkC (mem_filter.mp hy).1)).2.1)
    (fun y hy => (mem_filter.mp hy).2)
    sel.strip_pos (Real.rpow_nonneg hδ0.le _)
    (by
      intro z R hR1 hR2
      rw [hYF, filter_filter]
      exact sys.longitudinal sel.base hkC hωk sel.strip z R hR1 hR2)
    sel.K sys.w sys.ω sel.P hC hKpos hCfrost
    (fun l hl hωl => sel.P_fine l (sel.K_support l hl).1 hωl)
    hgood hθ (Real.rpow_pos_of_pos hr0 _) hKC hA hKB' hKC' hmass hfinal

end Submission.Obl.br3_rw_two_scale_projection_exclusion
