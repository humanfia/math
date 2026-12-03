/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/CoverRates.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.BaseRates
import Submission.Obl.br3_weighted_projection_of_ren_wang.RWApply
import Submission.Obl.br3_weighted_projection_of_ren_wang.UniformGraph
import Submission.Obl.br3_weighted_graph_separation
import Submission.Obl.br3_rw_original_marginal_robust_completion.Interfaces

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
open Submission.Obl.br3_weighted_projection_of_ren_wang
open scoped BigOperators

-- Generalized from this tree's accepted o022,
-- Submission/Obl/br3_weighted_projection_of_ren_wang/RWApply.lean, rw_apply.
-- Unlike its global RWHyp input, only the displayed parameter pair and
-- an arbitrary attainable exponent b are used here. Existing geometry,
-- Frostman transport and scalar budget lemmas are imported unchanged.
/-- An arbitrary incidence rate bounds actual intercept covers of a
uniform separated graph in the full unit chart. -/
theorem cover_apply {s d b : ℝ} (hrate : IncidenceBound s d b) (α : ℝ)
    (hd : 0 < d) (hd2 : d ≤ 2) (hs : 0 < s) (hs1 : s ≤ 1) (hα : 0 < α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ C : ℝ, 0 < C → ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₂ →
    ∀ (P : Finset Pt) (B : Finset ℕ) (a : ℕ → ℝ) (F : Pt → Finset ℕ) (m M : ℕ),
      P.Nonempty →
      (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
      (∀ b ∈ B, |a b| ≤ 1) →
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → ρ ≤ |a b - a b'|) →
      (∀ (z : Pt) (r : ℝ), ρ ≤ r → r ≤ 1 →
        ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ C * ρ ^ (-κ) * r ^ d * P.card) →
      (∀ x ∈ P, F x ⊆ B ∧ (F x).card = m) →
      (∀ x ∈ P, ∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
        (((F x).filter (fun b => |a b - t| ≤ r)).card : ℝ) ≤ C * ρ ^ (-κ) * r ^ s * m) →
      0 < m →
      ρ ^ κ * (B.card : ℝ) ≤ C * m →
      (∀ b ∈ B, ∃ S : Finset ℝ, S.card ≤ M ∧
        ∀ x ∈ P, b ∈ F x → ∃ c ∈ S, |x 1 - a b * x 0 - c| ≤ ρ) →
      ρ ^ (-b + α) ≤ (M : ℝ) := by
  classical
  obtain ⟨η₀, ρ₀, c₀, hη₀, hρ₀, hc₀, hRW'⟩ := hrate (α / 2) (by positivity)
  let χ := b
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (η₀ / 4) (α / 4) := ⟨_, rfl⟩
  have hκpos : 0 < κ := by rw [hκ]; positivity
  have hκη : κ ≤ η₀ / 4 := hκ ▸ min_le_left _ _
  have hκα : κ ≤ α / 4 := hκ ▸ min_le_right _ _
  refine ⟨κ, hκpos, fun C hC => ?_⟩
  have h4e : 0 < (4 : ℝ) ^ (-χ + α / 2) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨ρa, hρa, hA⟩ := eventually_le_rpow_neg (K := 16 * (C + 1)) (show 0 < η₀ / 2 by
    positivity)
  obtain ⟨ρb, hρb, hB⟩ := eventually_rpow_le (show 0 < α / 4 by positivity)
    (show 0 < c₀ / (4 : ℝ) ^ (-χ + α / 2) / C by positivity)
  refine ⟨min (min ρ₀ ρa) (min ρb (1 / 2)), by positivity, ?_⟩
  intro ρ hρ hρ₂ P B a F m M hPne hPbd hPsep hab hasep hPfr hF hFfr hm hBm hS
  have hρ₀' : ρ < ρ₀ := hρ₂.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρa' : ρ < ρa := hρ₂.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρb' : ρ < ρb := hρ₂.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρh : ρ < 1 / 2 := hρ₂.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hρ1 : ρ ≤ 1 := by linarith
  have hloss := loss_le hρ hρ1 hκη hη₀ (hA ρ hρ hρa')
  -- intercept sets and witnesses
  choose! S hScard hSwit using hS
  have hw : ∀ x ∈ P, ∀ b ∈ F x, ∃ c, c ∈ S b ∧ |x 1 - a b * x 0 - c| ≤ ρ := by
    intro x hx b hb
    obtain ⟨c, hc, hc'⟩ := hSwit b ((hF x hx).1 hb) x hx hb
    exact ⟨c, hc, hc'⟩
  choose! w hwS hwinc using hw
  -- the rescaled configuration
  obtain ⟨tube, htube⟩ : ∃ tube : Pt → ℕ → Pt, tube = fun x b => !₂[a b, w x b / 4] :=
    ⟨_, rfl⟩
  have htube0 : ∀ x b, tube x b 0 = a b := by intro x b; simp [htube]
  have htube1 : ∀ x b, tube x b 1 = w x b / 4 := by intro x b; simp [htube]
  obtain ⟨T, hT⟩ : ∃ T : Pt → Finset Pt,
      T = fun y => (F ((4 : ℝ) • y)).image (tube ((4 : ℝ) • y)) := ⟨_, rfl⟩
  have hTx : ∀ x : Pt, T ((4 : ℝ)⁻¹ • x) = (F x).image (tube x) := by
    intro x; rw [hT]; simp only [smul_quarter_smul]
  have hP'card : (P.image (fun x => (4 : ℝ)⁻¹ • x)).card = P.card :=
    Finset.card_image_of_injective _ quarter_injective
  have htube_inj : ∀ x ∈ P, Set.InjOn (tube x) (F x) := by
    intro x hx b hb b' hb' hbb
    by_contra hne
    have h1 := hasep b ((hF x hx).1 hb) b' ((hF x hx).1 hb') hne
    have h2 : a b = a b' := by
      have := congrArg (fun l : Pt => l 0) hbb
      simpa only [htube0] using this
    rw [h2, sub_self, abs_zero] at h1
    linarith
  have hTcard : ∀ x ∈ P, (T ((4 : ℝ)⁻¹ • x)).card = m := by
    intro x hx
    rw [hTx, Finset.card_image_of_injOn (htube_inj x hx)]
    exact (hF x hx).2
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- the fiber conditions of RW
  have hfiber : ∀ y ∈ P.image (fun x => (4 : ℝ)⁻¹ • x),
      (m : ℝ) ≤ ((T y).card : ℝ) ∧ ((T y).card : ℝ) ≤ 2 * (m : ℝ) ∧
      (∀ l ∈ T y, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T y, ∀ l' ∈ T y, l ≠ l' → ρ / 4 ≤ dist l l') ∧
      (∀ (z : Pt) (r : ℝ), ρ / 4 ≤ r → r ≤ 1 →
        (((T y).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
          (ρ / 4) ^ (-η₀) * r ^ s * (T y).card) ∧
      (∀ l ∈ T y, |y 1 - l 0 * y 0 - l 1| ≤ ρ / 4) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨by rw [hTcard x hx], by rw [hTcard x hx]; linarith, ?_, ?_, ?_, ?_⟩
    · intro l hl
      rw [hTx] at hl
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
      have hbB := (hF x hx).1 hb
      rw [htube0, htube1]
      refine ⟨hab b hbB, ?_⟩
      have hwb := hwinc x hx b hb
      obtain ⟨h0, h1⟩ := hPbd x hx
      have hab' := hab b hbB
      have hprod : |a b * x 0| ≤ 1 := by
        rw [abs_mul]
        calc |a b| * |x 0| ≤ 1 * 1 := mul_le_mul hab' h0 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (by norm_num)]
      have h6 := abs_sub (x 1 - a b * x 0) (x 1 - a b * x 0 - w x b)
      have h5 : |x 1 - a b * x 0| ≤ 2 := (abs_sub _ _).trans (by linarith)
      rw [show x 1 - a b * x 0 - (x 1 - a b * x 0 - w x b) = w x b by ring] at h6
      linarith
    · intro l hl l' hl' hne
      rw [hTx] at hl hl'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hl'
      have hbb : b ≠ b' := fun h => hne (by rw [h])
      have h1 := hasep b ((hF x hx).1 hb) b' ((hF x hx).1 hb') hbb
      have h2 := abs_sub_apply_le_dist (tube x b) (tube x b') 0
      rw [htube0, htube0] at h2
      linarith
    · intro z r hr hr1
      have hsub : (T ((4 : ℝ)⁻¹ • x)).filter (fun l => dist l z ≤ r) ⊆
          ((F x).filter (fun b => |a b - z 0| ≤ max r ρ)).image (tube x) := by
        intro l hl
        rw [Finset.mem_filter, hTx] at hl
        obtain ⟨hl1, hlz⟩ := hl
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl1
        refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩, rfl⟩
        have h2 := abs_sub_apply_le_dist (tube x b) z 0
        rw [htube0] at h2
        exact (h2.trans hlz).trans (le_max_left _ _)
      have hcard : (((T ((4 : ℝ)⁻¹ • x)).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
          ((F x).filter (fun b => |a b - z 0| ≤ max r ρ)).card := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
      have hr0 : 0 < r := by linarith
      have hfr := hFfr x hx (z 0) (max r ρ) (le_max_right _ _) (max_le hr1 hρ1)
      have hms := max_rpow_le_four hr hρ hs hs1
      have hrs : 0 ≤ r ^ s := Real.rpow_nonneg hr0.le s
      have hκ0 : 0 ≤ ρ ^ (-κ) := Real.rpow_nonneg hρ.le _
      rw [hTcard x hx]
      have h1 : C * ρ ^ (-κ) * (max r ρ) ^ s * m ≤ C * ρ ^ (-κ) * (4 * r ^ s) * m := by
        gcongr
      have h2 : C * ρ ^ (-κ) * (4 * r ^ s) * m ≤ 16 * (C + 1) * ρ ^ (-κ) * r ^ s * m := by
        have h0 : 0 ≤ ρ ^ (-κ) * r ^ s * m := by positivity
        have e1 : C * ρ ^ (-κ) * (4 * r ^ s) * m = 4 * C * (ρ ^ (-κ) * r ^ s * m) := by ring
        have e2 : 16 * (C + 1) * ρ ^ (-κ) * r ^ s * m =
            16 * (C + 1) * (ρ ^ (-κ) * r ^ s * m) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right (by linarith) h0
      have h3 : 16 * (C + 1) * ρ ^ (-κ) * r ^ s * m ≤ (ρ / 4) ^ (-η₀) * r ^ s * m := by
        have h0 : 0 ≤ r ^ s * m := by positivity
        have e1 : 16 * (C + 1) * ρ ^ (-κ) * r ^ s * m = 16 * (C + 1) * ρ ^ (-κ) * (r ^ s * m) := by
          ring
        have e2 : (ρ / 4) ^ (-η₀) * r ^ s * m = (ρ / 4) ^ (-η₀) * (r ^ s * m) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right hloss h0
      linarith
    · intro l hl
      rw [hTx] at hl
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
      rw [htube0, htube1]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have := hwinc x hx b hb
      rw [show (4 : ℝ)⁻¹ * x 1 - a b * ((4 : ℝ)⁻¹ * x 0) - w x b / 4 =
        (x 1 - a b * x 0 - w x b) / 4 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
  -- the point conditions of RW
  have hpt_bd : ∀ y ∈ P.image (fun x => (4 : ℝ)⁻¹ • x), |y 0| ≤ 1 ∧ |y 1| ≤ 1 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h0, h1⟩ := hPbd x hx
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
    constructor <;> norm_num <;> linarith
  have hpt_sep : ∀ y ∈ P.image (fun x => (4 : ℝ)⁻¹ • x),
      ∀ y' ∈ P.image (fun x => (4 : ℝ)⁻¹ • x), y ≠ y' → ρ / 4 ≤ dist y y' := by
    intro y hy y' hy' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
    have hxx : x ≠ x' := fun h => hne (by rw [h])
    rw [dist_quarter]
    have := hPsep x hx x' hx' hxx
    linarith
  have hpt_fr : ∀ (z : Pt) (r : ℝ), ρ / 4 ≤ r → r ≤ 1 →
      (((P.image (fun x => (4 : ℝ)⁻¹ • x)).filter (fun y => dist y z ≤ r)).card : ℝ) ≤
        (ρ / 4) ^ (-η₀) * r ^ d * (P.image (fun x => (4 : ℝ)⁻¹ • x)).card := by
    intro z r hr hr1
    have h1 := quarter_point_frostman hρ hκpos.le hρ1 hC hd hd2 hPfr z r hr
    rw [hP'card]
    have hr0 : 0 < r := by linarith
    have h0 : 0 ≤ r ^ d * P.card := by positivity
    have e1 : 16 * (C + 1) * ρ ^ (-κ) * r ^ d * P.card =
        16 * (C + 1) * ρ ^ (-κ) * (r ^ d * P.card) := by ring
    have e2 : (ρ / 4) ^ (-η₀) * r ^ d * P.card = (ρ / 4) ^ (-η₀) * (r ^ d * P.card) := by ring
    rw [e1] at h1
    rw [e2]
    exact h1.trans (mul_le_mul_of_nonneg_right hloss h0)
  have hexact : ∀ y ∈ P.image (fun x => (4 : ℝ)⁻¹ • x), (T y).card = m := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hTcard x hx
  have hcfg : Configuration (ρ / 4) η₀ s d m
      (P.image (fun x => (4 : ℝ)⁻¹ • x)) T := by
    apply Configuration.of_frozen (hPne.image _) hpt_bd hpt_sep hpt_fr
    intro y hy
    have hf := hfiber y hy
    exact ⟨hexact y hy, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
  have hRWapp := hRW' (ρ / 4) (by positivity) (by linarith)
    (P.image (fun x => (4 : ℝ)⁻¹ • x)) m T hm hcfg
  -- the union of tubes
  have hunion : (P.image (fun x => (4 : ℝ)⁻¹ • x)).biUnion T ⊆
      B.biUnion (fun b => (S b).image (fun c => !₂[a b, c / 4])) := by
    intro l hl
    obtain ⟨y, hy, hly⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hTx] at hly
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hly
    refine Finset.mem_biUnion.mpr ⟨b, (hF x hx).1 hb, Finset.mem_image.mpr
      ⟨w x b, hwS x hx b hb, ?_⟩⟩
    rw [htube]
  have hunion_card : (((P.image (fun x => (4 : ℝ)⁻¹ • x)).biUnion T).card : ℝ) ≤
      B.card * M := by
    have h1 := (Finset.card_le_card hunion).trans Finset.card_biUnion_le
    have h2 : ∑ b ∈ B, ((S b).image (fun c => !₂[a b, c / 4])).card ≤ ∑ b ∈ B, M :=
      Finset.sum_le_sum fun b hb => Finset.card_image_le.trans (hScard b hb)
    rw [Finset.sum_const, smul_eq_mul] at h2
    exact_mod_cast h1.trans h2
  -- the final comparison
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmain : c₀ * (ρ / 4) ^ (-χ + α / 2) * m ≤ B.card * M := hRWapp.trans hunion_card
  have hρ4 : (ρ / 4) ^ (-χ + α / 2) = ρ ^ (-χ + α / 2) / 4 ^ (-χ + α / 2) :=
    Real.div_rpow hρ.le (by norm_num) _
  have hρκ : 0 < ρ ^ κ := Real.rpow_pos_of_pos hρ κ
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hkey : c₀ * (ρ ^ (-χ + α / 2) / 4 ^ (-χ + α / 2)) * ρ ^ κ ≤ C * M := by
    have h1 : c₀ * (ρ ^ (-χ + α / 2) / 4 ^ (-χ + α / 2)) * m * ρ ^ κ ≤ B.card * M * ρ ^ κ := by
      rw [← hρ4]; exact mul_le_mul_of_nonneg_right hmain hρκ.le
    have h2 : (B.card : ℝ) * M * ρ ^ κ ≤ C * m * M := by
      have := mul_le_mul_of_nonneg_right hBm hM0
      linarith
    have h3 : c₀ * (ρ ^ (-χ + α / 2) / 4 ^ (-χ + α / 2)) * ρ ^ κ * m ≤ C * M * m := by
      linarith
    exact le_of_mul_le_mul_right h3 hm0'
  exact final_bound hρ hρ1 hC hκα hkey (hB ρ hρ hρb')


-- Generalized from this tree's accepted o022,
-- Submission/Obl/br3_weighted_projection_of_ren_wang/UniformGraph.lean,
-- uniform_graph_projection, using cover_apply at the displayed exponent.
/-- Point pruning transfers the same rate to a dense separated graph,
with each original direction's actual intercept cover. -/
theorem graph_cover_of_incidence {s d b : ℝ} (hrate : IncidenceBound s d b)
    (hd : 0 < d) (hd2 : d ≤ 2) (hs : 0 < s) (hs1 : s ≤ 1) :
    ∀ α : ℝ, 0 < α → ∃ ε ρ₀ : ℝ, 0 < ε ∧ 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (C : Finset ℕ) (a : ℕ → ℝ) (G : Finset (EuclideanSpace ℝ (Fin 2) × ℕ)) (M : ℕ), P.Nonempty → C.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ b ∈ C, |a b| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ b ∈ C, ∀ b' ∈ C, b ≠ b' → ρ ≤ |a b - a b'|) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-ε) * r ^ d * P.card) → (∀ t r : ℝ, ρ ≤ r → r ≤ 1 → ((C.filter (fun b => |a b - t| ≤ r)).card : ℝ) ≤ ρ ^ (-ε) * r ^ s * C.card) → ρ ^ ε * (P.card : ℝ) * C.card ≤ ((G.filter (fun p => p.1 ∈ P ∧ p.2 ∈ C)).card : ℝ) → (∀ b ∈ C, ∃ S : Finset ℝ, S.card ≤ M ∧ ∀ x ∈ P, (x, b) ∈ G → ∃ c ∈ S, |x 1 - a b * x 0 - c| ≤ ρ) → ρ ^ (-b + α) ≤ (M : ℝ) := by
  classical
  intro α hα
  obtain ⟨κ, hκ, hfin⟩ := cover_apply hrate α hd hd2 hs hs1 hα
  obtain ⟨ρ₂, hρ₂, happ⟩ := hfin 2 two_pos
  refine ⟨κ / 2, min ρ₂ 1, by positivity, by positivity, ?_⟩
  intro ρ hρ hρ₀ P C a G M hPne hCne hPbd hab hPsep hCsep hPfr hCfr hdens hS
  have hρ1 : ρ ≤ 1 := (hρ₀.trans_le (min_le_right _ _)).le
  have hρ₂' : ρ < ρ₂ := hρ₀.trans_le (min_le_left _ _)
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = ρ ^ (κ / 2) := ⟨_, rfl⟩
  have hq : 0 < q := hqdef ▸ Real.rpow_pos_of_pos hρ _
  -- `ρ^(-κ/2) * q = 1` and `ρ^(-κ/2) * ρ^(-κ/2) = ρ^(-κ)`
  have hinv : ρ ^ (-(κ / 2)) * q = 1 := by
    rw [hqdef, ← Real.rpow_add hρ]; simp
  have hsq : ρ ^ (-(κ / 2)) * ρ ^ (-(κ / 2)) = ρ ^ (-κ) := by
    rw [← Real.rpow_add hρ]; ring_nf
  have hneg : 0 < ρ ^ (-(κ / 2)) := Real.rpow_pos_of_pos hρ _
  have hE : q * (P.card : ℝ) * C.card ≤
      ∑ x ∈ P, ((C.filter (fun b => (x, b) ∈ G)).card : ℝ) := by
    have h := sum_card_neighbors_eq P C G
    have h' : (∑ x ∈ P, ((C.filter (fun b => (x, b) ∈ G)).card : ℝ)) =
        ((G.filter (fun p => p.1 ∈ P ∧ p.2 ∈ C)).card : ℝ) := by
      exact_mod_cast h
    rw [h', hqdef]
    exact hdens
  obtain ⟨P', m, F, hP'P, hP'ne, hP'card, hmC, hF⟩ :=
    prune_to_common_degree P C (fun x b => (x, b) ∈ G) hq hPne hCne hE
  have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hCne.card_pos
  have hm : 0 < m := by
    have : (0 : ℝ) < m := (by positivity : (0 : ℝ) < q / 2 * C.card).trans_le hmC
    exact_mod_cast this
  -- `#P ≤ 2 ρ^(-κ/2) #P'` and `#C ≤ 2 ρ^(-κ/2) m`
  have hPP' : (P.card : ℝ) ≤ 2 * ρ ^ (-(κ / 2)) * P'.card := by
    have h := mul_le_mul_of_nonneg_left hP'card (by positivity : (0 : ℝ) ≤ 2 * ρ ^ (-(κ / 2)))
    have e : 2 * ρ ^ (-(κ / 2)) * (q / 2 * P.card) = (ρ ^ (-(κ / 2)) * q) * P.card := by ring
    rw [e, hinv, one_mul] at h
    exact h
  have hCm : (C.card : ℝ) ≤ 2 * ρ ^ (-(κ / 2)) * m := by
    have h := mul_le_mul_of_nonneg_left hmC (by positivity : (0 : ℝ) ≤ 2 * ρ ^ (-(κ / 2)))
    have e : 2 * ρ ^ (-(κ / 2)) * (q / 2 * C.card) = (ρ ^ (-(κ / 2)) * q) * C.card := by ring
    rw [e, hinv, one_mul] at h
    exact h
  refine happ ρ hρ hρ₂' P' C a F m M hP'ne (fun x hx => hPbd x (hP'P hx))
    (fun x hx y hy hxy => hPsep x (hP'P hx) y (hP'P hy) hxy) hab hCsep ?_ ?_ ?_ hm ?_ ?_
  · -- point Frostman for `P'`
    intro z r hr hr1
    have hr0 : 0 < r := hρ.trans_le hr
    have h1 : ((P'.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        (P.filter (fun x => dist x z ≤ r)).card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hP'P)
    have h2 := hPfr z r hr hr1
    have hrd : 0 ≤ ρ ^ (-(κ / 2)) * r ^ d := by positivity
    have h3 : ρ ^ (-(κ / 2)) * r ^ d * P.card ≤
        ρ ^ (-(κ / 2)) * r ^ d * (2 * ρ ^ (-(κ / 2)) * P'.card) :=
      mul_le_mul_of_nonneg_left hPP' hrd
    have e : ρ ^ (-(κ / 2)) * r ^ d * (2 * ρ ^ (-(κ / 2)) * P'.card) =
        2 * (ρ ^ (-(κ / 2)) * ρ ^ (-(κ / 2))) * r ^ d * P'.card := by ring
    rw [e, hsq] at h3
    linarith
  · intro x hx
    obtain ⟨hFsub, hFcard⟩ := hF x hx
    exact ⟨hFsub.trans (Finset.filter_subset _ _), hFcard⟩
  · -- slope Frostman for each `F x`
    intro x hx t r hr hr1
    obtain ⟨hFsub, -⟩ := hF x hx
    have hr0 : 0 < r := hρ.trans_le hr
    have h1 : (((F x).filter (fun b => |a b - t| ≤ r)).card : ℝ) ≤
        (C.filter (fun b => |a b - t| ≤ r)).card := by
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter _ (hFsub.trans (Finset.filter_subset _ _)))
    have h2 := hCfr t r hr hr1
    have hrs : 0 ≤ ρ ^ (-(κ / 2)) * r ^ s := by positivity
    have h3 : ρ ^ (-(κ / 2)) * r ^ s * C.card ≤
        ρ ^ (-(κ / 2)) * r ^ s * (2 * ρ ^ (-(κ / 2)) * m) :=
      mul_le_mul_of_nonneg_left hCm hrs
    have e : ρ ^ (-(κ / 2)) * r ^ s * (2 * ρ ^ (-(κ / 2)) * m) =
        2 * (ρ ^ (-(κ / 2)) * ρ ^ (-(κ / 2))) * r ^ s * m := by ring
    rw [e, hsq] at h3
    linarith
  · -- `ρ^κ #C ≤ 2 m`
    have h1 : ρ ^ κ ≤ q := by
      rw [hqdef]; exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
    have h2 : ρ ^ κ * C.card ≤ q * C.card :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    linarith
  · intro b hb
    obtain ⟨S, hScard, hSw⟩ := hS b hb
    refine ⟨S, hScard, fun x hx hbx => hSw x (hP'P hx) ?_⟩
    have := (hF x hx).1 hbx
    exact (Finset.mem_filter.mp this).2


/-- Weighted projection rates in exactly the accepted original-marginal
interface, with the full unit chart and arbitrary real intercept centers. -/
theorem weighted_cover_of_incidence {s d b : ℝ}
    (hrate : IncidenceBound s d b) (hs : 0 < s) (hs1 : s ≤ 1)
    (hd : 0 < d) (hd2 : d ≤ 2) :
    Submission.Obl.br3_rw_original_marginal_robust_completion.Weighted s d b := by
  classical
  intro α hα
  obtain ⟨ε, D₁, hε, hD₁, hgraph⟩ :=
    graph_cover_of_incidence hrate hd hd2 hs hs1 α hα
  obtain ⟨η, D₂, hη, hD₂, hsep⟩ :=
    Submission.br3_weighted_graph_separation d s ε hd hd2 hs hs1 hε
  refine ⟨η, min D₁ D₂, hη, lt_min hD₁ hD₂, ?_⟩
  intro ρ hρ hρD X μ B ν a G M hX hμ hB hν hpoint hslope hmass hcover
  obtain ⟨P, C, hPX, hCB, hP, hC, hPs, hCs, hPn, hCn, hedges⟩ :=
    hsep ρ hρ (hρD.trans_le (min_le_right _ _)) X μ B ν a G
      hX hμ hB hν hpoint hslope hmass
  apply hgraph ρ hρ (hρD.trans_le (min_le_left _ _)) P C a G M hP hC
    (fun x hx => (hX x (hPX hx)).2) (fun k hk => (hB k (hCB hk)).2)
    hPs hCs hPn hCn hedges
  intro k hk
  obtain ⟨S, hS, hcov⟩ := hcover k (hCB hk)
  exact ⟨S, hS, fun x hx hG => hcov x (hPX hx) hG⟩

/-- All weighted epsilon-rate inputs of the sharp recurrence are actual
consequences of accepted o076. -/
theorem uniform_epsilon_weighted_cover {κ : ℝ} (hκ : 0 < κ) :
    ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
        Submission.Obl.br3_rw_original_marginal_robust_completion.Weighted s d (s + e) := by
  obtain ⟨e, he, hrate⟩ := uniform_epsilon_incidence hκ
  refine ⟨e, he, ?_⟩
  intro s d hs hs1 hsd hd
  exact weighted_cover_of_incidence (hrate s d hs hs1 hsd hd)
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- The critical weighted-rate input follows from accepted o077. -/
theorem critical_weighted_cover {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Submission.Obl.br3_rw_original_marginal_robust_completion.Weighted s (2 - s) 1 :=
  weighted_cover_of_incidence (critical_incidence hs hs1) hs hs1.le
    (by linarith) (by linarith)

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs
