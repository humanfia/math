-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/CanonicalPruning.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CanonicalPencils

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/CanonicalPruning.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Nonconcentrated)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
open CanonicalPencils

/-- A local coarse degree bound on the actual fine graph after a point
zoom. The two cell grids need only bounded overlap. Light cells cost
`7θ` of the original fine mass, and high-degree cells cost `7δ'^a`.
Every point and pencil NC input is verified before either removal. -/
theorem RwEstimate.prune_canonical_degrees {s d b : ℝ} (hR : RwEstimate s d b)
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a η : ℝ, 0 < a ∧ 0 < η ∧ ∀ C : ℝ, 7 ≤ C →
      ∃ D : ℝ, 0 < D ∧
        ∀ δ R r θ Cp Cl : ℝ, 0 < δ → 0 < R → R ≤ 1 → 0 < r → r ≤ 1 →
          R * r = δ → 0 < θ → 1 ≤ Cl → 3 * R / 4 < D →
          ∀ (q : Plane) (P : Finset Plane) (F μ : ℕ) (T : Plane → Finset Plane),
            |q 0| ≤ 1 → P.Nonempty → 0 < F → 0 < μ →
            (∀ x ∈ P, |x 0 - q 0| ≤ r ∧ |x 1 - q 1| ≤ r) →
            (∀ x ∈ P, (T x).card = F * μ) →
            (∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1) →
            (∀ x ∈ P, ∀ l ∈ T x, |Submission.Lib.BR3Incidence.residual x l| ≤ δ) →
            (∀ x ∈ P, ((T x).image
              (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R)).card = F) →
            (∀ x ∈ P, ∀ c ∈ (T x).image
              (Submission.Obl.br3_rw_critical_endpoint.Boot.cell R),
              ((T x).filter (fun l => Submission.Obl.br3_rw_critical_endpoint.Boot.cell R l = c)).card = μ) →
            Nonconcentrated (3 * R / 4) d Cp (P.image (localPoint r q)) →
            (∀ x ∈ P, Nonconcentrated (6 * R) s Cl (T x)) →
            Cp ≤ C * (3 * R / 4) ^ (-η) →
            Cl * (12 : ℝ) ^ s / θ ≤ C * (3 * R / 4) ^ (-η) →
            (P.card : ℝ) ≤ (3 * R / 4) ^ (-A) →
            (((P.image (localPoint r q)).biUnion
              (chartFamily R r q (fun x => heavyCells δ R q θ μ (T x)))).card : ℝ) ≤
                (3 * R / 4) ^ (-B) →
            ∃ W : Plane → Finset Plane,
              (∀ x ∈ P, W x ⊆ T x) ∧
              (1 - 7 * (θ + (3 * R / 4) ^ a)) * (P.card : ℝ) * (F * μ : ℕ) ≤
                ∑ x ∈ P, ((W x).card : ℝ) ∧
              ∀ c : ℤ × ℤ,
                ((P.filter (fun x => c ∈ (W x).image (canonicalCell δ R q))).card : ℝ) ≤
                  (3 * R / 4) ^ (b - ε) * P.card := by
  classical
  obtain ⟨a, η, ha, hη, hprune⟩ :=
    hR.few_high_degrees_reference hs hs2 hd hd2 A B hε
  refine ⟨a, η, ha, hη, ?_⟩
  intro C hC
  obtain ⟨D, hD, hbound⟩ := hprune C (by linarith)
  refine ⟨D, hD, ?_⟩
  intro δ R r θ Cp Cl hδ hR0 hR1 hr hr1 hscale hθ hCl hRD q P F μ T
    hq hP hF hμ hbox hcard hTbox hinc hFcard hpop hpoint hline hCp hCline hPcap hUcap
  let S := fun x => heavyCells δ R q θ μ (T x)
  let tag := canonicalCell δ R q
  let φ := canonicalLine R
  have hφ : Function.Injective φ := canonicalLine_injective hR0.ne'
  have hinj := localPoint_injective hr.ne' q
  have hRnew : 0 < 3 * R / 4 := by positivity
  have hRnew1 : 3 * R / 4 < 1 := by linarith
  have hS (x : Plane) (hx : x ∈ P) : S x ⊆ (T x).image tag := filter_subset _ _
  have hcaps (x : Plane) (hx : x ∈ P) := canonical_population_caps hδ hR0 hr.le hr1
    hscale hq (by simpa only [abs_sub_comm] using (hbox x hx).1)
    (T x) F μ (hinc x hx) (hFcard x hx) (hpop x hx)
  have hScap (x : Plane) (hx : x ∈ P) : ((S x).card : ℝ) ≤ 7 * F :=
    (Nat.cast_le.mpr (card_le_card (hS x hx))).trans (hcaps x hx).1
  have hheavy (x : Plane) (hx : x ∈ P) (c : ℤ × ℤ) (hc : c ∈ S x) :
      θ * μ ≤ (((T x).filter (fun l => tag l = c)).card : ℝ) := (mem_filter.mp hc).2
  have hcfg := canonical_reference_graph hδ hR0 hR1 hr hr1 hscale hq hs.le hCl hθ
    hP hF hμ hbox hcard hTbox hinc hS hScap hheavy hpoint hline hC hCp hCline
  have hPcap' : ((P.image (localPoint r q)).card : ℝ) ≤ (3 * R / 4) ^ (-A) := by
    rwa [card_image_of_injective _ hinj]
  obtain ⟨Bad, hBadsub, hbadmass, hdegree⟩ := hbound (3 * R / 4) hRnew hRD hRnew1
    (P.image (localPoint r q)) F (chartFamily R r q S) hcfg hPcap' hUcap
  have hbadmass' : (∑ x ∈ P, (((S x).image φ ∩ Bad).card : ℝ)) <
      (3 * R / 4) ^ a * (P.card : ℝ) * F := by
    rw [sum_image (fun x hx y hy he => hinj he), card_image_of_injective _ hinj] at hbadmass
    simpa only [chartFamily_localPoint hr.ne', φ] using hbadmass
  let W := fun x => (T x).filter (fun l => tag l ∈ S x ∧ φ (tag l) ∉ Bad)
  have hlight (x : Plane) (hx : x ∈ P) :
      (((T x).filter (fun l => tag l ∉ S x)).card : ℝ) ≤ 7 * θ * (F * μ : ℕ) := by
    have he : (T x).filter (fun l => tag l ∉ S x) =
        (T x).filter (fun l => (((T x).filter (fun z => tag z = tag l)).card : ℝ) < θ * μ) := by
      apply filter_congr
      intro l hl
      simp only [S, heavyCells, tag, mem_filter,
        mem_image_of_mem (canonicalCell δ R q) hl, true_and, not_le]
    rw [he]
    have hh := light_labels_mass_le (T x) tag (p := θ * μ) (by positivity)
    have hh' := mul_le_mul_of_nonneg_left (hcaps x hx).1
      (by positivity : (0 : ℝ) ≤ θ * μ)
    calc _ ≤ (θ * μ) * ((T x).image tag).card := hh
      _ ≤ (θ * μ) * (7 * F) := hh'
      _ = _ := by push_cast; ring
  have hlightSum : (∑ x ∈ P, (((T x).filter (fun l => tag l ∉ S x)).card : ℝ)) ≤
      7 * θ * (P.card : ℝ) * (F * μ : ℕ) := by
    exact (sum_le_sum hlight).trans_eq (by simp only [sum_const, nsmul_eq_mul]; ring)
  have hlift := lift_pruned_labels_mass P T tag S φ hφ Bad
    (p := 7 * (μ : ℝ)) (fun x hx c hc => (hcaps x hx).2 c)
  have htotal : (∑ x ∈ P, ((T x).card : ℝ)) = (P.card : ℝ) * (F * μ : ℕ) := by
    calc _ = ∑ _x ∈ P, ((F * μ : ℕ) : ℝ) :=
          sum_congr rfl (fun x hx => congrArg Nat.cast (hcard x hx))
      _ = _ := by simp only [sum_const, nsmul_eq_mul]
  have hbadFine : (7 * (μ : ℝ)) * (∑ x ∈ P, (((S x).image φ ∩ Bad).card : ℝ)) ≤
      7 * (3 * R / 4) ^ a * (P.card : ℝ) * (F * μ : ℕ) := by
    exact (mul_le_mul_of_nonneg_left hbadmass'.le (by positivity)).trans_eq
      (by push_cast; ring)
  refine ⟨W, fun _ _ => filter_subset _ _, ?_, ?_⟩
  · rw [htotal] at hlift
    change _ ≤ ∑ x ∈ P, (((T x).filter (fun l => tag l ∈ S x ∧ φ (tag l) ∉ Bad)).card : ℝ)
    nlinarith only [hlift, hlightSum, hbadFine]
  · intro c
    by_cases hcused : (P.filter (fun x => c ∈ (W x).image tag)).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hcused
      obtain ⟨hx₀P, l₀, hl₀W, hl₀c⟩ := (show x₀ ∈ P ∧ ∃ l ∈ W x₀, tag l = c from by
        simpa only [mem_filter, mem_image] using hx₀)
      have hcS : c ∈ S x₀ := hl₀c ▸ (mem_filter.mp hl₀W).2.1
      have hcBad : φ c ∉ Bad := hl₀c ▸ (mem_filter.mp hl₀W).2.2
      have hcU : φ c ∈ (P.image (localPoint r q)).biUnion (chartFamily R r q S) := by
        refine mem_biUnion.mpr ⟨localPoint r q x₀, mem_image_of_mem _ hx₀P, ?_⟩
        rw [chartFamily_localPoint hr.ne']
        exact mem_image_of_mem φ hcS
      have hd := hdegree (φ c) hcU hcBad
      rw [filter_image, card_image_of_injective _ hinj, card_image_of_injective _ hinj] at hd
      have hsub : P.filter (fun x => c ∈ (W x).image tag) ⊆
          P.filter (fun x => φ c ∈ chartFamily R r q S (localPoint r q x)) := by
        intro x hx
        obtain ⟨hxP, l, hlW, hlc⟩ := (show x ∈ P ∧ ∃ l ∈ W x, tag l = c from by
          simpa only [mem_filter, mem_image] using hx)
        refine mem_filter.mpr ⟨hxP, ?_⟩
        rw [chartFamily_localPoint hr.ne']
        exact mem_image_of_mem φ (hlc ▸ (mem_filter.mp hlW).2.1)
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans hd
    · have he := not_nonempty_iff_eq_empty.mp hcused
      rw [he, card_empty, Nat.cast_zero]
      positivity

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
