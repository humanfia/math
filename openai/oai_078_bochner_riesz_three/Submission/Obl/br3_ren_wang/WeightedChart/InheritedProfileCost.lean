import Submission.Obl.br3_ren_wang.WeightedChart.NativeProfileInformation
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Witness

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection (gridLogProfile)

/-- The actual cut cost for an inherited point profile in natural log
units. The old information cost is kept separate and is paid just once. -/
noncomputable def inheritedWindowCost (N : ℕ) (H : ℕ → ℝ) (κ : ℝ)
    (b u v : ℕ) : ℝ :=
  (H u + H v) / 2 + ((N : ℝ) * Real.log 2) *
    (κ * ((v : ℝ) - u) + ((b : ℝ) - v))

/-- All original native cuts are allowed; the inherited profile need
not be monotone or concave. No envelope replaces its actual values. -/
noncomputable def inheritedWindowProfile (N : ℕ) (H : ℕ → ℝ) (κ : ℝ) (a k : ℕ) : ℝ :=
  (originalWindowCuts a k).inf' (originalWindowCuts_nonempty a k)
    (fun q => inheritedWindowCost N H κ (a + k) q.1 q.2)

theorem inheritedWindowProfile_le (N : ℕ) (H : ℕ → ℝ) (κ : ℝ)
    {a k u v : ℕ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ a + k) :
    inheritedWindowProfile N H κ a k ≤ inheritedWindowCost N H κ (a + k) u v := by
  have hmem : (u, v) ∈ originalWindowCuts a k := mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨hau, huv.trans hvb⟩, mem_Icc.mpr ⟨hau.trans huv, hvb⟩⟩, huv⟩
  exact Finset.inf'_le (fun q : ℕ × ℕ => inheritedWindowCost N H κ (a + k) q.1 q.2) hmem

theorem originalWindowCost_log {N : ℕ} (hN : 0 < N) (Q : Finset Plane) (κ : ℝ)
    (a b u v : ℕ) :
    originalWindowCost N Q κ a b u v =
      (Real.log ((Q.image (blockGrid N u)).card : ℝ) +
        Real.log ((Q.image (blockGrid N v)).card : ℝ)) / 2 -
      Real.log ((Q.image (blockGrid N a)).card : ℝ) +
      ((N : ℝ) * Real.log 2) * (κ * ((v : ℝ) - u) + ((b : ℝ) - v)) := by
  have hL : (N : ℝ) * Real.log 2 ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))).ne'
  unfold originalWindowCost gridLogProfile
  field_simp
  <;> ring

/-- Every actual native prefix lower bound passes through the FULL cut
functional, paying the ORIGINAL information class I exactly once. A root
upper bound U is explicit. This argument uses no convexity assumption on H. -/
theorem inheritedWindowProfile_le_original
    {N a k : ℕ} (hN : 0 < N) (Q : Finset Plane) (H : ℕ → ℝ)
    (κ I E U : ℝ)
    (hlower : ∀ j, a ≤ j → j ≤ a + k →
      H j - I - E ≤ Real.log ((Q.image (blockGrid N j)).card : ℝ))
    (hroot : Real.log ((Q.image (blockGrid N a)).card : ℝ) ≤ U) :
    inheritedWindowProfile N H κ a k - I - E - U ≤ originalWindowProfile N Q κ a k := by
  obtain ⟨q, hq, hvalue⟩ := Finset.exists_mem_eq_inf' (originalWindowCuts_nonempty a k)
    (fun q : ℕ × ℕ => originalWindowCost N Q κ a (a + k) q.1 q.2)
  obtain ⟨hprod, huv⟩ := mem_filter.mp hq
  obtain ⟨hu, hv⟩ := mem_product.mp hprod
  obtain ⟨hau, hub⟩ := mem_Icc.mp hu
  obtain ⟨hav, hvb⟩ := mem_Icc.mp hv
  have hmin := inheritedWindowProfile_le N H κ hau huv hvb
  have hlowu := hlower q.1 hau hub
  have hlowv := hlower q.2 hav hvb
  change originalWindowProfile N Q κ a k = originalWindowCost N Q κ a (a + k) q.1 q.2 at hvalue
  rw [hvalue, originalWindowCost_log hN]
  dsimp only [inheritedWindowCost] at hmin
  linarith only [hmin, hlowu, hlowv, hroot]

/-- The native chart root has at most sixteen cells. Thus inherited
original point bounds with a common information cost retain that cost only
once in the entire native full profile. -/
theorem inherited_chart_profile_le_original
    {N k : ℕ} (hN : 0 < N) (Q : Finset Plane) (hQ : Q.Nonempty)
    (hbox : ∀ y ∈ Q, |y 0| ≤ 1 ∧ |y 1| ≤ 1)
    (H : ℕ → ℝ) (κ I E : ℝ)
    (hlower : ∀ j ≤ k, H j - I - E ≤ Real.log ((Q.image (blockGrid N j)).card : ℝ)) :
    inheritedWindowProfile N H κ 0 k - I - E - Real.log 16 ≤
      originalWindowProfile N Q κ 0 k := by
  have hc := Submission.Obl.br3_rw_sharp_joint_reverse_pruning.blockGrid_image_card_le N 0 Q hbox
  norm_num only [Nat.mul_zero, pow_zero, mul_one, one_pow] at hc
  have hroot : Real.log ((Q.image (blockGrid N 0)).card : ℝ) ≤ Real.log 16 :=
    Real.log_le_log (Nat.cast_pos.mpr (hQ.image _).card_pos) hc
  exact inheritedWindowProfile_le_original (a := 0) (k := k) hN Q H κ I E (Real.log 16)
    (by intro j _ hj; exact hlower j (by simpa only [Nat.zero_add] using hj)) hroot

/-- The FULL inherited (possibly nonconcave) original point profile is
paid on the SAME original atom law of the actual chart. The original
coarse-information class I is subtracted EXACTLY ONCE. All geometric
incidence rates, actual partitions, and probability transport are proved
by the native pipeline; no chart information hypothesis is supplied. -/
theorem uniform_pulled_inherited_profile_information {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (k : ℕ), k ≤ n → ρ ≤ mesh N k →
      (∀ x ∈ P, ∀ j ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card) →
      ∀ (H : ℕ → ℝ) (I E : ℝ),
      (∀ j ≤ k, H j - I - E ≤ Real.log ((P.image (blockGrid N j)).card : ℝ)) →
      ∀ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (q : Ω → ℝ), (∀ ω, 0 ≤ q ω) → ∀ pt ln : Ω → Plane,
      incPairs P T ⊆ univ.image (fun ω => (pt ω, ln ω)) →
      (∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
        if y ∈ P ∧ l ∈ T y then 1 / ((m : ℝ) * P.card) else 0) →
      inheritedWindowProfile N H (s / 2 - γ) 0 k - I - E - Real.log 16 -
          ε * Real.log (1 / ρ) ≤
        mutualInformation (tableMeasure q)
          (fun ω => Function.invFun (fun e : IΩ P T => e.1.2) (ln ω))
          (fun ω => Function.invFun (fun e : IΩ P T => e.1.1) (pt ω)) := by
  obtain ⟨η, hη, hfamily⟩ := uniform_pulled_native_profile_information hγ hs hs1 hbase hend hε
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ k hkn hρk hprefix
    H I E hlower Ω _ _ _ q hq pt ln himage hpush
  have hmin := inherited_chart_profile_le_original hN P src.cfg.1 src.cfg.2.1
    H (s / 2 - γ) I E hlower
  have hcost := hchoice ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ
    0 k (by simpa only [Nat.zero_add] using hkn) (by simpa only [Nat.zero_add] using hρk)
    hprefix q hq pt ln (by intro e he; simpa only [Finset.mem_image] using himage he) hpush
  linarith only [hmin, hcost]

end Submission.Obl.br3_ren_wang.WeightedChart
