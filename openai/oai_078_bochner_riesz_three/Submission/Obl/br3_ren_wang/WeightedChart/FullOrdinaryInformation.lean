import Submission.Obl.br3_ren_wang.Supercritical.FullCoarsePartition
import Submission.Obl.br3_ren_wang.WeightedChart.FullWindowFunctional

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ChartChainCuts (cutCost)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_mono log_mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open MI
open scoped Classical

/-- The full four-branch cost at two literal ORIGINAL point prefixes,
in actual logarithmic counting units. -/
noncomputable def fullOriginalWindowCost (N : ℕ) (P : Finset Plane) (s γ : ℝ)
    (a b u v : ℕ) : ℝ :=
  fullLogWindowCost (fun j => Real.log (((P.image (blockGrid N j)).card : ℝ)))
    ((N : ℝ) * Real.log 2) s γ a b u v

noncomputable def fullOriginalWindowProfile (N : ℕ) (P : Finset Plane)
    (s γ : ℝ) (a k : ℕ) : ℝ := windowCutInf (fullOriginalWindowCost N P s γ) a k

theorem fullOriginalWindowProfile_le (N : ℕ) (P : Finset Plane) (s γ : ℝ)
    {a k u v : ℕ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ a + k) :
    fullOriginalWindowProfile N P s γ a k ≤ fullOriginalWindowCost N P s γ a (a + k) u v := by
  have hmem : (u, v) ∈ originalWindowCuts a k := mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨hau, huv.trans hvb⟩, mem_Icc.mpr ⟨hau.trans huv, hvb⟩⟩, huv⟩
  exact inf'_le (fun q : ℕ × ℕ => fullOriginalWindowCost N P s γ a (a + k) q.1 q.2) hmem

theorem fullOriginalWindowCost_grid {N : ℕ} (hN : 0 < N) (P : Finset Plane)
    (s γ : ℝ) (a b u v : ℕ) :
    fullOriginalWindowCost N P s γ a b u v = ((N : ℝ) * Real.log 2) *
      cutCost s γ ((v : ℝ) - u) (gridLogProfile N P u - gridLogProfile N P a)
        (gridLogProfile N P v - gridLogProfile N P a) ((b : ℝ) - v) := by
  let B := (N : ℝ) * Real.log 2
  have hB : 0 < B := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  have hunit (j : ℕ) : B * gridLogProfile N P j =
      Real.log (((P.image (blockGrid N j)).card : ℝ)) := by
    change B * (Real.log (((P.image (blockGrid N j)).card : ℝ)) / B) = _
    field_simp
  have hA : Real.log (((P.image (blockGrid N u)).card : ℝ)) -
      Real.log (((P.image (blockGrid N a)).card : ℝ)) =
        B * (gridLogProfile N P u - gridLogProfile N P a) := by
    nlinarith only [hunit u, hunit a]
  have hV : Real.log (((P.image (blockGrid N v)).card : ℝ)) -
      Real.log (((P.image (blockGrid N a)).card : ℝ)) =
        B * (gridLogProfile N P v - gridLogProfile N P a) := by
    nlinarith only [hunit v, hunit a]
  change cutCost s γ (B * ((v : ℝ) - u)) _ _ (B * ((b : ℝ) - v)) = B * _
  rw [hA, hV, cutCost_nonneg_homogeneous hB.le]

/-- The raw central branch remains a lower bound for every full
original cut, including at pencil dimension one. -/
theorem originalWindowCost_le_fullOriginalWindowCost {N : ℕ} (hN : 0 < N)
    (P : Finset Plane) {s γ : ℝ} (hs : 0 < s) (a b u v : ℕ) :
    originalWindowCost N P (s / 2 - γ) a b u v ≤
      fullOriginalWindowCost N P s γ a b u v := by
  have hh : ((gridLogProfile N P u - gridLogProfile N P a +
      (gridLogProfile N P v - gridLogProfile N P a) + s * ((v : ℝ) - u)) / 2 -
      γ * ((v : ℝ) - u)) + ((b : ℝ) - v) ≤
      cutCost s γ ((v : ℝ) - u) (gridLogProfile N P u - gridLogProfile N P a)
        (gridLogProfile N P v - gridLogProfile N P a) ((b : ℝ) - v) := by
    unfold cutCost
    rw [if_neg hs.ne']
    exact add_le_add ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))) le_rfl
  rw [fullOriginalWindowCost_grid hN]
  unfold originalWindowCost
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  nlinarith only [hh]

theorem originalWindowProfile_le_fullOriginalWindowProfile {N : ℕ} (hN : 0 < N)
    (P : Finset Plane) {s γ : ℝ} (hs : 0 < s) (a k : ℕ) :
    originalWindowProfile N P (s / 2 - γ) a k ≤ fullOriginalWindowProfile N P s γ a k := by
  obtain ⟨w, hw, hval⟩ := exists_mem_eq_inf' (originalWindowCuts_nonempty a k)
    (fun q : ℕ × ℕ => fullOriginalWindowCost N P s γ a (a + k) q.1 q.2)
  obtain ⟨hprod, huv⟩ := mem_filter.mp hw
  have hau := (mem_Icc.mp (mem_product.mp hprod).1).1
  have hvb := (mem_Icc.mp (mem_product.mp hprod).2).2
  change fullOriginalWindowProfile N P s γ a k = _ at hval
  rw [hval]
  exact (originalWindowProfile_le N P (s / 2 - γ) hau huv hvb).trans
    (originalWindowCost_le_fullOriginalWindowCost hN P hs a (a + k) w.1 w.2)

/-- The FULL native profile bounds actual window information under every
mildly dominated law. The certified window pencil exponent is independent
of the source's pencil dimension; this permits the zero-dimensional
geometric source returned by the joint-profile regularizer. All partition,
short-window and finite-ambiguity errors are absorbed before the source. -/
theorem uniform_full_original_window_information {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hε : 0 < ε) :
    ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (q : IΩ P T → ℝ),
      (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) →
      (∀ ω, q ω ≤ ρ ^ (-ζ) * unif P m) →
      ∀ a k : ℕ, a + k ≤ n → ρ ≤ mesh N (a + k) →
      (∀ x ∈ P, ∀ j ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card) →
      fullOriginalWindowProfile N P s γ a k - ε * Real.log (1 / ρ) ≤
        information (tableMeasure q) (gLab N a (a + k) P T)
          (cLab N (a + k) P T) (cLab N a P T) := by
  classical
  obtain ⟨K, hK, hparts⟩ := Supercritical.exists_dominated_full_coarse_partition_bound
    hγ hs hs1 hbase hend (show 0 < ε / 8 by positivity)
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let ℓ := ε / (8 * K)
  have hℓ : 0 < ℓ := div_pos hε (by positivity)
  obtain ⟨η, ζ, hη, hζ, hfamily⟩ := hparts ℓ (ε / 8) hℓ (by positivity)
  let C₀ := 1 + ε / 8 * Real.log 4 + Real.log 121
  let C := (K : ℝ) * C₀
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨D, hD, hchoice⟩ := hfamily N hN
  refine ⟨min D (Real.exp ((-2 * (C + 1)) / ε)),
    lt_min hD (Real.exp_pos _), ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ q hq hq1 hdom a k hkn hρk hprefix
  obtain ⟨part, u, v, huv, hvK, hcost⟩ := hchoice ρ hρ
    (hρΔ.trans_le (min_le_left _ _)) hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ
    q hq hq1 hdom a (a + k) (by omega) hkn
    (by simpa only [Nat.add_sub_cancel_left] using hprefix)
  have hterminal : ρ ≤ mesh N (part.cut K) := by simpa only [part.last] using hρk
  have hshort := Supercritical.short_window_length_sum_le
    hρ hρ1 hℓ.le N K part.cut part.mono hterminal
  have hKℓ : (K : ℝ) * ℓ = ε / 8 := by dsimp only [ℓ]; field_simp
  rw [hKℓ] at hshort
  have hlength : ((N : ℝ) * Real.log 2) * k ≤ Real.log (1 / ρ) := by
    have hh := Real.log_le_log hρ (hρk.trans (mesh_mono N (by omega : k ≤ a + k)))
    rw [log_mesh] at hh
    simp only [one_div, Real.log_inv]
    nlinarith only [hh]
  have hprofile := mul_le_mul_of_nonneg_left hlength (by positivity : 0 ≤ ε / 4)
  have hconst : C ≤ ε / 2 * Real.log (1 / ρ) := by
    have hh := Real.log_lt_log hρ (hρΔ.trans_le (min_le_right _ _))
    rw [Real.log_exp] at hh
    have hm := mul_lt_mul_of_pos_right hh hε
    rw [div_mul_cancel₀ _ hε.ne'] at hm
    simp only [one_div, Real.log_inv]
    nlinarith only [hm.le]
  have hcost' : fullOriginalWindowCost N P s γ a (a + k) (part.cut u) (part.cut v) -
      ε / 4 * (((N : ℝ) * Real.log 2) * k) - (K : ℝ) * C₀ -
      (∑ i ∈ range K, if ρ ≤ mesh N (part.cut (i + 1)) ∧
          wmesh N (part.cut i) (part.cut (i + 1)) ≤ ρ ^ ℓ then 0 else
        ((N : ℝ) * Real.log 2) * ((part.cut (i + 1) : ℝ) - part.cut i)) ≤
      information (tableMeasure q) (gLab N a (a + k) P T)
        (cLab N (a + k) P T) (cLab N a P T) := by
    rw [fullOriginalWindowCost_grid hN]
    dsimp only [C₀]
    convert hcost using 1 <;> push_cast <;> ring
  have hmin := fullOriginalWindowProfile_le N P s γ
    (part.bounds u (huv.trans hvK)).1 (part.mono u v huv hvK) (part.bounds v hvK).2
  have hlogρ : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ).mpr hρ1.le)
  dsimp only [C] at hconst
  nlinarith only [hcost', hshort, hprofile, hconst, hmin, mul_nonneg hε.le hlogρ]


/-- The actual head before a chosen tube parent contributes its FULL
original profile on the final dominated law, with all errors absorbed. -/
theorem uniform_full_original_head_information {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hε : 0 < ε) :
    ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (q : IΩ P T → ℝ),
      (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) →
      (∀ ω, q ω ≤ ρ ^ (-ζ) * unif P m) →
      ∀ k : ℕ, k ≤ n → ρ ≤ mesh N k →
      (∀ x ∈ P, ∀ j ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card) →
      fullOriginalWindowProfile N P s γ 0 k - ε * Real.log (1 / ρ) ≤
        mutualInformation (tableMeasure q) (lineLab P T) (cLab N k P T) := by
  obtain ⟨η, ζ, hη, hζ, hfamily⟩ := uniform_full_original_window_information hγ hs hs1 hbase hend hε
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ q hq hq1 hdom k hkn hρk hprefix
  haveI := hΩ
  haveI := tableMeasure_probability q hq hq1
  have hc := hchoice ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ q hq hq1 hdom
    0 k (by simpa only [Nat.zero_add] using hkn) (by simpa only [Nat.zero_add] using hρk) hprefix
  have hu := ordinary_window_information_le_prefix (N := N) (a := 0) (b := k)
    (Nat.zero_le _) P T (tableMeasure q)
  exact hc.trans (by simpa only [Nat.zero_add] using hu)

end Submission.Obl.br3_ren_wang.WeightedChart
