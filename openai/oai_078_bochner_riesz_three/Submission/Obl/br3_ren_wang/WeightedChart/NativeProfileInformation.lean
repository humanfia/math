import Submission.Obl.br3_ren_wang.WeightedChart.WindowProfile
import Submission.Obl.br3_ren_wang.WeightedChart.ChartPullback

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_mono log_mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open MI

/-- An actual ordinary window uses a function of the full line and its
parent point. Its conditional information is bounded by line information
at the terminal point prefix on the SAME law, without regularity or cardinality assumptions. -/
theorem ordinary_window_information_le_prefix
    {N a b : ℕ} (hab : a ≤ b) (P : Finset Plane) (T : Plane → Finset Plane)
    [Nonempty (IΩ P T)] (μ : Measure (IΩ P T)) [IsProbabilityMeasure μ] :
    information μ (gLab N a b P T) (cLab N b P T) (cLab N a P T) ≤
      mutualInformation μ (lineLab P T) (cLab N b P T) := by
  have hdpi := information_comp_le μ
    (Measurable.of_discrete : Measurable (lineLab P T))
    (Measurable.of_discrete : Measurable (cLab N b P T))
    (Measurable.of_discrete : Measurable (cLab N a P T))
    (Measurable.of_discrete : Measurable (gLab N a b P T))
    (fun q => Function.invFun (fun ω : IΩ P T =>
      (blockGrid N a ω.1.1, wline N a b ω.1.1 ω.1.2))
      (blockGrid N a q.2.1.1, wline N a b q.2.1.1 q.1.1.2))
    (fun ω => gLab_eq a b ω)
  have hchain := information_eq_mutual_sub μ
    (Measurable.of_discrete : Measurable (lineLab P T))
    Measurable.of_discrete Measurable.of_discrete
    (cLab N a P T) (cLab_nested hab)
  have h0 := mutual_nonneg μ
    (Measurable.of_discrete : Measurable (lineLab P T))
    (Measurable.of_discrete : Measurable (cLab N a P T))
  linarith only [hdpi, hchain, h0]

/-- Full-point data processing for the actual ordinary window. -/
theorem ordinary_window_information_le_full
    {N a b : ℕ} (hab : a ≤ b) (P : Finset Plane) (T : Plane → Finset Plane)
    [Nonempty (IΩ P T)] (μ : Measure (IΩ P T)) [IsProbabilityMeasure μ] :
    information μ (gLab N a b P T) (cLab N b P T) (cLab N a P T) ≤
      mutualInformation μ (lineLab P T) (pointLab P T) := by
  exact (ordinary_window_information_le_prefix (N := N) hab P T μ).trans
    (mutual_comp_le μ (Measurable.of_discrete : Measurable (lineLab P T))
      (Measurable.of_discrete : Measurable (pointLab P T))
      (Measurable.of_discrete : Measurable (cLab N b P T))
      (cLab N b P T) (fun ω => cLab_of_point b ω))

/-- The FULL native profile bounds actual window information under every
mildly dominated law. The certified window pencil exponent is independent
of the source's pencil dimension; this permits the zero-dimensional
geometric source returned by the joint-profile regularizer. All partition,
short-window and finite-ambiguity errors are absorbed before the source. -/
theorem uniform_original_window_information {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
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
      originalWindowProfile N P (s / 2 - γ) a k - ε * Real.log (1 / ρ) ≤
        information (tableMeasure q) (gLab N a (a + k) P T)
          (cLab N (a + k) P T) (cLab N a P T) := by
  classical
  obtain ⟨K, hK, hparts⟩ := Supercritical.exists_dominated_coarse_partition_bound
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
  have hcost' : originalWindowCost N P (s / 2 - γ) a (a + k) (part.cut u) (part.cut v) -
      ε / 4 * (((N : ℝ) * Real.log 2) * k) - (K : ℝ) * C₀ -
      (∑ i ∈ range K, if ρ ≤ mesh N (part.cut (i + 1)) ∧
          wmesh N (part.cut i) (part.cut (i + 1)) ≤ ρ ^ ℓ then 0 else
        ((N : ℝ) * Real.log 2) * ((part.cut (i + 1) : ℝ) - part.cut i)) ≤
      information (tableMeasure q) (gLab N a (a + k) P T)
        (cLab N (a + k) P T) (cLab N a P T) := by
    dsimp only [originalWindowCost, C₀]
    convert hcost using 1 <;> push_cast <;> ring
  have hmin := originalWindowProfile_le N P (s / 2 - γ)
    (part.bounds u (huv.trans hvK)).1 (part.mono u v huv hvK) (part.bounds v hvK).2
  have hlogρ : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ).mpr hρ1.le)
  dsimp only [C] at hconst
  nlinarith only [hcost', hshort, hprofile, hconst, hmin, mul_nonneg hε.le hlogρ]

/-- A native natural-degree chart pays its full profile through its
actual uniform geometric-pair law. Its certified angular exponent may
differ from the source's (possibly zero) geometric pencil dimension. -/
theorem uniform_native_profile_information {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (a k : ℕ), a + k ≤ n → ρ ≤ mesh N (a + k) →
      (∀ x ∈ P, ∀ j ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card) →
      originalWindowProfile N P (s / 2 - γ) a k - ε * Real.log (1 / ρ) ≤
        mutualInformation (incLaw P T m) (lineLab P T) (pointLab P T) := by
  obtain ⟨η, ζ, hη, hζ, hfamily⟩ := uniform_original_window_information hγ hs hs1 hbase hend hε
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ a k hkn hρk hprefix
  have hcard : ∀ x ∈ P, (T x).card = m := fun x hx => (src.cfg.2.2.2.2.2 x hx).1
  have hm := src.cfg.2.2.2.2.1
  haveI := incΩ_nonempty src.cfg.1 hm hcard
  haveI := incLaw_prob src.cfg.1 hm hcard
  have hpow : 1 ≤ ρ ^ (-ζ) := by
    rw [← Real.rpow_zero ρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hζ.le])
  have hcost := hchoice ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src inferInstance
    (fun _ => unif P m) (fun _ => (unif_pos src.cfg.1 hm).le)
    (sum_unif src.cfg.1 hm hcard)
    (fun _ => le_mul_of_one_le_left (unif_pos src.cfg.1 hm).le hpow) a k hkn hρk hprefix
  have hfull := ordinary_window_information_le_full (N := N) (by omega : a ≤ a + k) P T (incLaw P T m)
  change _ ≤ information (incLaw P T m) _ _ _ at hcost
  exact hcost.trans hfull

/-- The native full profile is paid on the ORIGINAL atom law of the
regularized chart. Exact pair transport preserves the full information;
only coordinate-dependent point and line codes occur in the conclusion. -/
theorem uniform_pulled_native_profile_information {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (a k : ℕ), a + k ≤ n → ρ ≤ mesh N (a + k) →
      (∀ x ∈ P, ∀ j ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ s * ((T x).image (blockGrid N j)).card) →
      ∀ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (q : Ω → ℝ), (∀ ω, 0 ≤ q ω) → ∀ pt ln : Ω → Plane,
      incPairs P T ⊆ univ.image (fun ω => (pt ω, ln ω)) →
      (∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
        if y ∈ P ∧ l ∈ T y then 1 / ((m : ℝ) * P.card) else 0) →
      originalWindowProfile N P (s / 2 - γ) a k - ε * Real.log (1 / ρ) ≤
        mutualInformation (tableMeasure q)
          (fun ω => Function.invFun (fun e : IΩ P T => e.1.2) (ln ω))
          (fun ω => Function.invFun (fun e : IΩ P T => e.1.1) (pt ω)) := by
  obtain ⟨η, hη, hfamily⟩ := uniform_native_profile_information hγ hs hs1 hbase hend hε
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ a k hkn hρk hprefix
    Ω _ _ _ q hq pt ln himage hpush
  have hcard : ∀ x ∈ P, (T x).card = m := fun x hx => (src.cfg.2.2.2.2.2 x hx).1
  haveI := incΩ_nonempty src.cfg.1 src.cfg.2.2.2.2.1 hcard
  rw [chart_information_pullback q hq pt ln P T m hcard
    (by intro e he; simpa only [Finset.mem_image] using himage he) hpush]
  exact hchoice ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src inferInstance a k hkn hρk hprefix

/-- The actual head before a chosen tube parent contributes its FULL
original profile on the final dominated law, with all errors absorbed. -/
theorem uniform_original_head_information {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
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
      originalWindowProfile N P (s / 2 - γ) 0 k - ε * Real.log (1 / ρ) ≤
        mutualInformation (tableMeasure q) (lineLab P T) (cLab N k P T) := by
  obtain ⟨η, ζ, hη, hζ, hfamily⟩ := uniform_original_window_information hγ hs hs1 hbase hend hε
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
