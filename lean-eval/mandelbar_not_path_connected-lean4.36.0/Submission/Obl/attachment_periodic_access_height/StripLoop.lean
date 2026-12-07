import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.StripSymmetry
import Submission.Obl.attachment_periodic_access_height.WindingJump
import Submission.Obl.attachment_periodic_access_height.AttractingCritical

/-!
# Complementary components of a compact set, and the closed-up real line of a strip

Topology used to show that the left end of the middle strip is not on the marked cycle, without
any Jordan curve theorem.

For a compact `C ⊆ ℂ`, let `V` be the component of `Cᶜ` containing a point outside a disc around
`C`. Then `frontier V ⊆ C` (`frontier_component_subset`), the frontier of `V` is not contained in
a finite part of `C` (`exists_frontier_not_mem`), and an open continuous map `T` with `T C ⊆ C`
never sends a point of `Cᶜ \ V` into `V` (`mem_component_of_map_mem`): the image of the bounded
component through that point is open, and its closure adds only points of `T C ⊆ C`, so it would
swallow the connected unbounded set `V`.

`lineE χ P z` runs along `s ↦ χ (tan (π s - π / 2))` for `0 < s < 1`, and is `P` for `s ≤ 0` and
`z` for `1 ≤ s`; it is continuous when `χ t → P` as `t → -∞` and `χ t → z` as `t → +∞`
(`continuous_lineE`).
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate Real

namespace Submission.Obl.attachment_periodic_access_height

section components

/-- Outside a disc, the plane is connected. -/
lemma isPreconnected_norm_gt {R : ℝ} (hR : 0 ≤ R) : IsPreconnected {y : ℂ | R < ‖y‖} := by
  have hset : {y : ℂ | R < ‖y‖} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (Ioi R ×ˢ univ) := by
    ext y
    constructor
    · intro hy
      exact ⟨(‖y‖, arg y), ⟨hy, trivial⟩, norm_mul_exp_arg_mul_I y⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      have hr' : R < r := hr
      show R < ‖(r : ℂ) * exp (θ * I)‖
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      exact hr'
  rw [hset]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _
    (Continuous.continuousOn (by fun_prop))

/-- The frontier of a component of the complement of a closed set `C` lies in `C`. -/
lemma frontier_component_subset {C : Set ℂ} (hC : IsClosed C) (y : ℂ) :
    frontier (connectedComponentIn Cᶜ y) ⊆ C := by
  intro x hx
  by_contra hxC
  have hVo : IsOpen (connectedComponentIn Cᶜ y) := hC.isOpen_compl.connectedComponentIn
  rw [hVo.frontier_eq] at hx
  obtain ⟨hxcl, hxV⟩ := hx
  have hWo : IsOpen (connectedComponentIn Cᶜ x) := hC.isOpen_compl.connectedComponentIn
  have hxW : x ∈ connectedComponentIn Cᶜ x := mem_connectedComponentIn hxC
  obtain ⟨w, hwW, hwV⟩ := mem_closure_iff.mp hxcl _ hWo hxW
  apply hxV
  rw [connectedComponentIn_eq hwV, ← connectedComponentIn_eq hwW]
  exact hxW

/-- **An open map preserving a compact set `C` does not move a point of a bounded complementary
component into the unbounded one.** -/
theorem mem_component_of_map_mem {C : Set ℂ} (hC : IsCompact C) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ y ∈ C, ‖y‖ ≤ R) {y₀ : ℂ} (hy₀ : R < ‖y₀‖) {T : ℂ → ℂ} (hT : Continuous T)
    (hTo : IsOpenMap T) (hTC : MapsTo T C C) {x : ℂ} (hx : x ∉ C)
    (hTx : T x ∈ connectedComponentIn Cᶜ y₀) : x ∈ connectedComponentIn Cᶜ y₀ := by
  by_contra hxV
  have hCc : IsClosed C := hC.isClosed
  have hBig : {y : ℂ | R < ‖y‖} ⊆ connectedComponentIn Cᶜ y₀ := by
    apply (isPreconnected_norm_gt hR0).subset_connectedComponentIn hy₀
    intro y hy hyC
    exact absurd (hR y hyC) (not_le.mpr hy)
  have hU₀V : ∀ y ∈ connectedComponentIn Cᶜ x, y ∉ connectedComponentIn Cᶜ y₀ := by
    intro y hyU hyV
    apply hxV
    rw [connectedComponentIn_eq hyV, ← connectedComponentIn_eq hyU]
    exact mem_connectedComponentIn hx
  have hU₀B : connectedComponentIn Cᶜ x ⊆ closedBall 0 R := by
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    exact hU₀V y hy (hBig (not_le.mp h))
  have hU₀o : IsOpen (connectedComponentIn Cᶜ x) := hCc.isOpen_compl.connectedComponentIn
  have hclK : IsCompact (closure (connectedComponentIn Cᶜ x)) :=
    (isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure
      (closure_minimal hU₀B isClosed_closedBall)
  have hWo : IsOpen (T '' connectedComponentIn Cᶜ x) := hTo _ hU₀o
  have hK' : IsCompact (T '' closure (connectedComponentIn Cᶜ x)) := hclK.image hT
  have hclW : closure (T '' connectedComponentIn Cᶜ x) ⊆ T '' closure (connectedComponentIn Cᶜ x) :=
    closure_minimal (image_mono subset_closure) hK'.isClosed
  have hVcov : connectedComponentIn Cᶜ y₀ ⊆
      T '' connectedComponentIn Cᶜ x ∪ (closure (T '' connectedComponentIn Cᶜ x))ᶜ := by
    intro y hyV
    by_cases hyW : y ∈ closure (T '' connectedComponentIn Cᶜ x)
    · left
      obtain ⟨u, hu, rfl⟩ := hclW hyW
      by_cases huU : u ∈ connectedComponentIn Cᶜ x
      · exact mem_image_of_mem T huU
      · exfalso
        have hufr : u ∈ frontier (connectedComponentIn Cᶜ x) :=
          ⟨hu, by rwa [hU₀o.interior_eq]⟩
        exact (connectedComponentIn_subset _ _ hyV) (hTC (frontier_component_subset hCc x hufr))
    · right
      exact hyW
  have hVW : connectedComponentIn Cᶜ y₀ ⊆ T '' connectedComponentIn Cᶜ x :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hWo
      isClosed_closure.isOpen_compl
      ((disjoint_compl_right (a := closure (T '' connectedComponentIn Cᶜ x))).mono_left
        subset_closure) hVcov
      ⟨T x, hTx, mem_image_of_mem T (mem_connectedComponentIn hx)⟩
  obtain ⟨B, hB⟩ := hK'.isBounded.subset_closedBall 0
  have hr : (((max R B + 1 : ℝ)) : ℂ) ∈ connectedComponentIn Cᶜ y₀ := by
    apply hBig
    show R < ‖(((max R B + 1 : ℝ)) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [le_max_left R B]
  have h1 := hB (image_mono subset_closure (hVW hr))
  rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at h1
  linarith [le_max_right R B]

/-- The frontier of the component of `Cᶜ` through `y₀` is not contained in a finite part `C'` of
`C`, as long as `C \ C'` is not empty. -/
theorem exists_frontier_not_mem {C C' : Set ℂ} (hC : IsClosed C) (hC' : C'.Finite)
    (hC'C : C' ⊆ C) {y₀ w : ℂ} (hy₀ : y₀ ∉ C) (hw : w ∈ C) (hw' : w ∉ C') :
    ∃ x ∈ frontier (connectedComponentIn Cᶜ y₀), x ∉ C' := by
  by_contra hcon
  push Not at hcon
  have hVo : IsOpen (connectedComponentIn Cᶜ y₀) := hC.isOpen_compl.connectedComponentIn
  have hconn : IsPreconnected C'ᶜ :=
    (hC'.countable.isConnected_compl_of_one_lt_rank
      (by rw [rank_real_complex]; norm_num)).isPreconnected
  have hcov : C'ᶜ ⊆ connectedComponentIn Cᶜ y₀ ∪ (closure (connectedComponentIn Cᶜ y₀))ᶜ := by
    intro y hy
    by_cases hyc : y ∈ closure (connectedComponentIn Cᶜ y₀)
    · left
      by_contra hyV
      exact hy (hcon y ⟨hyc, by rwa [hVo.interior_eq]⟩)
    · right
      exact hyc
  have hsub := hconn.subset_left_of_subset_union hVo isClosed_closure.isOpen_compl
    ((disjoint_compl_right (a := closure (connectedComponentIn Cᶜ y₀))).mono_left
      subset_closure) hcov
    ⟨y₀, fun h => hy₀ (hC'C h), mem_connectedComponentIn hy₀⟩
  exact (connectedComponentIn_subset _ _ (hsub hw')) hw

end components

section line

/-- The real line of `χ` closed up by its ends: `P` for `s ≤ 0`, `z` for `1 ≤ s`, and
`χ (tan (π s - π / 2))` in between. -/
noncomputable def lineE (χ : ℂ → ℂ) (P z : ℂ) (s : ℝ) : ℂ :=
  if s ≤ 0 then P else if 1 ≤ s then z else χ (Real.tan (π * s - π / 2))

/-- The parameter at which `lineE` passes through `χ t`. -/
noncomputable def lineParam (t : ℝ) : ℝ := (Real.arctan t + π / 2) / π

lemma lineE_angle {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    π * s - π / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
  constructor <;> nlinarith [Real.pi_pos]

lemma lineParam_mem (t : ℝ) : 0 < lineParam t ∧ lineParam t < 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  have hπ := Real.pi_pos
  unfold lineParam
  constructor
  · apply div_pos _ hπ
    linarith
  · rw [div_lt_one hπ]
    linarith

lemma lineParam_angle (t : ℝ) : π * lineParam t - π / 2 = Real.arctan t := by
  unfold lineParam
  rw [mul_div_cancel₀ _ Real.pi_pos.ne']
  ring

lemma lineE_of_mem {χ : ℂ → ℂ} {P z : ℂ} {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    lineE χ P z s = χ (Real.tan (π * s - π / 2)) := by
  unfold lineE
  simp [not_le.mpr h0, not_le.mpr h1]

lemma lineE_lineParam (χ : ℂ → ℂ) (P z : ℂ) (t : ℝ) : lineE χ P z (lineParam t) = χ t := by
  rw [lineE_of_mem (lineParam_mem t).1 (lineParam_mem t).2, lineParam_angle, Real.tan_arctan]

lemma lineE_zero (χ : ℂ → ℂ) (P z : ℂ) : lineE χ P z 0 = P := by
  simp [lineE]

lemma lineE_one (χ : ℂ → ℂ) (P z : ℂ) : lineE χ P z 1 = z := by
  simp [lineE]

lemma lineE_cases (χ : ℂ → ℂ) (P z : ℂ) (s : ℝ) :
    lineE χ P z s = P ∨ lineE χ P z s = z ∨ ∃ t : ℝ, lineE χ P z s = χ t := by
  unfold lineE
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)

/-- Beyond the parameter of `a`, the closed-up line is `z` or a point `χ t` with `a ≤ t`. -/
lemma lineE_ge {χ : ℂ → ℂ} {P z : ℂ} {a s : ℝ} (hs : lineParam a ≤ s) (hs1 : s < 1) :
    ∃ t : ℝ, a ≤ t ∧ lineE χ P z s = χ t := by
  have h0 : 0 < s := lt_of_lt_of_le (lineParam_mem a).1 hs
  refine ⟨Real.tan (π * s - π / 2), ?_, lineE_of_mem h0 hs1⟩
  have hle : Real.arctan a ≤ π * s - π / 2 := by
    rw [← lineParam_angle]
    nlinarith [Real.pi_pos]
  calc a = Real.tan (Real.arctan a) := (Real.tan_arctan a).symm
    _ ≤ Real.tan (π * s - π / 2) :=
      Real.strictMonoOn_tan.monotoneOn
        ⟨Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a⟩ (lineE_angle h0 hs1) hle

/-- Before the parameter of `b`, the closed-up line is a point `χ t` with `t ≤ b`. -/
lemma lineE_le {χ : ℂ → ℂ} {P z : ℂ} {b s : ℝ} (hs0 : 0 < s) (hs : s ≤ lineParam b) :
    ∃ t : ℝ, t ≤ b ∧ lineE χ P z s = χ t := by
  have h1 : s < 1 := lt_of_le_of_lt hs (lineParam_mem b).2
  refine ⟨Real.tan (π * s - π / 2), ?_, lineE_of_mem hs0 h1⟩
  have hle : π * s - π / 2 ≤ Real.arctan b := by
    rw [← lineParam_angle]
    nlinarith [Real.pi_pos]
  calc Real.tan (π * s - π / 2) ≤ Real.tan (Real.arctan b) :=
      Real.strictMonoOn_tan.monotoneOn (lineE_angle hs0 h1)
        ⟨Real.neg_pi_div_two_lt_arctan b, Real.arctan_lt_pi_div_two b⟩ hle
    _ = b := Real.tan_arctan b

/-- The closed-up line is continuous. -/
theorem continuous_lineE {χ : ℂ → ℂ} {P z : ℂ} (hχ : ∀ t : ℝ, ContinuousAt χ t)
    (hl : Tendsto (fun t : ℝ => χ t) atBot (𝓝 P))
    (hr : Tendsto (fun t : ℝ => χ t) atTop (𝓝 z)) : Continuous (lineE χ P z) := by
  have hφ : ∀ s : ℝ, 0 < s → s < 1 →
      ContinuousAt (fun s : ℝ => χ (Real.tan (π * s - π / 2))) s := by
    intro s h0 h1
    have hcos : Real.cos (π * s - π / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo (lineE_angle h0 h1)).ne'
    have htan : ContinuousAt Real.tan (π * s - π / 2) := Real.continuousAt_tan.mpr hcos
    have h1' : ContinuousAt (fun s : ℝ => π * s - π / 2) s := by fun_prop
    have h2 : ContinuousAt (fun s : ℝ => Real.tan (π * s - π / 2)) s :=
      ContinuousAt.comp (g := Real.tan) (f := fun s : ℝ => π * s - π / 2) htan h1'
    have h3 : ContinuousAt (fun s : ℝ => ((Real.tan (π * s - π / 2) : ℝ) : ℂ)) s :=
      ContinuousAt.comp (g := fun r : ℝ => (r : ℂ))
        (f := fun s : ℝ => Real.tan (π * s - π / 2)) Complex.continuous_ofReal.continuousAt h2
    exact ContinuousAt.comp (g := χ) (f := fun s : ℝ => ((Real.tan (π * s - π / 2) : ℝ) : ℂ))
      (hχ _) h3
  have haff : Continuous (fun s : ℝ => π * s - π / 2) := by fun_prop
  have hlim0 : Tendsto (fun s : ℝ => χ (Real.tan (π * s - π / 2))) (𝓝[>] 0) (𝓝 P) := by
    have h1 : Tendsto (fun s : ℝ => π * s - π / 2) (𝓝[>] 0) (𝓝[>] (-(π / 2))) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h := haff.tendsto 0
        simp only [mul_zero, zero_sub] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : (0 : ℝ) < s := hs
        show -(π / 2) < π * s - π / 2
        nlinarith [Real.pi_pos]
    exact hl.comp (Real.tendsto_tan_neg_pi_div_two.comp h1)
  have hlim1 : Tendsto (fun s : ℝ => χ (Real.tan (π * s - π / 2))) (𝓝[<] 1) (𝓝 z) := by
    have h1 : Tendsto (fun s : ℝ => π * s - π / 2) (𝓝[<] 1) (𝓝[<] (π / 2)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h := haff.tendsto 1
        have he : π * 1 - π / 2 = π / 2 := by ring
        rw [he] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s < 1 := hs
        show π * s - π / 2 < π / 2
        nlinarith [Real.pi_pos]
    exact hr.comp (Real.tendsto_tan_pi_div_two.comp h1)
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have he : (fun _ : ℝ => P) =ᶠ[𝓝 s] lineE χ P z := by
      filter_upwards [Iio_mem_nhds hs] with u hu
      have hu' : u ≤ 0 := le_of_lt hu
      simp [lineE, hu']
    exact continuousAt_const.congr he
  · rw [continuousAt_iff_continuous_left'_right']
    constructor
    · show Tendsto (lineE χ P z) (𝓝[<] 0) (𝓝 (lineE χ P z 0))
      rw [lineE_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : u ≤ 0 := le_of_lt hu
      simp [lineE, hu']
    · show Tendsto (lineE χ P z) (𝓝[>] 0) (𝓝 (lineE χ P z 0))
      rw [lineE_zero]
      refine hlim0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
      exact (lineE_of_mem hu.1 hu.2).symm
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have he : (fun s : ℝ => χ (Real.tan (π * s - π / 2))) =ᶠ[𝓝 s] lineE χ P z := by
        filter_upwards [Ioo_mem_nhds hs hs1] with u hu
        exact (lineE_of_mem hu.1 hu.2).symm
      exact (hφ s hs hs1).congr he
    · rw [continuousAt_iff_continuous_left'_right']
      constructor
      · show Tendsto (lineE χ P z) (𝓝[<] 1) (𝓝 (lineE χ P z 1))
        rw [lineE_one]
        refine hlim1.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with u hu
        exact (lineE_of_mem hu.1 hu.2).symm
      · show Tendsto (lineE χ P z) (𝓝[>] 1) (𝓝 (lineE χ P z 1))
        rw [lineE_one]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
        have hu0 : ¬ u ≤ 0 := by
          have : (1 : ℝ) < u := hu
          linarith
        simp [lineE, hu0, hu1]
    · have he : (fun _ : ℝ => z) =ᶠ[𝓝 s] lineE χ P z := by
        filter_upwards [Ioi_mem_nhds hs1] with u hu
        have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
        have hu0 : ¬ u ≤ 0 := by
          have : (1 : ℝ) < u := hu
          linarith
        simp [lineE, hu0, hu1]
      exact continuousAt_const.congr he

end line

section cycle

open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.parabolic_basin_jordan_boundary (markedCycle)

/-- **The left end of the middle strip is not on the marked cycle.**

`χ` is injective and holomorphic on the strip `S = {|Im ζ| < h}`, conjugates `F = f^10` to
`ζ ↦ ζ + 1` and `f^5` to `ζ ↦ conj ζ + 1/2`, and its real line runs from `P` (at `-∞`) to `z` (at
`+∞`). If `P = f^j z`, the five arcs `f^k (χ ℝ)` and the cycle points form a compact set `C` with
`f C ⊆ C`. Let `V` be the unbounded component of `Cᶜ`. Its frontier lies in `C` and is not inside
the cycle, so near a frontier point `f^k (χ t)` the open map `f^k ∘ χ` puts a point `f^k (χ ζ)`,
`Im ζ ≠ 0`, into `V`; pulling back along `f` (which never moves a point of `Cᶜ \ V` into `V`) gives
`χ ζ ∈ V`. The connected half-strip of `ζ` then lies in `V`, and `f^5` sends the other half-strip
into it, so both half-strips lie in `V`. But the winding number of the closed loop
`χ ℝ ∪ (arcs back from z to P)` vanishes on `V` and jumps by `2πi` across `χ ℝ`
(`chain_jump`). -/
theorem not_mem_markedCycle_of_strip {c z P : ℂ} {χ : ℂ → ℂ} {h : ℝ} (hh : 0 < h)
    (hz5 : (Tantibar c)^[5] z = z) (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hχd : DifferentiableOn ℂ χ {ζ : ℂ | |ζ.im| < h}) (hχi : InjOn χ {ζ : ℂ | |ζ.im| < h})
    (hF : ∀ ζ : ℂ, |ζ.im| < h → (Tantibar c)^[10] (χ ζ) = χ (ζ + 1))
    (hsym : ∀ ζ : ℂ, |ζ.im| < h → (Tantibar c)^[5] (χ ζ) = χ (conj ζ + 1 / 2))
    (hbasin : ∀ ζ : ℂ, |ζ.im| < h →
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] (χ ζ)) atTop (𝓝 z))
    (hright : Tendsto (fun t : ℝ => χ t) atTop (𝓝 z))
    (hleft : Tendsto (fun t : ℝ => χ t) atBot (𝓝 P)) :
    P ∉ markedCycle c z := by
  intro hP
  set f := Tantibar c with hfdef
  set S : Set ℂ := {ζ : ℂ | |ζ.im| < h} with hSdef
  have hSo : IsOpen S := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have hS1 : ∀ ζ ∈ S, ζ + 1 ∈ S := fun ζ hζ => by simpa [hSdef] using hζ
  have hreal : ∀ t : ℝ, (t : ℂ) ∈ S := fun t => by simp [hSdef, hh]
  have hfc : ∀ n : ℕ, Continuous (f^[n]) := fun n =>
    (continuous_iterate_tantibar n).comp (continuous_const.prodMk continuous_id)
  have hfo : ∀ n : ℕ, IsOpenMap (f^[n]) := isOpenMap_iterate_tantibar c
  have hcomm : ∀ m n : ℕ, ∀ w, f^[m] (f^[n] w) = f^[n] (f^[m] w) := fun m n w => by
    rw [← iterate_add_apply, ← iterate_add_apply, add_comm]
  -- the marked cycle
  have hz10 : f^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, iterate_add_apply, hz5, hz5]
  have hzper : IsPeriodicPt f 5 z := hz5
  have hcycIter : ∀ n : ℕ, ∀ y ∈ markedCycle c z, f^[n] y ∈ markedCycle c z := by
    rintro n y ⟨i, rfl⟩
    refine ⟨⟨(n + i) % 5, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    show f^[(n + i) % 5] z = f^[n] (f^[i] z)
    rw [← iterate_add_apply, hzper.iterate_mod_apply]
  have hcyc10 : ∀ y ∈ markedCycle c z, f^[10] y = y := by
    rintro y ⟨i, rfl⟩
    show f^[10] (f^[i] z) = f^[i] z
    rw [hcomm, hz10]
  have hcyc5 : ∀ y ∈ markedCycle c z, f^[5] y = y := by
    rintro y ⟨i, rfl⟩
    show f^[5] (f^[i] z) = f^[i] z
    rw [hcomm, hz5]
  have hzM : z ∈ markedCycle c z := ⟨0, rfl⟩
  have hcycinj : ∀ k m : ℕ, k < 5 → m < 5 → f^[k] z = f^[m] z → k = m := by
    have key : ∀ k m : ℕ, k < m → m < 5 → f^[k] z ≠ f^[m] z := by
      intro k m hkm hm heq
      have h1 := congrArg (f^[5 - m]) heq
      rw [← iterate_add_apply, ← iterate_add_apply, show 5 - m + m = 5 by omega, hz5] at h1
      exact hper (5 - m + k) (by omega) (by omega) h1
    intro k m hk hm heq
    rcases lt_trichotomy k m with h' | h' | h'
    · exact absurd heq (key k m h' hm)
    · exact h'
    · exact absurd heq.symm (key m k h' hk)
  have hfixdvd : ∀ a : ℕ, f^[a] z = z → 5 ∣ a := by
    intro a ha
    by_contra hnd
    have h1 : f^[a % 5] z = z := by rw [hzper.iterate_mod_apply, ha]
    exact hper (a % 5) (Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)))
      (Nat.mod_lt _ (by norm_num)) h1
  -- no strip point is a cycle point
  have hnotcyc : ∀ ζ ∈ S, χ ζ ∉ markedCycle c z := by
    intro ζ hζ hc
    have h1 : χ (ζ + 1) = χ ζ := by rw [← hF ζ hζ, hcyc10 _ hc]
    have h2 := hχi (hS1 ζ hζ) hζ h1
    have h3 : (1 : ℂ) = 0 := by linear_combination h2
    exact one_ne_zero h3
  -- the closed-up real line
  have hχc : ∀ t : ℝ, ContinuousAt χ t := fun t =>
    hχd.continuousOn.continuousAt (hSo.mem_nhds (hreal t))
  have hEc : Continuous (lineE χ P z) := continuous_lineE hχc hleft hright
  set K₀ : Set ℂ := lineE χ P z '' Icc 0 1 with hK₀def
  have hK₀c : IsCompact K₀ := isCompact_Icc.image hEc
  have hχK₀ : ∀ t : ℝ, χ t ∈ K₀ := fun t =>
    ⟨lineParam t, Ioo_subset_Icc_self (lineParam_mem t), lineE_lineParam χ P z t⟩
  have hzK₀ : z ∈ K₀ := ⟨1, ⟨zero_le_one, le_refl _⟩, lineE_one χ P z⟩
  have hK₀cases : ∀ w ∈ K₀, w ∈ markedCycle c z ∨ ∃ t : ℝ, w = χ t := by
    rintro w ⟨s, -, rfl⟩
    rcases lineE_cases χ P z s with h' | h' | ⟨t, h'⟩
    · left
      rw [h']
      exact hP
    · left
      rw [h']
      exact hzM
    · exact Or.inr ⟨t, h'⟩
  have hgK₀ : ∀ w ∈ K₀, f^[5] w ∈ K₀ := by
    intro w hw
    rcases hK₀cases w hw with hwc | ⟨t, rfl⟩
    · rw [hcyc5 w hwc]
      exact hw
    · rw [hsym t (hreal t), Complex.conj_ofReal]
      have h1 : (t : ℂ) + 1 / 2 = ((t + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h1]
      exact hχK₀ _
  -- the invariant compact set
  set C : Set ℂ := ⋃ k : Fin 5, f^[k] '' K₀ with hCdef
  have hCc : IsCompact C := isCompact_iUnion fun k => hK₀c.image (hfc k)
  have hCmem : ∀ n : ℕ, ∀ w ∈ K₀, f^[n] w ∈ C := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hw
      by_cases hn : n < 5
      · exact mem_iUnion.mpr ⟨⟨n, hn⟩, w, hw, rfl⟩
      · have h1 : f^[n] w = f^[n - 5] (f^[5] w) := by
          rw [← iterate_add_apply, show n - 5 + 5 = n by omega]
        rw [h1]
        exact ih (n - 5) (by omega) _ (hgK₀ w hw)
  have hCK : ∀ y ∈ C, ∃ k : ℕ, k < 5 ∧ ∃ w ∈ K₀, f^[k] w = y := by
    intro y hy
    obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.mp hy
    exact ⟨k, k.2, w, hw, rfl⟩
  have hfC : ∀ n : ℕ, MapsTo (f^[n]) C C := by
    intro n y hy
    obtain ⟨k, -, w, hw, rfl⟩ := hCK y hy
    rw [← iterate_add_apply]
    exact hCmem _ w hw
  have hcycC : markedCycle c z ⊆ C := by
    rintro y ⟨i, rfl⟩
    exact hCmem i z hzK₀
  -- off the real line, the first five images of strip points avoid `C`
  have hAoff : ∀ ζ ∈ S, ζ.im ≠ 0 → ∀ k : ℕ, k < 5 → f^[k] (χ ζ) ∉ C := by
    intro ζ hζ him k hk hmem
    obtain ⟨m, hm, w, hw, hmw⟩ := hCK _ hmem
    rcases hK₀cases w hw with hwc | ⟨t, rfl⟩
    · have hy : f^[k] (χ ζ) ∈ markedCycle c z := hmw ▸ hcycIter m w hwc
      have h1 : f^[k] (χ (ζ + 1)) = f^[k] (χ ζ) := by
        rw [← hF ζ hζ, hcomm, hcyc10 _ hy]
      have h2 := congrArg (f^[10 - k]) h1
      rw [← iterate_add_apply, ← iterate_add_apply, show 10 - k + k = 10 by omega,
        hF _ (hS1 ζ hζ), hF ζ hζ] at h2
      have h3 := hχi (hS1 _ (hS1 ζ hζ)) (hS1 ζ hζ) h2
      have h4 : (1 : ℂ) = 0 := by linear_combination h3
      exact one_ne_zero h4
    · have hl1 : Tendsto (fun n : ℕ => f^[10 * n] (f^[k] (χ ζ))) atTop (𝓝 (f^[k] z)) := by
        have h1 := ((hfc k).tendsto z).comp (hbasin ζ hζ)
        refine h1.congr (fun n => ?_)
        simp only [comp_apply]
        rw [hcomm]
      have hl2 : Tendsto (fun n : ℕ => f^[10 * n] (f^[k] (χ ζ))) atTop (𝓝 (f^[m] z)) := by
        have h1 := ((hfc m).tendsto z).comp (hbasin t (hreal t))
        refine h1.congr (fun n => ?_)
        simp only [comp_apply]
        rw [← hmw, hcomm]
      have hkm : k = m := hcycinj k m hk hm (tendsto_nhds_unique hl1 hl2)
      subst hkm
      have h2 := congrArg (f^[10 - k]) hmw
      rw [← iterate_add_apply, ← iterate_add_apply, show 10 - k + k = 10 by omega,
        hF _ (hreal t), hF ζ hζ] at h2
      have h3 := hχi (hS1 _ (hreal t)) (hS1 ζ hζ) h2
      have h4 : ζ = t := by linear_combination -h3
      apply him
      rw [h4, Complex.ofReal_im]
  -- the unbounded component
  obtain ⟨R₁, hR₁⟩ := hCc.isBounded.subset_closedBall 0
  set R : ℝ := max R₁ 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : ∀ y ∈ C, ‖y‖ ≤ R := by
    intro y hy
    have h1 := hR₁ hy
    rw [mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left _ _)
  set y₀ : ℂ := ((R + 1 : ℝ) : ℂ) with hy₀def
  have hy₀R : R < ‖y₀‖ := by
    rw [hy₀def, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hy₀C : y₀ ∉ C := fun h' => absurd (hR _ h') (not_le.mpr hy₀R)
  set V := connectedComponentIn Cᶜ y₀ with hVdef
  have hVC : ∀ y ∈ V, y ∉ C := fun y hy => connectedComponentIn_subset _ _ hy
  have hy₀V : y₀ ∈ V := mem_connectedComponentIn hy₀C
  have hpull : ∀ T : ℂ → ℂ, Continuous T → IsOpenMap T → MapsTo T C C →
      ∀ x, x ∉ C → T x ∈ V → x ∈ V := fun T hT hTo hTC x hx hTx =>
    mem_component_of_map_mem hCc hR0 hR hy₀R hT hTo hTC hx hTx
  -- `χ` is an open map on the strip, and `χ'` does not vanish somewhere on the real line
  have hχa : AnalyticOnNhd ℂ χ S := hχd.analyticOnNhd hSo
  have hconv : ∀ a b : ℝ, Convex ℝ {ζ : ℂ | a < ζ.im ∧ ζ.im < b} := by
    intro a b
    have h1 : Convex ℝ {ζ : ℂ | a < ζ.im} := convex_halfSpace_gt Complex.imLm.isLinear a
    have h2 : Convex ℝ {ζ : ℂ | ζ.im < b} := convex_halfSpace_lt Complex.imLm.isLinear b
    exact h1.inter h2
  have hSeq : S = {ζ : ℂ | -h < ζ.im ∧ ζ.im < h} := by
    ext ζ
    simp [hSdef, abs_lt]
  have hSpc : IsPreconnected S := by
    rw [hSeq]
    exact (hconv _ _).isPreconnected
  have hχnc : ¬ ∃ w, ∀ ζ ∈ S, χ ζ = w := by
    rintro ⟨w, hw⟩
    have h01 := hχi (hreal 0) (hreal 1) ((hw _ (hreal 0)).trans (hw _ (hreal 1)).symm)
    norm_num at h01
  have hχopen : ∀ s ⊆ S, IsOpen s → IsOpen (χ '' s) :=
    (hχa.is_constant_or_isOpen hSpc).resolve_left hχnc
  have hderiv : ∃ t₀ : ℝ, deriv χ t₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hda : AnalyticOnNhd ℂ (deriv χ) S := hχa.deriv
    have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), deriv χ ζ = 0 := by
      have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h2 := Complex.continuous_ofReal.tendsto (0 : ℝ)
          rw [Complex.ofReal_zero] at h2
          exact h2.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact Complex.ofReal_ne_zero.mpr ht
      exact h1.frequently (Frequently.of_forall fun t => hall t)
    have h0S : (0 : ℂ) ∈ S := by simpa using hreal 0
    have hzero := hda.eqOn_zero_of_preconnected_of_frequently_eq_zero hSpc h0S hfreq
    have hconst := hSo.is_const_of_fderiv_eq_zero hSpc hχd (fun ζ hζ =>
      ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv]; exact hzero hζ)) (hreal 0) (hreal 1)
    have h01 := hχi (hreal 0) (hreal 1) hconst
    norm_num at h01
  -- a point of `V` on a half-strip
  have hK1 : ∃ ζ ∈ S, ζ.im ≠ 0 ∧ χ ζ ∈ V := by
    obtain ⟨x₀, hx₀fr, hx₀c⟩ := exists_frontier_not_mem hCc.isClosed (Set.finite_range _) hcycC
      hy₀C (hCmem 0 _ (hχK₀ 0)) (hnotcyc _ (hreal 0))
    have hx₀C := frontier_component_subset hCc.isClosed y₀ hx₀fr
    obtain ⟨k, hk, w, hw, rfl⟩ := hCK _ hx₀C
    rcases hK₀cases w hw with hwc | ⟨t₁, rfl⟩
    · exact absurd (hcycIter k w hwc) hx₀c
    have hN : f^[k] '' (χ '' S) ∈ 𝓝 (f^[k] (χ t₁)) :=
      (hfo k _ (hχopen S subset_rfl hSo)).mem_nhds ⟨χ t₁, ⟨(t₁ : ℂ), hreal t₁, rfl⟩, rfl⟩
    obtain ⟨y, ⟨u, ⟨ζ, hζ, rfl⟩, rfl⟩, hyV⟩ :=
      mem_closure_iff_nhds.mp (frontier_subset_closure hx₀fr) _ hN
    have him : ζ.im ≠ 0 := by
      intro him
      have hre : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simp [him])
      apply hVC _ hyV
      rw [hre]
      exact hCmem k _ (hχK₀ _)
    refine ⟨ζ, hζ, him, ?_⟩
    have hpb : ∀ i : ℕ, i < 5 → f^[i] (χ ζ) ∈ V → χ ζ ∈ V := by
      intro i
      induction i with
      | zero => exact fun _ h' => h'
      | succ i ih =>
        intro hi h'
        apply ih (by omega)
        apply hpull (f^[1]) (hfc 1) (hfo 1) (hfC 1) _ (hAoff ζ hζ him i (by omega))
        have h2 : f^[i + 1] (χ ζ) = f^[1] (f^[i] (χ ζ)) := by
          rw [← iterate_add_apply, add_comm]
        rwa [← h2]
    exact hpb k hk hyV
  -- a connected half-strip meeting `V` lies in `V`
  have hside : ∀ H : Set ℂ, Convex ℝ H → H ⊆ S → (∀ ζ ∈ H, ζ.im ≠ 0) →
      ∀ ζ₁ ∈ H, χ ζ₁ ∈ V → ∀ ζ ∈ H, χ ζ ∈ V := by
    intro H hHc hHS hHim ζ₁ hζ₁ hV ζ hζ
    have hpc : IsPreconnected (χ '' H) :=
      hHc.isPreconnected.image _ (hχd.continuousOn.mono hHS)
    have hsub : χ '' H ⊆ Cᶜ := by
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hAoff ξ (hHS hξ) (hHim ξ hξ) 0 (by norm_num)
    have h1 := hpc.subset_connectedComponentIn (mem_image_of_mem χ hζ₁) hsub
    rw [← connectedComponentIn_eq hV] at h1
    exact h1 (mem_image_of_mem χ hζ)
  have hflip : ∀ ζ ∈ S, ζ.im ≠ 0 → χ (conj ζ + 1 / 2) ∈ V → χ ζ ∈ V := by
    intro ζ hζ him hV
    apply hpull (f^[5]) (hfc 5) (hfo 5) (hfC 5) (χ ζ) (hAoff ζ hζ him 0 (by norm_num))
    rw [hsym ζ hζ]
    exact hV
  have hconjim : ∀ ζ : ℂ, (conj ζ + 1 / 2).im = -ζ.im := fun ζ => by simp
  have hHp : {ζ : ℂ | 0 < ζ.im ∧ ζ.im < h} ⊆ S := fun ζ hζ => by
    show |ζ.im| < h
    rw [abs_lt]
    exact ⟨by linarith [hζ.1], hζ.2⟩
  have hHm : {ζ : ℂ | -h < ζ.im ∧ ζ.im < 0} ⊆ S := fun ζ hζ => by
    show |ζ.im| < h
    rw [abs_lt]
    exact ⟨hζ.1, by linarith [hζ.2]⟩
  have hall : ∀ ζ ∈ S, ζ.im ≠ 0 → χ ζ ∈ V := by
    obtain ⟨ζ₁, hζ₁S, hζ₁im, hζ₁V⟩ := hK1
    have hζ₁' : |ζ₁.im| < h := hζ₁S
    rw [abs_lt] at hζ₁'
    intro ζ hζ him
    have hζ' : |ζ.im| < h := hζ
    rw [abs_lt] at hζ'
    have hc : |(conj ζ + 1 / 2).im| < h := by rw [hconjim, abs_neg]; exact hζ
    rcases lt_or_gt_of_ne hζ₁im with h₁ | h₁
    · have hside' := hside _ (hconv (-h) 0) hHm (fun ξ hξ => hξ.2.ne) ζ₁ ⟨hζ₁'.1, h₁⟩ hζ₁V
      rcases lt_or_gt_of_ne him with h₂ | h₂
      · exact hside' ζ ⟨hζ'.1, h₂⟩
      · apply hflip ζ hζ him
        exact hside' _ ⟨by rw [hconjim]; linarith, by rw [hconjim]; linarith⟩
    · have hside' := hside _ (hconv 0 h) hHp (fun ξ hξ => hξ.1.ne') ζ₁ ⟨h₁, hζ₁'.2⟩ hζ₁V
      rcases lt_or_gt_of_ne him with h₂ | h₂
      · apply hflip ζ hζ him
        exact hside' _ ⟨by rw [hconjim]; linarith, by rw [hconjim]; linarith⟩
      · exact hside' ζ ⟨h₂, hζ'.2⟩
  -- the closed loop through `χ ℝ`, and its winding number
  obtain ⟨t₀, ht₀⟩ := hderiv
  have hball : ball (t₀ : ℂ) h ⊆ S := by
    intro ζ hζ
    show |ζ.im| < h
    have h1 : |(ζ - t₀).im| ≤ ‖ζ - t₀‖ := Complex.abs_im_le_norm _
    rw [mem_ball, dist_eq_norm] at hζ
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    linarith
  obtain ⟨δ₀, hδ₀, hjump⟩ := chain_jump hh (hχd.mono hball) (hχi.mono hball) ht₀
  set δ := δ₀ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hδδ₀ : δ < δ₀ := by linarith
  set D : Set ℂ := C \ {χ t₀} with hDdef
  have hχt₀ : ∀ t : ℝ, t ≠ t₀ → χ t ≠ χ t₀ := fun t ht he =>
    ht (Complex.ofReal_injective (hχi (hreal t) (hreal t₀) he))
  have hcycD : ∀ y ∈ markedCycle c z, y ∈ D := fun y hy =>
    ⟨hcycC hy, fun he => hnotcyc _ (hreal t₀) (by rw [← mem_singleton_iff.mp he]; exact hy)⟩
  have hright_path : JoinedIn D (χ ((t₀ + δ : ℝ) : ℂ)) z := by
    have hJ : JoinedIn (Icc (lineParam (t₀ + δ)) 1) (lineParam (t₀ + δ)) 1 :=
      ((convex_Icc _ _).isPathConnected (nonempty_Icc.2 (lineParam_mem _).2.le)).joinedIn _
        ⟨le_rfl, (lineParam_mem _).2.le⟩ _ ⟨(lineParam_mem _).2.le, le_rfl⟩
    have hJ' := hJ.map (f := lineE χ P z) hEc.continuousOn
    rw [lineE_lineParam, lineE_one] at hJ'
    refine hJ'.mono ?_
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    rcases eq_or_lt_of_le hs2 with rfl | hs2'
    · rw [lineE_one]
      exact hcycD z hzM
    · obtain ⟨t, ht, he⟩ := lineE_ge (χ := χ) (P := P) (z := z) hs1 hs2'
      rw [he]
      exact ⟨hCmem 0 _ (hχK₀ t), hχt₀ t (ne_of_gt (by linarith))⟩
  have hleft_path : JoinedIn D P (χ ((t₀ - δ : ℝ) : ℂ)) := by
    have hJ : JoinedIn (Icc 0 (lineParam (t₀ - δ))) 0 (lineParam (t₀ - δ)) :=
      ((convex_Icc _ _).isPathConnected (nonempty_Icc.2 (lineParam_mem _).1.le)).joinedIn _
        ⟨le_rfl, (lineParam_mem _).1.le⟩ _ ⟨(lineParam_mem _).1.le, le_rfl⟩
    have hJ' := hJ.map (f := lineE χ P z) hEc.continuousOn
    rw [lineE_zero, lineE_lineParam] at hJ'
    refine hJ'.mono ?_
    rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    rcases eq_or_lt_of_le hs1 with rfl | hs1'
    · rw [lineE_zero]
      exact hcycD P hP
    · obtain ⟨t, ht, he⟩ := lineE_le (χ := χ) (P := P) (z := z) hs1' hs2
      rw [he]
      exact ⟨hCmem 0 _ (hχK₀ t), hχt₀ t (ne_of_lt (by linarith))⟩
  have hmid : JoinedIn D z P := by
    obtain ⟨j, hj'⟩ := id hP
    have hj : f^[(j : ℕ)] z = P := hj'
    by_cases hj0 : (j : ℕ) = 0
    · rw [← hj]
      show JoinedIn D z (f^[(j : ℕ)] z)
      rw [hj0]
      exact JoinedIn.refl (hcycD z hzM)
    have hJ01 : JoinedIn (Icc (0 : ℝ) 1) 0 1 :=
      ((convex_Icc _ _).isPathConnected (nonempty_Icc.2 zero_le_one)).joinedIn _
        ⟨le_rfl, zero_le_one⟩ _ ⟨zero_le_one, le_rfl⟩
    have harc : ∀ a : ℕ, ¬ 5 ∣ a → JoinedIn D (f^[a] P) (f^[a] z) := by
      intro a ha
      have hJ' := hJ01.map (f := fun s => f^[a] (lineE χ P z s)) ((hfc a).comp hEc).continuousOn
      simp only [lineE_zero, lineE_one] at hJ'
      refine hJ'.mono ?_
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨hCmem a _ ⟨s, hs, rfl⟩, ?_⟩
      intro he
      simp only [mem_singleton_iff] at he
      rcases hK₀cases _ ⟨s, hs, rfl⟩ with hwc | ⟨t, ht⟩
      · exact hnotcyc _ (hreal t₀) (he ▸ hcycIter a _ hwc)
      · rw [ht] at he
        have hl1 : Tendsto (fun n : ℕ => f^[10 * n] (χ t₀)) atTop (𝓝 (f^[a] z)) := by
          have h1 := ((hfc a).tendsto z).comp (hbasin t (hreal t))
          refine h1.congr (fun n => ?_)
          simp only [comp_apply]
          rw [← he, hcomm]
        exact ha (hfixdvd a (tendsto_nhds_unique hl1 (hbasin t₀ (hreal t₀))))
    have hj5 : ∀ k : ℕ, 0 < k → k < 5 → ¬ 5 ∣ k * j := by
      intro k hk0 hk5 hd
      rcases (Nat.prime_five.dvd_mul).mp hd with h' | h'
      · exact absurd (Nat.le_of_dvd hk0 h') (by omega)
      · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) h') (by omega)
    have hstep : ∀ k : ℕ, 0 < k → k < 5 → JoinedIn D (f^[(k + 1) * j] z) (f^[k * j] z) := by
      intro k hk0 hk5
      have h1 := harc (k * j) (hj5 k hk0 hk5)
      rwa [← hj, ← iterate_add_apply, show k * (j : ℕ) + j = (k + 1) * j by ring] at h1
    have h5j : f^[5 * j] z = z := (hzper.mul_const j).eq
    have hchain := ((hstep 4 (by norm_num) (by norm_num)).trans
      (hstep 3 (by norm_num) (by norm_num))).trans
      ((hstep 2 (by norm_num) (by norm_num)).trans (hstep 1 (by norm_num) (by norm_num)))
    rw [show (4 + 1) * (j : ℕ) = 5 * j by ring, h5j, one_mul, hj] at hchain
    exact hchain
  have hpath : JoinedIn D (χ ((t₀ + δ : ℝ) : ℂ)) (χ ((t₀ - δ : ℝ) : ℂ)) :=
    hright_path.trans (hmid.trans hleft_path)
  set γ := hpath.somePath with hγdef
  have hg₂c : Continuous γ.extend := γ.continuous_extend
  have hg₂0 : γ.extend 0 = χ ((t₀ + δ : ℝ) : ℂ) := γ.extend_zero
  have hg₂1 : γ.extend 1 = χ ((t₀ - δ : ℝ) : ℂ) := γ.extend_one
  have hg₂D : ∀ s, γ.extend s ∈ D := by
    intro s
    have h1 : γ.extend s ∈ range γ := by
      rw [← γ.extend_range]
      exact mem_range_self s
    obtain ⟨u, hu⟩ := h1
    rw [← hu]
    exact hpath.somePath_mem u
  have hKγ : IsCompact (range γ) := isCompact_range γ.continuous
  have hρ : 0 < infDist (χ t₀) (range γ) := by
    apply (hKγ.isClosed.notMem_iff_infDist_pos (range_nonempty γ)).mp
    rintro ⟨u, hu⟩
    exact (hpath.somePath_mem u).2 hu
  have hρle : ∀ s, infDist (χ t₀) (range γ) ≤ ‖γ.extend s - χ t₀‖ := by
    intro s
    rw [← dist_eq_norm, dist_comm]
    apply infDist_le_dist_of_mem
    rw [← γ.extend_range]
    exact mem_range_self s
  have hg₁c : Continuous (arcPath χ t₀ δ) := by
    unfold arcPath
    rw [continuous_iff_continuousAt]
    intro s
    exact ContinuousAt.comp (g := χ) (f := fun s => ((arcParam t₀ δ s : ℝ) : ℂ)) (hχc _)
      (Complex.continuous_ofReal.comp (continuous_arcParam t₀ δ)).continuousAt
  have he₁₂ : arcPath χ t₀ δ 1 = γ.extend 0 := by
    rw [hg₂0]
    unfold arcPath
    rw [arcParam_one]
  have he₃₁ : (fun _ : ℝ => χ ((t₀ - δ : ℝ) : ℂ)) 0 = arcPath χ t₀ δ 0 := by
    unfold arcPath
    rw [arcParam_zero]
  have hzeroV : ∀ x ∈ V,
      chain (arcPath χ t₀ δ) γ.extend (fun _ => χ ((t₀ - δ : ℝ) : ℂ)) x = 0 :=
    fun x hx => chain_eq_zero_of_isPreconnected hg₁c hg₂c continuous_const he₁₂ hg₂1 he₃₁
      hCc.isClosed (fun s => hCmem 0 _ (hχK₀ _)) (fun s => (hg₂D s).1)
      (fun _ => hCmem 0 _ (hχK₀ _)) hR isPreconnected_connectedComponentIn
      (disjoint_left.mpr (fun y hy => hVC y hy)) hx hy₀V hy₀R
  have hev := hjump δ hδ hδδ₀ γ.extend hg₂c hg₂0 hg₂1 _ hρ hρle
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < h := nhdsWithin_le_nhds (Iio_mem_nhds hh)
  obtain ⟨ε, hε, hεh, hεpos⟩ := (hev.and (hsmall.and self_mem_nhdsWithin)).exists
  have hεpos' : (0 : ℝ) < ε := hεpos
  have himp : ((t₀ : ℂ) + (ε : ℂ) * I).im = ε := by simp
  have himm : ((t₀ : ℂ) - (ε : ℂ) * I).im = -ε := by simp
  have hp : χ ((t₀ : ℂ) + (ε : ℂ) * I) ∈ V := hall _
    (by show |((t₀ : ℂ) + (ε : ℂ) * I).im| < h; rw [himp, abs_of_pos hεpos']; exact hεh)
    (by rw [himp]; exact hεpos'.ne')
  have hm : χ ((t₀ : ℂ) - (ε : ℂ) * I) ∈ V := hall _
    (by show |((t₀ : ℂ) - (ε : ℂ) * I).im| < h; rw [himm, abs_neg, abs_of_pos hεpos']; exact hεh)
    (by rw [himm]; exact neg_ne_zero.mpr hεpos'.ne')
  rw [hzeroV _ hp, hzeroV _ hm, sub_zero] at hε
  exact two_pi_I_ne_zero hε.symm

end cycle

end Submission.Obl.attachment_periodic_access_height
