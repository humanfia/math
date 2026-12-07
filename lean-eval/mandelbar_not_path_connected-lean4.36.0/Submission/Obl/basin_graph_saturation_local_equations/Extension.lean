import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Angles
import Submission.Obl.basin_graph_saturation_local_equations.Projection
import Submission.Obl.parabolic_basin_jordan_boundary.InverseBranches
import Submission.Obl.parabolic_basin_jordan_boundary.Postcritical
import Submission.Obl.parabolic_basin_jordan_boundary.FiniteCycleIsolation
import Submission.Obl.parabolic_basin_jordan_boundary.Unbranched
import Submission.Obl.parabolic_basin_covering_of_jordan.PeriodicJets

/-!
# Extension of the Böttcher conjugacy across the Julia set

Let `Ψ = b'⁻¹ (θ b)` be the conjugacy of the escaping sets of `F = T̄_c^10` and `G = T̄_{c'}^10`
given by the Böttcher coordinates (`θ ^ 1023 = 1`). Suppose a holomorphic map `E` on a disc
around the parabolic point `z` agrees with `Ψ` at the escaping points of the disc. Then `Ψ`
extends holomorphically across every point of the Julia set off the parabolic cycle, with a
radius that is uniform away from the cycle: a univalent inverse branch `g` of `F^n` maps a disc
around the point into the disc around `z` (forward images of a neighbourhood of `z` are dense,
and preconnected pullbacks of small discs shrink), and `G^n ∘ E ∘ g` is the extension.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes escapes_apply_iff escapes_iterate_iff)
open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia criticalTail markedCycle)

/-- The Böttcher conjugacy `b'⁻¹ (θ b)` of the escaping sets. -/
noncomputable def bconj (b b' : OpenPartialHomeomorph ℂ ℂ) (θ : ℂ) (w : ℂ) : ℂ :=
  b'.symm (θ * b w)

lemma norm_of_pow_eq_one {θ : ℂ} (hθ : θ ^ 1023 = 1) : ‖θ‖ = 1 := by
  have h := congrArg norm hθ
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h

lemma pow_1024_of_pow_eq_one {θ : ℂ} (hθ : θ ^ 1023 = 1) : θ ^ 1024 = θ := by
  rw [pow_succ, hθ, one_mul]

variable {c c' : ℂ} {b b' : OpenPartialHomeomorph ℂ ℂ} {θ : ℂ}

lemma IsBoettcher.isOpen_escapes (hb : IsBoettcher c b) : IsOpen {w : ℂ | Escapes c w} := by
  rw [← hb.source_eq]; exact b.open_source

lemma IsBoettcher.one_lt_norm_mul (hb : IsBoettcher c b) (hθ : θ ^ 1023 = 1) {w : ℂ}
    (hw : Escapes c w) : 1 < ‖θ * b w‖ := by
  rw [norm_mul, norm_of_pow_eq_one hθ, one_mul]; exact hb.one_lt_norm hw

lemma bconj_escapes (hb : IsBoettcher c b) (hb' : IsBoettcher c' b') (hθ : θ ^ 1023 = 1)
    {w : ℂ} (hw : Escapes c w) : Escapes c' (bconj b b' θ w) :=
  hb'.symm_escapes (hb.one_lt_norm_mul hθ hw)

lemma bconj_ten (hb : IsBoettcher c b) (hb' : IsBoettcher c' b') (hθ : θ ^ 1023 = 1)
    {w : ℂ} (hw : Escapes c w) :
    bconj b b' θ ((Tantibar c)^[10] w) = (Tantibar c')^[10] (bconj b b' θ w) := by
  unfold bconj
  rw [hb.apply_ten hw, hb'.ten_symm (hb.one_lt_norm_mul hθ hw), mul_pow,
    pow_1024_of_pow_eq_one hθ]

lemma bconj_ten_iterate (hb : IsBoettcher c b) (hb' : IsBoettcher c' b') (hθ : θ ^ 1023 = 1)
    (n : ℕ) {w : ℂ} (hw : Escapes c w) :
    bconj b b' θ (((Tantibar c)^[10])^[n] w) = ((Tantibar c')^[10])^[n] (bconj b b' θ w) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have hw' : Escapes c ((Tantibar c)^[10] w) := (escapes_iterate_iff c w 10).mpr hw
    rw [iterate_succ_apply (f := (Tantibar c)^[10]), iterate_succ_apply (f := (Tantibar c')^[10]),
      ih hw', bconj_ten hb hb' hθ hw]

lemma bconj_differentiableOn (hb : IsBoettcher c b) (hb' : IsBoettcher c' b')
    (hθ : θ ^ 1023 = 1) : DifferentiableOn ℂ (bconj b b' θ) {w | Escapes c w} := by
  have h1 : DifferentiableOn ℂ (fun w => θ * b w) {w | Escapes c w} := by
    rw [← hb.source_eq]
    exact (hb.analytic.differentiableOn).const_mul θ
  have h2 : DifferentiableOn ℂ b'.symm b'.target := hb'.symm_analytic.differentiableOn
  refine h2.comp h1 (fun w hw => ?_)
  rw [hb'.target_eq]
  exact hb.one_lt_norm_mul hθ hw

/-- Forward images of a neighbourhood of a simple parabolic fixed point, from any time on, are
dense. -/
lemma dense_forward_images_ge {F : ℂ → ℂ} {z : ℂ} {V : Set ℂ} (hF : Differentiable ℂ F)
    (hz : F z = z) (hd : deriv F z = 1) (hd2 : deriv (deriv F) z ≠ 0) (hV : V ∈ 𝓝 z) (N : ℕ) :
    Dense (⋃ n ∈ Ici N, F^[n] '' V) := by
  have hderN : HasDerivAt (F^[N]) 1 z := by
    have h := ((hd ▸ (hF z).hasDerivAt : HasDerivAt F 1 z)).iterate z hz N
    simpa using h
  have hstrict : HasStrictDerivAt (F^[N]) (deriv (F^[N]) z) z :=
    ((hF.iterate N).contDiff (n := 1)).contDiffAt.hasStrictDerivAt
      ((hF.iterate N) z).hasDerivAt one_ne_zero
  rw [hderN.deriv] at hstrict
  have hmap := hstrict.map_nhds_eq one_ne_zero
  have hzN : F^[N] z = z := IsFixedPt.iterate hz N
  rw [hzN] at hmap
  have hV' : F^[N] '' V ∈ 𝓝 z := by
    rw [← hmap]; exact image_mem_map hV
  refine (dense_parabolic_forward_images hF hz hd hd2 hV').mono ?_
  intro x hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  obtain ⟨y, ⟨v, hv, rfl⟩, rfl⟩ := hm
  refine mem_iUnion₂.mpr ⟨m + N, Nat.le_add_left N m, v, hv, ?_⟩
  rw [iterate_add_apply]

lemma tantibar_neg (c w : ℂ) : Tantibar c (-w) = Tantibar c w := by
  simp [Tantibar, map_neg, neg_sq]

lemma ten_neg (c w : ℂ) : (Tantibar c)^[10] (-w) = (Tantibar c)^[10] w := by
  rw [show (10 : ℕ) = 9 + 1 from rfl, iterate_succ_apply, tantibar_neg, ← iterate_succ_apply]

/-- Critical values of `F` lie among the first ten points of the critical orbit. -/
lemma critical_value_ten {c w : ℂ}
    (hw : (Submission.Obl.parabolic_basin_jordan_boundary.evenPolynomial c 5).derivative.eval w = 0) :
    ∃ i < 10, (Tantibar c)^[10] w = (Tantibar c)^[i] c := by
  have he : (fun w => (Submission.Obl.parabolic_basin_jordan_boundary.evenPolynomial c 5).eval w) =
      (Tantibar c)^[2 * 5] :=
    funext (Submission.Obl.parabolic_basin_jordan_boundary.eval_evenPolynomial c 5)
  have hder : deriv ((Tantibar c)^[2 * 5]) w = 0 := by
    rw [← he, Polynomial.deriv]; exact hw
  obtain ⟨j, hj, hj0⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.critical_even_iterate_hits_zero hder
  refine ⟨10 - (j + 1), by omega, ?_⟩
  have hc : (Tantibar c)^[j + 1] w = c := by
    rw [iterate_succ_apply', hj0]; simp [Tantibar]
  have hsplit : (Tantibar c)^[10] w = (Tantibar c)^[10 - (j + 1)] ((Tantibar c)^[j + 1] w) := by
    rw [← iterate_add_apply, show 10 - (j + 1) + (j + 1) = 10 by omega]
  rw [hsplit, hc]

section Extension

variable {z : ℂ}
  (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
  (hfix : (Tantibar c)^[5] z = z)
  (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
  (hd : deriv ((Tantibar c)^[10]) z = 1)
  (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
  (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
include hinj hfix hper hd hd2 ht

omit hinj hper hd hd2 ht in
lemma fixed_ten : (Tantibar c)^[10] z = z := by
  rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hfix, hfix]

/-- Points of the Julia set at distance at least `η` from the parabolic cycle stay a uniform
distance away from the critical tail. -/
lemma exists_tail_gap {η : ℝ} (hη : 0 < η) :
    ∃ d > (0 : ℝ), ∀ x ∈ frontier (filledJulia c), (∀ j < 5, η ≤ dist x ((Tantibar c)^[j] z)) →
      Disjoint (ball x d) (criticalTail c) := by
  classical
  set S : Set ℂ := {x | x ∈ frontier (filledJulia c) ∧ ∀ j < 5, η ≤ dist x ((Tantibar c)^[j] z)}
    with hS
  have hSc : IsClosed S := by
    have he : S = frontier (filledJulia c) ∩
        ⋂ j : ℕ, ⋂ (_ : j < 5), {x | η ≤ dist x ((Tantibar c)^[j] z)} := by
      ext x; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [he]
    exact isClosed_frontier.inter (isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hSk : IsCompact S :=
    (Submission.Obl.parabolic_basin_jordan_boundary.isCompact_filledJulia c).of_isClosed_subset hSc
      (fun x hx => (Submission.Obl.parabolic_basin_jordan_boundary.isClosed_filledJulia c).frontier_subset hx.1)
  have hdisj : Disjoint S (closure (criticalTail c)) := by
    refine Set.disjoint_left.mpr fun x hx hxP => ?_
    obtain ⟨i, hi⟩ :=
      Submission.Obl.parabolic_basin_jordan_boundary.closure_criticalTail_inter_frontier_subset_cycle
        hinj hfix hd hd2 ht ⟨hxP, hx.1⟩
    have h1 := hx.2 i.val i.isLt
    rw [← hi, dist_self] at h1
    linarith
  obtain ⟨d, hd0, hthick⟩ := hSk.exists_thickening_subset_open
    isClosed_closure.isOpen_compl (Set.disjoint_left.mp hdisj)
  refine ⟨d, hd0, fun x hxJ hxη => Set.disjoint_left.mpr fun v hv hvP => ?_⟩
  exact hthick (Metric.ball_subset_thickening (show x ∈ S from ⟨hxJ, hxη⟩) d hv)
    (subset_closure hvP)

/-- **Local extension of the Böttcher conjugacy across the Julia set, uniformly away from the
parabolic cycle.** -/
theorem exists_local_extension (hb : IsBoettcher c b) (hb' : IsBoettcher c' b')
    (hθ : θ ^ 1023 = 1)
    (hF : Differentiable ℂ ((Tantibar c)^[10])) (hG : Differentiable ℂ ((Tantibar c')^[10]))
    {E : ℂ → ℂ} {q₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hE : DifferentiableOn ℂ E (ball q₀ r₀))
    (hgood : ∀ w ∈ ball q₀ r₀, Escapes c w → E w = bconj b b' θ w)
    (hdense : ∀ N : ℕ, Dense (⋃ n ∈ Ici N, ((Tantibar c)^[10])^[n] '' ball q₀ (r₀ / 2)))
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ > (0 : ℝ), ∀ x ∈ frontier (filledJulia c),
      (∀ j < 5, η ≤ dist x ((Tantibar c)^[j] z)) →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball x ρ) ∧
        ∀ v ∈ ball x ρ, Escapes c v → h v = bconj b b' θ v := by
  obtain ⟨δ, hδ, hshrink⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.offcycle_pullbacks_shrink hinj hfix hper hd hd2 ht
      η hη
  obtain ⟨d, hd0, hgap⟩ := exists_tail_gap hinj hfix hper hd hd2 ht hη
  set ρ₁ : ℝ := min δ d / 2 with hρ₁
  have hρ₁pos : 0 < ρ₁ := by positivity
  have hρ₁δ : ρ₁ ≤ δ / 2 := by rw [hρ₁]; linarith [min_le_left δ d]
  have hρ₁d : ρ₁ ≤ d / 2 := by rw [hρ₁]; linarith [min_le_right δ d]
  obtain ⟨M, hM⟩ := hshrink (r₀ / 4) (by positivity)
  refine ⟨ρ₁ / 2, by positivity, fun x hxJ hxη => ?_⟩
  -- a forward image of the disc around `z`, at a late time, comes close to `x`
  obtain ⟨y, hy, hyx⟩ := ((hdense M).inter_open_nonempty (ball x (ρ₁ / 2)) isOpen_ball
    ⟨x, mem_ball_self (by positivity)⟩)
  obtain ⟨n, hn, w, hw, rfl⟩ := mem_iUnion₂.mp hyx
  set x' := ((Tantibar c)^[10])^[n] w with hx'
  have hx'x : dist x' x < ρ₁ / 2 := hy
  -- the univalent inverse branch on a disc around `x'`
  have hiter : (Tantibar c)^[2 * (5 * n)] w = x' := by
    rw [hx', ← iterate_mul]; congr 1; ring
  have hballd : Disjoint (ball x' ρ₁) (criticalTail c) := by
    refine Set.disjoint_of_subset_left ?_ (hgap x hxJ hxη)
    intro v hv
    rw [mem_ball] at hv ⊢
    have := dist_triangle v x' x
    linarith
  obtain ⟨g, hgd, hgx', hgF, hginj⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.even_iterate_inverse_on_ball (5 * n) hρ₁pos
      hiter hballd
  -- the branch maps into the good disc
  have hgsmall : ∀ v ∈ ball x' ρ₁, g v ∈ ball q₀ r₀ := by
    have hC : IsPreconnected (g '' ball x' ρ₁) :=
      (isPreconnected_ball).image g hgd.continuousOn
    have hmaps : MapsTo ((Tantibar c)^[2 * (5 * n)]) (g '' ball x' ρ₁) (closedBall x δ) := by
      rintro _ ⟨v, hv, rfl⟩
      rw [hgF v hv, mem_closedBall]
      have := dist_triangle v x' x
      rw [mem_ball] at hv
      linarith
    have hsm := hM (5 * n) (by have := mem_Ici.mp hn; omega) x hxJ hxη _ hC hmaps
    intro v hv
    have h1 : dist (g v) w < r₀ / 4 := by
      have := hsm (g v) (mem_image_of_mem g hv) (g x') (mem_image_of_mem g (mem_ball_self hρ₁pos))
      rwa [hgx'] at this
    rw [mem_ball] at hw ⊢
    have := dist_triangle (g v) w q₀
    linarith
  refine ⟨fun v => ((Tantibar c')^[10])^[n] (E (g v)), ?_, ?_⟩
  · have hsub : ball x (ρ₁ / 2) ⊆ ball x' ρ₁ := by
      intro v hv
      rw [mem_ball] at hv ⊢
      have := dist_triangle v x x'
      rw [dist_comm x x'] at this
      linarith
    have h1 : DifferentiableOn ℂ (fun v => E (g v)) (ball x' ρ₁) :=
      hE.comp hgd (fun v hv => hgsmall v hv)
    exact ((hG.iterate n).comp_differentiableOn h1).mono hsub
  · intro v hv hvesc
    have hsub : v ∈ ball x' ρ₁ := by
      rw [mem_ball] at hv ⊢
      have := dist_triangle v x x'
      rw [dist_comm x x'] at this
      linarith
    have hgv : ((Tantibar c)^[10])^[n] (g v) = v := by
      rw [← iterate_mul, show 10 * n = 2 * (5 * n) by ring]; exact hgF v hsub
    have hgesc : Escapes c (g v) := by
      have h1 : Escapes c (((Tantibar c)^[10])^[n] (g v)) := by rw [hgv]; exact hvesc
      rw [← iterate_mul] at h1
      exact (escapes_iterate_iff c (g v) (10 * n)).mp h1
    show ((Tantibar c')^[10])^[n] (E (g v)) = bconj b b' θ v
    rw [hgood (g v) (hgsmall v hsub) hgesc, ← bconj_ten_iterate hb hb' hθ n hgesc, hgv]

/-- **Local extension at the points of the parabolic cycle**, through the preimage `-p` of
the cycle point `p` (`F (-w) = F w`). -/
theorem exists_cycle_extension (hb : IsBoettcher c b) (hb' : IsBoettcher c' b')
    (hθ : θ ^ 1023 = 1)
    (hF : Differentiable ℂ ((Tantibar c)^[10])) (hG : Differentiable ℂ ((Tantibar c')^[10]))
    {E : ℂ → ℂ} {q₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hE : DifferentiableOn ℂ E (ball q₀ r₀))
    (hgood : ∀ w ∈ ball q₀ r₀, Escapes c w → E w = bconj b b' θ w)
    (hdense : ∀ N : ℕ, Dense (⋃ n ∈ Ici N, ((Tantibar c)^[10])^[n] '' ball q₀ (r₀ / 2)))
    (j : ℕ) (hj : j < 5) :
    ∃ ρ > (0 : ℝ), ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball ((Tantibar c)^[j] z) ρ) ∧
      ∀ v ∈ ball ((Tantibar c)^[j] z) ρ, Escapes c v → h v = bconj b b' θ v := by
  classical
  set p := (Tantibar c)^[j] z with hp
  have hcyc := Submission.Obl.parabolic_basin_covering_of_jordan.cycle_simple_parabolic
    (c := c) hfix hd hd2 j 1 one_pos
  simp only [Function.iterate_one] at hcyc
  have hpJ : p ∈ frontier (filledJulia c) :=
    Submission.Obl.parabolic_basin_jordan_boundary.parabolic_mem_frontier_filledJulia
      hcyc.1 hcyc.2.1 hcyc.2.2
  have hFp : (Tantibar c)^[10] p = p := hcyc.1
  have hcK : c ∈ interior (filledJulia c) :=
    Submission.Obl.parabolic_basin_jordan_boundary.criticalTail_subset_interior_filledJulia
      hinj hfix hd hd2 ht ⟨0, rfl⟩
  have h0K : (0 : ℂ) ∈ interior (filledJulia c) := by
    apply (Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_interior_filledJulia_iff
      c 0 1).mp
    simpa [Tantibar] using hcK
  have hp0 : p ≠ 0 := fun h => hpJ.2 (h ▸ h0K)
  have hnegJ : -p ∈ frontier (filledJulia c) := by
    apply (Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_frontier_filledJulia_iff
      c (-p) 10).mp
    rw [ten_neg, hFp]; exact hpJ
  -- `-p` stays away from the cycle
  have hnegcyc : ∀ i < 5, 0 < dist (-p) ((Tantibar c)^[i] z) := by
    intro i hi
    rw [dist_pos]
    intro heq
    have h1 : (Tantibar c)^[10] ((Tantibar c)^[i] z) = (Tantibar c)^[i] z := by
      have := Submission.Obl.parabolic_basin_covering_of_jordan.cycle_simple_parabolic
        (c := c) hfix hd hd2 i 1 one_pos
      simp only [Function.iterate_one] at this
      exact this.1
    have h2 : (Tantibar c)^[10] (-p) = p := by rw [ten_neg, hFp]
    rw [heq, h1] at h2
    rw [h2] at heq
    exact hp0 (by linear_combination (-1 / 2 : ℂ) * heq)
  obtain ⟨η, hη, hηle⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.finite_positive_common_bound (Finset.range 5)
      (r := fun i => dist (-p) ((Tantibar c)^[i] z)) (fun i hi => hnegcyc i (Finset.mem_range.mp hi))
  obtain ⟨ρ, hρ, hext⟩ := exists_local_extension hinj hfix hper hd hd2 ht hb hb' hθ hF hG hr₀ hE
    hgood hdense hη
  obtain ⟨h₁, hh₁d, hh₁⟩ := hext (-p) hnegJ (fun i hi => hηle i (Finset.mem_range.mpr hi))
  -- a ball around `p` free of critical values of `F`
  have hcv : ∀ i ∈ Finset.range 10, 0 < dist p ((Tantibar c)^[i] c) := by
    intro i _
    rw [dist_pos]
    intro heq
    have hint : (Tantibar c)^[i] c ∈ interior (filledJulia c) :=
      Submission.Obl.parabolic_basin_jordan_boundary.criticalTail_subset_interior_filledJulia
        hinj hfix hd hd2 ht ⟨i, rfl⟩
    exact hpJ.2 (heq ▸ hint)
  obtain ⟨r₁, hr₁, hr₁le⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.finite_positive_common_bound (Finset.range 10)
      (r := fun i => dist p ((Tantibar c)^[i] c)) hcv
  have hcrit : ∀ w : ℂ,
      (Submission.Obl.parabolic_basin_jordan_boundary.evenPolynomial c 5).eval w ∈ ball p r₁ →
      (Submission.Obl.parabolic_basin_jordan_boundary.evenPolynomial c 5).derivative.eval w ≠ 0 := by
    intro w hw hzero
    obtain ⟨i, hi, hval⟩ := critical_value_ten hzero
    rw [Submission.Obl.parabolic_basin_jordan_boundary.eval_evenPolynomial,
      show 2 * 5 = 10 by rfl, hval, mem_ball, dist_comm] at hw
    have := hr₁le i (Finset.mem_range.mpr hi)
    linarith
  have hpre : (Submission.Obl.parabolic_basin_jordan_boundary.evenPolynomial c 5).eval (-p) = p := by
    rw [Submission.Obl.parabolic_basin_jordan_boundary.eval_evenPolynomial, show 2 * 5 = 10 by rfl,
      ten_neg, hFp]
  obtain ⟨g, hgd, hgp, hgF, -⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.polynomial_inverse_on_ball_at _ hr₁
      (mem_ball_self hr₁) hpre hcrit
  -- shrink so that the branch lands in the extension disc around `-p`
  have hgc : ContinuousAt g p := (hgd.differentiableAt (ball_mem_nhds p hr₁)).continuousAt
  obtain ⟨r₂, hr₂, hr₂g⟩ := Metric.continuousAt_iff.mp hgc ρ hρ
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun v => (Tantibar c')^[10] (h₁ (g v)), ?_, ?_⟩
  · have hsub : ball p (min r₁ r₂) ⊆ ball p r₁ := ball_subset_ball (min_le_left _ _)
    have hmaps : MapsTo g (ball p (min r₁ r₂)) (ball (-p) ρ) := by
      intro v hv
      have := hr₂g (lt_of_lt_of_le (mem_ball.mp hv) (min_le_right _ _))
      rwa [hgp] at this
    exact (hG.comp_differentiableOn (hh₁d.comp (hgd.mono hsub) hmaps))
  · intro v hv hvesc
    have hv1 : v ∈ ball p r₁ := ball_subset_ball (min_le_left _ _) hv
    have hgv : (Tantibar c)^[10] (g v) = v := by
      have := hgF v hv1
      rwa [Submission.Obl.parabolic_basin_jordan_boundary.eval_evenPolynomial] at this
    have hgesc : Escapes c (g v) :=
      (escapes_iterate_iff c (g v) 10).mp (by rw [hgv]; exact hvesc)
    have hgball : g v ∈ ball (-p) ρ := by
      have := hr₂g (lt_of_lt_of_le (mem_ball.mp hv) (min_le_right _ _))
      rwa [hgp] at this
    show (Tantibar c')^[10] (h₁ (g v)) = bconj b b' θ v
    rw [hh₁ (g v) hgball hgesc, ← bconj_ten hb hb' hθ hgesc, hgv]

/-- **Uniform local extension across the whole Julia set.** -/
theorem exists_uniform_extension (hb : IsBoettcher c b) (hb' : IsBoettcher c' b')
    (hθ : θ ^ 1023 = 1)
    (hF : Differentiable ℂ ((Tantibar c)^[10])) (hG : Differentiable ℂ ((Tantibar c')^[10]))
    {E : ℂ → ℂ} {q₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hE : DifferentiableOn ℂ E (ball q₀ r₀))
    (hgood : ∀ w ∈ ball q₀ r₀, Escapes c w → E w = bconj b b' θ w)
    (hdense : ∀ N : ℕ, Dense (⋃ n ∈ Ici N, ((Tantibar c)^[10])^[n] '' ball q₀ (r₀ / 2))) :
    ∃ ρ > (0 : ℝ), ∀ x ∈ frontier (filledJulia c), ∃ h : ℂ → ℂ,
      DifferentiableOn ℂ h (ball x ρ) ∧ ∀ v ∈ ball x ρ, Escapes c v → h v = bconj b b' θ v := by
  classical
  have hcyc : ∀ j ∈ Finset.range 5, ∃ ρ > (0 : ℝ), ∃ h : ℂ → ℂ,
      DifferentiableOn ℂ h (ball ((Tantibar c)^[j] z) ρ) ∧
      ∀ v ∈ ball ((Tantibar c)^[j] z) ρ, Escapes c v → h v = bconj b b' θ v :=
    fun j hj => exists_cycle_extension hinj hfix hper hd hd2 ht hb hb' hθ hF hG hr₀ hE hgood hdense
      j (Finset.mem_range.mp hj)
  choose! ρc hρc hc hcd hcΨ using hcyc
  obtain ⟨ρm, hρm, hρmle⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.finite_positive_common_bound (Finset.range 5)
      hρc
  obtain ⟨ρη, hρη, hext⟩ := exists_local_extension hinj hfix hper hd hd2 ht hb hb' hθ hF hG hr₀ hE
    hgood hdense (half_pos hρm)
  refine ⟨min ρη (ρm / 2), lt_min hρη (half_pos hρm), fun x hxJ => ?_⟩
  by_cases hfar : ∀ j < 5, ρm / 2 ≤ dist x ((Tantibar c)^[j] z)
  · obtain ⟨h, hhd, hhΨ⟩ := hext x hxJ hfar
    exact ⟨h, hhd.mono (ball_subset_ball (min_le_left _ _)),
      fun v hv => hhΨ v (ball_subset_ball (min_le_left _ _) hv)⟩
  · push Not at hfar
    obtain ⟨j, hj, hjx⟩ := hfar
    have hjr := Finset.mem_range.mpr hj
    have hsub : ball x (min ρη (ρm / 2)) ⊆ ball ((Tantibar c)^[j] z) (ρc j) := by
      intro v hv
      rw [mem_ball] at hv ⊢
      have h1 := dist_triangle v x ((Tantibar c)^[j] z)
      have h2 := hρmle j hjr
      have h3 : dist v x < ρm / 2 := lt_of_lt_of_le hv (min_le_right _ _)
      linarith
    exact ⟨hc j, (hcd j hjr).mono hsub, fun v hv => hcΨ j hjr v (hsub hv)⟩

end Extension

end Submission.Obl.basin_graph_saturation_local_equations
