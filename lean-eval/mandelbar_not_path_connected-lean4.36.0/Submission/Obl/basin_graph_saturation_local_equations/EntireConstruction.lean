import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Trace

/-!
# The Böttcher conjugacy extends to an entire function

Assume that a holomorphic map `E` agrees with the Böttcher conjugacy `Ψ = b'⁻¹ (θ b)` at the
escaping points of a disc around a point `q₀` of the Julia set, whose forward images are dense.
Then `Ψ` extends to an entire function equal to `E` on that disc.

Across the Julia set `Ψ` extends by the S-branches (`exists_uniform_extension`), glued into one
function `Φ` on a uniform neighbourhood of the Julia set (`exists_glued_extension`). On a bounded
Fatou component `W` the extension is the trace of `G^k ∘ Φ` over a thin preimage component `Z`
of `W` (`exists_thin_preimage`, `exists_trace`). It agrees with `Φ` near the boundary of `W`
because near the boundary of `Z` the functional equation `Φ ∘ F^k = G^k ∘ Φ` holds, and by the
identity theorem it agrees with `Φ` on the part of `W` near the Julia set.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes escapes_apply_iff escapes_iterate_iff)
open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- Two holomorphic functions on an open set that agree near the frontier of `W` agree on every
point of `W` lying in a disc around a point outside `W` on which both are holomorphic. -/
lemma eq_of_eq_near_frontier {W : Set ℂ} (hWo : IsOpen W) {h Φ : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hcollar : ∀ x ∈ W, Metric.infDist x (frontier W) < s → h x = Φ x)
    {y : ℂ} (hyW : y ∉ W) {ρ : ℝ} (hh : DifferentiableOn ℂ h W)
    (hΦ : DifferentiableOn ℂ Φ (ball y ρ)) {u : ℂ} (huW : u ∈ W) (huy : u ∈ ball y ρ) :
    h u = Φ u := by
  classical
  set S := W ∩ ball y ρ with hS
  have hSo : IsOpen S := hWo.inter isOpen_ball
  set C := connectedComponentIn S u with hC
  have huS : u ∈ S := ⟨huW, huy⟩
  have hCo : IsOpen C := hSo.connectedComponentIn
  have hCS : C ⊆ S := connectedComponentIn_subset _ _
  -- the first exit point of the segment from `u` to `y`
  let seg : ℝ → ℂ := fun t => u + (t : ℂ) * (y - u)
  have hsegc : Continuous seg := by fun_prop
  set T := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ seg t ∉ W} with hT
  have hT1 : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by simp [seg, hyW]⟩
  have hTb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  set t₀ := sInf T with ht₀
  have hTc : IsClosed T :=
    isClosed_Icc.inter (hWo.isClosed_compl.preimage hsegc)
  have ht₀T : t₀ ∈ T := hTc.csInf_mem ⟨1, hT1⟩ hTb
  have ht₀pos : 0 < t₀ := by
    rcases ht₀T.1.1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply ht₀T.2
      rw [← h]
      simpa [seg] using huW
  have hbefore : ∀ t, 0 ≤ t → t < t₀ → seg t ∈ W := by
    intro t ht0 htt
    by_contra hn
    have : t ∈ T := ⟨⟨ht0, by linarith [ht₀T.1.2]⟩, hn⟩
    exact absurd (csInf_le hTb this) (not_le.mpr htt)
  have hsegball : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ ball y ρ := by
    intro t ht
    have h1 : seg t = (1 - t : ℝ) • u + (t : ℝ) • y := by
      simp only [seg, Complex.real_smul]; push_cast; ring
    rw [h1]
    exact (convex_ball y ρ) huy (mem_ball_self (pos_of_mem_ball huy)) (by linarith [ht.2])
      ht.1 (by ring)
  -- the exit point lies on the frontier of `W`
  have hefr : seg t₀ ∈ frontier W := by
    refine ⟨?_, fun h => ht₀T.2 (interior_subset h)⟩
    have hlim : Tendsto seg (𝓝[<] t₀) (𝓝 (seg t₀)) := hsegc.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
    apply mem_closure_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT ht₀pos] with t ht
    exact hbefore t ht.1.le ht.2
  -- a point of the segment just before the exit point, inside the collar
  have hd : 0 < ‖y - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hyW (h ▸ huW)))
  set t₁ := max (t₀ / 2) (t₀ - s / (2 * ‖y - u‖)) with ht₁
  have ht₁lt : t₁ < t₀ := max_lt (by linarith) (by
    have : 0 < s / (2 * ‖y - u‖) := by positivity
    linarith)
  have ht₁0 : 0 ≤ t₁ := le_max_of_le_left (by linarith)
  have hp₁W : seg t₁ ∈ W := hbefore t₁ ht₁0 ht₁lt
  have hp₁col : Metric.infDist (seg t₁) (frontier W) < s := by
    refine lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hefr) ?_
    rw [dist_eq_norm]
    have : seg t₁ - seg t₀ = ((t₁ - t₀ : ℝ) : ℂ) * (y - u) := by simp only [seg]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have h2 : t₀ - t₁ ≤ s / (2 * ‖y - u‖) := by
      have := le_max_right (t₀ / 2) (t₀ - s / (2 * ‖y - u‖)); linarith
    calc -(t₁ - t₀) * ‖y - u‖ ≤ s / (2 * ‖y - u‖) * ‖y - u‖ := by
          apply mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = s / 2 := by field_simp
      _ < s := by linarith
  -- the sub-segment `[u, seg t₁]` connects `u` to the collar inside `S`
  have hp₁C : seg t₁ ∈ C := by
    have hpre : IsPreconnected (seg '' Icc 0 t₁) :=
      isPreconnected_Icc.image seg hsegc.continuousOn
    have hsub : seg '' Icc 0 t₁ ⊆ S := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hbefore t ht.1 (lt_of_le_of_lt ht.2 ht₁lt),
        hsegball t ⟨ht.1, by linarith [ht.2, ht₀T.1.2]⟩⟩
    have hu0 : u ∈ seg '' Icc 0 t₁ := ⟨0, ⟨le_rfl, ht₁0⟩, by simp [seg]⟩
    exact hpre.subset_connectedComponentIn hu0 hsub ⟨t₁, ⟨ht₁0, le_rfl⟩, rfl⟩
  -- identity theorem on the component
  have hcol_open : IsOpen {x | x ∈ W ∧ Metric.infDist x (frontier W) < s} :=
    hWo.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
  have hev : h =ᶠ[𝓝 (seg t₁)] Φ := by
    filter_upwards [hcol_open.mem_nhds ⟨hp₁W, hp₁col⟩] with x hx
    exact hcollar x hx.1 hx.2
  have hhC : AnalyticOnNhd ℂ h C := (hh.mono (hCS.trans inter_subset_left)).analyticOnNhd hCo
  have hΦC : AnalyticOnNhd ℂ Φ C := (hΦ.mono (hCS.trans inter_subset_right)).analyticOnNhd hCo
  exact hhC.eqOn_of_preconnected_of_eventuallyEq hΦC isPreconnected_connectedComponentIn hp₁C hev
    (mem_connectedComponentIn huS)

variable {c c' : ℂ} {b b' : OpenPartialHomeomorph ℂ ℂ} {θ : ℂ} {z : ℂ}

section Construction

variable (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
  (hfix : (Tantibar c)^[5] z = z)
  (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
  (hd : deriv ((Tantibar c)^[10]) z = 1)
  (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
  (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
include hinj hfix hper hd hd2 ht

/-- **The Böttcher conjugacy extends to an entire function.** -/
theorem exists_entire_extension {U : Set ℂ}
    (hUK : U = connectedComponentIn (interior (filledJulia c)) c)
    (hUb : ∀ w ∈ U, Tendsto (fun n : ℕ => ((Tantibar c)^[10])^[n] w) atTop (𝓝 z))
    (hb : IsBoettcher c b) (hb' : IsBoettcher c' b') (hθ : θ ^ 1023 = 1)
    (hF : Differentiable ℂ ((Tantibar c)^[10])) (hG : Differentiable ℂ ((Tantibar c')^[10]))
    {E : ℂ → ℂ} {q₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hE : DifferentiableOn ℂ E (ball q₀ r₀))
    (hgood : ∀ w ∈ ball q₀ r₀, Escapes c w → E w = bconj b b' θ w)
    (hdense : ∀ N : ℕ, Dense (⋃ n ∈ Ici N, ((Tantibar c)^[10])^[n] '' ball q₀ (r₀ / 2)))
    (hq₀ : q₀ ∈ frontier (filledJulia c)) :
    ∃ Ê : ℂ → ℂ, Differentiable ℂ Ê ∧ EqOn E Ê (ball q₀ r₀) := by
  classical
  set J := frontier (filledJulia c) with hJ
  set IK := interior (filledJulia c) with hIK
  set Ψ := bconj b b' θ with hΨ
  set F := (Tantibar c)^[10] with hFdef
  set G := (Tantibar c')^[10] with hGdef
  have hesc := hb.isOpen_escapes
  obtain ⟨ρ₀, hρ₀, hext⟩ :=
    exists_uniform_extension hinj hfix hper hd hd2 ht hb hb' hθ hF hG hr₀ hE hgood hdense
  obtain ⟨Φ, hΦΨ, hΦd⟩ := exists_glued_extension hb hρ₀ hext
  set ρ := ρ₀ / 4 with hρ
  have hρpos : 0 < ρ := by positivity
  have hΨd := bconj_differentiableOn hb hb' hθ
  -- `Φ` is holomorphic near every escaping point and near the Julia set
  have hΦesc : ∀ v, Escapes c v → DifferentiableAt ℂ Φ v := by
    intro v hv
    have heq : Φ =ᶠ[𝓝 v] Ψ := by
      filter_upwards [hesc.mem_nhds hv] with u hu
      exact hΦΨ u hu
    exact ((hΨd v hv).differentiableAt (hesc.mem_nhds hv)).congr_of_eventuallyEq heq
  have hJK : J ⊆ filledJulia c :=
    (Submission.Obl.parabolic_basin_jordan_boundary.isClosed_filledJulia c).frontier_subset
  have hFJ : ∀ k (w : ℂ), w ∈ J → F^[k] w ∈ J := by
    intro k w hw
    rw [hFdef, ← iterate_mul]
    exact (Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_frontier_filledJulia_iff
      c w (10 * k)).mpr hw
  -- functional equation near the Julia set
  have hFE : ∀ k : ℕ, ∀ w₀ ∈ J, ∃ r > (0 : ℝ), ∀ w ∈ ball w₀ r, Φ (F^[k] w) = G^[k] (Φ w) := by
    intro k w₀ hw₀
    have hc : ContinuousAt (F^[k]) w₀ := (hF.iterate k).continuous.continuousAt
    obtain ⟨r₁, hr₁, hr₁F⟩ := Metric.continuousAt_iff.mp hc ρ hρpos
    refine ⟨min r₁ ρ, lt_min hr₁ hρpos, ?_⟩
    have hsub : ball w₀ (min r₁ ρ) ⊆ ball w₀ ρ := ball_subset_ball (min_le_right _ _)
    have hmaps : MapsTo (F^[k]) (ball w₀ (min r₁ ρ)) (ball (F^[k] w₀) ρ) := fun w hw =>
      hr₁F (lt_of_lt_of_le (mem_ball.mp hw) (min_le_left _ _))
    have hL : DifferentiableOn ℂ (fun w => Φ (F^[k] w)) (ball w₀ (min r₁ ρ)) :=
      (hΦd _ (hFJ k w₀ hw₀)).comp (hF.iterate k).differentiableOn hmaps
    have hR : DifferentiableOn ℂ (fun w => G^[k] (Φ w)) (ball w₀ (min r₁ ρ)) :=
      (hG.iterate k).comp_differentiableOn ((hΦd w₀ hw₀).mono hsub)
    refine eqOn_ball_of_eq_escapes hw₀ (lt_min hr₁ hρpos) hesc hL hR (fun w _ hwe => ?_)
    have hwe' : Escapes c (F^[k] w) := by
      rw [hFdef, ← iterate_mul]; exact (escapes_iterate_iff c w (10 * k)).mpr hwe
    show Φ (F^[k] w) = G^[k] (Φ w)
    rw [hΦΨ _ hwe', hΦΨ _ hwe]
    exact bconj_ten_iterate hb hb' hθ k hwe
  -- the construction on each bounded Fatou component
  have hcomp : ∀ w₀ ∈ IK, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (connectedComponentIn IK w₀) ∧
      ∀ u ∈ connectedComponentIn IK w₀, ∀ y ∈ J, u ∈ ball y ρ → h u = Φ u := by
    intro w₀ hw₀
    set W := connectedComponentIn IK w₀ with hW
    have hWo : IsOpen W := isOpen_interior.connectedComponentIn
    have hWIK : W ⊆ IK := connectedComponentIn_subset _ _
    have hWc : IsConnected W := isConnected_connectedComponentIn_iff.mpr hw₀
    obtain ⟨v, hv, k, hk, hthin⟩ :=
      exists_thin_preimage hinj hfix hper hd hd2 ht hUK hUb hw₀ (half_pos hρpos)
    set Z := connectedComponentIn IK v with hZ
    have hZo : IsOpen Z := isOpen_interior.connectedComponentIn
    have hZIK : Z ⊆ IK := connectedComponentIn_subset _ _
    have hZb : Bornology.IsBounded Z :=
      (Submission.Obl.parabolic_basin_jordan_boundary.isCompact_filledJulia c).isBounded.subset
        (hZIK.trans interior_subset)
    -- `Z` lies in the neighbourhood of the Julia set where `Φ` is holomorphic
    have hZnear : ∀ u ∈ closure Z, ∃ y ∈ J, u ∈ ball y ρ := by
      intro u hu
      have hJne : J.Nonempty := ⟨q₀, hq₀⟩
      have hle : Metric.infDist u J ≤ ρ / 2 := by
        have hcl : u ∈ closure {x | Metric.infDist x J ≤ ρ / 2} :=
          closure_mono (fun x hx => (hthin x hx).le) hu
        rwa [(isClosed_le (Metric.continuous_infDist_pt _) continuous_const).closure_eq] at hcl
      obtain ⟨y, hy, hyd⟩ := (Metric.infDist_lt_iff hJne).mp (lt_of_le_of_lt hle (half_lt_self hρpos))
      exact ⟨y, hy, by rw [mem_ball]; exact hyd⟩
    have hΦZ : ∀ u ∈ closure Z, DifferentiableAt ℂ Φ u := by
      intro u hu
      obtain ⟨y, hy, huy⟩ := hZnear u hu
      exact (hΦd y hy).differentiableAt (isOpen_ball.mem_nhds huy)
    -- `F^k` maps `Z` into `W`, its frontier away from `W`, and onto `W`
    have hFkIK : MapsTo (F^[k]) IK IK := by
      rw [hFdef, ← iterate_mul]
      exact Submission.Obl.parabolic_basin_jordan_boundary.mapsTo_interior_filledJulia c (10 * k)
    have hmapZW : MapsTo (F^[k]) Z W := by
      have h1 := mapsTo_connectedComponentIn_of_mapsTo (hF.iterate k).continuous hFkIK hv
      rwa [← connectedComponentIn_eq hk] at h1
    have hfrZ : frontier Z ⊆ J := fun x hx => frontier_interior_subset
      (Submission.Obl.parabolic_basin_jordan_boundary.frontier_connectedComponentIn_subset_frontier
        isOpen_interior v hx)
    have hbdry : ∀ w ∈ frontier Z, F^[k] w ∉ W := by
      intro w hw hwW
      exact (hFJ k w (hfrZ hw)).2 (hWIK hwW)
    have hsurj : ∀ x ∈ W, ∃ w ∈ Z, F^[k] w = x := by
      have hopen : IsOpen (F^[k] '' Z) := by
        rcases ((hF.iterate k).differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpenMap with
          ⟨w, hw⟩ | hom
        · exfalso
          have h1 := hw v
          have h2 := hw q₀
          have h3 : F^[k] q₀ ∈ J := hFJ k q₀ hq₀
          rw [h2, ← h1] at h3
          exact h3.2 (hFkIK hv)
        · exact hom Z hZo
      have hclosed : W ∩ closure (F^[k] '' Z) ⊆ F^[k] '' Z := by
        rintro x ⟨hxW, hxcl⟩
        have hcpt : IsCompact (F^[k] '' closure Z) :=
          hZb.isCompact_closure.image (hF.iterate k).continuous
        have hsub : closure (F^[k] '' Z) ⊆ F^[k] '' closure Z :=
          closure_minimal (image_mono subset_closure) hcpt.isClosed
        obtain ⟨w, hwcl, rfl⟩ := hsub hxcl
        by_cases hwZ : w ∈ Z
        · exact ⟨w, hwZ, rfl⟩
        · exact absurd hxW (hbdry w ⟨hwcl, by rw [hZo.interior_eq]; exact hwZ⟩)
      intro x hx
      by_contra hnot
      have hcov : W ⊆ (F^[k] '' Z) ∪ (closure (F^[k] '' Z))ᶜ := by
        intro y hy
        by_cases hy' : y ∈ closure (F^[k] '' Z)
        · exact Or.inl (hclosed ⟨hy, hy'⟩)
        · exact Or.inr hy'
      obtain ⟨y, -, hy1, hy2⟩ := hWc.isPreconnected _ _ hopen isClosed_closure.isOpen_compl hcov
        ⟨F^[k] v, hk, mem_image_of_mem _ (mem_connectedComponentIn hv)⟩
        ⟨x, hx, fun hxcl => hnot (by obtain ⟨w, hw, hwx⟩ := hclosed ⟨hx, hxcl⟩; exact ⟨w, hw, hwx⟩)⟩
      exact hy2 (subset_closure hy1)
    -- the polynomial `F^k`
    set p := Submission.Obl.parabolic_basin_jordan_boundary.evenPolynomial c (5 * k) with hp
    have hpeval : ∀ w, p.eval w = F^[k] w := by
      intro w
      rw [hp, Submission.Obl.parabolic_basin_jordan_boundary.eval_evenPolynomial, hFdef,
        ← iterate_mul]
      congr 1; ring
    have hpdeg : 0 < p.natDegree := by
      rw [hp, Submission.Obl.parabolic_basin_jordan_boundary.natDegree_evenPolynomial]
      positivity
    -- the bounded holomorphic function to push forward
    set φ : ℂ → ℂ := fun w => G^[k] (Φ w) with hφ
    have hφd : DifferentiableOn ℂ φ Z := fun w hw =>
      ((hG.iterate k).differentiableAt.comp w (hΦZ w (subset_closure hw))).differentiableWithinAt
    obtain ⟨M, hM⟩ : ∃ M, ∀ w ∈ Z, ‖φ w‖ ≤ M := by
      have hcont : ContinuousOn φ (closure Z) := fun w hw =>
        ((hG.iterate k).continuous.continuousAt.comp
          (hΦZ w hw).continuousAt).continuousWithinAt
      obtain ⟨M, hM⟩ := hZb.isCompact_closure.exists_bound_of_continuousOn hcont
      exact ⟨M, fun w hw => hM w (subset_closure hw)⟩
    obtain ⟨hW', hW'd, hW'val⟩ := exists_trace hpdeg hZo hZb hWo
      (fun w hw => by rw [hpeval]; exact hbdry w hw)
      (fun x hx => by obtain ⟨w, hw, hwx⟩ := hsurj x hx; exact ⟨w, hw, by rw [hpeval]; exact hwx⟩)
      hφd hM
    -- near the frontier of `Z`, `φ = Φ ∘ F^k`
    have hfrZne : (frontier Z).Nonempty := by
      rw [nonempty_frontier_iff]
      refine ⟨⟨v, mem_connectedComponentIn hv⟩, fun h => ?_⟩
      have : q₀ ∈ Z := h ▸ mem_univ q₀
      exact hq₀.2 (hZIK this)
    have hfrZc : IsCompact (frontier Z) := hZb.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure
    choose! rk hrk hrkFE using fun w₀ (hw₀ : w₀ ∈ J) => hFE k w₀ hw₀
    obtain ⟨t, ht0, hleb⟩ := lebesgue_number_lemma_of_metric hfrZc
      (c := fun w : frontier Z => ball (w : ℂ) (rk w)) (fun _ => isOpen_ball)
      (fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self (hrk w (hfrZ hw))⟩)
    have hφnear : ∀ w ∈ Z, Metric.infDist w (frontier Z) < t → φ w = Φ (F^[k] w) := by
      intro w _ hwt
      obtain ⟨w', hw', hww'⟩ := (Metric.infDist_lt_iff hfrZne).mp hwt
      obtain ⟨i, hi⟩ := hleb w' hw'
      have hmem : w ∈ ball (i : ℂ) (rk i) := hi (by rw [mem_ball]; exact hww')
      exact (hrkFE i (hfrZ i.2) w hmem).symm
    -- the collar of `W`
    set Kt := {w | w ∈ closure Z ∧ t ≤ Metric.infDist w (frontier Z)} with hKt
    have hKtc : IsCompact Kt := hZb.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt _)))
      (fun w hw => hw.1)
    have hKtZ : Kt ⊆ Z := by
      intro w hw
      by_contra hwZ
      have hwfr : w ∈ frontier Z := ⟨hw.1, by rw [hZo.interior_eq]; exact hwZ⟩
      have := hw.2
      rw [Metric.infDist_zero_of_mem hwfr] at this
      linarith
    have hfrWne : (frontier W).Nonempty := by
      rw [nonempty_frontier_iff]
      refine ⟨⟨w₀, mem_connectedComponentIn hw₀⟩, fun h => ?_⟩
      have : q₀ ∈ W := h ▸ mem_univ q₀
      exact hq₀.2 (hWIK this)
    have hWpos : ∀ x ∈ W, 0 < Metric.infDist x (frontier W) := by
      intro x hx
      apply (isClosed_frontier.notMem_iff_infDist_pos hfrWne).mp
      intro hxfr
      exact hxfr.2 (by rw [hWo.interior_eq]; exact hx)
    obtain ⟨s₁, hs₁, hs₁le⟩ : ∃ s₁ > (0 : ℝ), ∀ w ∈ Kt, s₁ ≤ Metric.infDist (F^[k] w) (frontier W) := by
      rcases Kt.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, one_pos, fun w hw => by rw [hemp] at hw; exact hw.elim⟩
      · obtain ⟨w₁, hw₁, hmin⟩ := hKtc.exists_isMinOn hne
          ((Metric.continuous_infDist_pt _).comp (hF.iterate k).continuous).continuousOn
        exact ⟨_, hWpos _ (hmapZW (hKtZ hw₁)), fun w hw => isMinOn_iff.mp hmin w hw⟩
    obtain ⟨s₂, hs₂, hs₂le⟩ :=
      Submission.Obl.parabolic_basin_jordan_boundary.finite_positive_common_bound
        ((critVals p).filter (· ∈ W)) (r := fun x => Metric.infDist x (frontier W))
        (fun x hx => hWpos x (Finset.mem_filter.mp hx).2)
    have hcollar : ∀ x ∈ W, Metric.infDist x (frontier W) < min s₁ s₂ → hW' x = Φ x := by
      intro x hxW hxs
      have hxcv : x ∉ critVals p := by
        intro hxc
        have := hs₂le x (Finset.mem_filter.mpr ⟨hxc, hxW⟩)
        linarith [min_le_right s₁ s₂]
      apply hW'val x hxW hxcv
      intro w hw hwx
      rw [hpeval] at hwx
      have hwt : Metric.infDist w (frontier Z) < t := by
        by_contra hge
        push Not at hge
        have := hs₁le w ⟨subset_closure hw, hge⟩
        rw [hwx] at this
        linarith [min_le_left s₁ s₂]
      rw [hφnear w hw hwt, hwx]
    refine ⟨hW', hW'd, fun u hu y hy huy => ?_⟩
    have hyW : y ∉ W := fun hyW => hy.2 (hWIK hyW)
    exact eq_of_eq_near_frontier hWo (lt_min hs₁ hs₂) hcollar hyW hW'd (hΦd y hy) hu huy
  choose! hW hWd hWΦ using hcomp
  -- a representative of each component
  let rep : ℂ → ℂ := fun v => Classical.epsilon (fun x => x ∈ connectedComponentIn IK v)
  have hrep : ∀ v ∈ IK, rep v ∈ connectedComponentIn IK v := fun v hv =>
    Classical.epsilon_spec (p := fun x => x ∈ connectedComponentIn IK v) ⟨v, mem_connectedComponentIn hv⟩
  have hrepIK : ∀ v ∈ IK, rep v ∈ IK := fun v hv => connectedComponentIn_subset _ _ (hrep v hv)
  have hcomprep : ∀ v ∈ IK, connectedComponentIn IK (rep v) = connectedComponentIn IK v :=
    fun v hv => (connectedComponentIn_eq (hrep v hv)).symm
  have hrep_eq : ∀ v ∈ IK, ∀ u ∈ connectedComponentIn IK v, rep u = rep v := by
    intro v hv u hu
    simp only [rep, (connectedComponentIn_eq hu).symm]
  let Ê : ℂ → ℂ := fun v => if v ∈ IK then hW (rep v) v else Φ v
  have hÊ : Differentiable ℂ Ê := by
    intro v
    by_cases hvIK : v ∈ IK
    · have hCo : IsOpen (connectedComponentIn IK v) := isOpen_interior.connectedComponentIn
      have hvC := mem_connectedComponentIn hvIK
      have heq : Ê =ᶠ[𝓝 v] hW (rep v) := by
        filter_upwards [hCo.mem_nhds hvC] with u hu
        have huIK : u ∈ IK := connectedComponentIn_subset _ _ hu
        simp only [Ê, if_pos huIK, hrep_eq v hvIK u hu]
      have hdv : DifferentiableAt ℂ (hW (rep v)) v := by
        have := hWd (rep v) (hrepIK v hvIK)
        rw [hcomprep v hvIK] at this
        exact this.differentiableAt (hCo.mem_nhds hvC)
      exact hdv.congr_of_eventuallyEq heq
    · by_cases hve : Escapes c v
      · have hdisj : ∀ u, Escapes c u → u ∉ IK := fun u hu hIKu =>
          (mem_filledJulia_iff.mp (interior_subset hIKu)) hu
        have heq : Ê =ᶠ[𝓝 v] Φ := by
          filter_upwards [hesc.mem_nhds hve] with u hu
          simp only [Ê, if_neg (hdisj u hu)]
        exact (hΦesc v hve).congr_of_eventuallyEq heq
      · have hvJ : v ∈ J := ⟨subset_closure (mem_filledJulia_iff.mpr hve), hvIK⟩
        have heq : Ê =ᶠ[𝓝 v] Φ := by
          filter_upwards [ball_mem_nhds v hρpos] with u hu
          by_cases huIK : u ∈ IK
          · simp only [Ê, if_pos huIK]
            have hmemu : u ∈ connectedComponentIn IK (rep u) := by
              rw [hcomprep u huIK]; exact mem_connectedComponentIn huIK
            exact hWΦ (rep u) (hrepIK u huIK) u hmemu v hvJ hu
          · simp only [Ê, if_neg huIK]
        exact ((hΦd v hvJ).differentiableAt (ball_mem_nhds v hρpos)).congr_of_eventuallyEq heq
  refine ⟨Ê, hÊ, ?_⟩
  refine eqOn_ball_of_eq_escapes hq₀ hr₀ hesc hE hÊ.differentiableOn (fun w _ hwe => ?_)
  have hwIK : w ∉ IK := fun hIKw => (mem_filledJulia_iff.mp (interior_subset hIKw)) hwe
  simp only [Ê, if_neg hwIK]
  rw [hΦΨ w hwe]
  exact hgood w (by assumption) hwe

end Construction

end Submission.Obl.basin_graph_saturation_local_equations
