import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.RiemannMappingTheorem.Montel
import Submission.Obl.root_characteristic_loop_common_access.NoAttracting
import Submission.Obl.parabolic_basin_jordan_boundary.ExpansionAwayCycle
import Submission.Obl.parabolic_basin_jordan_boundary.ParabolicIsolation
import Submission.Obl.parabolic_basin_jordan_boundary.PullbackShrinking
import Submission.Obl.parabolic_basin_jordan_boundary.Components
import Submission.Obl.parabolic_basin_jordan_boundary.FiniteCycleIsolation

open Set Filter Topology Function Metric UniformConvergence
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_characteristic_loop_common_access

/-- **Sequential Montel.** A uniformly bounded sequence of holomorphic maps on an open set
has a locally uniformly convergent subsequence with holomorphic limit. -/
theorem exists_subseq_tendstoLocallyUniformlyOn {U : Set ℂ} (hU : IsOpen U)
    {F : ℕ → ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) U) {R : ℝ}
    (hb : ∀ n, ∀ w ∈ U, ‖F n w‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g U ∧
      TendstoLocallyUniformlyOn (fun k => F (φ k)) g atTop U := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let K : CompactExhaustion U := CompactExhaustion.choice U
  let t : ℕ → Set ℂ := fun n => Subtype.val '' K n
  have ht : ∀ n, t n ∈ compacts U := fun n =>
    ⟨by rintro _ ⟨v, -, rfl⟩; exact v.property, (K.isCompact n).image continuous_subtype_val⟩
  have hmono : Monotone t := fun m n hmn => image_mono (K.subset hmn)
  have hex : ∀ s ∈ compacts U, ∃ n, s ⊆ t n := by
    intro s hs
    have hs' : IsCompact ((Subtype.val : U → ℂ) ⁻¹' s) :=
      hU.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hs.2 (by
        rw [Subtype.range_coe]; exact hs.1)
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hs'
    refine ⟨n, fun v hv => ⟨⟨v, hs.1 hv⟩, hn hv, rfl⟩⟩
  have : IsCountablyGenerated (uniformity (𝓒 U)) :=
    UniformOnFun.isCountablyGenerated_uniformity (compacts U) ht hmono hex
  have : FirstCountableTopology (𝓒 U) := UniformSpace.firstCountableTopology _
  have hBc : IsCompact (𝓑 U (fun _ => closedBall (0 : ℂ) R)) :=
    isCompact_𝓑 hU (fun _ _ => isCompact_closedBall _ _)
  let G : ℕ → 𝓒 U := fun n => UniformOnFun.ofFun (compacts U) (F n)
  have hG : ∀ n, G n ∈ 𝓑 U (fun _ => closedBall (0 : ℂ) R) := by
    intro n
    rw [𝓑_const]
    refine ⟨hd n, fun w hw => ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact hb n w hw
  obtain ⟨g, hgB, φ, hφ, hlim⟩ := hBc.tendsto_subseq hG
  refine ⟨φ, g, hφ, ?_, ?_⟩
  · rw [𝓑_const] at hgB
    exact hgB.1
  · exact (tendsto_𝓒_iff hU).mp hlim


open parabolic_basin_jordan_boundary

/-- Cauchy's estimate: on an open subset of the filled Julia set, the derivatives of all
even iterates are bounded at each point. -/
lemma deriv_even_iterate_bounded {c w : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUK : U ⊆ filledJulia c) (hw : w ∈ U) :
    ∃ C : ℝ, ∀ n : ℕ, ‖deriv ((Tantibar c)^[2 * n]) w‖ ≤ C := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU w hw
  refine ⟨2 * (‖c‖ + 2) / (ρ / 2), fun n => ?_⟩
  have hdiff : Differentiable ℂ ((Tantibar c)^[2 * n]) := by
    have he : (Tantibar c)^[2 * n] = fun v => (evenPolynomial c n).eval v :=
      funext fun v => (eval_evenPolynomial c n v).symm
    rw [he]; exact (evenPolynomial c n).differentiable
  have hdc : DiffContOnCl ℂ (fun v => (Tantibar c)^[2 * n] v - (Tantibar c)^[2 * n] w)
      (ball w (ρ / 2)) :=
    (hdiff.sub_const _).diffContOnCl
  have hb : ∀ v ∈ sphere w (ρ / 2),
      ‖(Tantibar c)^[2 * n] v - (Tantibar c)^[2 * n] w‖ ≤ 2 * (‖c‖ + 2) := by
    intro v hv
    have hvU : v ∈ U := hρU (sphere_subset_ball (half_lt_self hρ) hv)
    have h1 := norm_le_of_mem_filledJulia (iterate_mem_filledJulia (hUK hvU) (2 * n))
    have h2 := norm_le_of_mem_filledJulia (iterate_mem_filledJulia (hUK hw) (2 * n))
    calc _ ≤ ‖(Tantibar c)^[2 * n] v‖ + ‖(Tantibar c)^[2 * n] w‖ := norm_sub_le _ _
      _ ≤ 2 * (‖c‖ + 2) := by linarith
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hρ) hdc hb
  rwa [deriv_sub_const] at this

/-- Bounded derivatives along an orbit keep it away from each Julia point off the
critical-orbit closure. -/
lemma eventually_not_mem_closedBall_of_deriv_bounded {c w x : ℂ} {r C : ℝ} (hr : 0 < r)
    (hx : x ∈ frontier (filledJulia c)) (hball : Disjoint (ball x r) (criticalTail c))
    (hC : ∀ n : ℕ, ‖deriv ((Tantibar c)^[2 * n]) w‖ ≤ C) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (Tantibar c)^[2 * n] w ∉ closedBall x (r / 2) := by
  obtain ⟨N₀, hN₀⟩ := deriv_even_iterate_large_over_ball hr hx hball C
  refine ⟨N₀, fun n hn hmem => ?_⟩
  have := hN₀ n hn w hmem
  linarith [hC n]


/-- Reindexing a locally uniformly convergent sequence along a sequence tending to infinity. -/
lemma tendstoLocallyUniformlyOn_comp_tendsto {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {s : Set ℂ}
    (h : TendstoLocallyUniformlyOn F f atTop s) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    TendstoLocallyUniformlyOn (fun k => F (σ k)) f atTop s := by
  intro u hu x hx
  obtain ⟨t, ht, hev⟩ := h u hu x hx
  exact ⟨t, ht, hσ.eventually hev⟩

/-- A connected open subset of the closure of a component of `interior K` lies in it. -/
lemma subset_component_of_isOpen_subset_closure {K W O : Set ℂ} {w₀ : ℂ}
    (hW : W = connectedComponentIn (interior K) w₀) (hK : IsClosed K) (hO : IsOpen O)
    (hOc : IsPreconnected O) (hOn : O.Nonempty) (hOW : O ⊆ closure W) : O ⊆ W := by
  have hWK : W ⊆ interior K := by rw [hW]; exact connectedComponentIn_subset _ _
  have hclK : closure W ⊆ K := closure_minimal (hWK.trans interior_subset) hK
  have hOK : O ⊆ interior K := interior_maximal (hOW.trans hclK) hO
  obtain ⟨y, hy⟩ := hOn
  obtain ⟨v, hvO, hvW⟩ := mem_closure_iff.mp (hOW hy) O hO hy
  have hsub := hOc.subset_connectedComponentIn hvO hOK
  have hvW' : v ∈ connectedComponentIn (interior K) w₀ := hW ▸ hvW
  rw [← connectedComponentIn_eq hvW', ← hW] at hsub
  exact hsub

/-- A self-map of a closed disc which is differentiable with derivative at most `1/2`
there has a fixed point in the disc. -/
lemma exists_fixed_of_contracting {T : ℂ → ℂ} {x : ℂ} {ρ : ℝ}
    (hT : ∀ v ∈ closedBall x ρ, DifferentiableAt ℂ T v)
    (hmaps : ∀ v ∈ closedBall x ρ, T v ∈ closedBall x ρ)
    (hder : ∀ v ∈ closedBall x ρ, ‖deriv T v‖ ≤ 1 / 2) (hx : x ∈ closedBall x ρ) :
    ∃ q ∈ closedBall x ρ, T q = q := by
  let s := closedBall x ρ
  have hlip : ∀ a ∈ s, ∀ b ∈ s, ‖T a - T b‖ ≤ 1 / 2 * ‖a - b‖ := fun a ha b hb =>
    (convex_closedBall x ρ).norm_image_sub_le_of_norm_deriv_le hT hder hb ha
  have : CompleteSpace s := (isClosed_closedBall).completeSpace_coe
  let T' : s → s := fun v => ⟨T v, hmaps v v.2⟩
  have hK : ContractingWith (1 / 2 : NNReal) T' := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (T a) (T b) ≤ ((1 / 2 : NNReal) : ℝ) * dist (a : ℂ) b
    rw [dist_eq_norm, dist_eq_norm]
    simpa using hlip a a.2 b b.2
  obtain ⟨y, hy, -⟩ := hK.exists_fixedPoint ⟨x, hx⟩ (edist_ne_top _ _)
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

/-- An open bounded nonempty set avoiding a finite set has a frontier point outside it. -/
lemma exists_frontier_not_mem_of_finite {W S : Set ℂ} (hWo : IsOpen W) (hWne : W.Nonempty)
    (hWb : Bornology.IsBounded W) (hS : S.Finite) (hWS : Disjoint W S) :
    ∃ x₀ ∈ frontier W, x₀ ∉ S := by
  by_contra hcon
  push Not at hcon
  have hconn : IsPreconnected Sᶜ :=
    (hS.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  obtain ⟨w, hw⟩ := hWne
  have hsub : Sᶜ ⊆ W := by
    refine hconn.subset_of_closure_inter_subset hWo ⟨w, Set.disjoint_left.mp hWS hw, hw⟩ ?_
    rintro y ⟨hycl, hyS⟩
    by_contra hyW
    exact hyS (hcon y ⟨hycl, by rwa [hWo.interior_eq]⟩)
  have hb : Bornology.IsBounded (univ : Set ℂ) := by
    rw [← union_compl_self S]
    exact hS.isBounded.union (hWb.subset hsub)
  exact NormedSpace.unbounded_univ ℝ ℂ hb


lemma differentiable_even_iterate (c : ℂ) (n : ℕ) : Differentiable ℂ ((Tantibar c)^[2 * n]) := by
  have he : (Tantibar c)^[2 * n] = fun v => (evenPolynomial c n).eval v :=
    funext fun v => (eval_evenPolynomial c n v).symm
  rw [he]; exact (evenPolynomial c n).differentiable

lemma iterate_even_iterate (c : ℂ) (N n : ℕ) :
    ((Tantibar c)^[2 * N])^[n] = (Tantibar c)^[2 * (N * n)] := by
  rw [← Function.iterate_mul, mul_assoc]

/-- The points of the marked cycle lie on the Julia set. -/
lemma markedCycle_subset_frontier {c z : ℂ} (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1) (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) :
    markedCycle c z ⊆ frontier (filledJulia c) := by
  rintro _ ⟨i, rfl⟩
  have hc := parabolic_basin_covering_of_jordan.cycle_simple_parabolic (c := c) (z := z) hfix hd hd2
    i.val 1 one_pos
  simp only [Function.iterate_one] at hc
  exact parabolic_mem_frontier_filledJulia hc.1 hc.2.1 hc.2.2

/-- A Julia point off the marked cycle has a disc avoiding the critical orbit. -/
lemma exists_ball_disjoint_criticalTail {c z x₀ : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hx₀ : x₀ ∈ frontier (filledJulia c)) (hx₀C : x₀ ∉ markedCycle c z) :
    ∃ r : ℝ, 0 < r ∧ Disjoint (ball x₀ r) (criticalTail c) := by
  have hx : x₀ ∉ closure (criticalTail c) := fun hP =>
    hx₀C (closure_criticalTail_inter_frontier_subset_cycle hinj hfix hd hd2 ht ⟨hP, hx₀⟩)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x₀ hx
  exact ⟨r, hr, Set.disjoint_left.mpr (fun v hv hvP => hball hv (subset_closure hvP))⟩

/-- **No recurrence inside a periodic Fatou component.** An orbit of an even iterate which
maps a component of the interior of the filled Julia set into itself cannot accumulate at a
point of that component: a constant normal limit would produce an attracting cycle, and a
non-constant one would make deep iterates converge to the identity, against the expansion
near the Julia set. -/
theorem no_cluster_in_periodic_component {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {N : ℕ} (hN : 0 < N) {W : Set ℂ} {w₀ : ℂ}
    (hW : W = connectedComponentIn (interior (filledJulia c)) w₀)
    (hmaps : MapsTo ((Tantibar c)^[2 * N]) W W) {w x : ℂ} (hw : w ∈ W) (hx : x ∈ W)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k => ((Tantibar c)^[2 * N])^[φ k] w) atTop (𝓝 x)) : False := by
  set G := (Tantibar c)^[2 * N] with hG
  have hGit : ∀ n, G^[n] = (Tantibar c)^[2 * (N * n)] := fun n => iterate_even_iterate c N n
  have hGd : ∀ n, Differentiable ℂ (G^[n]) := fun n => by
    rw [hGit]; exact differentiable_even_iterate c _
  have hWo : IsOpen W := by rw [hW]; exact isOpen_interior.connectedComponentIn
  have hWc : IsPreconnected W := by rw [hW]; exact isPreconnected_connectedComponentIn
  have hWint : W ⊆ interior (filledJulia c) := by
    rw [hW]; exact connectedComponentIn_subset _ _
  have hWK : W ⊆ filledJulia c := hWint.trans interior_subset
  have hGW : ∀ n, MapsTo (G^[n]) W W := fun n => hmaps.iterate n
  have hbd : ∀ n, ∀ v ∈ W, ‖G^[n] v‖ ≤ ‖c‖ + 2 := fun n v hv => by
    rw [hGit]; exact norm_le_of_mem_filledJulia (iterate_mem_filledJulia (hWK hv) _)
  -- first normal-family limit
  obtain ⟨ψ, h, hψ, hhd, hconv⟩ := exists_subseq_tendstoLocallyUniformlyOn hWo
    (F := fun k => G^[φ k]) (fun k => (hGd _).differentiableOn) (fun k => hbd _)
  have hφψ : StrictMono (fun k => φ (ψ k)) := hφ.comp hψ
  have hhw : h w = x := tendsto_nhds_unique (hconv.tendsto_at hw)
    (hlim.comp hψ.tendsto_atTop)
  by_cases hconst : ∀ v ∈ W, h v = x
  · -- constant limit: an attracting cycle
    obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.mp hWo x hx
    set ρ' := ρ / 2 with hρ'
    have hρ'pos : 0 < ρ' := half_pos hρ
    have hcb : closedBall x ρ' ⊆ W := (closedBall_subset_ball (half_lt_self hρ)).trans hρW
    have hderh : ∀ v ∈ W, deriv h v = 0 := fun v hv => by
      have heq : h =ᶠ[𝓝 v] fun _ => x :=
        Filter.eventually_of_mem (hWo.mem_nhds hv) hconst
      rw [heq.deriv_eq, deriv_const]
    have hdconv := hconv.deriv (Eventually.of_forall fun k => (hGd _).differentiableOn) hWo
    have hU1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hWo).mp hconv _ hcb
      (isCompact_closedBall x ρ')
    have hU2 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hWo).mp hdconv _ hcb
      (isCompact_closedBall x ρ')
    rw [Metric.tendstoUniformlyOn_iff] at hU1 hU2
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((hU1 (ρ' / 2) (half_pos hρ'pos)).and
      (hU2 (1 / 2) (by norm_num)))
    set k := max k₀ 1
    obtain ⟨hk1, hk2⟩ := hk₀ k (le_max_left _ _)
    set m := φ (ψ k)
    have hmaps' : ∀ v ∈ closedBall x ρ', G^[m] v ∈ closedBall x ρ' := by
      intro v hv
      have h1 := hk1 v hv
      rw [hconst v (hcb hv)] at h1
      rw [mem_closedBall, dist_comm]
      linarith
    have hder' : ∀ v ∈ closedBall x ρ', ‖deriv (G^[m]) v‖ ≤ 1 / 2 := by
      intro v hv
      have h2 := hk2 v hv
      rw [hderh v (hcb hv)] at h2
      simp only [Function.comp_apply, dist_zero_left] at h2
      linarith
    obtain ⟨q, hq, hqfix⟩ := exists_fixed_of_contracting (fun v _ => (hGd m).differentiableAt)
      hmaps' hder' (mem_closedBall_self hρ'pos.le)
    have hder'' := hder' q hq
    rw [hGit] at hqfix hder''
    exact no_attracting_even_periodic hinj hfix hper hd hd2 ht hqfix
      (hder''.trans_lt (by norm_num))
  · -- non-constant limit: iterates return to the identity
    push Not at hconst
    obtain ⟨v₀, hv₀, hv₀x⟩ := hconst
    have hhan : AnalyticOnNhd ℂ h W := hhd.analyticOnNhd hWo
    have hopen : IsOpen (h '' W) := by
      rcases hhan.is_constant_or_isOpen hWc with ⟨w', hw'⟩ | hop
      · exact absurd (((hw' v₀ hv₀).trans (hw' w hw).symm).trans hhw) hv₀x
      · exact hop W subset_rfl hWo
    have hhcl : h '' W ⊆ closure W := by
      rintro _ ⟨v, hv, rfl⟩
      exact mem_closure_of_tendsto (hconv.tendsto_at hv)
        (Eventually.of_forall fun k => hGW _ hv)
    have hhW : h '' W ⊆ W := subset_component_of_isOpen_subset_closure hW
      (isClosed_filledJulia c) hopen (hWc.image h hhd.continuousOn)
      ⟨h w, mem_image_of_mem h hw⟩ hhcl
    -- second normal-family limit along the gaps
    let gap : ℕ → ℕ := fun k => φ (ψ (2 * k)) - φ (ψ k)
    have hgap : ∀ k, k ≤ gap k := by
      intro k
      have := hφψ.add_le_nat k k
      simp only [gap, show k + k = 2 * k by ring] at this ⊢
      omega
    obtain ⟨χ, h₂, hχ, hh₂d, hconv₂⟩ := exists_subseq_tendstoLocallyUniformlyOn hWo
      (F := fun k => G^[gap k]) (fun k => (hGd _).differentiableOn) (fun k => hbd _)
    have hsplit : ∀ k v, G^[φ (ψ (2 * k))] v = G^[gap k] (G^[φ (ψ k)] v) := by
      intro k v
      rw [← Function.iterate_add_apply]
      congr 1
      have : φ (ψ k) ≤ φ (ψ (2 * k)) := hφψ.monotone (by omega)
      simp only [gap]
      omega
    have hfix₂ : ∀ v ∈ W, h₂ (h v) = h v := by
      intro v hv
      have hA : Tendsto (fun k => G^[φ (ψ (2 * χ k))] v) atTop (𝓝 (h v)) :=
        (hconv.tendsto_at hv).comp
          ((tendsto_id.const_mul_atTop' (by norm_num : (0:ℕ) < 2)).comp hχ.tendsto_atTop)
      have hy : Tendsto (fun k => G^[φ (ψ (χ k))] v) atTop (𝓝[W] (h v)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(hconv.tendsto_at hv).comp hχ.tendsto_atTop,
          Eventually.of_forall fun k => hGW _ hv⟩
      have hB := hconv₂.tendsto_comp (hh₂d.continuousOn.continuousWithinAt (hhW ⟨v, hv, rfl⟩))
        (hhW ⟨v, hv, rfl⟩) hy
      have hAB : (fun k => G^[φ (ψ (2 * χ k))] v) =
          fun k => G^[gap (χ k)] (G^[φ (ψ (χ k))] v) := funext fun k => hsplit _ _
      rw [hAB] at hA
      exact tendsto_nhds_unique hB hA
    have hh₂id : EqOn h₂ id W := by
      have hev : h₂ =ᶠ[𝓝 (h w)] id := by
        filter_upwards [hopen.mem_nhds ⟨w, hw, rfl⟩] with y hy
        obtain ⟨v, hv, rfl⟩ := hy
        exact hfix₂ v hv
      exact (hh₂d.analyticOnNhd hWo).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id hWc
        (hhW ⟨w, hw, rfl⟩) hev
    -- a frontier point off the cycle
    have hWb : Bornology.IsBounded W := (isCompact_filledJulia c).isBounded.subset hWK
    have hcycleK := markedCycle_subset_frontier hfix hd hd2
    obtain ⟨x₀, hx₀, hx₀C⟩ := exists_frontier_not_mem_of_finite hWo ⟨w, hw⟩ hWb
      (Set.finite_range _) (Set.disjoint_left.mpr fun v hv hvC => (hcycleK hvC).2 (hWint hv))
    have hx₀J : x₀ ∈ frontier (filledJulia c) := by
      have h1 : frontier W ⊆ frontier (interior (filledJulia c)) := by
        rw [hW]; exact frontier_connectedComponentIn_subset_frontier isOpen_interior w₀
      exact frontier_interior_subset (h1 hx₀)
    obtain ⟨r, hr, hball⟩ := exists_ball_disjoint_criticalTail hinj hfix hd hd2 ht hx₀J hx₀C
    obtain ⟨a, haW, hax⟩ : ∃ a ∈ W, dist a x₀ < r / 4 := by
      obtain ⟨a, ha, hd'⟩ := Metric.mem_closure_iff.mp hx₀.1 (r / 4) (by positivity)
      exact ⟨a, ha, by rw [dist_comm]; exact hd'⟩
    obtain ⟨N₀, hN₀⟩ := deriv_even_iterate_large_over_ball hr hx₀J hball 2
    have hlimA : Tendsto (fun k => G^[gap (χ k)] a) atTop (𝓝 a) := by
      have := hconv₂.tendsto_at haW
      rwa [hh₂id haW] at this
    have hdconv₂ := hconv₂.deriv (Eventually.of_forall fun k => (hGd _).differentiableOn) hWo
    have hlimD : Tendsto (fun k => deriv (G^[gap (χ k)]) a) atTop (𝓝 1) := by
      have := hdconv₂.tendsto_at haW
      have hev : h₂ =ᶠ[𝓝 a] id := Filter.eventually_of_mem (hWo.mem_nhds haW) hh₂id
      rwa [Function.comp_def, hev.deriv_eq, deriv_id] at this
    have e1 := (Metric.tendsto_nhds.mp hlimA) (r / 4) (by positivity)
    have e2 := (Metric.tendsto_nhds.mp hlimD) 1 one_pos
    have e3 : ∀ᶠ k in atTop, N₀ ≤ N * gap (χ k) := by
      filter_upwards [eventually_ge_atTop N₀] with k hk
      have h1 : k ≤ χ k := hχ.id_le k
      have h2 := hgap (χ k)
      nlinarith
    obtain ⟨k, hk1, hk2, hk3⟩ := (e1.and (e2.and e3)).exists
    have hmem : (Tantibar c)^[2 * (N * gap (χ k))] a ∈ closedBall x₀ (r / 2) := by
      rw [← hGit, mem_closedBall]
      calc dist (G^[gap (χ k)] a) x₀ ≤ dist (G^[gap (χ k)] a) a + dist a x₀ := dist_triangle _ _ _
        _ ≤ r / 2 := by linarith
    have hbig := hN₀ _ hk3 a hmem
    rw [← hGit] at hbig
    have hsmall : ‖deriv (G^[gap (χ k)]) a‖ < 2 := by
      have := norm_sub_norm_le (deriv (G^[gap (χ k)]) a) 1
      rw [dist_eq_norm] at hk2
      rw [norm_one] at this
      linarith
    linarith


/-- **Cluster points of interior orbits.** Every cluster point of the return-map orbit of an
interior point of the filled Julia set lies on the marked cycle. -/
theorem cluster_mem_markedCycle {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {w x : ℂ} (hw : w ∈ interior (filledJulia c)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k => (Tantibar c)^[10 * φ k] w) atTop (𝓝 x)) :
    x ∈ markedCycle c z := by
  have hwK : w ∈ filledJulia c := interior_subset hw
  have hxK : x ∈ filledJulia c := (isClosed_filledJulia c).mem_of_tendsto hlim
    (Eventually.of_forall fun k => iterate_mem_filledJulia hwK _)
  by_cases hxi : x ∈ interior (filledJulia c)
  · exfalso
    set W := connectedComponentIn (interior (filledJulia c)) x with hW
    have hWo : IsOpen W := isOpen_interior.connectedComponentIn
    have hxW : x ∈ W := mem_connectedComponentIn hxi
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hlim.eventually (hWo.mem_nhds hxW))
    set p := φ (K₀ + 1) - φ K₀ with hp
    have hφK : φ K₀ < φ (K₀ + 1) := hφ (Nat.lt_succ_self _)
    have hppos : 0 < p := by omega
    have hmaps : MapsTo ((Tantibar c)^[2 * (5 * p)]) W W := by
      have hsub : (Tantibar c)^[2 * (5 * p)] '' W ⊆ W := by
        have hpre : IsPreconnected ((Tantibar c)^[2 * (5 * p)] '' W) :=
          isPreconnected_connectedComponentIn.image _
            ((differentiable_even_iterate c _).continuous.continuousOn)
        have hint : (Tantibar c)^[2 * (5 * p)] '' W ⊆ interior (filledJulia c) := by
          rintro _ ⟨v, hv, rfl⟩
          exact mapsTo_interior_filledJulia c _ (connectedComponentIn_subset _ _ hv)
        have hmem : (Tantibar c)^[10 * φ (K₀ + 1)] w ∈ (Tantibar c)^[2 * (5 * p)] '' W := by
          refine ⟨(Tantibar c)^[10 * φ K₀] w, hK₀ K₀ le_rfl, ?_⟩
          rw [← Function.iterate_add_apply]
          congr 1
          omega
        have := hpre.subset_connectedComponentIn hmem hint
        rwa [← connectedComponentIn_eq (hK₀ (K₀ + 1) (Nat.le_succ _))] at this
      exact fun v hv => hsub ⟨v, hv, rfl⟩
    have hfreq : ∃ i ∈ Finset.range p, ∃ᶠ k in atTop, K₀ ≤ k ∧ (φ k - φ K₀) % p = i := by
      rw [← Finset.frequently_exists]
      refine Filter.Eventually.frequently ?_
      filter_upwards [eventually_ge_atTop K₀] with k hk
      exact ⟨(φ k - φ K₀) % p, Finset.mem_range.mpr (Nat.mod_lt _ hppos), hk, rfl⟩
    obtain ⟨i, -, hi⟩ := hfreq
    obtain ⟨ψ, hψ, hψP⟩ := Filter.extraction_of_frequently_atTop hi
    have hφψ : StrictMono (fun n => φ (ψ n)) := hφ.comp hψ
    set k₀ := ψ 0
    set w'' := (Tantibar c)^[10 * φ k₀] w
    have hw'' : w'' ∈ W := hK₀ _ (hψP 0).1
    have hdiv : ∀ n, p ∣ φ (ψ n) - φ k₀ := by
      intro n
      have h1 := (hψP n).2
      have h0 := (hψP 0).2
      have hge1 : φ K₀ ≤ φ (ψ n) := hφ.monotone (hψP n).1
      have hge0 : φ K₀ ≤ φ k₀ := hφ.monotone (hψP 0).1
      have hle : φ k₀ ≤ φ (ψ n) := hφψ.monotone (Nat.zero_le n)
      have hmod := Nat.sub_mod_eq_zero_of_mod_eq (h1.trans h0.symm)
      have he : φ (ψ n) - φ K₀ - (φ k₀ - φ K₀) = φ (ψ n) - φ k₀ := by omega
      rw [he] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod
    let q : ℕ → ℕ := fun n => (φ (ψ n) - φ k₀) / p
    have hq : ∀ n, p * q n = φ (ψ n) - φ k₀ := fun n => Nat.mul_div_cancel' (hdiv n)
    have hqmono : StrictMono q := by
      apply strictMono_nat_of_lt_succ
      intro n
      have h1 := hq n
      have h2 := hq (n + 1)
      have h3 : φ (ψ n) < φ (ψ (n + 1)) := hφψ (Nat.lt_succ_self n)
      have h4 : φ k₀ ≤ φ (ψ n) := hφψ.monotone (Nat.zero_le n)
      by_contra hcon
      push Not at hcon
      have := Nat.mul_le_mul_left p hcon
      omega
    have hlim' : Tendsto (fun n => ((Tantibar c)^[2 * (5 * p)])^[q n] w'') atTop (𝓝 x) := by
      have := hlim.comp hψ.tendsto_atTop
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, w'']
      rw [iterate_even_iterate, ← Function.iterate_add_apply]
      congr 1
      have h4 : φ k₀ ≤ φ (ψ n) := hφψ.monotone (Nat.zero_le n)
      have := hq n
      rw [show 2 * (5 * p * q n) = 10 * (p * q n) by ring, this]
      omega
    exact no_cluster_in_periodic_component hinj hfix hper hd hd2 ht (by positivity : 0 < 5 * p)
      hW hmaps hw'' hxW hqmono hlim'
  · by_contra hxC
    have hxJ : x ∈ frontier (filledJulia c) := by
      rw [(isClosed_filledJulia c).frontier_eq]
      exact ⟨hxK, hxi⟩
    obtain ⟨r, hr, hball⟩ := exists_ball_disjoint_criticalTail hinj hfix hd hd2 ht hxJ hxC
    obtain ⟨C, hC⟩ := deriv_even_iterate_bounded isOpen_interior interior_subset hw
    obtain ⟨N₀, hN₀⟩ := eventually_not_mem_closedBall_of_deriv_bounded hr hxJ hball hC
    have e1 := hlim.eventually (closedBall_mem_nhds x (half_pos hr))
    obtain ⟨k, hk1, hk2⟩ := (e1.and (eventually_ge_atTop N₀)).exists
    have hk3 : N₀ ≤ 5 * φ k := by
      have h5 : k ≤ φ k := hφ.id_le k
      omega
    apply hN₀ (5 * φ k) hk3
    rw [show 2 * (5 * φ k) = 10 * φ k by ring]
    exact hk1

/-- **Orbits in the interior converge to the cycle.** The return-map orbit of every interior
point of the filled Julia set converges to one point of the marked cycle. -/
theorem tendsto_markedCycle_of_mem_interior {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {w : ℂ} (hw : w ∈ interior (filledJulia c)) :
    ∃ i : Fin 5, Tendsto (fun n => (Tantibar c)^[10 * n] w) atTop
      (𝓝 ((Tantibar c)^[i.val] z)) := by
  set F := (Tantibar c)^[10] with hF
  have hFit : ∀ n, F^[n] = (Tantibar c)^[10 * n] := fun n => (Function.iterate_mul _ 10 n).symm
  have hFc : Continuous F := (continuous_tantibar c).iterate 10
  have hS : (markedCycle c z).Finite := Set.finite_range _
  have hSfix : ∀ a ∈ markedCycle c z, F a = a := by
    rintro _ ⟨i, rfl⟩
    have hc := parabolic_basin_covering_of_jordan.cycle_simple_parabolic (c := c) (z := z) hfix hd
      hd2 i.val 1 one_pos
    simp only [Function.iterate_one] at hc
    exact hc.1
  have hpar : ∀ i : Fin 5, ∃ r : ℝ, 0 < r ∧ ∀ v : ℂ,
      (∀ n, F^[n] v ∈ closedBall ((Tantibar c)^[i.val] z) r) →
      Tendsto (fun n => F^[n] v) atTop (𝓝 ((Tantibar c)^[i.val] z)) := by
    intro i
    have hc := parabolic_basin_covering_of_jordan.cycle_simple_parabolic (c := c) (z := z) hfix hd
      hd2 i.val 1 one_pos
    simp only [Function.iterate_one] at hc
    set P := evenPolynomial c 5
    have hPF : (fun v => P.eval v) = F := funext fun v => by
      rw [eval_evenPolynomial]
    have hR : parabolic_characteristic_component_properties.returnMap c = F := rfl
    rw [hR] at hc
    have hd1 : P.derivative.eval ((Tantibar c)^[i.val] z) = 1 := by
      rw [← Polynomial.deriv, hPF]; exact hc.2.1
    have hd2' : P.derivative.derivative.eval ((Tantibar c)^[i.val] z) ≠ 0 := by
      have hPd : (fun v => P.derivative.eval v) = deriv F := by
        rw [← hPF]; funext v; exact (Polynomial.deriv P).symm
      rw [← Polynomial.deriv, hPd]; exact hc.2.2
    have hfx : P.eval ((Tantibar c)^[i.val] z) = (Tantibar c)^[i.val] z := by
      change (fun v => P.eval v) _ = _
      rw [hPF]; exact hc.1
    obtain ⟨r, hr, hconv⟩ := parabolic_orbits_staying_near_converge hfx hd1 hd2'
    have hPF' : P.eval = F := hPF
    refine ⟨r, hr, fun v hv => ?_⟩
    have := hconv v (by rw [hPF']; exact hv)
    rwa [hPF'] at this
  choose r hr hconv using hpar
  obtain ⟨δ, hδ, hδle⟩ := finite_positive_common_bound (Finset.univ : Finset (Fin 5)) (r := r)
    (fun i _ => hr i)
  obtain ⟨ρ, hρ, hρδ, hjump⟩ := finite_fixed_set_no_jumps hS hFc hSfix hδ
  have hnear : ∀ᶠ n in atTop, ∃ a ∈ markedCycle c z, F^[n] w ∈ closedBall a ρ := by
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hcon
    obtain ⟨x, -, ψ, hψ, hlim⟩ := (isCompact_filledJulia c).tendsto_subseq
      (x := fun k => F^[φ k] w)
      (fun k => by rw [hFit]; exact iterate_mem_filledJulia (interior_subset hw) _)
    have hlim' : Tendsto (fun k => (Tantibar c)^[10 * φ (ψ k)] w) atTop (𝓝 x) := by
      refine hlim.congr fun k => ?_
      simp only [Function.comp_apply, hFit]
    have hx := cluster_mem_markedCycle hinj hfix hper hd hd2 ht hw (hφ.comp hψ) hlim'
    obtain ⟨k, hk⟩ := (hlim.eventually (closedBall_mem_nhds x hρ)).exists
    exact hφP (ψ k) ⟨x, hx, hk⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hnear
  obtain ⟨a, haS, ha⟩ := hjump (F^[N₀] w) (fun n => by
    rw [← Function.iterate_add_apply]; exact hN₀ _ (by omega))
  obtain ⟨i, rfl⟩ := haS
  refine ⟨i, ?_⟩
  have h1 := hconv i (F^[N₀] w) (fun n => closedBall_subset_closedBall
    (hρδ.trans (hδle i (Finset.mem_univ _))) (ha n))
  rw [← tendsto_add_atTop_iff_nat N₀]
  refine h1.congr fun n => ?_
  rw [← Function.iterate_add_apply, hFit]

end Submission.Obl.root_characteristic_loop_common_access
