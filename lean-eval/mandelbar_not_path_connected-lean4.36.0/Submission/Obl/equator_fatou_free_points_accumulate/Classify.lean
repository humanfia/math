import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.ClassifyInverse

/-!
# Every orbit in `interior K` converges to the parabolic cycle

Normal families on the components of `interior K`: a subsequential limit of `f^(10 n)` on a
component is either constant (with value in the cycle, or excluded by pullback shrinking or by
the attracting obstruction) or nonconstant (excluded by the rotation obstruction, or by
wandering of the component).

Subsequential limits are taken along ultrafilters (Montel: `cl_montel`). For the rotation case,
the limit `ψ` of `G^[j - n]` along the curried ultrafilter satisfies `ψ ∘ φ = φ`, hence `ψ = id`;
first countability of the compact-open topology (`cl_firstCountable`) turns it into a sequence
(`cl_rotation_seq`). Finally all cluster points of the orbit lie in the finite cycle
(`cl_cluster_mem_cycle`), and `finite_fixed_set_no_jumps` forces convergence to one of them.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- Montel along ultrafilters: a uniformly bounded family of holomorphic maps on an open set
converges locally uniformly along every ultrafilter. -/
lemma cl_montel {U : Set ℂ} (hU : IsOpen U) {ι : Type*} {g : ι → ℂ → ℂ} {R : ℝ}
    (hg : ∀ i, DifferentiableOn ℂ (g i) U) (hb : ∀ i, ∀ x ∈ U, ‖g i x‖ ≤ R)
    (L : Ultrafilter ι) :
    ∃ φ : ℂ → ℂ, TendstoLocallyUniformlyOn g φ (L : Filter ι) U := by
  let G : ι → 𝓒 U := g
  have hGn : ∀ i, G i ∈ 𝓑 U (fun _ => closedBall (0 : ℂ) R) := by
    intro i
    rw [𝓑_const]
    refine ⟨hg i, fun x hx => ?_⟩
    simpa using hb i x hx
  have hcompact : IsCompact (𝓑 U (fun _ => closedBall (0 : ℂ) R)) :=
    isCompact_𝓑 hU (fun _ _ => isCompact_closedBall _ _)
  obtain ⟨φ, -, hLφ⟩ := hcompact.ultrafilter_le_nhds (Ultrafilter.map G L)
    (by
      apply le_principal_iff.mpr
      change ∀ᶠ i in (L : Filter ι), G i ∈ 𝓑 U (fun _ => closedBall (0 : ℂ) R)
      exact Eventually.of_forall hGn)
  have hGt : Tendsto G (L : Filter ι) (𝓝 φ) := hLφ
  exact ⟨φ, (tendsto_𝓒_iff hU).mp hGt⟩

/-- A compact exhaustion of an open subset of `ℂ`. -/
lemma cl_exhaustion {U : Set ℂ} (hU : IsOpen U) :
    ∃ t : ℕ → Set ℂ, (∀ n, t n ∈ compacts U) ∧ Monotone t ∧
      ∀ s ∈ compacts U, ∃ n, s ⊆ t n := by
  refine ⟨fun n => {x | ‖x‖ ≤ n ∧ ∀ y ∉ U, 1 / ((n : ℝ) + 1) ≤ dist x y}, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · intro x hx
      by_contra hxU
      have h1 := hx.2 x hxU
      rw [dist_self] at h1
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · apply Metric.isCompact_of_isClosed_isBounded
      · dsimp only
        have he : {x : ℂ | ‖x‖ ≤ n ∧ ∀ y ∉ U, 1 / ((n : ℝ) + 1) ≤ dist x y} =
            {x : ℂ | ‖x‖ ≤ n} ∩ ⋂ y ∈ Uᶜ, {x | 1 / ((n : ℝ) + 1) ≤ dist x y} := by
          ext x
          simp
        rw [he]
        apply IsClosed.inter
        · exact isClosed_le continuous_norm continuous_const
        · exact isClosed_biInter fun y _ =>
            isClosed_le continuous_const (continuous_id.dist continuous_const)
      · exact isBounded_iff_forall_norm_le.mpr ⟨n, fun x hx => hx.1⟩
  · intro m n hmn x hx
    refine ⟨hx.1.trans (by exact_mod_cast hmn), fun y hy => le_trans ?_ (hx.2 y hy)⟩
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    gcongr
  · rintro s ⟨hsU, hs⟩
    obtain ⟨δ, hδ, hδs⟩ := hs.exists_thickening_subset_open hU hsU
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hs.isBounded
    obtain ⟨n, hn⟩ := exists_nat_gt (max B (1 / δ))
    refine ⟨n, fun x hx => ⟨(hB x hx).trans ((le_max_left _ _).trans hn.le), fun y hy => ?_⟩⟩
    have hy' : y ∉ thickening δ s := fun h => hy (hδs h)
    rw [mem_thickening_iff] at hy'
    have h1 : δ ≤ dist x y := by
      rw [dist_comm]
      exact not_lt.mp fun h => hy' ⟨x, hx, h⟩
    have h2 : 1 / δ < (n : ℝ) + 1 := by linarith [le_max_right B (1 / δ)]
    have h3 : 1 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at h2
      linarith
    linarith

lemma cl_firstCountable {U : Set ℂ} (hU : IsOpen U) : FirstCountableTopology (𝓒 U) := by
  obtain ⟨t, ht, hmono, hex⟩ := cl_exhaustion hU
  have : IsCountablyGenerated (uniformity (𝓒 U)) :=
    UniformOnFun.isCountablyGenerated_uniformity (compacts U) ht hmono hex
  infer_instance


/-- Shrinking of pullbacks: iterates of `f^10` cannot converge locally uniformly to a constant
in the Julia set off the parabolic cycle. -/
lemma cl_shrink {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {W : Set ℂ} (hW : IsOpen W) {w₀ : ℂ} (hw₀ : w₀ ∈ W)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {a : ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun n => (Tantibar c)^[10 * n]) (fun _ => a) l W)
    (ha : a ∈ frontier (filledJulia c))
    (haC : ∀ j < 5, a ≠ (Tantibar c)^[j] z) : False := by
  obtain ⟨η, hη, hηle⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.finite_positive_common_bound
      (Finset.range 5) (r := fun j => dist a ((Tantibar c)^[j] z))
      (fun j hj => dist_pos.mpr (haC j (Finset.mem_range.mp hj)))
  obtain ⟨δ, hδ, hshr⟩ :=
    Submission.Obl.parabolic_basin_jordan_boundary.offcycle_pullbacks_shrink
      hinj hfix hper hd hd2 ht η hη
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.mp hW w₀ hw₀
  have hr0 : 0 < ρ / 2 := half_pos hρ
  have hBW : closedBall w₀ (ρ / 2) ⊆ W :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hρW
  obtain ⟨M, hM⟩ := hshr (ρ / 2 / 2) (half_pos hr0)
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hW).mp hconv
    (closedBall w₀ (ρ / 2)) hBW (isCompact_closedBall _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  have hev := (hunif δ hδ).and ((tendsto_id.mono_left hl).eventually (eventually_ge_atTop M))
  obtain ⟨n, hn, hnM⟩ := hev.exists
  have hmaps : MapsTo ((Tantibar c)^[2 * (5 * n)]) (closedBall w₀ (ρ / 2)) (closedBall a δ) := by
    intro x hx
    rw [show 2 * (5 * n) = 10 * n by ring, mem_closedBall, dist_comm]
    exact (hn x hx).le
  have hw₁ : w₀ + ((ρ / 2 : ℝ) : ℂ) ∈ closedBall w₀ (ρ / 2) := by
    rw [mem_closedBall, dist_comm, dist_self_add_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0]
  have h := hM (5 * n) (by simp only [id] at hnM; omega) a ha
    (fun j hj => hηle j (Finset.mem_range.mpr hj)) (closedBall w₀ (ρ / 2))
    (convex_closedBall w₀ (ρ / 2)).isPreconnected hmaps w₀ (mem_closedBall_self hr0.le) _ hw₁
  rw [dist_self_add_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at h
  linarith

/-- An attracting limit: if the iterates of a holomorphic self-map of an open set converge
locally uniformly to a constant `a` of the set, then `a` is an attracting fixed point. -/
lemma cl_attracting {G : ℂ → ℂ} (hGd : Differentiable ℂ G) {V : Set ℂ} (hVo : IsOpen V)
    (hmaps : MapsTo G V V) {l : Filter ℕ} [l.NeBot] {a : ℂ} (haV : a ∈ V)
    (hφ : TendstoLocallyUniformlyOn (fun j => G^[j]) (fun _ => a) l V) :
    G a = a ∧ ‖deriv G a‖ < 1 := by
  have hGa : G a = a := by
    have h1 : Tendsto (fun j => G (G^[j] a)) l (𝓝 (G a)) :=
      (hGd.continuous.tendsto a).comp (hφ.tendsto_at haV)
    have h2 : Tendsto (fun j => G^[j] (G a)) l (𝓝 a) := hφ.tendsto_at (hmaps haV)
    have h3 : (fun j => G (G^[j] a)) = (fun j => G^[j] (G a)) := by
      funext j
      rw [← Function.iterate_succ_apply' G j a, Function.iterate_succ_apply]
    rw [h3] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨hGa, ?_⟩
  have hder := (hφ.deriv (Eventually.of_forall fun j => (hGd.iterate j).differentiableOn)
    hVo).tendsto_at haV
  have hpow : ∀ j : ℕ, deriv (G^[j]) a = (deriv G a) ^ j := fun j =>
    (HasDerivAt.iterate a (hGd a).hasDerivAt hGa j).deriv
  simp only [Function.comp_apply, hpow, deriv_const] at hder
  by_contra hge
  have hge' : 1 ≤ ‖deriv G a‖ := not_lt.mp hge
  have hn := hder.norm
  rw [norm_zero] at hn
  obtain ⟨j, hj⟩ := (hn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  rw [norm_pow] at hj
  have : 1 ≤ ‖deriv G a‖ ^ j := one_le_pow₀ hge'
  linarith


/-- From a nonconstant limit `φ` of the iterates of `G` along an ultrafilter, with `φ` mapping
`V` into itself and `φ '' V` open, extract iterates converging locally uniformly to the
identity: the limit `ψ` of `G^[j - n]` along the curried ultrafilter satisfies `ψ ∘ φ = φ`. -/
lemma cl_rotation_seq {G : ℂ → ℂ} (hGd : Differentiable ℂ G) {V : Set ℂ} (hVo : IsOpen V)
    (hVc : IsPreconnected V) (hmaps : MapsTo G V V) {R : ℝ}
    (hbound : ∀ j : ℕ, ∀ x ∈ V, ‖G^[j] x‖ ≤ R)
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop) {φ : ℂ → ℂ}
    (hφ : TendstoLocallyUniformlyOn (fun j => G^[j]) φ L V)
    (himgV : MapsTo φ V V) {u : ℂ} (hu : u ∈ V) (hopen : IsOpen (φ '' V)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ TendstoLocallyUniformlyOn (fun k => G^[σ k]) id atTop V := by
  have hGjd : ∀ j, Differentiable ℂ (G^[j]) := fun j => hGd.iterate j
  have hGjV : ∀ j, MapsTo (G^[j]) V V := fun j => hmaps.iterate j
  let P : Filter (ℕ × ℕ) := (L : Filter ℕ).curry (L : Filter ℕ)
  have hPne : P.NeBot := by
    have hL1 : ∃ᶠ _ in (L : Filter ℕ), True := (frequently_true_iff_neBot _).mpr inferInstance
    have h2 : ∃ᶠ _ in P, True := (frequently_curry_iff _).mpr (hL1.mono fun _ _ => hL1)
    exact (frequently_true_iff_neBot _).mp h2
  let U' : Ultrafilter (ℕ × ℕ) := Ultrafilter.of P
  have hU'P : (U' : Filter (ℕ × ℕ)) ≤ P := Ultrafilter.of_le P
  have hfst : Tendsto Prod.fst (U' : Filter (ℕ × ℕ)) L := fun s hs =>
    hU'P (mem_curry_iff.mpr (Eventually.mono hs fun n hn => Eventually.of_forall fun _ => hn))
  have hsnd : Tendsto Prod.snd (U' : Filter (ℕ × ℕ)) L := fun s hs =>
    hU'P (mem_curry_iff.mpr (Eventually.of_forall fun _ => hs))
  have hLge : ∀ k : ℕ, ∀ᶠ j in (L : Filter ℕ), k ≤ j := fun k => hL (eventually_ge_atTop k)
  have hle : ∀ᶠ nj in (U' : Filter (ℕ × ℕ)), nj.1 ≤ nj.2 :=
    hU'P (mem_curry_iff.mpr (Eventually.of_forall fun n => hLge n))
  have hdiff : Tendsto (fun nj : ℕ × ℕ => nj.2 - nj.1) (U' : Filter (ℕ × ℕ)) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    exact hU'P (mem_curry_iff.mpr (Eventually.of_forall fun n =>
      (hLge (n + M)).mono fun j hj => by
        show M ≤ j - n
        omega))
  obtain ⟨ψ, hψ⟩ := cl_montel hVo (g := fun nj : ℕ × ℕ => G^[nj.2 - nj.1])
    (fun nj => (hGjd _).differentiableOn) (fun nj => hbound _) U'
  have hψd : DifferentiableOn ℂ ψ V :=
    hψ.differentiableOn (Eventually.of_forall fun nj => (hGjd _).differentiableOn) hVo
  have hψφ : ∀ x ∈ V, ψ (φ x) = φ x := by
    intro x hx
    have hφx : φ x ∈ V := himgV hx
    have h1 : Tendsto (fun nj : ℕ × ℕ => G^[nj.2 - nj.1] (G^[nj.1] x)) U' (𝓝 (ψ (φ x))) := by
      refine hψ.tendsto_comp (hψd.continuousOn.continuousWithinAt hφx) hφx ?_
      exact tendsto_nhdsWithin_iff.mpr ⟨(hφ.tendsto_at hx).comp hfst,
        Eventually.of_forall fun nj => hGjV _ hx⟩
    have h2 : Tendsto (fun nj : ℕ × ℕ => G^[nj.2] x) U' (𝓝 (φ x)) :=
      (hφ.tendsto_at hx).comp hsnd
    have h3 : (fun nj : ℕ × ℕ => G^[nj.2 - nj.1] (G^[nj.1] x)) =ᶠ[(U' : Filter (ℕ × ℕ))]
        (fun nj => G^[nj.2] x) := by
      filter_upwards [hle] with nj hnj
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hnj]
    exact tendsto_nhds_unique (h1.congr' h3) h2
  have hψid : EqOn ψ id V := by
    have hψa : AnalyticOnNhd ℂ ψ V := hψd.analyticOnNhd hVo
    have hev : ψ =ᶠ[𝓝 (φ u)] id := by
      filter_upwards [hopen.mem_nhds (mem_image_of_mem φ hu)] with y hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hψφ x hx
    exact hψa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id hVc (himgV hu) hev
  have := cl_firstCountable hVo
  let Gs : ℕ → 𝓒 V := fun m => G^[m]
  let ψ' : 𝓒 V := ψ
  have hclus : MapClusterPt ψ' atTop Gs := by
    have h1 : Tendsto (fun nj : ℕ × ℕ => Gs (nj.2 - nj.1)) U' (𝓝 ψ') :=
      (tendsto_𝓒_iff hVo).mpr hψ
    exact MapClusterPt.of_comp hdiff h1.mapClusterPt
  obtain ⟨σ, hσmono, hσ⟩ := hclus.tendsto_subseq
  refine ⟨σ, hσmono, ?_⟩
  have hσ' := (tendsto_𝓒_iff hVo).mp hσ
  exact hσ'.congr_right hψid

/-- The periodic case: an orbit in a periodic Fatou component cannot accumulate at a point of
`interior K`. -/
lemma cl_periodic {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {q : ℕ} (hq : 0 < q) {v : ℂ} (hv : v ∈ interior (filledJulia c))
    (hmaps : MapsTo ((Tantibar c)^[10 * q]) (fcomp c v) (fcomp c v))
    {u : ℂ} (hu : u ∈ fcomp c v) (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop) {a : ℂ}
    (ha : Tendsto (fun j => ((Tantibar c)^[10 * q])^[j] u) L (𝓝 a))
    (haK : a ∈ interior (filledJulia c)) : False := by
  have hGd : Differentiable ℂ ((Tantibar c)^[10 * q]) := by
    rw [Function.iterate_mul]
    exact (Submission.Obl.parabolic_characteristic_component_properties.differentiable_returnMap
      c).iterate q
  have hVo : IsOpen (fcomp c v) := isOpen_fcomp c v
  have hVc : IsPreconnected (fcomp c v) := isPreconnected_fcomp c v
  have hGjV : ∀ j : ℕ, MapsTo (((Tantibar c)^[10 * q])^[j]) (fcomp c v) (fcomp c v) :=
    fun j => hmaps.iterate j
  have hbound : ∀ j : ℕ, ∀ x ∈ fcomp c v, ‖((Tantibar c)^[10 * q])^[j] x‖ ≤ ‖c‖ + 2 :=
    fun j x hx => Submission.Obl.parabolic_basin_jordan_boundary.norm_le_of_mem_filledJulia
      (fcomp_subset c v (hGjV j hx))
  obtain ⟨φ, hφ⟩ := cl_montel hVo (g := fun j : ℕ => ((Tantibar c)^[10 * q])^[j])
    (fun j => (hGd.iterate j).differentiableOn) hbound L
  have hφu : φ u = a := tendsto_nhds_unique (hφ.tendsto_at hu) ha
  have haV : a ∈ fcomp c v := by
    have hcl : a ∈ closure (fcomp c v) :=
      mem_closure_of_tendsto ha (Eventually.of_forall fun j => hGjV j hu)
    rw [← fcomp_eq_of_mem_closure haK hcl]
    exact mem_fcomp haK
  have hφd : DifferentiableOn ℂ φ (fcomp c v) :=
    hφ.differentiableOn (Eventually.of_forall fun j => (hGd.iterate j).differentiableOn) hVo
  have hφK : ∀ x ∈ fcomp c v, φ x ∈ filledJulia c := fun x hx =>
    (Submission.Obl.parabolic_basin_jordan_boundary.isClosed_filledJulia c).mem_of_tendsto
      (hφ.tendsto_at hx) (Eventually.of_forall fun j => fcomp_subset c v (hGjV j hx))
  rcases (hφd.analyticOnNhd hVo).is_constant_or_isOpen hVc with ⟨b, hb⟩ | hopen
  · have hba : b = a := (hb u hu).symm.trans hφu
    have hconst : TendstoLocallyUniformlyOn (fun j : ℕ => ((Tantibar c)^[10 * q])^[j])
        (fun _ => a) L (fcomp c v) :=
      hφ.congr_right fun x hx => (hb x hx).trans hba
    obtain ⟨hfa, hder⟩ := cl_attracting hGd hVo hmaps haV hconst
    exact no_attracting_periodic_interior hinj hfix hper hd hd2 ht hq haK hfa hder
  · have himgo : IsOpen (φ '' fcomp c v) := hopen _ subset_rfl hVo
    have himgV : MapsTo φ (fcomp c v) (fcomp c v) := by
      have hsubK : φ '' fcomp c v ⊆ interior (filledJulia c) :=
        interior_maximal (by rintro _ ⟨x, hx, rfl⟩; exact hφK x hx) himgo
      have hpre : IsPreconnected (φ '' fcomp c v) := hVc.image φ hφd.continuousOn
      have h1 := hpre.subset_connectedComponentIn (⟨u, hu, hφu⟩ : a ∈ φ '' fcomp c v) hsubK
      have h2 : connectedComponentIn (interior (filledJulia c)) a = fcomp c v :=
        fcomp_eq_of_mem haV
      rw [h2] at h1
      exact mapsTo_iff_image_subset.mpr h1
    obtain ⟨σ, hσmono, hσ⟩ :=
      cl_rotation_seq hGd hVo hVc hmaps hbound L hL hφ himgV hu himgo
    have hid : TendstoLocallyUniformlyOn (fun k => (Tantibar c)^[10 * q * σ k]) id atTop
        (fcomp c v) := by
      have he : ∀ k, (Tantibar c)^[10 * q * σ k] = ((Tantibar c)^[10 * q])^[σ k] :=
        fun k => Function.iterate_mul _ _ _
      simp only [he]
      exact hσ
    exact no_rotation_component hinj hfix hper hd hd2 ht hq hv hmaps hσmono.tendsto_atTop hid


/-- Every limit point, along an ultrafilter, of an orbit of `f^10` in `interior K` is a point of
the parabolic cycle. -/
lemma cl_cluster_mem_cycle {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {w : ℂ} (hw : w ∈ interior (filledJulia c))
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop) {a : ℂ}
    (ha : Tendsto (fun n => (Tantibar c)^[10 * n] w) L (𝓝 a)) :
    ∃ j < 5, a = (Tantibar c)^[j] z := by
  have hFd : ∀ n, Differentiable ℂ ((Tantibar c)^[10 * n]) := fun n => by
    rw [Function.iterate_mul]
    exact (Submission.Obl.parabolic_characteristic_component_properties.differentiable_returnMap
      c).iterate n
  have hKc := Submission.Obl.parabolic_basin_jordan_boundary.isClosed_filledJulia c
  have haK : a ∈ filledJulia c := hKc.mem_of_tendsto ha (Eventually.of_forall fun n =>
    Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_filledJulia (interior_subset hw) _)
  by_cases hai : a ∈ interior (filledJulia c)
  · exfalso
    have hVo := isOpen_fcomp c a
    have haV : a ∈ fcomp c a := mem_fcomp hai
    have hev : ∀ᶠ n in (L : Filter ℕ), (Tantibar c)^[10 * n] w ∈ fcomp c a :=
      ha (hVo.mem_nhds haV)
    have hLgt : ∀ k : ℕ, ∀ᶠ j in (L : Filter ℕ), k < j := fun k => hL (eventually_gt_atTop k)
    have hLge : ∀ k : ℕ, ∀ᶠ j in (L : Filter ℕ), k ≤ j := fun k => hL (eventually_ge_atTop k)
    obtain ⟨n₁, hn₁⟩ := hev.exists
    obtain ⟨n₂, hn₂, hn₁₂⟩ := (hev.and (hLgt n₁)).exists
    have hq : 0 < n₂ - n₁ := by omega
    have hmaps : MapsTo ((Tantibar c)^[10 * (n₂ - n₁)]) (fcomp c a) (fcomp c a) := by
      have hw₁ : (Tantibar c)^[10 * n₁] w ∈ interior (filledJulia c) := iterate_mem_interior hw _
      have h1 := mapsTo_fcomp c hw₁ (10 * (n₂ - n₁))
      have e1 : fcomp c ((Tantibar c)^[10 * n₁] w) = fcomp c a := fcomp_eq_of_mem hn₁
      have e2 : (Tantibar c)^[10 * (n₂ - n₁)] ((Tantibar c)^[10 * n₁] w) =
          (Tantibar c)^[10 * n₂] w := by
        rw [← Function.iterate_add_apply]
        congr 1
        omega
      rw [e1, e2, fcomp_eq_of_mem hn₂] at h1
      exact h1
    obtain ⟨r, -, hLr⟩ : ∃ r ∈ Set.Iio (n₂ - n₁), {n : ℕ | n % (n₂ - n₁) = r} ∈ L := by
      have hmem : (⋃ r ∈ Set.Iio (n₂ - n₁), {n : ℕ | n % (n₂ - n₁) = r}) ∈ L := by
        apply Filter.univ_mem'
        intro n
        simp only [mem_iUnion, mem_Iio, mem_ofPred_eq]
        exact ⟨n % (n₂ - n₁), Nat.mod_lt n hq, rfl⟩
      exact (Ultrafilter.finite_biUnion_mem_iff (Set.finite_Iio _)).mp hmem
    have hLr' : ∀ᶠ n in (L : Filter ℕ), n % (n₂ - n₁) = r := hLr
    obtain ⟨n₃, hn₃V, hn₃r⟩ := (hev.and hLr').exists
    let g : ℕ → ℕ := fun n => (n - n₃) / (n₂ - n₁)
    have hS : ∀ᶠ n in (L : Filter ℕ), (Tantibar c)^[10 * n] w =
        ((Tantibar c)^[10 * (n₂ - n₁)])^[g n] ((Tantibar c)^[10 * n₃] w) := by
      filter_upwards [hLr', hLge n₃] with n hnr hn3
      have hdiv : (n₂ - n₁) ∣ n - n₃ :=
        Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (hnr.trans hn₃r.symm))
      have hk : (n₂ - n₁) * g n = n - n₃ := Nat.mul_div_cancel' hdiv
      have hn : 10 * n = 10 * (n₂ - n₁) * g n + 10 * n₃ := by
        rw [mul_assoc, hk]
        omega
      rw [hn, Function.iterate_add_apply, Function.iterate_mul (Tantibar c) (10 * (n₂ - n₁))]
    have hg : Tendsto g (L : Filter ℕ) atTop :=
      (Nat.tendsto_div_const_atTop hq.ne').comp ((tendsto_sub_atTop_nat n₃).comp hL)
    let L' : Ultrafilter ℕ := L.map g
    have hL' : (L' : Filter ℕ) ≤ atTop := hg
    have ha' : Tendsto (fun j => ((Tantibar c)^[10 * (n₂ - n₁)])^[j]
        ((Tantibar c)^[10 * n₃] w)) L' (𝓝 a) := by
      change Tendsto _ (map g L) _
      rw [tendsto_map'_iff]
      exact ha.congr' hS
    exact cl_periodic hinj hfix hper hd hd2 ht hq hai hmaps hn₃V L' hL' ha' hai
  · by_contra hnot
    have hnot' : ∀ j < 5, a ≠ (Tantibar c)^[j] z := fun j hj h => hnot ⟨j, hj, h⟩
    have hWo := isOpen_fcomp c w
    have hwW := mem_fcomp hw
    obtain ⟨φ, hφ⟩ := cl_montel hWo (g := fun n : ℕ => (Tantibar c)^[10 * n])
      (fun n => (hFd n).differentiableOn)
      (fun n x hx => Submission.Obl.parabolic_basin_jordan_boundary.norm_le_of_mem_filledJulia
        (Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_filledJulia
          (fcomp_subset c w hx) _)) L
    have hφw : φ w = a := tendsto_nhds_unique (hφ.tendsto_at hwW) ha
    have hφd : DifferentiableOn ℂ φ (fcomp c w) :=
      hφ.differentiableOn (Eventually.of_forall fun n => (hFd n).differentiableOn) hWo
    rcases (hφd.analyticOnNhd hWo).is_constant_or_isOpen (isPreconnected_fcomp c w) with
      ⟨b, hb⟩ | hopen
    · have hba : b = a := (hb w hwW).symm.trans hφw
      have hconst : TendstoLocallyUniformlyOn (fun n : ℕ => (Tantibar c)^[10 * n]) (fun _ => a)
          L (fcomp c w) :=
        hφ.congr_right fun x hx => (hb x hx).trans hba
      have hfr : a ∈ frontier (filledJulia c) := by
        rw [hKc.frontier_eq]
        exact ⟨haK, hai⟩
      exact cl_shrink hinj hfix hper hd hd2 ht hWo hwW hL hconst hfr hnot'
    · have himgo : IsOpen (φ '' fcomp c w) := hopen _ subset_rfl hWo
      have hφK : φ '' fcomp c w ⊆ filledJulia c := by
        rintro _ ⟨x, hx, rfl⟩
        exact hKc.mem_of_tendsto (hφ.tendsto_at hx) (Eventually.of_forall fun n =>
          Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_filledJulia
            (fcomp_subset c w hx) _)
      exact hai (interior_maximal hφK himgo ⟨w, hwW, hφw⟩)


/-- Every orbit in `interior K` converges, under `f^10`, to a point of the parabolic cycle. -/
theorem interior_tendsto_cycle {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    {w : ℂ} (hw : w ∈ interior (filledJulia c)) :
    ∃ j : ℕ, j < 5 ∧
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 ((Tantibar c)^[j] z)) := by
  let F : ℂ → ℂ := (Tantibar c)^[10]
  have hFc : Continuous F :=
    (Submission.Obl.parabolic_characteristic_component_properties.continuous_tantibar c).iterate 10
  have hFn : ∀ n, F^[n] = (Tantibar c)^[10 * n] := fun n => (Function.iterate_mul _ 10 n).symm
  let C : Set ℂ := (fun j => (Tantibar c)^[j] z) '' Set.Iio 5
  have hCfin : C.Finite := (Set.finite_Iio 5).image _
  have hCfix : ∀ x ∈ C, F x = x := by
    rintro _ ⟨j, -, rfl⟩
    show (Tantibar c)^[10] ((Tantibar c)^[j] z) = (Tantibar c)^[j] z
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    congr 1
    rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply, hfix, hfix]
  let u : ℕ → ℂ := fun n => (Tantibar c)^[10 * n] w
  have huK : ∀ n, u n ∈ filledJulia c := fun n =>
    Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_filledJulia (interior_subset hw) _
  have hK := Submission.Obl.parabolic_basin_jordan_boundary.isCompact_filledJulia c
  have hclus : ∀ L : Ultrafilter ℕ, (L : Filter ℕ) ≤ atTop → ∀ a, Tendsto u L (𝓝 a) → a ∈ C := by
    intro L hL a ha
    obtain ⟨j, hj, rfl⟩ := cl_cluster_mem_cycle hinj hfix hper hd hd2 ht hw L hL ha
    exact ⟨j, hj, rfl⟩
  have hconf : ∀ ε > 0, ∃ x, ∀ᶠ n in atTop, u n ∈ closedBall x ε := by
    intro ε hε
    obtain ⟨r, hr, hrε, hjump⟩ :=
      Submission.Obl.parabolic_basin_jordan_boundary.finite_fixed_set_no_jumps hCfin hFc hCfix hε
    let O : Set ℂ := ⋃ x ∈ C, ball x r
    have hO : IsOpen O := isOpen_biUnion fun _ _ => isOpen_ball
    have hev : ∀ᶠ n in atTop, u n ∈ O := by
      by_contra hne
      rw [not_eventually] at hne
      have hnb : (atTop ⊓ 𝓟 {n | u n ∉ O}).NeBot := frequently_iff_neBot.mp hne
      let L : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {n | u n ∉ O})
      have hLle : (L : Filter ℕ) ≤ atTop ⊓ 𝓟 {n | u n ∉ O} := Ultrafilter.of_le _
      obtain ⟨x, -, hx⟩ := hK.ultrafilter_le_nhds (L.map u)
        (le_principal_iff.mpr (show u ⁻¹' filledJulia c ∈ (L : Filter ℕ) from
          univ_mem' fun n => huK n))
      have hxt : Tendsto u L (𝓝 x) := hx
      have hxC := hclus L (hLle.trans inf_le_left) x hxt
      have h1 : ∀ᶠ n in (L : Filter ℕ), u n ∈ O :=
        hxt (hO.mem_nhds (mem_biUnion hxC (mem_ball_self hr)))
      have h2 : ∀ᶠ n in (L : Filter ℕ), u n ∉ O :=
        (hLle.trans inf_le_right) (mem_principal_self _)
      obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
      exact hn2 hn1
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hstep : ∀ n, F^[n] (u N) = u (n + N) := by
      intro n
      simp only [u]
      rw [hFn, ← Function.iterate_add_apply]
      congr 1
      ring
    obtain ⟨x, -, hx⟩ := hjump (u N) (fun n => by
      have h1 := hN (n + N) (by omega)
      obtain ⟨y, hyC, hy⟩ := mem_iUnion₂.mp h1
      exact ⟨y, hyC, by rw [hstep]; exact ball_subset_closedBall hy⟩)
    refine ⟨x, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
    have h1 := hx (n - N)
    rw [hstep, Nat.sub_add_cancel hn] at h1
    exact closedBall_subset_closedBall hrε h1
  obtain ⟨y, -, hy⟩ := hK.exists_clusterPt (f := map u atTop)
    (le_principal_iff.mpr (show u ⁻¹' filledJulia c ∈ (atTop : Filter ℕ) from
      univ_mem' fun n => huK n))
  have hy' : MapClusterPt y atTop u := hy
  have hyC : y ∈ C := by
    obtain ⟨L, hL, hLy⟩ := mapClusterPt_iff_ultrafilter.mp hy'
    exact hclus L hL y hLy
  have huniq : ∀ x ∈ filledJulia c, MapClusterPt x atTop u → x = y := by
    intro x _ hx
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨x₀, hx₀⟩ := hconf (ε / 2) (half_pos hε)
    have h1 : x ∈ closedBall x₀ (ε / 2) := isClosed_closedBall.mem_of_mapClusterPt hx hx₀
    have h2 : y ∈ closedBall x₀ (ε / 2) := isClosed_closedBall.mem_of_mapClusterPt hy' hx₀
    rw [mem_closedBall] at h1 h2
    calc dist x y ≤ dist x x₀ + dist y x₀ := dist_triangle_right _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := by ring
  have hlim : Tendsto u atTop (𝓝 y) :=
    hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall huK) huniq
  obtain ⟨j, hj, rfl⟩ := hyC
  exact ⟨j, hj, hlim⟩

end Submission.Obl.equator_fatou_free_points_accumulate
