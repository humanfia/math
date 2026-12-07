import Mathlib

/-!
# Real-variable calculus for `curvature_lower_decay`

* `hasDerivAt_deriv_slice`: mixed partial derivatives of a `C³` function of `(s, r)` commute, in
  the form needed to differentiate chart-line second derivatives in time.
* `min_principle`: the first-touching minimum principle on `[0,T) × X`, `X` compact.
* `tendsto_deriv_slice_zero`: `r`-derivatives of a `C²` function on `[0,T) × (-ρ,ρ)` are
  continuous up to `s = 0`.
-/

open Set Filter Topology

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

/-- Derivative of a function of two variables along the second coordinate line. -/
private lemma hasDerivAt_snd_line {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun r : ℝ => f (p.1, r)) (fderiv ℝ f p ((0 : ℝ), (1 : ℝ))) p.2 := by
  have hline : HasDerivAt (fun r : ℝ => (p.1, r)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact hf.hasFDerivAt.comp_hasDerivAt (x := p.2) (f := fun r : ℝ => (p.1, r)) hline

/-- Derivative of a function of two variables along the first coordinate line. -/
private lemma hasDerivAt_fst_line {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s : ℝ => f (s, p.2)) (fderiv ℝ f p ((1 : ℝ), (0 : ℝ))) p.1 := by
  have hline : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact hf.hasFDerivAt.comp_hasDerivAt (x := p.1) (f := fun s : ℝ => (s, p.2)) hline

/-- Symmetry of mixed directional derivatives of a `C²` function on an open set. -/
private lemma fderiv_fderiv_apply_comm {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {p : ℝ × ℝ} (hp : p ∈ U) (v w : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ f q v) p w = fderiv ℝ (fun q => fderiv ℝ f q w) p v := by
  have hfp : ContDiffAt ℝ 2 f p := hf.contDiffAt (hU.mem_nhds hp)
  have hsymm := hfp.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hfp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hd (differentiableAt_const v), fderiv_clm_apply hd (differentiableAt_const w)]
  simpa using hsymm.eq w v

/-- Mixed partial derivatives commute: for `G` of class `C³` on an open box, the time derivatives
of the first and second `r`-derivatives at `r = 0` are the corresponding `r`-derivatives of the
time derivative. -/
theorem hasDerivAt_deriv_slice {G : ℝ → ℝ → ℝ} {a b ρ : ℝ} (hρ : 0 < ρ)
    (hG : ContDiffOn ℝ 3 (Function.uncurry G) (Ioo a b ×ˢ Ioo (-ρ) ρ)) {t : ℝ}
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => deriv (G s) 0) (deriv (fun r => deriv (fun s => G s r) t) 0) t ∧
    HasDerivAt (fun s => deriv (deriv (G s)) 0)
      (deriv (deriv (fun r => deriv (fun s => G s r) t)) 0) t := by
  set B := Ioo a b ×ˢ Ioo (-ρ) ρ with hB_def
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  set F := Function.uncurry G with hF_def
  set e₁ : ℝ × ℝ := ((1 : ℝ), (0 : ℝ)) with he₁
  set e₂ : ℝ × ℝ := ((0 : ℝ), (1 : ℝ)) with he₂
  -- the partial derivatives `∂ₛG`, `∂ᵣG`, `∂ᵣ∂ₛG`, `∂ₛ∂ᵣG`, `∂ᵣ²G` as functions on the box
  set D₁ : ℝ × ℝ → ℝ := fun q => fderiv ℝ F q e₁ with hD₁_def
  set D₂ : ℝ × ℝ → ℝ := fun q => fderiv ℝ F q e₂ with hD₂_def
  set D₁₂ : ℝ × ℝ → ℝ := fun q => fderiv ℝ D₁ q e₂ with hD₁₂_def
  set D₂₁ : ℝ × ℝ → ℝ := fun q => fderiv ℝ D₂ q e₁ with hD₂₁_def
  set D₂₂ : ℝ × ℝ → ℝ := fun q => fderiv ℝ D₂ q e₂ with hD₂₂_def
  -- regularity
  have hF2 : ContDiffOn ℝ 2 (fderiv ℝ F) B := hG.fderiv_of_isOpen hB (by norm_num)
  have hD₁ : ContDiffOn ℝ 2 D₁ B := hF2.clm_apply contDiffOn_const
  have hD₂ : ContDiffOn ℝ 2 D₂ B := hF2.clm_apply contDiffOn_const
  have hD₁₂ : ContDiffOn ℝ 1 D₁₂ B :=
    (hD₁.fderiv_of_isOpen hB (by norm_num)).clm_apply contDiffOn_const
  have hD₂₂ : ContDiffOn ℝ 1 D₂₂ B :=
    (hD₂.fderiv_of_isOpen hB (by norm_num)).clm_apply contDiffOn_const
  have hdiff : ∀ {f : ℝ × ℝ → ℝ} {n : WithTop ℕ∞}, ContDiffOn ℝ n f B → n ≠ 0 →
      ∀ q ∈ B, DifferentiableAt ℝ f q := fun hf hn q hq =>
    (hf.differentiableOn hn q hq).differentiableAt (hB.mem_nhds hq)
  have ht0 : ((t, (0 : ℝ)) : ℝ × ℝ) ∈ B := ⟨ht, ⟨by linarith, hρ⟩⟩
  -- slices of `G` and of `∂ᵣG`
  have hGr : ∀ q ∈ B, HasDerivAt (G q.1) (D₂ q) q.2 := fun q hq =>
    hasDerivAt_snd_line (hdiff hG (by norm_num) q hq)
  have hGs : ∀ q ∈ B, HasDerivAt (fun s => G s q.2) (D₁ q) q.1 := fun q hq =>
    hasDerivAt_fst_line (hdiff hG (by norm_num) q hq)
  have hGrr : ∀ q ∈ B, HasDerivAt (deriv (G q.1)) (D₂₂ q) q.2 := by
    intro q hq
    have hev : deriv (G q.1) =ᶠ[𝓝 q.2] fun r => D₂ (q.1, r) := by
      filter_upwards [Ioo_mem_nhds hq.2.1 hq.2.2] with r hr
      exact (hGr (q.1, r) ⟨hq.1, hr⟩).deriv
    exact (hasDerivAt_snd_line (hdiff hD₂ (by norm_num) q hq)).congr_of_eventuallyEq hev
  -- the slice `r ↦ ∂ₛG(t,r)` and its derivative
  have hevs : ∀ r₀ ∈ Ioo (-ρ) ρ,
      (fun r => deriv (fun s => G s r) t) =ᶠ[𝓝 r₀] fun r => D₁ (t, r) := by
    intro r₀ hr₀
    filter_upwards [Ioo_mem_nhds hr₀.1 hr₀.2] with r hr
    exact (hGs (t, r) ⟨ht, hr⟩).deriv
  have h0ρ : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  have hevs' : deriv (fun r => deriv (fun s => G s r) t) =ᶠ[𝓝 (0 : ℝ)]
      fun r => D₁₂ (t, r) := by
    filter_upwards [Ioo_mem_nhds h0ρ.1 h0ρ.2] with r hr
    rw [(hevs r hr).deriv_eq]
    exact (hasDerivAt_snd_line (hdiff hD₁ (by norm_num) (t, r) ⟨ht, hr⟩)).deriv
  -- symmetry of the second derivatives of `G`
  have hsym₁ : ∀ q ∈ B, D₁₂ q = D₂₁ q := fun q hq =>
    fderiv_fderiv_apply_comm hB (hG.of_le (by norm_num)) hq e₁ e₂
  -- first statement
  have h1 : HasDerivAt (fun s => deriv (G s) 0) (D₂₁ (t, 0)) t := by
    have hev : (fun s => deriv (G s) 0) =ᶠ[𝓝 t] fun s => D₂ (s, 0) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (hGr (s, 0) ⟨hs, h0ρ⟩).deriv
    exact (hasDerivAt_fst_line (hdiff hD₂ (by norm_num) (t, 0) ht0)).congr_of_eventuallyEq hev
  have h1' : deriv (fun r => deriv (fun s => G s r) t) 0 = D₂₁ (t, 0) := by
    have hA : HasDerivAt (fun r => D₁ (t, r)) (D₁₂ (t, 0)) 0 :=
      hasDerivAt_snd_line (hdiff hD₁ (by norm_num) (t, 0) ht0)
    rw [(hevs 0 h0ρ).deriv_eq, hA.deriv]
    exact hsym₁ (t, 0) ht0
  -- second statement: symmetry of the second derivatives of `∂ᵣG`
  have h2 : HasDerivAt (fun s => deriv (deriv (G s)) 0) (fderiv ℝ D₂₂ (t, 0) e₁) t := by
    have hev : (fun s => deriv (deriv (G s)) 0) =ᶠ[𝓝 t] fun s => D₂₂ (s, 0) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (hGrr (s, 0) ⟨hs, h0ρ⟩).deriv
    exact (hasDerivAt_fst_line (hdiff hD₂₂ (by norm_num) (t, 0) ht0)).congr_of_eventuallyEq hev
  have h2' : deriv (deriv (fun r => deriv (fun s => G s r) t)) 0 = fderiv ℝ D₂₂ (t, 0) e₁ := by
    have hA : HasDerivAt (fun r => D₁₂ (t, r)) (fderiv ℝ D₁₂ (t, 0) e₂) 0 :=
      hasDerivAt_snd_line (hdiff hD₁₂ (by norm_num) (t, 0) ht0)
    have hD : D₁₂ =ᶠ[𝓝 ((t, (0 : ℝ)) : ℝ × ℝ)] D₂₁ := by
      filter_upwards [hB.mem_nhds ht0] with q hq
      exact hsym₁ q hq
    rw [hevs'.deriv_eq, hA.deriv, hD.fderiv_eq]
    exact fderiv_fderiv_apply_comm hB hD₂ ht0 e₁ e₂
  refine ⟨?_, ?_⟩
  · rw [h1']
    exact h1
  · rw [h2']
    exact h2


/-- A minimum principle: if `Φ` is continuous on `[0,T) × X` with `X` compact, `Φ(0,·) ≥ c`, and
at every `t ∈ (0,T)` and every spatial minimum point `x` of `Φ(t,·)` the time derivative of
`s ↦ Φ(s,x)` exists and is nonnegative, then `Φ ≥ c` on `[0,T) × X`. -/
theorem min_principle {X : Type*} [TopologicalSpace X] [CompactSpace X] {T c : ℝ}
    {Φ : ℝ → X → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × X => Φ p.1 p.2) (Ico 0 T ×ˢ univ))
    (h0 : ∀ x, c ≤ Φ 0 x)
    (hderiv : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, Φ t x ≤ Φ t y) →
      ∃ d, 0 ≤ d ∧ HasDerivAt (fun s => Φ s x) d t) :
    ∀ t ∈ Ico 0 T, ∀ x, c ≤ Φ t x := by
  -- First the version with the barrier `ε t` (first-touching argument).
  have key : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Ico 0 T, ∀ x, c ≤ Φ t x + ε * t := by
    intro ε hε t₁ ht₁ x₁
    by_contra hcon
    have hlt : Φ t₁ x₁ + ε * t₁ < c := not_le.mp hcon
    set c' := Φ t₁ x₁ + ε * t₁ with hc'
    set Ψ : ℝ × X → ℝ := fun p => Φ p.1 p.2 + ε * p.1 with hΨ
    have hΨcont : ContinuousOn Ψ (Ico 0 T ×ˢ univ) :=
      hcont.add (continuousOn_const.mul continuous_fst.continuousOn)
    -- the compact set of points of `[0,t₁] × X` where `Ψ ≤ c'`
    set K := (Icc 0 t₁ ×ˢ (univ : Set X)) ∩ Ψ ⁻¹' (Iic c') with hK
    have hsub : Icc 0 t₁ ×ˢ (univ : Set X) ⊆ Ico 0 T ×ˢ univ :=
      prod_mono (Icc_subset_Ico_right ht₁.2) subset_rfl
    have hKclosed : IsClosed K :=
      (hΨcont.mono hsub).preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ)
        isClosed_Iic
    have hKcpt : IsCompact K :=
      (isCompact_Icc.prod isCompact_univ).of_isClosed_subset hKclosed inter_subset_left
    have hKne : K.Nonempty :=
      ⟨(t₁, x₁), ⟨⟨⟨ht₁.1, le_rfl⟩, mem_univ _⟩, mem_preimage.mpr (mem_Iic.mpr le_rfl)⟩⟩
    -- the first touching time `ts`, attained at `xs`
    obtain ⟨⟨ts, xs⟩, hpK, hmin⟩ := hKcpt.exists_isMinOn hKne continuous_fst.continuousOn
    obtain ⟨⟨⟨hts0, hts1⟩, -⟩, hΨs⟩ := hpK
    have hts0' : 0 ≤ ts := hts0
    have hts1' : ts ≤ t₁ := hts1
    have hΨs' : Φ ts xs + ε * ts ≤ c' := hΨs
    have htsT : ts < T := lt_of_le_of_lt hts1' ht₁.2
    have hts_pos : 0 < ts := by
      rcases hts0'.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h] at hΨs'
        have := h0 xs
        linarith
    -- below `ts`, `Ψ` stays above `c'`
    have hbelow : ∀ s ∈ Ico 0 ts, ∀ y, c' < Φ s y + ε * s := by
      intro s hs y
      by_contra hle
      have hle' : Φ s y + ε * s ≤ c' := not_lt.mp hle
      have hmem : (s, y) ∈ K :=
        ⟨⟨⟨hs.1, by linarith [hs.2]⟩, mem_univ _⟩, mem_preimage.mpr (mem_Iic.mpr hle')⟩
      have h1 : ts ≤ s := hmin hmem
      linarith [hs.2]
    -- at `ts`, `Ψ` is still `≥ c'` (continuity from the left)
    have hat : ∀ y, c' ≤ Φ ts y + ε * ts := by
      intro y
      have hmaps : MapsTo (fun s : ℝ => (s, y)) (Ico 0 T) (Ico 0 T ×ˢ univ) :=
        fun s hs => ⟨hs, mem_univ _⟩
      have hcy : ContinuousOn (fun s => Φ s y + ε * s) (Ico 0 T) :=
        hΨcont.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
      have hcy' : ContinuousWithinAt (fun s => Φ s y + ε * s) (Ico 0 ts) ts :=
        (hcy ts ⟨hts0', htsT⟩).mono (Ico_subset_Ico_right htsT.le)
      have hcl : ts ∈ closure (Ico 0 ts) := by
        rw [closure_Ico hts_pos.ne]
        exact ⟨hts0', le_rfl⟩
      exact ContinuousWithinAt.closure_le (f := fun _ => c') (g := fun s => Φ s y + ε * s)
        (x := ts) hcl continuousWithinAt_const hcy' (fun s hs => (hbelow s hs y).le)
    -- so `xs` is a spatial minimum point of `Φ(ts,·)`
    have hxsmin : ∀ y, Φ ts xs ≤ Φ ts y := by
      intro y
      have := hat y
      linarith
    obtain ⟨d, hd, hdd⟩ := hderiv ts ⟨hts_pos, htsT⟩ xs hxsmin
    have hg : HasDerivAt (fun s => Φ s xs + ε * s) (d + ε) ts := by
      have := hdd.fun_add ((hasDerivAt_id' ts).const_mul ε)
      rwa [mul_one] at this
    -- the derivative `d + ε > 0` makes `Ψ(s,xs) < Ψ(ts,xs)` just before `ts`: contradiction
    have hslope := hasDerivAt_iff_tendsto_slope.mp hg
    have hev : ∀ᶠ s in 𝓝[<] ts, 0 < slope (fun s => Φ s xs + ε * s) ts s :=
      (hslope.eventually (lt_mem_nhds (by linarith))).filter_mono
        (nhdsWithin_mono _ (fun s hs => ne_of_lt hs))
    have hev2 : ∀ᶠ s in 𝓝[<] ts, s ∈ Ico 0 ts := Ico_mem_nhdsLT hts_pos
    obtain ⟨s, hs1, hs2⟩ := (hev.and hev2).exists
    rw [slope_def_field] at hs1
    have h3 := hbelow s hs2 xs
    have h4 : s - ts < 0 := by linarith [hs2.2]
    have h5 : (Φ s xs + ε * s) - (Φ ts xs + ε * ts) < 0 := by
      by_contra hh
      have := div_nonpos_of_nonneg_of_nonpos (not_lt.mp hh) h4.le
      linarith
    linarith
  -- let `ε → 0`
  intro t ht x
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  rcases ht.1.lt_or_eq with htpos | ht0
  · have := key (δ / t) (div_pos hδ htpos) t ht x
    rwa [div_mul_cancel₀ δ htpos.ne'] at this
  · rw [← ht0]
    linarith [h0 x]

/-- Continuity up to `s = 0` of the slices `s ↦ ∂ᵣG(s,0)` and `s ↦ ∂ᵣ²G(s,0)` of a `C²`
function on `[0,T) × (-ρ,ρ)`. -/
theorem tendsto_deriv_slice_zero {G : ℝ → ℝ → ℝ} {T ρ : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (hG : ContDiffOn ℝ 2 (Function.uncurry G) (Ico 0 T ×ˢ Ioo (-ρ) ρ)) :
    Tendsto (fun s => deriv (G s) 0) (𝓝[>] 0) (𝓝 (deriv (G 0) 0)) ∧
    Tendsto (fun s => deriv (deriv (G s)) 0) (𝓝[>] 0) (𝓝 (deriv (deriv (G 0)) 0)) := by
  set S := Ico 0 T ×ˢ Ioo (-ρ) ρ with hS_def
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T).prod isOpen_Ioo.uniqueDiffOn
  set F := Function.uncurry G with hF_def
  set e : ℝ × ℝ := (0, 1) with he
  -- `D1 p = ∂ᵣG(p)` and `D2 p = ∂ᵣ²G(p)`, as within-derivatives on `S`
  set D1 : ℝ × ℝ → ℝ := fun p => fderivWithin ℝ F S p e with hD1_def
  have hD1 : ContDiffOn ℝ 1 D1 S :=
    (hG.fderivWithin hS (by norm_num)).clm_apply contDiffOn_const
  set D2 : ℝ × ℝ → ℝ := fun p => fderivWithin ℝ D1 S p e with hD2_def
  have hD2c : ContinuousOn D2 S :=
    (hD1.continuousOn_fderivWithin hS le_rfl).clm_apply continuousOn_const
  have hline : ∀ p : ℝ × ℝ, HasDerivAt (fun r : ℝ => (p.1, r)) e p.2 := fun p =>
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hmaps : ∀ p ∈ S, MapsTo (fun r : ℝ => (p.1, r)) (Ioo (-ρ) ρ) S :=
    fun p hp r hr => ⟨hp.1, hr⟩
  -- first derivative along the slice (a genuine derivative: `Ioo (-ρ) ρ` is a neighbourhood)
  have hGd : ∀ p ∈ S, HasDerivAt (G p.1) (D1 p) p.2 := by
    intro p hp
    have h1 : HasFDerivWithinAt F (fderivWithin ℝ F S p) S p :=
      ((hG.differentiableOn (by norm_num)) p hp).hasFDerivWithinAt
    have h2 := h1.comp_hasDerivWithinAt (x := p.2) (f := fun r : ℝ => (p.1, r))
      (hline p).hasDerivWithinAt (hmaps p hp)
    exact h2.hasDerivAt (Ioo_mem_nhds hp.2.1 hp.2.2)
  -- second derivative along the slice
  have hDd : ∀ p ∈ S, HasDerivAt (fun r => D1 (p.1, r)) (D2 p) p.2 := by
    intro p hp
    have h1 : HasFDerivWithinAt D1 (fderivWithin ℝ D1 S p) S p :=
      ((hD1.differentiableOn (by norm_num)) p hp).hasFDerivWithinAt
    have h2 := h1.comp_hasDerivWithinAt (x := p.2) (f := fun r : ℝ => (p.1, r))
      (hline p).hasDerivWithinAt (hmaps p hp)
    exact h2.hasDerivAt (Ioo_mem_nhds hp.2.1 hp.2.2)
  have hEq1 : ∀ p ∈ S, deriv (G p.1) p.2 = D1 p := fun p hp => (hGd p hp).deriv
  have hev : ∀ p ∈ S, deriv (G p.1) =ᶠ[𝓝 p.2] fun r => D1 (p.1, r) := by
    intro p hp
    filter_upwards [Ioo_mem_nhds hp.2.1 hp.2.2] with r hr
    exact hEq1 (p.1, r) ⟨hp.1, hr⟩
  have hEq2 : ∀ p ∈ S, deriv (deriv (G p.1)) p.2 = D2 p := fun p hp =>
    ((hDd p hp).congr_of_eventuallyEq (hev p hp)).deriv
  -- restriction to the slice `r = 0`, approached from `s > 0`
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ S := ⟨⟨le_rfl, hT⟩, ⟨by linarith, hρ⟩⟩
  have hmaps0 : MapsTo (fun s : ℝ => (s, (0 : ℝ))) (Ico 0 T) S :=
    fun s hs => ⟨hs, ⟨by linarith, hρ⟩⟩
  have hcont0 : ContinuousOn (fun s : ℝ => (s, (0 : ℝ))) (Ico 0 T) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hIco : Ico 0 T ∈ 𝓝[>] (0 : ℝ) := mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Ico_self
  have h0T : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  constructor
  · have hc : ContinuousWithinAt (fun s => D1 (s, 0)) (Ioi 0) 0 :=
      ((hD1.continuousOn.comp hcont0 hmaps0) 0 h0T).mono_of_mem_nhdsWithin hIco
    have h1 : deriv (G 0) 0 = D1 (0, 0) := hEq1 (0, 0) h00
    rw [h1]
    refine hc.tendsto.congr' ?_
    filter_upwards [hIco] with s hs
    exact (hEq1 (s, 0) (hmaps0 hs)).symm
  · have hc : ContinuousWithinAt (fun s => D2 (s, 0)) (Ioi 0) 0 :=
      ((hD2c.comp hcont0 hmaps0) 0 h0T).mono_of_mem_nhdsWithin hIco
    have h1 : deriv (deriv (G 0)) 0 = D2 (0, 0) := hEq2 (0, 0) h00
    rw [h1]
    refine hc.tendsto.congr' ?_
    filter_upwards [hIco] with s hs
    exact (hEq2 (s, 0) (hmaps0 hs)).symm

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
