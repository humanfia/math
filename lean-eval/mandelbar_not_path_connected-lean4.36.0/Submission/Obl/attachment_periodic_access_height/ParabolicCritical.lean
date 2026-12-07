import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.attachment_periodic_access_height.Vitali

-- v4.36 port: noncomputable section
noncomputable section


/-!
# A critical point in a parabolic basin (Fatou's theorem)

Let `p` be a complex polynomial and `z` a point whose basin `B = {w | p^n w → z}` is bounded.
Suppose an open set `V ⊆ B` contains the image of a right half-plane under an injective
holomorphic map `χ` with `p ∘ χ = χ ∘ (· + 1)` (an inverse Fatou coordinate). Then the component
`U` of the interior of `B` containing the image of `χ` contains a critical point of `p`
(`exists_critical_point_in_basin`).

Proof: otherwise `p : U → U` is a closed local homeomorphism with finite fibres, i.e. a covering
map. Lifting `ξ ↦ χ(ξ + n)` successively through it extends `χ` to an entire map with values in
the bounded set `U`; by Liouville's theorem it is constant, contradicting injectivity.

If moreover `p z = z` and `p'(z) = 1`, the point `z` is not in the interior of `B`
(`not_mem_interior_basinOf`, by Vitali's theorem: the derivatives of the iterates at `z` would
tend to `0`).
-/

open Complex Filter Topology Set Function Metric Polynomial

namespace Submission.Obl.attachment_periodic_access_height

/-- The basin of attraction of `z` for the map `g`. -/
def basinOf (g : ℂ → ℂ) (z : ℂ) : Set ℂ := {w | Tendsto (fun n : ℕ => g^[n] w) atTop (𝓝 z)}

lemma apply_mem_basinOf_iff {g : ℂ → ℂ} {z w : ℂ} : g w ∈ basinOf g z ↔ w ∈ basinOf g z := by
  have h : (fun n : ℕ => g^[n] (g w)) = fun n : ℕ => g^[n + 1] w := by
    funext n
    rw [Function.iterate_succ_apply]
  show Tendsto (fun n : ℕ => g^[n] (g w)) atTop (𝓝 z) ↔ Tendsto (fun n : ℕ => g^[n] w) atTop (𝓝 z)
  rw [h]
  exact tendsto_add_atTop_iff_nat (f := fun n : ℕ => g^[n] w) 1

lemma iterate_mem_basinOf {g : ℂ → ℂ} {z w : ℂ} (hw : w ∈ basinOf g z) (n : ℕ) :
    g^[n] w ∈ basinOf g z := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact apply_mem_basinOf_iff.mpr ih

lemma preimage_interior_basinOf_subset {g : ℂ → ℂ} (hg : Continuous g) (z : ℂ) :
    g ⁻¹' interior (basinOf g z) ⊆ interior (basinOf g z) :=
  interior_maximal (fun _ hw => apply_mem_basinOf_iff.mp (interior_subset hw))
    (isOpen_interior.preimage hg)

lemma image_interior_basinOf_subset {g : ℂ → ℂ} (hg : IsOpenMap g) (z : ℂ) :
    g '' interior (basinOf g z) ⊆ interior (basinOf g z) := by
  refine interior_maximal ?_ (hg _ isOpen_interior)
  rintro _ ⟨w, hw, rfl⟩
  exact apply_mem_basinOf_iff.mpr (interior_subset hw)

/-! ### The fixed point is not interior to its basin -/

/-- A fixed point with multiplier `1` is not an interior point of its (bounded) basin. -/
theorem not_mem_interior_basinOf {g : ℂ → ℂ} (hg : Differentiable ℂ g) {z : ℂ} (hz : g z = z)
    (hd : deriv g z = 1) {M : ℝ} (hB : ∀ w ∈ basinOf g z, ‖w‖ ≤ M) :
    z ∉ interior (basinOf g z) := by
  intro hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hint
  have hzB : z ∈ basinOf g z := interior_subset hint
  have hM : ‖z‖ ≤ M := hB z hzB
  set K : ℝ := M + ‖z‖ + 1 with hK
  have hKpos : 0 < K := by have := norm_nonneg z; linarith
  set Fn : ℕ → ℂ → ℂ := fun n w => (g^[n] w - z) / K with hFn
  have hdiff : ∀ n, Differentiable ℂ (Fn n) := fun n =>
    ((hg.iterate n).sub_const z).div_const _
  have hmaps : ∀ n, MapsTo (Fn n) (ball z r) (closedBall 0 1) := by
    intro n w hw
    have hwB : g^[n] w ∈ basinOf g z :=
      iterate_mem_basinOf (interior_subset (hball hw)) n
    have h1 : ‖g^[n] w‖ ≤ M := hB _ hwB
    rw [mem_closedBall, dist_zero_right, hFn, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hKpos.le, div_le_one hKpos]
    calc ‖g^[n] w - z‖ ≤ ‖g^[n] w‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ K := by linarith
  have hconv : ∀ w ∈ ball z r, Tendsto (fun n => Fn n w) atTop (𝓝 ((fun _ : ℂ => (0 : ℂ)) w)) := by
    intro w hw
    have h1 : Tendsto (fun n : ℕ => g^[n] w) atTop (𝓝 z) := interior_subset (hball hw)
    have h2 := (h1.sub_const z).div_const (K : ℂ)
    simpa [hFn] using h2
  have hloc : TendstoLocallyUniformlyOn Fn (fun _ => (0 : ℂ)) atTop (ball z r) :=
    tendstoLocallyUniformlyOn_of_bounded isOpen_ball (convex_ball z r).isPreconnected
      (mem_ball_self hr) (differentiableOn_const 0)
      (Eventually.of_forall fun n => ⟨(hdiff n).differentiableOn, hmaps n⟩)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) hconv)
  have hder := (hloc.deriv (Eventually.of_forall fun n => (hdiff n).differentiableOn)
    isOpen_ball).tendsto_at (mem_ball_self hr)
  have hval : ∀ n, (deriv ∘ Fn) n z = 1 / K := by
    intro n
    have h1 : HasDerivAt (g^[n]) (1 ^ n) z := by
      have := (hg z).hasDerivAt
      rw [hd] at this
      exact HasDerivAt.iterate z this hz n
    have h2 : HasDerivAt (Fn n) (1 ^ n / K) z := (h1.sub_const z).div_const _
    simp only [Function.comp_apply]
    rw [h2.deriv, one_pow]
  simp only [hval, deriv_const] at hder
  have := tendsto_nhds_unique tendsto_const_nhds hder
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hKpos.ne'
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · exact one_ne_zero h
  · exact hK0 h

/-! ### Uniqueness of lifts through a locally injective map -/

/-- Two continuous lifts through a locally injective map that agree at one point of a
preconnected set agree on it. -/
theorem eqOn_of_comp_eq {q : ℂ → ℂ} {U s : Set ℂ} (hinj : ∀ x ∈ U, ∃ V ∈ 𝓝 x, InjOn q V)
    (hs : IsPreconnected s) {φ₁ φ₂ : ℂ → ℂ} (h₁ : ContinuousOn φ₁ s) (h₂ : ContinuousOn φ₂ s)
    (h₁U : MapsTo φ₁ s U) (he : ∀ ξ ∈ s, q (φ₁ ξ) = q (φ₂ ξ)) {a : ℂ} (ha : a ∈ s)
    (ha' : φ₁ a = φ₂ a) : EqOn φ₁ φ₂ s := by
  set u : Set ℂ := {ξ | ∃ W : Set ℂ, IsOpen W ∧ ξ ∈ W ∧ ∀ ξ' ∈ W ∩ s, φ₁ ξ' = φ₂ ξ'} with hu
  set v : Set ℂ := {ξ | ∃ W : Set ℂ, IsOpen W ∧ ξ ∈ W ∧ ∀ ξ' ∈ W ∩ s, φ₁ ξ' ≠ φ₂ ξ'} with hv
  have huo : IsOpen u := by
    rw [isOpen_iff_forall_mem_open]
    rintro ξ ⟨W, hW, hξW, hWs⟩
    exact ⟨W, fun ξ' hξ' => ⟨W, hW, hξ', hWs⟩, hW, hξW⟩
  have hvo : IsOpen v := by
    rw [isOpen_iff_forall_mem_open]
    rintro ξ ⟨W, hW, hξW, hWs⟩
    exact ⟨W, fun ξ' hξ' => ⟨W, hW, hξ', hWs⟩, hW, hξW⟩
  have hagree : ∀ ξ ∈ s, φ₁ ξ = φ₂ ξ → ξ ∈ u := by
    intro ξ hξ heq
    obtain ⟨V, hV, hVinj⟩ := hinj (φ₁ ξ) (h₁U hξ)
    have hV2 : V ∈ 𝓝 (φ₂ ξ) := heq ▸ hV
    have hev : ∀ᶠ ξ' in 𝓝[s] ξ, φ₁ ξ' ∈ V ∧ φ₂ ξ' ∈ V :=
      ((h₁ ξ hξ).eventually_mem hV).and ((h₂ ξ hξ).eventually_mem hV2)
    obtain ⟨W, hW, hξW, hWs⟩ := mem_nhdsWithin.mp hev
    exact ⟨W, hW, hξW, fun ξ' hξ' => hVinj (hWs hξ').1 (hWs hξ').2 (he ξ' hξ'.2)⟩
  have hdisagree : ∀ ξ ∈ s, φ₁ ξ ≠ φ₂ ξ → ξ ∈ v := by
    intro ξ hξ hne
    have hev : ∀ᶠ ξ' in 𝓝[s] ξ, φ₁ ξ' - φ₂ ξ' ≠ 0 :=
      ((h₁ ξ hξ).sub (h₂ ξ hξ)).eventually_ne (sub_ne_zero.mpr hne)
    obtain ⟨W, hW, hξW, hWs⟩ := mem_nhdsWithin.mp hev
    exact ⟨W, hW, hξW, fun ξ' hξ' => sub_ne_zero.mp (hWs hξ')⟩
  intro ξ hξ
  by_contra hne
  have hsuv : s ⊆ u ∪ v := by
    intro x hx
    by_cases h : φ₁ x = φ₂ x
    · exact Or.inl (hagree x hx h)
    · exact Or.inr (hdisagree x hx h)
  obtain ⟨x, hxs, ⟨W₁, _, hxW₁, hW₁⟩, ⟨W₂, _, hxW₂, hW₂⟩⟩ :=
    hs u v huo hvo hsuv ⟨a, ha, hagree a ha ha'⟩ ⟨ξ, hξ, hdisagree ξ hξ hne⟩
  exact hW₂ x ⟨hxW₂, hxs⟩ (hW₁ x ⟨hxW₁, hxs⟩)

/-! ### The component of the interior of the basin -/

lemma mapsTo_basinComponent {g : ℂ → ℂ} {z w₀ : ℂ} (hg : Continuous g) (hgo : IsOpenMap g)
    (hw₀ : w₀ ∈ interior (basinOf g z))
    (hgw₀ : g w₀ ∈ connectedComponentIn (interior (basinOf g z)) w₀) :
    MapsTo g (connectedComponentIn (interior (basinOf g z)) w₀)
      (connectedComponentIn (interior (basinOf g z)) w₀) := by
  intro w hw
  have hpre : IsPreconnected (g '' connectedComponentIn (interior (basinOf g z)) w₀) :=
    isPreconnected_connectedComponentIn.image g hg.continuousOn
  have hsub : g '' connectedComponentIn (interior (basinOf g z)) w₀ ⊆ interior (basinOf g z) :=
    (image_mono (connectedComponentIn_subset _ _)).trans (image_interior_basinOf_subset hgo z)
  have h1 := hpre.subset_connectedComponentIn
    (mem_image_of_mem g (mem_connectedComponentIn hw₀)) hsub
  rw [← connectedComponentIn_eq hgw₀] at h1
  exact h1 (mem_image_of_mem g hw)

lemma mem_basinComponent_of_closure {g : ℂ → ℂ} {z w₀ w : ℂ} (hg : Continuous g)
    (hw : w ∈ closure (connectedComponentIn (interior (basinOf g z)) w₀))
    (hgw : g w ∈ connectedComponentIn (interior (basinOf g z)) w₀) :
    w ∈ connectedComponentIn (interior (basinOf g z)) w₀ := by
  have h0 : g w ∈ interior (basinOf g z) := connectedComponentIn_subset _ _ hgw
  have hwI : w ∈ interior (basinOf g z) :=
    preimage_interior_basinOf_subset hg z (show w ∈ g ⁻¹' interior (basinOf g z) from h0)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hwI
  obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hw ε hε
  have hyb : y ∈ ball w ε := by rw [mem_ball, dist_comm]; exact hyd
  have h1 := (convex_ball w ε).isPreconnected.subset_connectedComponentIn hyb hball
  rw [← connectedComponentIn_eq hyU] at h1
  exact h1 (mem_ball_self hε)

/-! ### Covering -/

lemma isLocalHomeomorphOn_eval (p : ℂ[X]) {U : Set ℂ}
    (hcrit : ∀ w ∈ U, p.derivative.eval w ≠ 0) : IsLocalHomeomorphOn p.eval U := fun x hx =>
  ⟨_, ((p.hasStrictDerivAt x).hasStrictFDerivAt_equiv (hcrit x hx)).mem_toOpenPartialHomeomorph_source,
    by simp⟩

/-- A polynomial without critical points on a bounded open set `U` which it maps into itself,
such that `U` is closed in `p⁻¹(U)`, is a covering map `U → U`. -/
theorem isCoveringMap_restrict_eval (p : ℂ[X]) {U : Set ℂ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hmaps : MapsTo p.eval U U)
    (hcl : ∀ w ∈ closure U, p.eval w ∈ U → w ∈ U)
    (hfin : ∀ y : ℂ, (p.eval ⁻¹' {y}).Finite)
    (hcrit : ∀ w ∈ U, p.derivative.eval w ≠ 0) :
    IsCoveringMap (hmaps.restrict p.eval U U) := by
  set f := hmaps.restrict p.eval U U with hf
  have hcont : Continuous f := Continuous.restrict hmaps p.continuous
  have hproper : IsProperMap f := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hcont, fun K hK => ?_⟩
    rw [Subtype.isCompact_iff]
    have heq : ((↑) : U → ℂ) '' (f ⁻¹' K) = closure U ∩ p.eval ⁻¹' (((↑) : U → ℂ) '' K) := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨subset_closure x.2, ⟨f x, hx, rfl⟩⟩
      · rintro ⟨hw, ⟨y, hy, hyw⟩⟩
        have hyw' : (y : ℂ) = p.eval w := hyw
        have hwU : w ∈ U := hcl w hw (hyw' ▸ y.2)
        refine ⟨⟨w, hwU⟩, ?_, rfl⟩
        have : f ⟨w, hwU⟩ = y := Subtype.ext hyw'.symm
        show f ⟨w, hwU⟩ ∈ K
        rw [this]
        exact hy
    rw [heq]
    refine Metric.isCompact_of_isClosed_isBounded ?_ (hUb.closure.subset inter_subset_left)
    exact isClosed_closure.inter
      ((hK.image continuous_subtype_val).isClosed.preimage p.continuous)
  have hfinf : ∀ y : U, (f ⁻¹' {y}).Finite := by
    intro y
    refine (((hfin y).preimage Subtype.val_injective.injOn)).subset ?_
    intro x hx
    simp only [mem_preimage, mem_singleton_iff] at hx ⊢
    rw [← hx]
    rfl
  have hval : IsLocalHomeomorph ((↑) : U → ℂ) := hUo.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hcomp : IsLocalHomeomorph (((↑) : U → ℂ) ∘ f) := by
    have : ((↑) : U → ℂ) ∘ f = p.eval ∘ ((↑) : U → ℂ) := rfl
    rw [this, isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    exact (isLocalHomeomorphOn_eval p hcrit).comp hval.isLocalHomeomorphOn (fun x _ => x.2)
  have hfloc : IsLocalHomeomorph f := IsLocalHomeomorph.of_comp hcomp hval hcont
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  refine hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => hfinf y) ?_
  simpa using hfloc.isLocalHomeomorphOn

/-! ### Fatou's theorem -/

/-- **Fatou's theorem.** If the bounded basin of `z` contains an open set `V` containing the image
of a right half-plane under an injective holomorphic `χ` with `p ∘ χ = χ ∘ (· + 1)`, the component
of the interior of the basin containing `χ(R + 1)` contains a critical point of `p`. -/
theorem exists_critical_point_in_basin (p : ℂ[X]) {z : ℂ} {M : ℝ}
    (hB : ∀ w ∈ basinOf p.eval z, ‖w‖ ≤ M) {V : Set ℂ} (hVo : IsOpen V)
    (hVB : V ⊆ basinOf p.eval z) {χ : ℂ → ℂ} {R : ℝ} (hχV : ∀ ξ : ℂ, R < ξ.re → χ ξ ∈ V)
    (hχd : DifferentiableOn ℂ χ {ξ : ℂ | R < ξ.re}) (hχi : InjOn χ {ξ : ℂ | R < ξ.re})
    (hχF : ∀ ξ : ℂ, R < ξ.re → p.eval (χ ξ) = χ (ξ + 1)) :
    ∃ w ∈ connectedComponentIn (interior (basinOf p.eval z)) (χ ((R + 1 : ℝ) : ℂ)),
      p.derivative.eval w = 0 := by
  by_contra hcon
  push Not at hcon
  set ξ₀ : ℂ := ((R + 1 : ℝ) : ℂ) with hξ₀
  set U := connectedComponentIn (interior (basinOf p.eval z)) (χ ξ₀) with hUdef
  set H : ℕ → Set ℂ := fun n => {ξ : ℂ | R - (n : ℝ) < ξ.re} with hHdef
  have hHmem : ∀ (n : ℕ) (ξ : ℂ), ξ ∈ H n ↔ R - (n : ℝ) < ξ.re := fun _ _ => Iff.rfl
  have hH0 : ∀ ξ : ℂ, ξ ∈ H 0 ↔ R < ξ.re := by intro ξ; rw [hHmem]; simp
  have hHo : ∀ n, IsOpen (H n) := fun n => isOpen_lt continuous_const Complex.continuous_re
  have hHc : ∀ n, IsPreconnected (H n) := fun n =>
    (convex_halfSpace_re_gt (R - (n : ℝ))).isPreconnected
  have hHmono : ∀ {m n : ℕ}, m ≤ n → H m ⊆ H n := by
    intro m n hmn ξ hξ
    rw [hHmem] at hξ ⊢
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have hshift : ∀ (n : ℕ) (ξ : ℂ), ξ ∈ H (n + 1) → ξ + 1 ∈ H n := by
    intro n ξ hξ
    rw [hHmem] at hξ ⊢
    rw [Complex.add_re, Complex.one_re]
    push_cast at hξ
    linarith
  have hshift0 : ∀ ξ : ℂ, R < ξ.re → R < (ξ + 1).re := by
    intro ξ hξ
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hξ₀R : R < ξ₀.re := by rw [hξ₀, Complex.ofReal_re]; linarith
  have hξ₀H : ξ₀ ∈ H 0 := (hH0 ξ₀).mpr hξ₀R
  -- `p` is not constant
  have hnotconst : ∀ y : ℂ, ¬ ∀ x, p.eval x = y := by
    intro y hy
    have h1 := hχF ξ₀ hξ₀R
    have h2 := hχF (ξ₀ + 1) (hshift0 _ hξ₀R)
    rw [hy] at h1 h2
    have h3 := hχi (hshift0 _ hξ₀R) (hshift0 _ (hshift0 _ hξ₀R)) (h1.symm.trans h2)
    have h4 := congrArg Complex.re h3
    simp only [Complex.add_re, Complex.one_re] at h4
    linarith
  have hnc : ∀ y : ℂ, p ≠ C y := by
    intro y hy
    exact hnotconst y (fun x => by rw [hy, eval_C])
  have hopen : IsOpenMap p.eval := by
    have han : AnalyticOnNhd ℂ p.eval univ := fun x _ => p.differentiable.analyticAt x
    rcases han.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
    · exact absurd (fun x => hw x (mem_univ x)) (hnotconst w)
    · exact fun s hs => h s (subset_univ s) hs
  -- `χ` maps the half-plane into `U`
  have hVI : V ⊆ interior (basinOf p.eval z) := interior_maximal hVB hVo
  have hχU : ∀ ξ, R < ξ.re → χ ξ ∈ U := by
    have hpc : IsPreconnected (χ '' {ξ : ℂ | R < ξ.re}) :=
      (convex_halfSpace_re_gt R).isPreconnected.image χ hχd.continuousOn
    have hsub : χ '' {ξ : ℂ | R < ξ.re} ⊆ interior (basinOf p.eval z) := by
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hVI (hχV ξ hξ)
    have h1 := hpc.subset_connectedComponentIn (mem_image_of_mem χ (show ξ₀ ∈ {ξ : ℂ | R < ξ.re} from hξ₀R)) hsub
    intro ξ hξ
    exact h1 (mem_image_of_mem χ hξ)
  have hUo : IsOpen U := isOpen_interior.connectedComponentIn
  have hUb : Bornology.IsBounded U := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := M)).subset (fun w hw => ?_)
    rw [mem_closedBall_zero_iff]
    exact hB w (interior_subset (connectedComponentIn_subset _ _ hw))
  have hmaps : MapsTo p.eval U U := by
    refine mapsTo_basinComponent p.continuous hopen (hVI (hχV ξ₀ hξ₀R)) ?_
    show p.eval (χ ξ₀) ∈ U
    rw [hχF ξ₀ hξ₀R]
    exact hχU _ (hshift0 _ hξ₀R)
  have hcl : ∀ w ∈ closure U, p.eval w ∈ U → w ∈ U := fun w hw hpw =>
    mem_basinComponent_of_closure p.continuous hw hpw
  have hfin : ∀ y : ℂ, (p.eval ⁻¹' {y}).Finite := fun y => by
    rw [preimage_eval_singleton (hnc y)]
    exact rootSet_finite _ _
  have hcov := isCoveringMap_restrict_eval p hUo hUb hmaps hcl hfin hcon
  have hinj : ∀ x ∈ U, ∃ W ∈ 𝓝 x, InjOn p.eval W := by
    intro x hx
    obtain ⟨e, hxe, heq⟩ := isLocalHomeomorphOn_eval p hcon x hx
    exact ⟨e.source, e.open_source.mem_nhds hxe, heq ▸ e.injOn⟩
  -- extensions of `χ` to larger half-planes
  set Good : ℕ → (ℂ → ℂ) → Prop := fun n ψ => (∀ ξ ∈ H n, ψ ξ ∈ U) ∧
    DifferentiableOn ℂ ψ (H n) ∧ (∀ ξ ∈ H n, p.eval (ψ ξ) = ψ (ξ + 1)) ∧ EqOn ψ χ (H 0)
    with hGood
  have hres : ∀ {m n : ℕ} {ψ : ℂ → ℂ}, m ≤ n → Good n ψ → Good m ψ := by
    intro m n ψ hmn ⟨h1, h2, h3, h4⟩
    exact ⟨fun ξ hξ => h1 ξ (hHmono hmn hξ), h2.mono (hHmono hmn),
      fun ξ hξ => h3 ξ (hHmono hmn hξ), h4⟩
  have huniq : ∀ n ψ₁ ψ₂, Good n ψ₁ → Good n ψ₂ → EqOn ψ₁ ψ₂ (H n) := by
    intro n
    induction n with
    | zero =>
      intro ψ₁ ψ₂ h₁ h₂ ξ hξ
      rw [h₁.2.2.2 hξ, h₂.2.2.2 hξ]
    | succ n ih =>
      intro ψ₁ ψ₂ h₁ h₂
      have hn := ih ψ₁ ψ₂ (hres (Nat.le_succ n) h₁) (hres (Nat.le_succ n) h₂)
      refine eqOn_of_comp_eq hinj (hHc (n + 1)) h₁.2.1.continuousOn h₂.2.1.continuousOn h₁.1
        (fun ξ hξ => ?_) (hHmono (Nat.zero_le _) hξ₀H) ?_
      · rw [h₁.2.2.1 ξ hξ, h₂.2.2.1 ξ hξ, hn (hshift n ξ hξ)]
      · rw [h₁.2.2.2 hξ₀H, h₂.2.2.2 hξ₀H]
  have hstep : ∀ n ψ, Good n ψ → ∃ ψ', Good (n + 1) ψ' := by
    intro n ψ hψ
    obtain ⟨hψU, hψd, hψF, hψχ⟩ := hψ
    set S : Set ℂ := H (n + 1) with hS
    have hξ₀S : ξ₀ ∈ S := hHmono (Nat.zero_le _) hξ₀H
    have : ContractibleSpace S :=
      (convex_halfSpace_re_gt (R - ((n + 1 : ℕ) : ℝ))).contractibleSpace ⟨ξ₀, hξ₀S⟩
    have : LocallyPathConnectedSpace S := (hHo (n + 1)).locallyPathConnectedSpace
    have hgc : Continuous (fun ξ : S => ψ ((ξ : ℂ) + 1)) :=
      hψd.continuousOn.comp_continuous (continuous_subtype_val.add continuous_const)
        (fun ξ => hshift n _ ξ.2)
    let gS : C(S, U) := ⟨fun ξ => ⟨ψ ((ξ : ℂ) + 1), hψU _ (hshift n _ ξ.2)⟩, hgc.subtype_mk _⟩
    have hξ₀n : ξ₀ ∈ H n := hHmono (Nat.zero_le _) hξ₀H
    have he : (hmaps.restrict p.eval U U) ⟨ψ ξ₀, hψU ξ₀ hξ₀n⟩ = gS ⟨ξ₀, hξ₀S⟩ :=
      Subtype.ext (hψF ξ₀ hξ₀n)
    obtain ⟨Λ, ⟨hΛ0, hΛ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts gS ⟨ξ₀, hξ₀S⟩ _ he
    classical
    set ψ' : ℂ → ℂ := fun ξ => if h : ξ ∈ S then ((Λ ⟨ξ, h⟩ : U) : ℂ) else ψ ξ with hψ'def
    have hψ'S : ∀ ξ (h : ξ ∈ S), ψ' ξ = ((Λ ⟨ξ, h⟩ : U) : ℂ) := fun ξ h => by
      rw [hψ'def]
      exact dite_eq_left h
    have hψ'U : ∀ ξ ∈ S, ψ' ξ ∈ U := fun ξ h => by
      rw [hψ'S ξ h]
      exact (Λ ⟨ξ, h⟩).2
    have hψ'F : ∀ ξ ∈ S, p.eval (ψ' ξ) = ψ (ξ + 1) := by
      intro ξ h
      rw [hψ'S ξ h]
      exact congrArg Subtype.val (congrFun hΛ ⟨ξ, h⟩)
    have hψ'c : ContinuousOn ψ' S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : S.domRestrict ψ' = fun ξ : S => ((Λ ξ : U) : ℂ) := by
        funext ξ
        exact hψ'S ξ ξ.2
      rw [this]
      exact continuous_subtype_val.comp Λ.continuous
    have hψ'eq : EqOn ψ' ψ (H n) := by
      refine eqOn_of_comp_eq hinj (hHc n) (hψ'c.mono (hHmono (Nat.le_succ n)))
        hψd.continuousOn (fun ξ h => hψ'U ξ (hHmono (Nat.le_succ n) h))
        (fun ξ h => ?_) hξ₀n ?_
      · rw [hψ'F ξ (hHmono (Nat.le_succ n) h), hψF ξ h]
      · rw [hψ'S ξ₀ hξ₀S, hΛ0]
    have hψ'd : DifferentiableOn ℂ ψ' S := by
      intro ξ hξ
      have hne := hcon _ (hψ'U ξ hξ)
      have hs := p.hasStrictDerivAt (ψ' ξ)
      have hLd := (HasStrictDerivAt.hasDerivAt (hs.to_localInverse hne)).differentiableAt
      have hgd : DifferentiableAt ℂ (fun ξ' => ψ (ξ' + 1)) ξ := by
        have h1 : DifferentiableAt ℂ ψ (ξ + 1) :=
          hψd.differentiableAt ((hHo n).mem_nhds (hshift n ξ hξ))
        exact h1.comp ξ (differentiableAt_id.add_const 1)
      have heq : ψ' =ᶠ[𝓝 ξ] fun ξ' =>
          hs.localInverse p.eval (p.derivative.eval (ψ' ξ)) (ψ' ξ) hne (ψ (ξ' + 1)) := by
        have h1 := (hψ'c.continuousAt ((hHo (n + 1)).mem_nhds hξ)).eventually
          (hs.eventually_left_inverse hne)
        filter_upwards [h1, (hHo (n + 1)).mem_nhds hξ] with ξ' h1 h2
        rw [← hψ'F ξ' h2]
        exact h1.symm
      have hcomp : DifferentiableAt ℂ (fun ξ' =>
          hs.localInverse p.eval (p.derivative.eval (ψ' ξ)) (ψ' ξ) hne (ψ (ξ' + 1))) ξ := by
        refine DifferentiableAt.comp ξ ?_ hgd
        rw [← hψ'F ξ hξ]
        exact hLd
      exact (hcomp.congr_of_eventuallyEq heq).differentiableWithinAt
    refine ⟨ψ', hψ'U, hψ'd, fun ξ h => ?_, fun ξ h => ?_⟩
    · rw [hψ'F ξ h, hψ'eq (hshift n ξ h)]
    · rw [hψ'eq (hHmono (Nat.zero_le n) h)]
      exact hψχ h
  have hgood : ∀ n, ∃ ψ, Good n ψ := by
    intro n
    induction n with
    | zero =>
      refine ⟨χ, fun ξ h => hχU ξ ((hH0 ξ).mp h), hχd.mono (fun ξ h => (hH0 ξ).mp h),
        fun ξ h => hχF ξ ((hH0 ξ).mp h), fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨ψ, hψ⟩ := ih
      exact hstep n ψ hψ
  choose ψs hψs using hgood
  have hcons : ∀ n m ξ, ξ ∈ H n → ξ ∈ H m → ψs n ξ = ψs m ξ := by
    intro n m ξ hn hm
    rcases le_total n m with h | h
    · exact huniq n _ _ (hψs n) (hres h (hψs m)) hn
    · exact huniq m _ _ (hres h (hψs n)) (hψs m) hm
  set N : ℂ → ℕ := fun ξ => ⌈R - ξ.re⌉₊ + 1 with hNdef
  have hN : ∀ ξ, ξ ∈ H (N ξ) := by
    intro ξ
    rw [hHmem]
    have := Nat.le_ceil (R - ξ.re)
    simp only [hNdef]
    push_cast
    linarith
  set Ψ : ℂ → ℂ := fun ξ => ψs (N ξ) ξ with hΨdef
  have hΨd : Differentiable ℂ Ψ := by
    intro ξ
    have heq : Ψ =ᶠ[𝓝 ξ] ψs (N ξ) := by
      filter_upwards [(hHo (N ξ)).mem_nhds (hN ξ)] with ξ' h
      exact hcons _ _ ξ' (hN ξ') h
    exact ((hψs (N ξ)).2.1.differentiableAt ((hHo (N ξ)).mem_nhds (hN ξ))).congr_of_eventuallyEq
      heq
  have hΨb : Bornology.IsBounded (range Ψ) := by
    refine hUb.subset ?_
    rintro _ ⟨ξ, rfl⟩
    exact (hψs (N ξ)).1 ξ (hN ξ)
  have h1 := hΨd.apply_eq_apply_of_bounded hΨb ξ₀ (ξ₀ + 1)
  have hξ₁H : ξ₀ + 1 ∈ H 0 := (hH0 _).mpr (hshift0 _ hξ₀R)
  have e1 : Ψ ξ₀ = χ ξ₀ := (hcons _ 0 ξ₀ (hN ξ₀) hξ₀H).trans ((hψs 0).2.2.2 hξ₀H)
  have e2 : Ψ (ξ₀ + 1) = χ (ξ₀ + 1) :=
    (hcons _ 0 _ (hN _) hξ₁H).trans ((hψs 0).2.2.2 hξ₁H)
  have h2 := hχi hξ₀R (hshift0 _ hξ₀R) (e1.symm.trans (h1.trans e2))
  have h3 := congrArg Complex.re h2
  simp only [Complex.add_re, Complex.one_re] at h3
  linarith

/-! ### The attracting case -/

/-- An attracting fixed point is an interior point of its basin. -/
lemma mem_interior_basinOf_of_attracting {g : ℂ → ℂ} {z₀ : ℂ} (hg : DifferentiableAt ℂ g z₀)
    (hz : g z₀ = z₀) (hlam : ‖deriv g z₀‖ < 1) : z₀ ∈ interior (basinOf g z₀) := by
  set lam := deriv g z₀ with hlamdef
  set μ : ℝ := (‖lam‖ + 1) / 2 with hμ
  have hμ1 : μ < 1 := by rw [hμ]; linarith
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hlo := hg.hasDerivAt.isLittleO
  have hev := hlo.def (show (0 : ℝ) < μ - ‖lam‖ by rw [hμ]; linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hstep : ∀ w ∈ ball z₀ r, ‖g w - z₀‖ ≤ μ * ‖w - z₀‖ := by
    intro w hw
    have h1 := hball (mem_ball.mp hw)
    rw [hz] at h1
    have h2 : ‖(w - z₀) • lam‖ = ‖lam‖ * ‖w - z₀‖ := by rw [norm_smul, mul_comm]
    calc ‖g w - z₀‖ = ‖(g w - z₀ - (w - z₀) • lam) + (w - z₀) • lam‖ := by ring_nf
      _ ≤ ‖g w - z₀ - (w - z₀) • lam‖ + ‖(w - z₀) • lam‖ := norm_add_le _ _
      _ ≤ (μ - ‖lam‖) * ‖w - z₀‖ + ‖lam‖ * ‖w - z₀‖ := by rw [h2]; linarith
      _ = μ * ‖w - z₀‖ := by ring
  have hmaps : ∀ w ∈ ball z₀ r, g w ∈ ball z₀ r := by
    intro w hw
    rw [mem_ball, dist_eq_norm]
    have := hstep w hw
    have hw' : ‖w - z₀‖ < r := by rw [← dist_eq_norm]; exact hw
    calc ‖g w - z₀‖ ≤ μ * ‖w - z₀‖ := this
      _ ≤ 1 * ‖w - z₀‖ := by gcongr
      _ < r := by linarith
  have hiter : ∀ n : ℕ, ∀ w ∈ ball z₀ r, g^[n] w ∈ ball z₀ r ∧ ‖g^[n] w - z₀‖ ≤ μ ^ n * ‖w - z₀‖ := by
    intro n
    induction n with
    | zero => intro w hw; simp [hw]
    | succ n ih =>
      intro w hw
      obtain ⟨h1, h2⟩ := ih w hw
      rw [Function.iterate_succ_apply']
      refine ⟨hmaps _ h1, ?_⟩
      calc ‖g (g^[n] w) - z₀‖ ≤ μ * ‖g^[n] w - z₀‖ := hstep _ h1
        _ ≤ μ * (μ ^ n * ‖w - z₀‖) := by gcongr
        _ = μ ^ (n + 1) * ‖w - z₀‖ := by ring
  refine interior_maximal (fun w hw => ?_) isOpen_ball (mem_ball_self hr)
  show Tendsto (fun n : ℕ => g^[n] w) atTop (𝓝 z₀)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => μ ^ n * ‖w - z₀‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).mul_const ‖w - z₀‖
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hiter n w hw).2) hlim

lemma isOpenMap_eval_of_derivative_ne_zero (p : ℂ[X]) {x : ℂ} (hx : p.derivative.eval x ≠ 0) :
    IsOpenMap p.eval := by
  have han : AnalyticOnNhd ℂ p.eval univ := fun x _ => p.differentiable.analyticAt x
  rcases han.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
  · exfalso
    apply hx
    have : p.eval = fun _ => w := funext fun y => hw y (mem_univ y)
    rw [← Polynomial.deriv, this, deriv_const]
  · exact fun s hs => h s (subset_univ s) hs

/-- **Fatou's theorem, attracting case.** The component of the interior of a bounded basin of an
attracting fixed point `z₀` of a polynomial `p` containing `z₀` contains a critical point. -/
theorem exists_critical_point_in_attracting_basin (p : ℂ[X]) {z₀ : ℂ} (hz : p.eval z₀ = z₀)
    (hlam : ‖p.derivative.eval z₀‖ < 1) {M : ℝ} (hB : ∀ w ∈ basinOf p.eval z₀, ‖w‖ ≤ M) :
    ∃ w ∈ connectedComponentIn (interior (basinOf p.eval z₀)) z₀, p.derivative.eval w = 0 := by
  by_contra hcon
  push Not at hcon
  have hderiv : ∀ x, deriv p.eval x = p.derivative.eval x := fun x => Polynomial.deriv p
  have hz₀I : z₀ ∈ interior (basinOf p.eval z₀) :=
    mem_interior_basinOf_of_attracting p.differentiable.differentiableAt hz
      (by rw [hderiv]; exact hlam)
  set U := connectedComponentIn (interior (basinOf p.eval z₀)) z₀ with hUdef
  have hz₀U : z₀ ∈ U := mem_connectedComponentIn hz₀I
  have hlam0 : p.derivative.eval z₀ ≠ 0 := hcon z₀ hz₀U
  have hnc : ∀ y : ℂ, p ≠ C y := by
    intro y hy
    apply hlam0
    rw [hy, derivative_C, eval_zero]
  have hopen : IsOpenMap p.eval := isOpenMap_eval_of_derivative_ne_zero p hlam0
  have hUo : IsOpen U := isOpen_interior.connectedComponentIn
  have hUb : Bornology.IsBounded U := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := M)).subset (fun w hw => ?_)
    rw [mem_closedBall_zero_iff]
    exact hB w (interior_subset (connectedComponentIn_subset _ _ hw))
  have hmaps : MapsTo p.eval U U := by
    refine mapsTo_basinComponent p.continuous hopen hz₀I ?_
    show p.eval z₀ ∈ U
    rw [hz]
    exact hz₀U
  have hcl : ∀ w ∈ closure U, p.eval w ∈ U → w ∈ U := fun w hw hpw =>
    mem_basinComponent_of_closure p.continuous hw hpw
  have hfin : ∀ y : ℂ, (p.eval ⁻¹' {y}).Finite := fun y => by
    rw [preimage_eval_singleton (hnc y)]
    exact rootSet_finite _ _
  have hcov := isCoveringMap_restrict_eval p hUo hUb hmaps hcl hfin hcon
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀U
  set D : Set ℂ := ball z₀ r with hD
  have hDo : IsOpen D := isOpen_ball
  -- inverse branches of the iterates on `D`
  set Good : ℕ → (ℂ → ℂ) → Prop := fun n G => (∀ ξ ∈ D, G ξ ∈ U) ∧
    DifferentiableOn ℂ G D ∧ G z₀ = z₀ ∧ ∀ ξ ∈ D, p.eval^[n] (G ξ) = ξ with hGood
  have hstep : ∀ n G, Good n G → ∃ G', Good (n + 1) G' := by
    intro n G hG
    obtain ⟨hGU, hGd, hG0, hGinv⟩ := hG
    have hz₀D : z₀ ∈ D := mem_ball_self hr
    have : ContractibleSpace D := (convex_ball z₀ r).contractibleSpace ⟨z₀, hz₀D⟩
    have : LocallyPathConnectedSpace D := hDo.locallyPathConnectedSpace
    have hgc : Continuous (fun ξ : D => G ξ) :=
      hGd.continuousOn.comp_continuous continuous_subtype_val (fun ξ => ξ.2)
    let gS : C(D, U) := ⟨fun ξ => ⟨G ξ, hGU _ ξ.2⟩, hgc.subtype_mk _⟩
    have he : (hmaps.restrict p.eval U U) ⟨z₀, hz₀U⟩ = gS ⟨z₀, hz₀D⟩ := by
      apply Subtype.ext
      show p.eval z₀ = G z₀
      rw [hz, hG0]
    obtain ⟨Λ, ⟨hΛ0, hΛ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts gS ⟨z₀, hz₀D⟩ _ he
    classical
    set G' : ℂ → ℂ := fun ξ => if h : ξ ∈ D then ((Λ ⟨ξ, h⟩ : U) : ℂ) else z₀ with hG'def
    have hG'D : ∀ ξ (h : ξ ∈ D), G' ξ = ((Λ ⟨ξ, h⟩ : U) : ℂ) := fun ξ h => by
      rw [hG'def]
      exact dite_eq_left h
    have hG'U : ∀ ξ ∈ D, G' ξ ∈ U := fun ξ h => by
      rw [hG'D ξ h]
      exact (Λ ⟨ξ, h⟩).2
    have hG'F : ∀ ξ ∈ D, p.eval (G' ξ) = G ξ := by
      intro ξ h
      rw [hG'D ξ h]
      exact congrArg Subtype.val (congrFun hΛ ⟨ξ, h⟩)
    have hG'c : ContinuousOn G' D := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : D.domRestrict G' = fun ξ : D => ((Λ ξ : U) : ℂ) := by
        funext ξ
        exact hG'D ξ ξ.2
      rw [this]
      exact continuous_subtype_val.comp Λ.continuous
    have hG'd : DifferentiableOn ℂ G' D := by
      intro ξ hξ
      have hne := hcon _ (hG'U ξ hξ)
      have hs := p.hasStrictDerivAt (G' ξ)
      have hLd := (HasStrictDerivAt.hasDerivAt (hs.to_localInverse hne)).differentiableAt
      have hgd : DifferentiableAt ℂ G ξ := hGd.differentiableAt (hDo.mem_nhds hξ)
      have heq : G' =ᶠ[𝓝 ξ] fun ξ' =>
          hs.localInverse p.eval (p.derivative.eval (G' ξ)) (G' ξ) hne (G ξ') := by
        have h1 := (hG'c.continuousAt (hDo.mem_nhds hξ)).eventually
          (hs.eventually_left_inverse hne)
        filter_upwards [h1, hDo.mem_nhds hξ] with ξ' h1 h2
        rw [← hG'F ξ' h2]
        exact h1.symm
      have hcomp : DifferentiableAt ℂ (fun ξ' =>
          hs.localInverse p.eval (p.derivative.eval (G' ξ)) (G' ξ) hne (G ξ')) ξ := by
        refine DifferentiableAt.comp ξ ?_ hgd
        rw [← hG'F ξ hξ]
        exact hLd
      exact (hcomp.congr_of_eventuallyEq heq).differentiableWithinAt
    refine ⟨G', hG'U, hG'd, ?_, fun ξ h => ?_⟩
    · rw [hG'D z₀ hz₀D, hΛ0]
    · rw [Function.iterate_succ_apply, hG'F ξ h, hGinv ξ h]
  have hgood : ∀ n, ∃ G, Good n G := by
    intro n
    induction n with
    | zero =>
      exact ⟨id, fun ξ h => hball h, differentiableOn_id, rfl, fun ξ _ => rfl⟩
    | succ n ih =>
      obtain ⟨G, hG⟩ := ih
      exact hstep n G hG
  -- derivative of the inverse branches at `z₀`
  set lam := p.derivative.eval z₀ with hlam'
  have hlampos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
  have hpow : ∀ n : ℕ, HasDerivAt (p.eval^[n]) (lam ^ n) z₀ := by
    intro n
    have h1 : HasDerivAt p.eval lam z₀ := p.hasDerivAt z₀
    exact HasDerivAt.iterate z₀ h1 hz n
  have hderG : ∀ n G, Good n G → deriv G z₀ * lam ^ n = 1 := by
    intro n G hG
    obtain ⟨hGU, hGd, hG0, hGinv⟩ := hG
    have hGda : HasDerivAt G (deriv G z₀) z₀ :=
      (hGd.differentiableAt (hDo.mem_nhds (mem_ball_self hr))).hasDerivAt
    have h1 : HasDerivAt (fun ξ => p.eval^[n] (G ξ)) (lam ^ n * deriv G z₀) z₀ := by
      have h3 : HasDerivAt (p.eval^[n]) (lam ^ n) (G z₀) := by rw [hG0]; exact hpow n
      exact h3.comp z₀ hGda
    have h2 : HasDerivAt (fun ξ => p.eval^[n] (G ξ)) 1 z₀ := by
      have : (fun ξ => p.eval^[n] (G ξ)) =ᶠ[𝓝 z₀] id := by
        filter_upwards [hDo.mem_nhds (mem_ball_self hr)] with ξ h
        exact hGinv ξ h
      exact (hasDerivAt_id z₀).congr_of_eventuallyEq this
    rw [mul_comm]
    exact h1.unique h2
  -- Cauchy estimate
  have hM0 : 0 ≤ M := (norm_nonneg z₀).trans (hB z₀ (interior_subset hz₀I))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * M / r) (one_lt_inv_iff₀.mpr ⟨hlampos, hlam⟩)
  obtain ⟨G, hG⟩ := hgood n
  have hcauchy : ‖deriv G z₀‖ ≤ M / (r / 2) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ ?_
    · exact hG.2.1.diffContOnCl_ball (closedBall_subset_ball (by linarith))
    · intro w hw
      have hwD : w ∈ D := by
        rw [mem_sphere] at hw
        rw [hD, mem_ball, hw]
        linarith
      exact hB _ (interior_subset (connectedComponentIn_subset _ _ (hG.1 w hwD)))
  have hval := hderG n G hG
  have hnorm : ‖deriv G z₀‖ = (‖lam‖⁻¹) ^ n := by
    have h1 : deriv G z₀ = (lam ^ n)⁻¹ := eq_inv_of_mul_eq_one_left hval
    rw [h1, norm_inv, norm_pow, inv_pow]
  rw [hnorm] at hcauchy
  have : M / (r / 2) = 2 * M / r := by field_simp
  rw [this] at hcauchy
  linarith

end Submission.Obl.attachment_periodic_access_height
