import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Defs

/-!
# Bochner identity and evolution identities in a chart

All statements are pointwise identities for chart coefficients satisfying `CoeffHyp`.

* `bochner`: `Δ|df|² = 2|Hess f|² + 2⟨df, dΔf⟩ + R(df, df)` with an explicit remainder
  `bochnerR` that does not depend on `f`.
* `hessSq_ge`: in dimension two, `|H|²_P ≥ (tr_P H)² / 2` for symmetric `H`.
* `sqTerm_nonneg`: `|H - 2 df⊗df + |df|² g|²_P ≥ 0`, written without `g = P⁻¹`.
* `vfun_evolution`, `gradSq_evolution`, `qfun_evolution`: evolution of `v = ∂ₜw`, of `|dw|²`
  and of `e^{-2w}|dw|²` along a chart solution.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

/-! ### Calculus helpers

Directional derivatives `dd` of smooth functions on open sets (sum/product/exp rules, symmetry of
second derivatives), derivatives of time slices of a jointly smooth `w : ℝ → E → ℝ`, the chart
formulas for the derivatives of `gradSq` and `lapOp`, and the algebraic core of the Bochner
identity. -/

namespace Boch

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem diffAt {U : Set F} {g : F → ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {y : F} (hy : y ∈ U) : DifferentiableAt ℝ g y :=
  (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)

theorem cd_dd {U : Set F} {g : F → ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (v : F) :
    ContDiffOn ℝ ∞ (dd g v) U :=
  (hg.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem dd_congr {U : Set F} {g h : F → ℝ} (hU : IsOpen U) (hgh : ∀ x ∈ U, g x = h x)
    {y : F} (hy : y ∈ U) (v : F) : dd g v y = dd h v y := by
  have : g =ᶠ[𝓝 y] h := Filter.eventually_of_mem (hU.mem_nhds hy) hgh
  simp only [dd, this.fderiv_eq]

theorem dd_comm {U : Set F} {g : F → ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {y : F} (hy : y ∈ U) (u v : F) : dd (dd g u) v y = dd (dd g v) u y := by
  have hga : ContDiffAt ℝ ∞ g y := hg.contDiffAt (hU.mem_nhds hy)
  have hs : IsSymmSndFDerivAt ℝ g y := hga.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ g) y :=
    ((hg.fderiv_of_isOpen hU (m := 1) (by simp)).contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)
  have key : ∀ u v, dd (dd g u) v y = fderiv ℝ (fderiv ℝ g) y v u := by
    intro u v
    show fderiv ℝ (fun x => fderiv ℝ g x u) y v = _
    rw [fderiv_clm_apply hd (differentiableAt_const u)]
    simp
  rw [key, key]
  exact hs.eq v u

theorem dd_add {g h : F → ℝ} {y : F} (hg : DifferentiableAt ℝ g y) (hh : DifferentiableAt ℝ h y)
    (v : F) : dd (fun x => g x + h x) v y = dd g v y + dd h v y := by
  simp only [dd]; rw [fderiv_fun_add hg hh]; rfl

theorem dd_sub {g h : F → ℝ} {y : F} (hg : DifferentiableAt ℝ g y) (hh : DifferentiableAt ℝ h y)
    (v : F) : dd (fun x => g x - h x) v y = dd g v y - dd h v y := by
  simp only [dd]; rw [fderiv_fun_sub hg hh]; rfl

theorem dd_neg {g : F → ℝ} {y : F} (v : F) : dd (fun x => -g x) v y = -dd g v y := by
  simp only [dd]; rw [fderiv_fun_neg]; rfl

theorem dd_const (c : ℝ) (v y : F) : dd (fun _ => c) v y = 0 := by
  simp only [dd]; rw [fderiv_const_apply]; rfl

theorem dd_mul {g h : F → ℝ} {y : F} (hg : DifferentiableAt ℝ g y) (hh : DifferentiableAt ℝ h y)
    (v : F) : dd (fun x => g x * h x) v y = dd g v y * h y + g y * dd h v y := by
  simp only [dd]; rw [fderiv_fun_mul hg hh]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem dd_const_mul (c : ℝ) {g : F → ℝ} {y : F} (hg : DifferentiableAt ℝ g y) (v : F) :
    dd (fun x => c * g x) v y = c * dd g v y := by
  rw [dd_mul (differentiableAt_const c) hg, dd_const]; ring

theorem dd_mul3 {g h l : F → ℝ} {y : F} (hg : DifferentiableAt ℝ g y)
    (hh : DifferentiableAt ℝ h y) (hl : DifferentiableAt ℝ l y) (v : F) :
    dd (fun x => g x * h x * l x) v y
      = dd g v y * h y * l y + g y * dd h v y * l y + g y * h y * dd l v y := by
  rw [dd_mul (g := fun x => g x * h x) (hg.mul hh) hl, dd_mul hg hh]; ring

theorem dd_sum {ι : Type*} (s : Finset ι) {g : ι → F → ℝ} {y : F}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) y) (v : F) :
    dd (fun x => ∑ i ∈ s, g i x) v y = ∑ i ∈ s, dd (g i) v y := by
  simp only [dd]; rw [fderiv_fun_sum hg]; simp

theorem dd_exp {g : F → ℝ} {y : F} (hg : DifferentiableAt ℝ g y) (v : F) :
    dd (fun x => Real.exp (g x)) v y = Real.exp (g y) * dd g v y := by
  simp only [dd]; rw [fderiv_exp hg]; rfl

end General

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dd_slice {G : ℝ × E → ℝ} {t : ℝ} {y : E} (hG : DifferentiableAt ℝ G (t, y)) (u : E) :
    dd (fun y' => G (t, y')) u y = dd G (0, u) (t, y) := by
  have h2 : HasFDerivAt (fun y' => G (t, y'))
      ((fderiv ℝ G (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    hG.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
  simp only [dd]
  rw [h2.fderiv]
  simp

theorem hasDerivAt_slice {G : ℝ × E → ℝ} {t : ℝ} {y : E} (hG : DifferentiableAt ℝ G (t, y)) :
    HasDerivAt (fun s => G (s, y)) (dd G (1, 0) (t, y)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  exact hG.hasFDerivAt.comp_hasDerivAt t h1

variable {I : Set ℝ} {Ω : Set E} {w V : ℝ → E → ℝ}

theorem slice_smooth (hw : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) (I ×ˢ Ω)) {t : ℝ}
    (ht : t ∈ I) : ContDiffOn ℝ ∞ (w t) Ω := by
  have := hw.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨ht, hy⟩)
  exact this

theorem V_eq (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) (I ×ˢ Ω))
    (hV : ∀ t ∈ I, ∀ y ∈ Ω, HasDerivAt (fun s => w s y) (V t y) t) {q : ℝ × E}
    (hq : q ∈ I ×ˢ Ω) : dd (fun q : ℝ × E => w q.1 q.2) (1, 0) q = V q.1 q.2 := by
  obtain ⟨t, y⟩ := q
  exact (hasDerivAt_slice (diffAt (hI.prod hΩ) hw hq)).unique (hV t hq.1 y hq.2)

theorem V_smooth (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) (I ×ˢ Ω))
    (hV : ∀ t ∈ I, ∀ y ∈ Ω, HasDerivAt (fun s => w s y) (V t y) t) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => V q.1 q.2) (I ×ˢ Ω) :=
  (cd_dd (hI.prod hΩ) hw (1, 0)).congr (fun _ hq => (V_eq hI hΩ hw hV hq).symm)

theorem hasDerivAt_dd (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) (I ×ˢ Ω))
    (hV : ∀ t ∈ I, ∀ y ∈ Ω, HasDerivAt (fun s => w s y) (V t y) t) {t : ℝ} (ht : t ∈ I)
    {z : E} (hz : z ∈ Ω) (u : E) :
    HasDerivAt (fun s => dd (w s) u z) (dd (V t) u z) t := by
  have hU : IsOpen (I ×ˢ Ω) := hI.prod hΩ
  have hW1 := cd_dd hU hw (0, u)
  have hVs := V_smooth hI hΩ hw hV
  have hev : (fun s => dd (w s) u z) =ᶠ[𝓝 t]
      (fun s => dd (fun q : ℝ × E => w q.1 q.2) (0, u) (s, z)) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact dd_slice (G := fun q : ℝ × E => w q.1 q.2) (diffAt hU hw ⟨hs, hz⟩) u
  have hd := hasDerivAt_slice (diffAt hU hW1 ⟨ht, hz⟩)
  have heq : dd (dd (fun q : ℝ × E => w q.1 q.2) (0, u)) (1, 0) (t, z) = dd (V t) u z := by
    rw [dd_comm hU hw ⟨ht, hz⟩, dd_congr hU (fun q hq => V_eq hI hΩ hw hV hq) ⟨ht, hz⟩]
    exact (dd_slice (G := fun q : ℝ × E => V q.1 q.2) (diffAt hU hVs ⟨ht, hz⟩) u).symm
  exact (hd.congr_of_eventuallyEq hev).congr_deriv heq

theorem hasDerivAt_dd2 (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) (I ×ˢ Ω))
    (hV : ∀ t ∈ I, ∀ y ∈ Ω, HasDerivAt (fun s => w s y) (V t y) t) {t : ℝ} (ht : t ∈ I)
    {z : E} (hz : z ∈ Ω) (u u' : E) :
    HasDerivAt (fun s => dd (dd (w s) u) u' z) (dd (dd (V t) u) u' z) t := by
  have hU : IsOpen (I ×ˢ Ω) := hI.prod hΩ
  have hW1 := cd_dd hU hw (0, u)
  have hW2 := cd_dd hU hW1 (0, u')
  have hVs := V_smooth hI hΩ hw hV
  have hV1 := cd_dd hU hVs (0, u)
  have hev : (fun s => dd (dd (w s) u) u' z) =ᶠ[𝓝 t]
      (fun s => dd (dd (fun q : ℝ × E => w q.1 q.2) (0, u)) (0, u') (s, z)) := by
    filter_upwards [hI.mem_nhds ht] with s hs
    rw [dd_congr hΩ (fun y hy => dd_slice (G := fun q : ℝ × E => w q.1 q.2)
      (diffAt hU hw ⟨hs, hy⟩) u) hz u']
    exact dd_slice (diffAt hU hW1 ⟨hs, hz⟩) u'
  have hd := hasDerivAt_slice (diffAt hU hW2 ⟨ht, hz⟩)
  have heq : dd (dd (dd (fun q : ℝ × E => w q.1 q.2) (0, u)) (0, u')) (1, 0) (t, z)
      = dd (dd (V t) u) u' z := by
    rw [dd_comm hU hW1 ⟨ht, hz⟩,
      dd_congr hU (fun q hq => dd_comm hU hw hq (0, u) (1, 0)) ⟨ht, hz⟩,
      dd_congr hU (fun q hq => dd_congr hU (fun q' hq' => V_eq hI hΩ hw hV hq') hq (0, u))
        ⟨ht, hz⟩,
      ← dd_slice (diffAt hU hV1 ⟨ht, hz⟩) u']
    exact dd_congr hΩ (fun y hy => (dd_slice (G := fun q : ℝ × E => V q.1 q.2)
      (diffAt hU hVs ⟨ht, hy⟩) u).symm) hz u'
  exact (hd.congr_of_eventuallyEq hev).congr_deriv heq

end Slice

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
  {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E}

theorem dd_gradSq {f : E → ℝ} {y : E}
    (hP : ∀ i j, DifferentiableAt ℝ (P i j) y) (hf : ∀ i, DifferentiableAt ℝ (dd f (b i)) y)
    (u : E) :
    dd (gradSq b P f) u y = ∑ i, ∑ j, (dd (P i j) u y * dd f (b i) y * dd f (b j) y
      + P i j y * dd (dd f (b i)) u y * dd f (b j) y
      + P i j y * dd f (b i) y * dd (dd f (b j)) u y) := by
  unfold gradSq
  rw [dd_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [dd_sum]
    · exact Finset.sum_congr rfl (fun j _ => dd_mul3 (hP i j) (hf i) (hf j) u)
    · intro j _; fun_prop
  · intro i _; fun_prop

theorem dd2_gradSq (hc : CoeffHyp b P Γ Ω) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) {z : E}
    (hz : z ∈ Ω) (u v : E) :
    dd (dd (gradSq b P f) u) v z = ∑ i, ∑ j,
      ((dd (dd (P i j) u) v z * dd f (b i) z * dd f (b j) z
        + dd (P i j) u z * dd (dd f (b i)) v z * dd f (b j) z
        + dd (P i j) u z * dd f (b i) z * dd (dd f (b j)) v z)
      + (dd (P i j) v z * dd (dd f (b i)) u z * dd f (b j) z
        + P i j z * dd (dd (dd f (b i)) u) v z * dd f (b j) z
        + P i j z * dd (dd f (b i)) u z * dd (dd f (b j)) v z)
      + (dd (P i j) v z * dd f (b i) z * dd (dd f (b j)) u z
        + P i j z * dd (dd f (b i)) v z * dd (dd f (b j)) u z
        + P i j z * dd f (b i) z * dd (dd (dd f (b j)) u) v z)) := by
  have hU := hc.isOpen
  have hP := hc.P_smooth
  have hf1 : ∀ i, ContDiffOn ℝ ∞ (dd f (b i)) Ω := fun i => cd_dd hU hf (b i)
  have d0 : ∀ i j, DifferentiableAt ℝ (P i j) z := fun i j => diffAt hU (hP i j) hz
  have d1 : ∀ i j, DifferentiableAt ℝ (dd (P i j) u) z := fun i j =>
    diffAt hU (cd_dd hU (hP i j) u) hz
  have e1 : ∀ i, DifferentiableAt ℝ (dd f (b i)) z := fun i => diffAt hU (hf1 i) hz
  have e2 : ∀ i, DifferentiableAt ℝ (dd (dd f (b i)) u) z := fun i =>
    diffAt hU (cd_dd hU (hf1 i) u) hz
  rw [dd_congr hU (fun y hy => dd_gradSq (fun i j => diffAt hU (hP i j) hy)
    (fun i => diffAt hU (hf1 i) hy) u) hz v]
  rw [dd_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [dd_sum]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [dd_add, dd_add, dd_mul3 (d1 i j) (e1 i) (e1 j), dd_mul3 (d0 i j) (e2 i) (e1 j),
        dd_mul3 (d0 i j) (e1 i) (e2 j)]
      all_goals fun_prop
    · intro j _; fun_prop
  · intro i _; fun_prop

theorem dd_lapOp {g : E → ℝ} {y : E} (hP : ∀ i j, DifferentiableAt ℝ (P i j) y)
    (hΓ : ∀ i j k, DifferentiableAt ℝ (Γ i j k) y) (hg1 : ∀ k, DifferentiableAt ℝ (dd g (b k)) y)
    (hg2 : ∀ i j, DifferentiableAt ℝ (dd (dd g (b j)) (b i)) y) (u : E) :
    dd (lapOp b P Γ g) u y = ∑ i, ∑ j, (dd (P i j) u y * (dd (dd g (b j)) (b i) y
        - ∑ k, Γ i j k y * dd g (b k) y)
      + P i j y * (dd (dd (dd g (b j)) (b i)) u y
        - ∑ k, (dd (Γ i j k) u y * dd g (b k) y + Γ i j k y * dd (dd g (b k)) u y))) := by
  unfold lapOp
  rw [dd_sum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [dd_sum]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [dd_mul, dd_sub, dd_sum, Finset.sum_congr rfl (fun k _ => dd_mul (hΓ i j k) (hg1 k) u)]
      all_goals (try intro k _); fun_prop
    · intro j _; fun_prop
  · intro i _; fun_prop

theorem dd_lapQ_form {l : Fin 2} {y : E} (hP : ∀ i j, DifferentiableAt ℝ (P i j) y)
    (hΓ : ∀ i j k, DifferentiableAt ℝ (Γ i j k) y) (u : E) :
    dd (fun z => -∑ a, ∑ c, P a c z * Γ a c l z) u y
      = -∑ a, ∑ c, (dd (P a c) u y * Γ a c l y + P a c y * dd (Γ a c l) u y) := by
  rw [dd_neg, dd_sum]
  · congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [dd_sum]
    · exact Finset.sum_congr rfl (fun c _ => dd_mul (hP a c) (hΓ a c l) u)
    · intro c _; fun_prop
  · intro a _; fun_prop

theorem lapOp_smooth (hc : CoeffHyp b P Γ Ω) {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiffOn ℝ ∞ (lapOp b P Γ g) Ω := by
  have hU := hc.isOpen
  have h0 := hc.P_smooth
  have h1 := hc.Γ_smooth
  have h2 : ∀ k, ContDiffOn ℝ ∞ (dd g (b k)) Ω := fun k => cd_dd hU hg _
  have h3 : ∀ i j, ContDiffOn ℝ ∞ (dd (dd g (b j)) (b i)) Ω := fun i j => cd_dd hU (h2 j) _
  unfold lapOp
  fun_prop

theorem gradSq_smooth (hc : CoeffHyp b P Γ Ω) {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω) :
    ContDiffOn ℝ ∞ (gradSq b P g) Ω := by
  have hU := hc.isOpen
  have h0 := hc.P_smooth
  have h2 : ∀ k, ContDiffOn ℝ ∞ (dd g (b k)) Ω := fun k => cd_dd hU hg _
  unfold gradSq
  fun_prop

theorem lapOp_mul (hc : CoeffHyp b P Γ Ω) {g h : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω)
    (hh : ContDiffOn ℝ ∞ h Ω) {z : E} (hz : z ∈ Ω) :
    lapOp b P Γ (fun y => g y * h y) z = g z * lapOp b P Γ h z + h z * lapOp b P Γ g z
      + 2 * ∑ i, ∑ j, P i j z * dd g (b i) z * dd h (b j) z := by
  have hU := hc.isOpen
  have hg1 : ∀ v, ContDiffOn ℝ ∞ (dd g v) Ω := fun v => cd_dd hU hg v
  have hh1 : ∀ v, ContDiffOn ℝ ∞ (dd h v) Ω := fun v => cd_dd hU hh v
  have d0 : DifferentiableAt ℝ g z := diffAt hU hg hz
  have d0' : DifferentiableAt ℝ h z := diffAt hU hh hz
  have d1 : ∀ v, DifferentiableAt ℝ (dd g v) z := fun v => diffAt hU (hg1 v) hz
  have d1' : ∀ v, DifferentiableAt ℝ (dd h v) z := fun v => diffAt hU (hh1 v) hz
  have h1 : ∀ v, dd (fun y => g y * h y) v z = dd g v z * h z + g z * dd h v z :=
    fun v => dd_mul d0 d0' v
  have h2 : ∀ u v, dd (dd (fun y => g y * h y) v) u z
      = dd (dd g v) u z * h z + dd g v z * dd h u z
        + (dd g u z * dd h v z + g z * dd (dd h v) u z) := by
    intro u v
    rw [dd_congr hU (fun y hy => dd_mul (diffAt hU hg hy) (diffAt hU hh hy) v) hz u,
      dd_add, dd_mul (d1 v) d0', dd_mul d0 (d1' v)]
    all_goals fun_prop
  simp only [lapOp, h1, h2]
  simp only [Fin.sum_univ_two]
  rw [hc.P_symm 1 0 z hz]
  ring

theorem dd_exp_mul {g : E → ℝ} {y : E} (hg : DifferentiableAt ℝ g y) (c : ℝ) (v : E) :
    dd (fun x => Real.exp (c * g x)) v y = Real.exp (c * g y) * (c * dd g v y) := by
  rw [dd_exp (g := fun x => c * g x) (hg.const_mul c), dd_const_mul c hg]

theorem lapOp_exp (hc : CoeffHyp b P Γ Ω) {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g Ω) (c : ℝ)
    {z : E} (hz : z ∈ Ω) :
    lapOp b P Γ (fun y => Real.exp (c * g y)) z
      = Real.exp (c * g z) * (c * lapOp b P Γ g z + c ^ 2 * gradSq b P g z) := by
  have hU := hc.isOpen
  have hg1 : ∀ v, ContDiffOn ℝ ∞ (dd g v) Ω := fun v => cd_dd hU hg v
  have d0 : DifferentiableAt ℝ g z := diffAt hU hg hz
  have d1 : ∀ v, DifferentiableAt ℝ (dd g v) z := fun v => diffAt hU (hg1 v) hz
  have h2 : ∀ u v, dd (dd (fun y => Real.exp (c * g y)) v) u z
      = Real.exp (c * g z) * (c * dd g u z) * (c * dd g v z)
        + Real.exp (c * g z) * (c * dd (dd g v) u z) := by
    intro u v
    rw [dd_congr hU (fun y hy => dd_exp_mul (diffAt hU hg hy) c v) hz u,
      dd_mul, dd_exp_mul d0 c u, dd_const_mul c (d1 v)]
    all_goals fun_prop
  simp only [lapOp, gradSq, h2, dd_exp_mul d0 c]
  simp only [Fin.sum_univ_two]
  ring

theorem dd_vform (k : ℝ) {g L κ : E → ℝ} {y : E} (hg : DifferentiableAt ℝ g y)
    (hL : DifferentiableAt ℝ L y) (hκ : DifferentiableAt ℝ κ y) (u : E) :
    dd (fun x => k + Real.exp (-2 * g x) * (L x - κ x)) u y
      = Real.exp (-2 * g y) * (-2 * dd g u y) * (L y - κ y)
        + Real.exp (-2 * g y) * (dd L u y - dd κ u y) := by
  rw [dd_add, dd_const, dd_mul, dd_exp_mul hg, dd_sub hL hκ]
  · ring
  all_goals fun_prop

end Chart

section ChartTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
  {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {I : Set ℝ} {Ω : Set E} {w V : ℝ → E → ℝ}

theorem hasDerivAt_gradSq (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) (I ×ˢ Ω))
    (hV : ∀ t ∈ I, ∀ y ∈ Ω, HasDerivAt (fun s => w s y) (V t y) t) {t : ℝ} (ht : t ∈ I)
    {z : E} (hz : z ∈ Ω) :
    HasDerivAt (fun s => gradSq b P (w s) z)
      (∑ i, ∑ j, (P i j z * dd (V t) (b i) z * dd (w t) (b j) z
        + P i j z * dd (w t) (b i) z * dd (V t) (b j) z)) t := by
  unfold gradSq
  apply HasDerivAt.fun_sum; intro i _
  apply HasDerivAt.fun_sum; intro j _
  exact ((hasDerivAt_dd hI hΩ hw hV ht hz (b i)).const_mul (P i j z)).mul
    (hasDerivAt_dd hI hΩ hw hV ht hz (b j))

theorem hasDerivAt_lapOp (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) (I ×ˢ Ω))
    (hV : ∀ t ∈ I, ∀ y ∈ Ω, HasDerivAt (fun s => w s y) (V t y) t) {t : ℝ} (ht : t ∈ I)
    {z : E} (hz : z ∈ Ω) :
    HasDerivAt (fun s => lapOp b P Γ (w s) z) (lapOp b P Γ (V t) z) t := by
  unfold lapOp
  apply HasDerivAt.fun_sum; intro i _
  apply HasDerivAt.fun_sum; intro j _
  apply HasDerivAt.const_mul
  apply HasDerivAt.sub (hasDerivAt_dd2 hI hΩ hw hV ht hz (b j) (b i))
  apply HasDerivAt.fun_sum; intro k _
  exact (hasDerivAt_dd hI hΩ hw hV ht hz (b k)).const_mul _

end ChartTime

section Alg

theorem bochner_alg (p0 : Fin 2 → Fin 2 → ℝ) (p1 : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (p2 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (g0 : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (g1 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (f1 : Fin 2 → ℝ) (f2 : Fin 2 → Fin 2 → ℝ)
    (f3 : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hp0 : ∀ i j, p0 i j = p0 j i) (hg0 : ∀ i j k, g0 i j k = g0 j i k)
    (hf2 : ∀ i j, f2 i j = f2 j i) (hf3a : ∀ i j l, f3 i j l = f3 j i l)
    (hf3b : ∀ i j l, f3 i j l = f3 i l j)
    (hcompat : ∀ a i j, p1 i j a = -∑ c, (g0 a c j * p0 i c + g0 a c i * p0 c j)) :
    (∑ i, ∑ j, p0 i j * ((∑ i', ∑ j', ((p2 i' j' i j * f1 i' * f1 j'
        + p1 i' j' j * f2 i i' * f1 j' + p1 i' j' j * f1 i' * f2 i j')
        + (p1 i' j' i * f2 j i' * f1 j' + p0 i' j' * f3 i j i' * f1 j'
        + p0 i' j' * f2 j i' * f2 i j')
        + (p1 i' j' i * f1 i' * f2 j j' + p0 i' j' * f2 i i' * f2 j j'
        + p0 i' j' * f1 i' * f3 i j j')))
      - ∑ k, g0 i j k * (∑ i', ∑ j', (p1 i' j' k * f1 i' * f1 j' + p0 i' j' * f2 k i' * f1 j'
        + p0 i' j' * f1 i' * f2 k j')))) =
    2 * (∑ i, ∑ j, ∑ a, ∑ c, p0 i a * p0 j c * (f2 i j - ∑ k, g0 i j k * f1 k)
        * (f2 a c - ∑ k, g0 a c k * f1 k))
      + 2 * ∑ i, ∑ j, p0 i j * f1 i * (∑ a, ∑ b', (p1 a b' j * (f2 a b' - ∑ c, g0 a b' c * f1 c)
        + p0 a b' * (f3 j a b' - ∑ c, (g1 a b' c j * f1 c + g0 a b' c * f2 j c))))
      + ∑ k, ∑ l, ((∑ i, ∑ j, p0 i j * (p2 k l i j - ∑ k', g0 i j k' * p1 k l k'))
        - 2 * ∑ i, p0 i k * (-∑ a, ∑ c, (p1 a c i * g0 a c l + p0 a c * g1 a c l i))
        - 2 * ∑ i, ∑ j, ∑ a, ∑ c, p0 i a * p0 j c * g0 i j k * g0 a c l) * f1 k * f1 l := by
  simp only [hcompat]
  simp only [Fin.sum_univ_two]
  rw [hp0 1 0, hg0 1 0 0, hg0 1 0 1, hf2 1 0, hf3b 0 1 0, (hf3a 1 0 0).trans (hf3b 0 1 0),
    hf3a 1 0 1, (hf3b 1 1 0).trans (hf3a 1 0 1)]
  ring

theorem pos_facts (P : Fin 2 → Fin 2 → ℝ) (hPs : ∀ i j, P i j = P j i)
    (hPp : ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, P i j * ξ i * ξ j) :
    0 < P 0 0 ∧ 0 < P 0 0 * P 1 1 - P 0 1 ^ 2 := by
  have hp : 0 < P 0 0 := by
    have h := hPp ![1, 0] (fun h => by have := congr_fun h 0; simp at this)
    simpa [Fin.sum_univ_two] using h
  have h2 := hPp ![-P 0 1, P 0 0] (fun h => by
    have := congr_fun h 1; simp at this; linarith)
  simp [Fin.sum_univ_two] at h2
  rw [hPs 1 0] at h2
  have h3 : 0 < P 0 0 * (P 0 0 * P 1 1 - P 0 1 ^ 2) := by nlinarith
  exact ⟨hp, pos_of_mul_pos_right h3 hp.le⟩

end Alg

end Boch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The covariant Hessian components `∂ᵢ∂ⱼf - ∑ k, Γ i j k ∂ₖf`. -/
noncomputable def hess (b : Module.Basis (Fin 2) ℝ E) (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (f : E → ℝ) (z : E) (i j : Fin 2) : ℝ :=
  dd (dd f (b j)) (b i) z - ∑ k, Γ i j k z * dd f (b k) z

/-- `|H|²_P = ∑ P i a P j c H i j H a c`. -/
noncomputable def hessSq (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ) (f : E → ℝ) (z : E) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ c, P i a z * P j c z * hess b Γ f z i j * hess b Γ f z a c

/-- The first-order coefficient `Qˡ = -∑ a c, P a c Γ a c l` of `lapOp`. -/
noncomputable def lapQ (P : Fin 2 → Fin 2 → E → ℝ) (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (l : Fin 2) (z : E) : ℝ :=
  -∑ a, ∑ c, P a c z * Γ a c l z

/-- The Bochner remainder:
`R k l = Δ(Pᵏˡ) - 2 ∑ i, Pⁱᵏ ∂ᵢQˡ - 2 ∑ i j a c, Pⁱᵃ Pʲᶜ Γ i j k Γ a c l`. -/
noncomputable def bochnerR (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ) (z : E) (k l : Fin 2) : ℝ :=
  lapOp b P Γ (P k l) z - 2 * ∑ i, P i k z * dd (lapQ P Γ l) (b i) z
    - 2 * ∑ i, ∑ j, ∑ a, ∑ c, P i a z * P j c z * Γ i j k z * Γ a c l z

/-- The Bochner identity in a chart. -/
theorem bochner {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} (hc : CoeffHyp b P Γ Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) {z : E} (hz : z ∈ Ω) :
    lapOp b P Γ (gradSq b P f) z =
      2 * hessSq b P Γ f z
      + 2 * ∑ i, ∑ j, P i j z * dd f (b i) z * dd (lapOp b P Γ f) (b j) z
      + ∑ k, ∑ l, bochnerR b P Γ z k l * dd f (b k) z * dd f (b l) z := by
  have hU := hc.isOpen
  have hf1 : ∀ i, ContDiffOn ℝ ∞ (dd f (b i)) Ω := fun i => Boch.cd_dd hU hf _
  have hd0 : ∀ i j, DifferentiableAt ℝ (P i j) z := fun i j =>
    Boch.diffAt hU (hc.P_smooth i j) hz
  have hdΓ : ∀ i j k, DifferentiableAt ℝ (Γ i j k) z := fun i j k =>
    Boch.diffAt hU (hc.Γ_smooth i j k) hz
  have he1 : ∀ i, DifferentiableAt ℝ (dd f (b i)) z := fun i => Boch.diffAt hU (hf1 i) hz
  have he2 : ∀ i j, DifferentiableAt ℝ (dd (dd f (b j)) (b i)) z := fun i j =>
    Boch.diffAt hU (Boch.cd_dd hU (hf1 j) _) hz
  have key := Boch.bochner_alg (fun i j => P i j z) (fun i j c => dd (P i j) (b c) z)
    (fun i j a c => dd (dd (P i j) (b c)) (b a) z) (fun i j k => Γ i j k z)
    (fun a b' c j => dd (Γ a b' c) (b j) z) (fun i => dd f (b i) z)
    (fun i j => dd (dd f (b j)) (b i) z) (fun i j l => dd (dd (dd f (b l)) (b j)) (b i) z)
    (fun i j => hc.P_symm i j z hz) (fun i j k => hc.Γ_symm i j k z hz)
    (fun i j => Boch.dd_comm hU hf hz (b j) (b i))
    (fun i j l => Boch.dd_comm hU (hf1 l) hz (b j) (b i))
    (fun i j l => Boch.dd_congr hU (fun y hy => Boch.dd_comm hU hf hy (b l) (b j)) hz (b i))
    (fun a i j => hc.compat z hz a i j)
  have hL : lapOp b P Γ (gradSq b P f) z = ∑ i, ∑ j, P i j z *
      (dd (dd (gradSq b P f) (b j)) (b i) z - ∑ k, Γ i j k z * dd (gradSq b P f) (b k) z) := rfl
  have hQ : ∀ l u, dd (lapQ P Γ l) u z
      = -∑ a, ∑ c, (dd (P a c) u z * Γ a c l z + P a c z * dd (Γ a c l) u z) :=
    fun l u => Boch.dd_lapQ_form hd0 hdΓ u
  rw [hL]
  simp only [Boch.dd2_gradSq hc hf hz, Boch.dd_gradSq hd0 he1, Boch.dd_lapOp hd0 hdΓ he1 he2]
  simp only [bochnerR, hQ, hessSq, hess]
  simp only [lapOp]
  exact key

/-- In dimension two, `(tr_P H)² ≤ 2 |H|²_P` for symmetric `H` and positive definite `P`. -/
theorem trace_sq_le (P : Fin 2 → Fin 2 → ℝ) (hPs : ∀ i j, P i j = P j i)
    (hPp : ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, P i j * ξ i * ξ j)
    (H : Fin 2 → Fin 2 → ℝ) (hHs : ∀ i j, H i j = H j i) :
    (∑ i, ∑ j, P i j * H i j) ^ 2 ≤ 2 * ∑ i, ∑ j, ∑ a, ∑ c, P i a * P j c * H i j * H a c := by
  obtain ⟨hp, hD⟩ := Boch.pos_facts P hPs hPp
  have key : P 0 0 ^ 2 * (2 * (∑ i, ∑ j, ∑ a, ∑ c, P i a * P j c * H i j * H a c)
      - (∑ i, ∑ j, P i j * H i j) ^ 2)
      = (P 0 0 ^ 2 * H 0 0 + 2 * P 0 0 * P 0 1 * H 0 1
          + (2 * P 0 1 ^ 2 - P 0 0 * P 1 1) * H 1 1) ^ 2
        + 4 * (P 0 0 * P 1 1 - P 0 1 ^ 2) * (P 0 0 * H 0 1 + P 0 1 * H 1 1) ^ 2 := by
    simp only [Fin.sum_univ_two]
    rw [hPs 1 0, hHs 1 0]
    ring
  have hs : 0 ≤ P 0 0 ^ 2 * (2 * (∑ i, ∑ j, ∑ a, ∑ c, P i a * P j c * H i j * H a c)
      - (∑ i, ∑ j, P i j * H i j) ^ 2) := by
    rw [key]; positivity
  have := nonneg_of_mul_nonneg_right hs (by positivity)
  linarith

/-- `|H - 2 ξ⊗ξ + p g|²_P ≥ 0` with `p = P(ξ, ξ)` and `g = P⁻¹`, expanded:
`|H|²_P - 4 H(Pξ, Pξ) + 2 p tr_P H + 2 p² ≥ 0`. -/
theorem sqTerm_nonneg (P : Fin 2 → Fin 2 → ℝ) (hPs : ∀ i j, P i j = P j i)
    (hPp : ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, P i j * ξ i * ξ j)
    (H : Fin 2 → Fin 2 → ℝ) (hHs : ∀ i j, H i j = H j i) (ξ : Fin 2 → ℝ) :
    0 ≤ (∑ i, ∑ j, ∑ a, ∑ c, P i a * P j c * H i j * H a c)
      - 4 * (∑ i, ∑ j, ∑ k, ∑ l, P i j * P k l * ξ i * ξ l * H j k)
      + 2 * (∑ i, ∑ j, P i j * ξ i * ξ j) * (∑ i, ∑ j, P i j * H i j)
      + 2 * (∑ i, ∑ j, P i j * ξ i * ξ j) ^ 2 := by
  obtain ⟨hp, hD⟩ := Boch.pos_facts P hPs hPp
  have key : P 0 0 ^ 2 * ((∑ i, ∑ j, ∑ a, ∑ c, P i a * P j c * H i j * H a c)
      - 4 * (∑ i, ∑ j, ∑ k, ∑ l, P i j * P k l * ξ i * ξ l * H j k)
      + 2 * (∑ i, ∑ j, P i j * ξ i * ξ j) * (∑ i, ∑ j, P i j * H i j)
      + 2 * (∑ i, ∑ j, P i j * ξ i * ξ j) ^ 2)
      = (P 0 0 ^ 2 * H 0 0 + 2 * P 0 0 * P 0 1 * H 0 1 + P 0 1 ^ 2 * H 1 1
          - 2 * (P 0 0 * ξ 0 + P 0 1 * ξ 1) ^ 2
          + P 0 0 * (P 0 0 * ξ 0 ^ 2 + 2 * P 0 1 * ξ 0 * ξ 1 + P 1 1 * ξ 1 ^ 2)) ^ 2
        + 2 * (P 0 0 * P 1 1 - P 0 1 ^ 2)
          * (P 0 0 * H 0 1 + P 0 1 * H 1 1 - 2 * (P 0 0 * ξ 0 + P 0 1 * ξ 1) * ξ 1) ^ 2
        + ((P 0 0 * P 1 1 - P 0 1 ^ 2) * (H 1 1 - 2 * ξ 1 ^ 2)
          + P 0 0 * (P 0 0 * ξ 0 ^ 2 + 2 * P 0 1 * ξ 0 * ξ 1 + P 1 1 * ξ 1 ^ 2)) ^ 2 := by
    simp only [Fin.sum_univ_two]
    rw [hPs 1 0, hHs 1 0]
    ring
  have hs : 0 ≤ P 0 0 ^ 2 * ((∑ i, ∑ j, ∑ a, ∑ c, P i a * P j c * H i j * H a c)
      - 4 * (∑ i, ∑ j, ∑ k, ∑ l, P i j * P k l * ξ i * ξ l * H j k)
      + 2 * (∑ i, ∑ j, P i j * ξ i * ξ j) * (∑ i, ∑ j, P i j * H i j)
      + 2 * (∑ i, ∑ j, P i j * ξ i * ξ j) ^ 2) := by
    rw [key]; positivity
  exact nonneg_of_mul_nonneg_right hs (by positivity)

/-- The time derivative `v = ∂ₜw = k + e^{-2w}(Δw - κ)` of a chart solution, as a function. -/
noncomputable def vfun (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ) (κ : E → ℝ) (k : ℝ) (w : ℝ → E → ℝ) (t : ℝ) (z : E) :
    ℝ :=
  k + Real.exp (-2 * w t z) * (lapOp b P Γ (w t) z - κ z)

variable {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
  {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} {κ : E → ℝ} {k a T : ℝ} {w : ℝ → E → ℝ}

/-- `v = ∂ₜw` is smooth on `(a, T) × Ω`. -/
theorem vfun_smooth (hc : CoeffHyp b P Γ Ω) (hκ : ContDiffOn ℝ ∞ κ Ω)
    (hw : ChartSol b P Γ κ k Ω a T w) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => vfun b P Γ κ k w q.1 q.2) (Ioo a T ×ˢ Ω) := by
  exact Boch.V_smooth (V := vfun b P Γ κ k w) isOpen_Ioo hc.isOpen hw.1 hw.2

/-- `∂ₜv = e^{-2w} Δv - 2 v (v - k)`. -/
theorem vfun_evolution (hc : CoeffHyp b P Γ Ω) (hκ : ContDiffOn ℝ ∞ κ Ω)
    (hw : ChartSol b P Γ κ k Ω a T w) {t : ℝ} (ht : t ∈ Ioo a T) {z : E} (hz : z ∈ Ω) :
    HasDerivAt (fun s => vfun b P Γ κ k w s z)
      (Real.exp (-2 * w t z) * lapOp b P Γ (vfun b P Γ κ k w t) z
        - 2 * vfun b P Γ κ k w t z * (vfun b P Γ κ k w t z - k)) t := by
  have hU := hc.isOpen
  have hV : ∀ t ∈ Ioo a T, ∀ y ∈ Ω,
      HasDerivAt (fun s => w s y) (vfun b P Γ κ k w t y) t := hw.2
  have h1 : HasDerivAt (fun s => Real.exp (-2 * w s z))
      (Real.exp (-2 * w t z) * (-2 * vfun b P Γ κ k w t z)) t :=
    ((hV t ht z hz).const_mul (-2)).exp
  have h2 : HasDerivAt (fun s => lapOp b P Γ (w s) z) (lapOp b P Γ (vfun b P Γ κ k w t) z) t :=
    Boch.hasDerivAt_lapOp isOpen_Ioo hU hw.1 hV ht hz
  have h3 := (h1.mul (h2.sub_const (κ z))).const_add k
  have hv : vfun b P Γ κ k w t z = k + Real.exp (-2 * w t z) * (lapOp b P Γ (w t) z - κ z) := rfl
  refine h3.congr_deriv ?_
  rw [hv]
  ring

/-- Evolution of `p = |dw|²`:
`∂ₜp = e^{-2w}(Δp - 2|Hess w|² - 2⟨dw, dκ⟩ - R(dw, dw)) - 4 (v - k) p`. -/
theorem gradSq_evolution (hc : CoeffHyp b P Γ Ω) (hκ : ContDiffOn ℝ ∞ κ Ω)
    (hw : ChartSol b P Γ κ k Ω a T w) {t : ℝ} (ht : t ∈ Ioo a T) {z : E} (hz : z ∈ Ω) :
    HasDerivAt (fun s => gradSq b P (w s) z)
      (Real.exp (-2 * w t z) * (lapOp b P Γ (gradSq b P (w t)) z
          - 2 * hessSq b P Γ (w t) z
          - 2 * (∑ i, ∑ j, P i j z * dd (w t) (b i) z * dd κ (b j) z)
          - ∑ k', ∑ l, bochnerR b P Γ z k' l * dd (w t) (b k') z * dd (w t) (b l) z)
        - 4 * (vfun b P Γ κ k w t z - k) * gradSq b P (w t) z) t := by
  have hU := hc.isOpen
  have hV : ∀ t ∈ Ioo a T, ∀ y ∈ Ω,
      HasDerivAt (fun s => w s y) (vfun b P Γ κ k w t y) t := hw.2
  have hwt : ContDiffOn ℝ ∞ (w t) Ω := Boch.slice_smooth hw.1 ht
  have h := Boch.hasDerivAt_gradSq (b := b) (P := P) isOpen_Ioo hU hw.1 hV ht hz
  refine h.congr_deriv ?_
  have hdv : ∀ u, dd (vfun b P Γ κ k w t) u z
      = Real.exp (-2 * w t z) * (-2 * dd (w t) u z) * (lapOp b P Γ (w t) z - κ z)
        + Real.exp (-2 * w t z) * (dd (lapOp b P Γ (w t)) u z - dd κ u z) :=
    fun u => Boch.dd_vform k (Boch.diffAt hU hwt hz)
      (Boch.diffAt hU (Boch.lapOp_smooth hc hwt) hz) (Boch.diffAt hU hκ hz) u
  have hv : vfun b P Γ κ k w t z = k + Real.exp (-2 * w t z) * (lapOp b P Γ (w t) z - κ z) := rfl
  have hp : gradSq b P (w t) z = ∑ i, ∑ j, P i j z * dd (w t) (b i) z * dd (w t) (b j) z := rfl
  rw [bochner hc hwt hz]
  simp only [hdv]
  rw [hv, hp]
  simp only [Fin.sum_univ_two]
  rw [hc.P_symm 1 0 z hz]
  ring

/-- Evolution of `q = e^{-2w}|dw|²`, with `ξ = dw`, `H = Hess w`, `p = |dw|²`:
`∂ₜq = e^{-2w} Δq - 2e^{-4w} S - 2 k e^{-2w} p + 6 e^{-4w} κ p - 2 e^{-4w}⟨dw, dκ⟩
  - e^{-4w} R(dw, dw)`, where `S` is the nonnegative expression of `sqTerm_nonneg`. -/
theorem qfun_evolution (hc : CoeffHyp b P Γ Ω) (hκ : ContDiffOn ℝ ∞ κ Ω)
    (hw : ChartSol b P Γ κ k Ω a T w) {t : ℝ} (ht : t ∈ Ioo a T) {z : E} (hz : z ∈ Ω) :
    HasDerivAt (fun s => Real.exp (-2 * w s z) * gradSq b P (w s) z)
      (Real.exp (-2 * w t z) *
          lapOp b P Γ (fun y => Real.exp (-2 * w t y) * gradSq b P (w t) y) z
        - 2 * Real.exp (-4 * w t z) *
          ((∑ i, ∑ j, ∑ a', ∑ c, P i a' z * P j c z * hess b Γ (w t) z i j * hess b Γ (w t) z a' c)
            - 4 * (∑ i, ∑ j, ∑ k', ∑ l, P i j z * P k' l z * dd (w t) (b i) z * dd (w t) (b l) z
                * hess b Γ (w t) z j k')
            + 2 * gradSq b P (w t) z * (∑ i, ∑ j, P i j z * hess b Γ (w t) z i j)
            + 2 * gradSq b P (w t) z ^ 2)
        - 2 * k * Real.exp (-2 * w t z) * gradSq b P (w t) z
        + 6 * Real.exp (-4 * w t z) * κ z * gradSq b P (w t) z
        - 2 * Real.exp (-4 * w t z) * (∑ i, ∑ j, P i j z * dd (w t) (b i) z * dd κ (b j) z)
        - Real.exp (-4 * w t z) *
          ∑ k', ∑ l, bochnerR b P Γ z k' l * dd (w t) (b k') z * dd (w t) (b l) z) t := by
  have hU := hc.isOpen
  have hV : ∀ t ∈ Ioo a T, ∀ y ∈ Ω,
      HasDerivAt (fun s => w s y) (vfun b P Γ κ k w t y) t := hw.2
  have hwt : ContDiffOn ℝ ∞ (w t) Ω := Boch.slice_smooth hw.1 ht
  have h1 : HasDerivAt (fun s => Real.exp (-2 * w s z))
      (Real.exp (-2 * w t z) * (-2 * vfun b P Γ κ k w t z)) t :=
    ((hV t ht z hz).const_mul (-2)).exp
  have h2 := gradSq_evolution hc hκ hw ht hz
  refine (h1.mul h2).congr_deriv ?_
  have hE : ContDiffOn ℝ ∞ (fun y => Real.exp (-2 * w t y)) Ω := by fun_prop
  have hd0 : ∀ i j, DifferentiableAt ℝ (P i j) z := fun i j =>
    Boch.diffAt hU (hc.P_smooth i j) hz
  have he1 : ∀ i, DifferentiableAt ℝ (dd (w t) (b i)) z := fun i =>
    Boch.diffAt hU (Boch.cd_dd hU hwt _) hz
  rw [Boch.lapOp_mul hc hE (Boch.gradSq_smooth hc hwt) hz, Boch.lapOp_exp hc hwt (-2) hz]
  simp only [Boch.dd_exp_mul (Boch.diffAt hU hwt hz) (-2), Boch.dd_gradSq hd0 he1,
    hc.compat z hz]
  have hv : vfun b P Γ κ k w t z = k + Real.exp (-2 * w t z) * (lapOp b P Γ (w t) z - κ z) := rfl
  have hL : lapOp b P Γ (w t) z = ∑ i, ∑ j, P i j z *
      (dd (dd (w t) (b j)) (b i) z - ∑ k, Γ i j k z * dd (w t) (b k) z) := rfl
  have hp : gradSq b P (w t) z = ∑ i, ∑ j, P i j z * dd (w t) (b i) z * dd (w t) (b j) z := rfl
  have he4 : Real.exp (-4 * w t z) = Real.exp (-2 * w t z) * Real.exp (-2 * w t z) := by
    rw [← Real.exp_add]; ring_nf
  rw [hv]
  rw [hL, hp, he4]
  simp only [hessSq, hess, Fin.sum_univ_two]
  rw [hc.P_symm 1 0 z hz]
  ring

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
