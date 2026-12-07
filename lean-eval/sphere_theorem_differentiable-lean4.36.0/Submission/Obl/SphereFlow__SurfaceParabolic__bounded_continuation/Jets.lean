import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Defs

/-!
# Space-time jets of chart solutions

* `jet_representation`: every space-time derivative of a chart solution is a fixed smooth function
  (independent of the solution) of a spatial jet of the solution.

Proof outline (helpers are prefixed `jr`):
* `jr_partial_comm`: time and space derivatives of a smooth function on `ℝ × E` commute
  (symmetry of the second derivative); hence `∂ₜ Dⁱw = Dⁱ(∂ₜw)` (`jr_hasDerivAt_iteratedFDeriv`)
  and `(t, z) ↦ Dⁱ(w t) z` is smooth (`jr_contDiffOn_iteratedFDeriv`).
* `jr_step`, `jr_iter`: an abstract chain rule for maps `x ↦ Ψ (π x) (J r x)` along families of
  jet-valued maps whose derivatives are smooth functions of higher jets; it is applied to spatial
  jets (`jr_spatial_iter`, via `jr_hasFDerivAt_jet`) and to space-time jets of chart solutions,
  where the chart equation reads `∂ₜw = jrPhi z (jet 2 (w t) z)` (`jrPhi_jet`).
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Spatial jets of order `r`. -/
abbrev Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ) :=
  (i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin (i : ℕ) => E) ℝ

/-- The jet of order `r` of `f` at `z`. -/
noncomputable def jet (r : ℕ) (f : E → ℝ) (z : E) : Jet E r :=
  fun i => iteratedFDeriv ℝ i f z

section JetRepresentation

set_option linter.unusedSectionVars false

section Partial

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem jr_eventually_left {U : Set (ℝ × E)} (hU : IsOpen U) {t : ℝ} {z : E} (hq : (t, z) ∈ U) :
    ∀ᶠ s in 𝓝 t, (s, z) ∈ U :=
  ((continuous_id.prodMk continuous_const).continuousAt (x := t)).eventually_mem (hU.mem_nhds hq)

theorem jr_eventually_right {U : Set (ℝ × E)} (hU : IsOpen U) {t : ℝ} {z : E} (hq : (t, z) ∈ U) :
    ∀ᶠ y in 𝓝 z, (t, y) ∈ U :=
  ((continuous_const.prodMk continuous_id).continuousAt (x := z)).eventually_mem (hU.mem_nhds hq)

/-- Spatial partial derivative of a jointly differentiable function. -/
theorem jr_hasFDerivAt_right {g : ℝ → E → Y} {s : ℝ} {y : E}
    (hg : DifferentiableAt ℝ (fun q : ℝ × E => g q.1 q.2) (s, y)) :
    HasFDerivAt (g s)
      ((fderiv ℝ (fun q : ℝ × E => g q.1 q.2) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
  hg.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)

/-- Time partial derivative of a jointly differentiable function. -/
theorem jr_hasDerivAt_left {g : ℝ → E → Y} {s : ℝ} {y : E}
    (hg : DifferentiableAt ℝ (fun q : ℝ × E => g q.1 q.2) (s, y)) :
    HasDerivAt (fun s' => g s' y) (fderiv ℝ (fun q : ℝ × E => g q.1 q.2) (s, y) (1, 0)) s := by
  have h1 : HasDerivAt (fun s' : ℝ => (s', y)) ((1 : ℝ), (0 : E)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  exact hg.hasFDerivAt.comp_hasDerivAt s h1

/-- The derivative of a jointly differentiable function from its partial derivatives. -/
theorem jr_hasFDerivAt_of_partials {g : ℝ → E → Y} {t : ℝ} {z : E}
    (hg : DifferentiableAt ℝ (fun q : ℝ × E => g q.1 q.2) (t, z)) {a : Y} {B : E →L[ℝ] Y}
    (ht : HasDerivAt (fun s => g s z) a t) (hz : HasFDerivAt (g t) B z) :
    HasFDerivAt (fun q : ℝ × E => g q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight a + B.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (t, z) := by
  have h1 := ht.unique (jr_hasDerivAt_left hg)
  have h2 := hz.unique (jr_hasFDerivAt_right hg)
  convert hg.hasFDerivAt using 1
  ext p
  · simp [h1]
  · simp [h2]

/-- Time and space derivatives commute for smooth functions. -/
theorem jr_partial_comm {g : ℝ → E → Y} {U : Set (ℝ × E)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ (fun q : ℝ × E => g q.1 q.2) U) {t : ℝ} {z : E} (hq : (t, z) ∈ U) :
    HasDerivAt (fun s => fderiv ℝ (g s) z) (fderiv ℝ (fun y => deriv (fun s => g s y) t) z) t := by
  set G : ℝ × E → Y := fun q => g q.1 q.2 with hGdef
  have hdiff : ∀ q ∈ U, DifferentiableAt ℝ G q := fun q hq =>
    (hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hG' : ContDiffOn ℝ ∞ (fderiv ℝ G) U := hg.fderiv_of_isOpen hU le_rfl
  have hG'd : DifferentiableAt ℝ (fderiv ℝ G) (t, z) :=
    (hG'.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hsymm : IsSymmSndFDerivAt ℝ G (t, z) :=
    (hg.contDiffAt (hU.mem_nhds hq)).isSymmSndFDerivAt (by simp)
  set G2 := fderiv ℝ (fderiv ℝ G) (t, z) with hG2
  have hL : HasDerivAt (fun s => fderiv ℝ (g s) z)
      ((G2 (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) t := by
    have h1 : HasDerivAt (fun s => fderiv ℝ G (s, z)) (G2 (1, 0)) t :=
      jr_hasDerivAt_left (g := fun s y => fderiv ℝ G (s, y)) hG'd
    have h2 := h1.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ E))
    simp only [ContinuousLinearMap.comp_zero, add_zero] at h2
    apply h2.congr_of_eventuallyEq
    filter_upwards [jr_eventually_left hU hq] with s hs
    exact (jr_hasFDerivAt_right (hdiff _ hs)).fderiv
  have hR : fderiv ℝ (fun y => deriv (fun s => g s y) t) z =
      (G2.comp (ContinuousLinearMap.inr ℝ ℝ E)).flip ((1 : ℝ), (0 : E)) := by
    have h1 : HasFDerivAt (fun y => fderiv ℝ G (t, y)) (G2.comp (ContinuousLinearMap.inr ℝ ℝ E)) z :=
      jr_hasFDerivAt_right (g := fun s y => fderiv ℝ G (s, y)) hG'd
    have h2 := h1.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) z)
    simp only [ContinuousLinearMap.comp_zero, zero_add] at h2
    apply HasFDerivAt.fderiv
    apply h2.congr_of_eventuallyEq
    filter_upwards [jr_eventually_right hU hq] with y hy
    exact (jr_hasDerivAt_left (hdiff _ hy)).deriv
  rw [hR]
  convert hL using 1
  ext h
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]
  exact hsymm _ _

end Partial
section Abstract

/-- Truncation of jets. -/
noncomputable def jrTrunc {r s : ℕ} (h : r ≤ s) : Jet E s →L[ℝ] Jet E r :=
  ContinuousLinearMap.pi fun i : Fin (r + 1) =>
    ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin (s + 1) => ContinuousMultilinearMap ℝ (fun _ : Fin (i : ℕ) => E) ℝ)
      (Fin.castLE (by omega) i)

theorem jrTrunc_apply {r s : ℕ} (h : r ≤ s) (j : Jet E s) (i : Fin (r + 1)) :
    jrTrunc h j i = j (Fin.castLE (by omega) i) := rfl

theorem jrTrunc_jet {r s : ℕ} (h : r ≤ s) (f : E → ℝ) (z : E) :
    jrTrunc h (jet s f z) = jet r f z := rfl

theorem jr_contDiffOn_clm_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {f : ∀ i, Z → (X →L[ℝ] F i)} {s : Set Z} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) s) :
    ContDiffOn ℝ ∞ (fun z => ContinuousLinearMap.pi (fun i => f i z)) s := by
  have h : (fun z => ContinuousLinearMap.pi (fun i => f i z)) =
      fun z => ∑ i, (ContinuousLinearMap.single ℝ F i).comp (f i z) := by
    funext z
    ext x j
    simp [Finset.sum_apply]
  rw [h]
  exact ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (hf i)

theorem jrTrunc_contDiff {r s : ℕ} (h : r ≤ s) : ContDiff ℝ ∞ (jrTrunc (E := E) h) := by
  apply ContinuousLinearMap.contDiff

/-- Component `i` of the spatial derivative of jets. -/
noncomputable def jrSpaceAux (r : ℕ) (i : Fin (r + 1)) :
    Jet E (r + 1) →L[ℝ] (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin (i : ℕ) => E) ℝ) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin ((i : ℕ) + 1) => E) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin (r + 2) => ContinuousMultilinearMap ℝ (fun _ : Fin (i : ℕ) => E) ℝ)
      ⟨(i : ℕ) + 1, by omega⟩)

/-- The spatial derivative of jets: `jrSpace r j h i = (j (i + 1)) (h, ⋯)`. -/
noncomputable def jrSpace (r : ℕ) (j : Jet E (r + 1)) : E →L[ℝ] Jet E r :=
  ContinuousLinearMap.pi fun i => jrSpaceAux (E := E) r i j

theorem jrSpace_contDiff (r : ℕ) : ContDiff ℝ ∞ (jrSpace (E := E) r) := by
  rw [← contDiffOn_univ]
  refine jr_contDiffOn_clm_pi fun i => ?_
  have : ContDiff ℝ ∞ (jrSpaceAux (E := E) r i) := by apply ContinuousLinearMap.contDiff
  exact this.contDiffOn

theorem jrSpace_apply (r : ℕ) (j : Jet E (r + 1)) (h : E) (i : Fin (r + 1)) :
    jrSpace r j h i =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin ((i : ℕ) + 1) => E) ℝ
        (j ⟨(i : ℕ) + 1, by omega⟩) h := rfl

theorem jrSpace_jet (r : ℕ) (f : E → ℝ) (z : E) (i : Fin (r + 1)) :
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin (r + 1) => ContinuousMultilinearMap ℝ (fun _ : Fin (i : ℕ) => E) ℝ) i).comp
        (jrSpace r (jet (r + 1) f z)) = fderiv ℝ (iteratedFDeriv ℝ i f) z := by
  ext1 h
  show continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin ((i : ℕ) + 1) => E) ℝ
        (iteratedFDeriv ℝ ((i : ℕ) + 1) f z) h = _
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Spatial derivative of the jet map. -/
theorem jr_hasFDerivAt_jet {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ ∞ f z) (r : ℕ) :
    HasFDerivAt (jet r f) (jrSpace r (jet (r + 1) f z)) z := by
  rw [hasFDerivAt_pi']
  intro i
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ i f) z :=
    hf.differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top (i : ℕ))
  rw [jrSpace_jet]
  exact hd.hasFDerivAt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- One differentiation step for functions of jets. -/
theorem jr_step {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E}
    (hΩ : IsOpen Ω) (π : X →L[ℝ] E) {r s : ℕ} (hrs : r ≤ s) (L : E → Jet E s → (X →L[ℝ] Jet E r))
    (hL : ContDiffOn ℝ ∞ (fun q : E × Jet E s => L q.1 q.2) (Ω ×ˢ univ))
    {Ψ : E → Jet E r → F} (hΨ : ContDiffOn ℝ ∞ (fun q : E × Jet E r => Ψ q.1 q.2) (Ω ×ˢ univ)) :
    ∃ Ψ' : E → Jet E s → (X →L[ℝ] F),
      ContDiffOn ℝ ∞ (fun q : E × Jet E s => Ψ' q.1 q.2) (Ω ×ˢ univ) ∧
      ∀ (J₀ : X → Jet E r) (J₁ : X → Jet E s) (x : X), π x ∈ Ω →
        HasFDerivAt J₀ (L (π x) (J₁ x)) x → J₀ x = jrTrunc hrs (J₁ x) →
        HasFDerivAt (fun x => Ψ (π x) (J₀ x)) (Ψ' (π x) (J₁ x)) x := by
  set Ψu : E × Jet E r → F := fun q => Ψ q.1 q.2 with hΨu
  have hO : IsOpen (Ω ×ˢ (univ : Set (Jet E r))) := hΩ.prod isOpen_univ
  refine ⟨fun z j => (fderiv ℝ Ψu (z, jrTrunc hrs j)).comp
      ((ContinuousLinearMap.inl ℝ E (Jet E r)).comp π +
        (ContinuousLinearMap.inr ℝ E (Jet E r)).comp (L z j)), ?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fderiv ℝ Ψu) (Ω ×ˢ univ) := hΨ.fderiv_of_isOpen hO le_rfl
    have h2 : ContDiffOn ℝ ∞ (fun q : E × Jet E s => fderiv ℝ Ψu (q.1, jrTrunc hrs q.2))
        (Ω ×ˢ univ) :=
      h1.comp (contDiffOn_fst.prodMk ((jrTrunc_contDiff hrs).comp_contDiffOn contDiffOn_snd))
        (fun q hq => ⟨hq.1, trivial⟩)
    exact h2.clm_comp (contDiffOn_const.add (contDiffOn_const.clm_comp hL))
  · intro J₀ J₁ x hx hJ htr
    have hd : DifferentiableAt ℝ Ψu (π x, J₀ x) :=
      (hΨ.contDiffAt (hO.mem_nhds ⟨hx, trivial⟩)).differentiableAt (by simp)
    have hpair : HasFDerivAt (fun x => (π x, J₀ x))
        ((ContinuousLinearMap.inl ℝ E (Jet E r)).comp π +
          (ContinuousLinearMap.inr ℝ E (Jet E r)).comp (L (π x) (J₁ x))) x := by
      convert π.hasFDerivAt.prodMk hJ using 1
      ext1 v
      simp
    have := hd.hasFDerivAt.comp x hpair
    rw [htr] at this
    exact this

/-- Iterated differentiation of functions of jets. -/
theorem jr_iter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E}
    (hΩ : IsOpen Ω) (π : X →L[ℝ] E) (σ : ℕ → ℕ) (hσ : ∀ r, r ≤ σ r)
    (L : (r : ℕ) → E → Jet E (σ r) → (X →L[ℝ] Jet E r))
    (hL : ∀ r, ContDiffOn ℝ ∞ (fun q : E × Jet E (σ r) => L r q.1 q.2) (Ω ×ˢ univ)) (n : ℕ)
    {r : ℕ} {Ψ : E → Jet E r → F}
    (hΨ : ContDiffOn ℝ ∞ (fun q : E × Jet E r => Ψ q.1 q.2) (Ω ×ˢ univ)) :
    ∃ (r' : ℕ) (Ψ' : E → Jet E r' → ContinuousMultilinearMap ℝ (fun _ : Fin n => X) F),
      ContDiffOn ℝ ∞ (fun q : E × Jet E r' => Ψ' q.1 q.2) (Ω ×ˢ univ) ∧
      ∀ (U : Set X), IsOpen U → ∀ (J : (r : ℕ) → X → Jet E r), (∀ x ∈ U, π x ∈ Ω) →
        (∀ r, ∀ x ∈ U, HasFDerivAt (J r) (L r (π x) (J (σ r) x)) x) →
        (∀ r, ∀ x ∈ U, J r x = jrTrunc (hσ r) (J (σ r) x)) →
        ∀ x ∈ U, iteratedFDeriv ℝ n (fun x => Ψ (π x) (J r x)) x = Ψ' (π x) (J r' x) := by
  induction n with
  | zero =>
    refine ⟨r, fun z j => (continuousMultilinearCurryFin0 ℝ X F).symm (Ψ z j), ?_, ?_⟩
    · exact (continuousMultilinearCurryFin0 ℝ X F).symm.contDiff.comp_contDiffOn hΨ
    · intro U _ J _ _ _ x _
      rfl
  | succ n ih =>
    obtain ⟨r', Ψ', hΨ', hrep⟩ := ih
    obtain ⟨Ψ'', hΨ'', hstep⟩ := jr_step hΩ π (hσ r') (L r') (hL r') hΨ'
    refine ⟨σ r', fun z j =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => X) F).symm (Ψ'' z j), ?_, ?_⟩
    · exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => X) F).symm.contDiff.comp_contDiffOn
        hΨ''
    · intro U hU J hπ hJd hJt x hx
      have hev : iteratedFDeriv ℝ n (fun x => Ψ (π x) (J r x)) =ᶠ[𝓝 x]
          fun y => Ψ' (π y) (J r' y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hrep U hU J hπ hJd hJt y hy
      have hd := hstep (J r') (J (σ r')) x (hπ x hx) (hJd r' x hx) (hJt r' x hx)
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq, hd.fderiv]

/-- Iterated spatial derivatives of functions of jets. -/
theorem jr_spatial_iter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E}
    (hΩ : IsOpen Ω) (n : ℕ) {r : ℕ} {Ψ : E → Jet E r → F}
    (hΨ : ContDiffOn ℝ ∞ (fun q : E × Jet E r => Ψ q.1 q.2) (Ω ×ˢ univ)) :
    ∃ (r' : ℕ) (Ψ' : E → Jet E r' → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F),
      ContDiffOn ℝ ∞ (fun q : E × Jet E r' => Ψ' q.1 q.2) (Ω ×ˢ univ) ∧
      ∀ f : E → ℝ, ContDiffOn ℝ ∞ f Ω → ∀ z ∈ Ω,
        iteratedFDeriv ℝ n (fun z => Ψ z (jet r f z)) z = Ψ' z (jet r' f z) := by
  obtain ⟨r', Ψ', hΨ', hrep⟩ := jr_iter hΩ (ContinuousLinearMap.id ℝ E) (fun r => r + 1)
    (fun r => Nat.le_succ r) (fun r _ j => jrSpace r j)
    (fun r => (jrSpace_contDiff r).comp_contDiffOn contDiffOn_snd) n hΨ
  refine ⟨r', Ψ', hΨ', fun f hf z hz => ?_⟩
  exact hrep Ω hΩ (fun r => jet r f) (fun x hx => hx)
    (fun r x hx => jr_hasFDerivAt_jet (hf.contDiffAt (hΩ.mem_nhds hx)) r) (fun r x hx => rfl) z hz

end Abstract
section Joint

/-- Spatial derivatives of a jointly smooth function are jointly smooth. -/
theorem jr_contDiffOn_iteratedFDeriv {w : ℝ → E → ℝ} {U : Set (ℝ × E)} (hU : IsOpen U)
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) U) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => iteratedFDeriv ℝ i (w q.1) q.2) U := by
  induction i with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.contDiff.comp_contDiffOn hw
  | succ i ih =>
    have hd : ∀ q ∈ U, DifferentiableAt ℝ (fun q : ℝ × E => iteratedFDeriv ℝ i (w q.1) q.2) q :=
      fun q hq => (ih.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × E =>
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) ℝ).symm
          ((fderiv ℝ (fun q : ℝ × E => iteratedFDeriv ℝ i (w q.1) q.2) q).comp
            (ContinuousLinearMap.inr ℝ ℝ E))) U :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) ℝ).symm.contDiff.comp_contDiffOn
        ((ih.fderiv_of_isOpen hU le_rfl).clm_comp contDiffOn_const)
    refine h1.congr fun q hq => ?_
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    congr 1
    exact (jr_hasFDerivAt_right (g := fun s => iteratedFDeriv ℝ i (w s)) (s := q.1) (y := q.2)
      (hd q hq)).fderiv

/-- Time derivatives of spatial derivatives: `∂ₜ Dⁱw = Dⁱ(∂ₜw)`. -/
theorem jr_hasDerivAt_iteratedFDeriv {w V : ℝ → E → ℝ} {U : Set (ℝ × E)} (hU : IsOpen U)
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) U)
    (hV : ∀ q ∈ U, HasDerivAt (fun s => w s q.2) (V q.1 q.2) q.1) (i : ℕ) :
    ∀ q ∈ U, HasDerivAt (fun s => iteratedFDeriv ℝ i (w s) q.2)
      (iteratedFDeriv ℝ i (V q.1) q.2) q.1 := by
  induction i with
  | zero =>
    intro q hq
    exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
      q.1 (hV q hq)
  | succ i ih =>
    rintro ⟨t, z⟩ hq
    have hC := jr_partial_comm (g := fun s => iteratedFDeriv ℝ i (w s)) hU
      (jr_contDiffOn_iteratedFDeriv hU hw i) hq
    have hev : (fun y => deriv (fun s => iteratedFDeriv ℝ i (w s) y) t) =ᶠ[𝓝 z]
        iteratedFDeriv ℝ i (V t) := by
      filter_upwards [jr_eventually_right hU hq] with y hy
      exact (ih (t, y) hy).deriv
    rw [hev.fderiv_eq] at hC
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
      t hC

theorem jr_slice_contDiffOn {w : ℝ → E → ℝ} {U : Set (ℝ × E)} {Ω : Set E}
    (hw : ContDiffOn ℝ ∞ (fun q : ℝ × E => w q.1 q.2) U) {t : ℝ} (hΩU : ∀ y ∈ Ω, (t, y) ∈ U) :
    ContDiffOn ℝ ∞ (w t) Ω :=
  hw.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) hΩU

end Joint

section PDE

/-- Evaluations of jets of order two. -/
noncomputable def jrEv0 : Jet E 2 →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin 3 => ContinuousMultilinearMap ℝ (fun _ : Fin (i : ℕ) => E) ℝ) ⟨0, by norm_num⟩)

noncomputable def jrEv1 (v : E) : Jet E 2 →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ ![v]).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin 3 => ContinuousMultilinearMap ℝ (fun _ : Fin (i : ℕ) => E) ℝ) ⟨1, by norm_num⟩)

noncomputable def jrEv2 (u v : E) : Jet E 2 →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ ![u, v]).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin 3 => ContinuousMultilinearMap ℝ (fun _ : Fin (i : ℕ) => E) ℝ) ⟨2, by norm_num⟩)

theorem jrEv0_jet (f : E → ℝ) (z : E) : jrEv0 (jet 2 f z) = f z := rfl

theorem jrEv1_jet (f : E → ℝ) (z v : E) : jrEv1 v (jet 2 f z) = dd f v z := by
  show iteratedFDeriv ℝ 1 f z ![v] = fderiv ℝ f z v
  rw [iteratedFDeriv_one_apply]
  rfl

theorem jrEv2_jet {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ ∞ f z) (u v : E) :
    jrEv2 u v (jet 2 f z) = dd (dd f v) u z := by
  show iteratedFDeriv ℝ 2 f z ![u, v] = fderiv ℝ (fun x => fderiv ℝ f x v) z u
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z := (hf.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- The right-hand side of the chart equation as a function of the 2-jet. -/
noncomputable def jrPhi (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ) (κ : E → ℝ) (k : ℝ) (z : E) (j : Jet E 2) : ℝ :=
  k + Real.exp (-2 * jrEv0 j) *
    ((∑ i, ∑ l, P i l z * (jrEv2 (b i) (b l) j - ∑ m, Γ i l m z * jrEv1 (b m) j)) - κ z)

theorem jrPhi_jet (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ) (κ : E → ℝ) (k : ℝ) {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ ∞ f z) :
    jrPhi b P Γ κ k z (jet 2 f z) = k + Real.exp (-2 * f z) * (lapOp b P Γ f z - κ z) := by
  simp only [jrPhi, lapOp, jrEv0_jet, jrEv1_jet, jrEv2_jet hf]

theorem jrPhi_contDiffOn {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} (hc : CoeffHyp b P Γ Ω)
    {κ : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ Ω) (k : ℝ) :
    ContDiffOn ℝ ∞ (fun q : E × Jet E 2 => jrPhi b P Γ κ k q.1 q.2) (Ω ×ˢ univ) := by
  have hfst : MapsTo Prod.fst (Ω ×ˢ (univ : Set (Jet E 2))) Ω := fun q hq => hq.1
  have hP : ∀ i l, ContDiffOn ℝ ∞ (fun q : E × Jet E 2 => P i l q.1) (Ω ×ˢ univ) :=
    fun i l => (hc.P_smooth i l).comp contDiffOn_fst hfst
  have hΓ : ∀ i l m, ContDiffOn ℝ ∞ (fun q : E × Jet E 2 => Γ i l m q.1) (Ω ×ˢ univ) :=
    fun i l m => (hc.Γ_smooth i l m).comp contDiffOn_fst hfst
  have hκ' : ContDiffOn ℝ ∞ (fun q : E × Jet E 2 => κ q.1) (Ω ×ˢ univ) :=
    hκ.comp contDiffOn_fst hfst
  have hev0 : ContDiffOn ℝ ∞ (fun q : E × Jet E 2 => jrEv0 q.2) (Ω ×ˢ univ) := by
    have : ContDiff ℝ ∞ (jrEv0 (E := E)) := by apply ContinuousLinearMap.contDiff
    exact this.comp_contDiffOn contDiffOn_snd
  have hev1 : ∀ v : E, ContDiffOn ℝ ∞ (fun q : E × Jet E 2 => jrEv1 v q.2) (Ω ×ˢ univ) := by
    intro v
    have : ContDiff ℝ ∞ (jrEv1 (E := E) v) := by apply ContinuousLinearMap.contDiff
    exact this.comp_contDiffOn contDiffOn_snd
  have hev2 : ∀ u v : E, ContDiffOn ℝ ∞ (fun q : E × Jet E 2 => jrEv2 u v q.2) (Ω ×ˢ univ) := by
    intro u v
    have : ContDiff ℝ ∞ (jrEv2 (E := E) u v) := by apply ContinuousLinearMap.contDiff
    exact this.comp_contDiffOn contDiffOn_snd
  unfold jrPhi
  apply contDiffOn_const.add
  apply ContDiffOn.mul
  · exact Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hev0)
  · apply ContDiffOn.sub _ hκ'
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro l _
    apply (hP i l).mul
    apply (hev2 _ _).sub
    apply ContDiffOn.sum
    intro m _
    exact (hΓ i l m).mul (hev1 _)

end PDE

/-- Every space-time derivative of a chart solution is a fixed smooth function of its spatial jet
of some order. -/
theorem jet_representation {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} (hc : CoeffHyp b P Γ Ω)
    {κ : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ Ω) (k : ℝ) (n : ℕ) :
    ∃ (r : ℕ) (Ψ : E → Jet E r → ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × E) ℝ),
      ContDiffOn ℝ ∞ (fun q : E × Jet E r => Ψ q.1 q.2) (Ω ×ˢ univ) ∧
      ∀ (a T : ℝ) (w : ℝ → E → ℝ), ChartSol b P Γ κ k Ω a T w →
        ∀ t ∈ Ioo a T, ∀ z ∈ Ω,
          iteratedFDeriv ℝ n (fun q : ℝ × E => w q.1 q.2) (t, z) = Ψ z (jet r (w t) z) := by
  have hΩ : IsOpen Ω := hc.isOpen
  have hPhi := jrPhi_contDiffOn hc hκ k
  choose R Φ' hΦs hΦ' using fun i : ℕ =>
    jr_spatial_iter (F := ℝ) (Ψ := jrPhi b P Γ κ k) hΩ i hPhi
  set σ : ℕ → ℕ := fun r => r + 1 + ∑ i ∈ Finset.range (r + 1), R i with hσdef
  have hσ1 : ∀ r, r + 1 ≤ σ r := fun r => Nat.le_add_right _ _
  have hσR : ∀ r (i : Fin (r + 1)), R i ≤ σ r := fun r i =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 i.2)).trans
      (Nat.le_add_left _ _)
  have hσ : ∀ r, r ≤ σ r := fun r => (Nat.le_succ r).trans (hσ1 r)
  let A : (r : ℕ) → E → Jet E (σ r) → Jet E r := fun r z j i => Φ' i z (jrTrunc (hσR r i) j)
  let L : (r : ℕ) → E → Jet E (σ r) → ((ℝ × E) →L[ℝ] Jet E r) := fun r z j =>
    (ContinuousLinearMap.fst ℝ ℝ E).smulRight (A r z j) +
      (jrSpace r (jrTrunc (hσ1 r) j)).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hA : ∀ r, ContDiffOn ℝ ∞ (fun q : E × Jet E (σ r) => A r q.1 q.2) (Ω ×ˢ univ) := by
    intro r
    refine contDiffOn_pi.2 fun i => ?_
    exact (hΦs i).comp (contDiffOn_fst.prodMk
      ((jrTrunc_contDiff (hσR r i)).comp_contDiffOn contDiffOn_snd)) (fun q hq => ⟨hq.1, trivial⟩)
  have hL : ∀ r, ContDiffOn ℝ ∞ (fun q : E × Jet E (σ r) => L r q.1 q.2) (Ω ×ˢ univ) := by
    intro r
    exact (contDiffOn_const.smulRight (hA r)).add
      (((jrSpace_contDiff r).comp_contDiffOn
        ((jrTrunc_contDiff (hσ1 r)).comp_contDiffOn contDiffOn_snd)).clm_comp contDiffOn_const)
  let Ψ0 : E → Jet E 0 → ℝ := fun _ j => continuousMultilinearCurryFin0 ℝ E ℝ (j 0)
  have hΨ0 : ContDiffOn ℝ ∞ (fun q : E × Jet E 0 => Ψ0 q.1 q.2) (Ω ×ˢ univ) := by
    have h0 : ContDiff ℝ ∞ (fun j : Jet E 0 => continuousMultilinearCurryFin0 ℝ E ℝ (j 0)) := by
      have : ContDiff ℝ ∞ (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun i : Fin 1 => ContinuousMultilinearMap ℝ (fun _ : Fin (i : ℕ) => E) ℝ) 0) := by
        apply ContinuousLinearMap.contDiff
      exact (continuousMultilinearCurryFin0 ℝ E ℝ).contDiff.comp this
    exact h0.comp_contDiffOn contDiffOn_snd
  obtain ⟨r', Ψ', hΨ's, hrep⟩ :=
    jr_iter hΩ (ContinuousLinearMap.snd ℝ ℝ E) σ hσ L hL n (Ψ := Ψ0) hΨ0
  refine ⟨r', Ψ', hΨ's, ?_⟩
  intro a T w hw t ht z hz
  have hU : IsOpen (Ioo a T ×ˢ Ω) := isOpen_Ioo.prod hΩ
  have hwt : ∀ s ∈ Ioo a T, ContDiffOn ℝ ∞ (w s) Ω := fun s hs =>
    jr_slice_contDiffOn hw.1 (fun y hy => ⟨hs, hy⟩)
  have hV : ∀ q ∈ Ioo a T ×ˢ Ω,
      HasDerivAt (fun s => w s q.2) (jrPhi b P Γ κ k q.2 (jet 2 (w q.1) q.2)) q.1 := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    rw [jrPhi_jet b P Γ κ k ((hwt s hs).contDiffAt (hΩ.mem_nhds hy))]
    exact hw.2 s hs y hy
  have hJd : ∀ r, ∀ q ∈ Ioo a T ×ˢ Ω, HasFDerivAt (fun q : ℝ × E => jet r (w q.1) q.2)
      (L r q.2 (jet (σ r) (w q.1) q.2)) q := by
    rintro r ⟨s, y⟩ ⟨hs, hy⟩
    rw [hasFDerivAt_pi']
    intro i
    have hdiff : DifferentiableAt ℝ (fun q : ℝ × E => iteratedFDeriv ℝ i (w q.1) q.2) (s, y) :=
      ((jr_contDiffOn_iteratedFDeriv hU hw.1 i).contDiffAt (hU.mem_nhds ⟨hs, hy⟩)).differentiableAt
        (by simp)
    have ht' := jr_hasDerivAt_iteratedFDeriv (V := fun s y => jrPhi b P Γ κ k y (jet 2 (w s) y))
      hU hw.1 hV i (s, y) ⟨hs, hy⟩
    have hz' : HasFDerivAt (iteratedFDeriv ℝ i (w s)) (fderiv ℝ (iteratedFDeriv ℝ i (w s)) y) y :=
      (((hwt s hs).contDiffAt (hΩ.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top (i : ℕ))).hasFDerivAt
    have key := jr_hasFDerivAt_of_partials (g := fun s => iteratedFDeriv ℝ i (w s)) hdiff ht' hz'
    have e1 : Φ' i y (jrTrunc (hσR r i) (jet (σ r) (w s) y)) =
        iteratedFDeriv ℝ i (fun y => jrPhi b P Γ κ k y (jet 2 (w s) y)) y :=
      (hΦ' i (w s) (hwt s hs) y hy).symm
    refine key.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    have e2 : jrSpace r (jrTrunc (hσ1 r) (jet (σ r) (w s) y)) p.2 i =
        fderiv ℝ (iteratedFDeriv ℝ i (w s)) y p.2 := by
      rw [jrTrunc_jet, ← jrSpace_jet r (w s) y i]
      rfl
    show p.1 • iteratedFDeriv ℝ i (fun y => jrPhi b P Γ κ k y (jet 2 (w s) y)) y +
        fderiv ℝ (iteratedFDeriv ℝ i (w s)) y p.2 =
      p.1 • Φ' i y (jrTrunc (hσR r i) (jet (σ r) (w s) y)) +
        jrSpace r (jrTrunc (hσ1 r) (jet (σ r) (w s) y)) p.2 i
    rw [e1, e2]
  have := hrep (Ioo a T ×ˢ Ω) hU (fun r q => jet r (w q.1) q.2) (fun q hq => hq.2) hJd
    (fun r q _ => rfl) (t, z) ⟨ht, hz⟩
  exact this

end JetRepresentation

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
