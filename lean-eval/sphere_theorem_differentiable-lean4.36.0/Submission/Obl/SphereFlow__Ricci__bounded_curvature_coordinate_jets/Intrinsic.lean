import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.ChartRing
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.LinAlgT
import Submission.Seed.SphereBridge

/-!
# The intrinsic norm of `∇ᵐ Rm`

`uI m t q = |∇ᵐ Rm|²` at time `t` and point `q`, defined without reference to a chart. In every
chart it is given by the coordinate formula `inner P (N m) (N m)` of `chartData`.

## Proof outline

* `Tc x₀ m t y v` is the multilinear form on `T_y M` whose coefficients in the coordinate frame of
  the chart at `x₀` are the values of `(chartData b hF x₀).N m` at `(t, φ₀ y)`.
* `step`: for smooth vector fields `W`, `Tc x₀ (m+1)` evaluated at `(v, W y)` is
  `v (Tc x₀ m (W)) - Σₗ Tc x₀ m (…, ∇ᵥ Wₗ, …)`. This uses the coordinate formula of the
  connection (`kap_cov`, via the difference with the flat connection of the chart, and Koszul's
  formula `CrlGood.koszul`) and the product rule in the chart (`fderiv_mlin`), and reduces to the
  algebraic identity `step_alg`.
* `chart_indep`: by induction on `m`, `Tc x₀ m t y = Tc y m t y` for every chart `x₀`
  (the case `m = 0` is `Rm` itself, `Tc_zero`).
* The norm is then independent of the frame (`inner_basis_indep`).
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
namespace Shi

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open LocAlg

/-! ### Helpers (namespace `Intr`) -/

namespace Intr

section Lin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  (b : Module.Basis (Fin n) ℝ E)

/-- The multilinear form with coefficients `s` in the basis `b`. -/
noncomputable def mlin {k : ℕ} (s : (Fin k → Fin n) → ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => E) ℝ :=
  ∑ J, s J • (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap (fun l => b.coord (J l))

theorem mlin_apply {k : ℕ} (s : (Fin k → Fin n) → ℝ) (w : Fin k → E) :
    mlin b s w = ∑ J, s J * ∏ l, b.repr (w l) (J l) := by
  simp [mlin, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]

theorem prod_repr_basis {k : ℕ} (I J : Fin k → Fin n) :
    ∏ l, b.repr (b (I l)) (J l) = if I = J then 1 else 0 := by
  classical
  simp only [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h
  · subst h; simp
  · obtain ⟨l, hl⟩ : ∃ l, I l ≠ J l := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

theorem mlin_basis {k : ℕ} (s : (Fin k → Fin n) → ℝ) (I : Fin k → Fin n) :
    mlin b s (fun l => b (I l)) = s I := by
  rw [mlin_apply]
  simp only [prod_repr_basis]
  simp

theorem ml_expand {k : ℕ} (Φ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => E) ℝ) (w : Fin k → E) :
    Φ w = ∑ J : Fin k → Fin n, Φ (fun l => b (J l)) * ∏ l, b.repr (w l) (J l) := by
  conv_lhs => rw [show w = fun l => ∑ j, b.repr (w l) j • b j from
    funext fun l => (b.sum_repr (w l)).symm]
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  simp only [RingHom.id_apply]
  rw [mul_comm]

theorem ml_eq_mlin {k : ℕ} (Φ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => E) ℝ) :
    Φ = mlin b (fun J => Φ (fun l => b (J l))) := by
  ext w
  rw [ml_expand b Φ w, mlin_apply]

/-- The Christoffel form `(u, w) ↦ Γ(u, w)` in coordinates, linear in `w`. -/
noncomputable def gamL (Γc : Fin n → Fin n → Fin n → ℝ) (u : E) : E →ₗ[ℝ] E :=
  ∑ a, ∑ c, ∑ p, (b.repr u a * Γc p a c) • (b.coord c).smulRight (b p)

theorem gamL_apply (Γc : Fin n → Fin n → Fin n → ℝ) (u w : E) :
    gamL b Γc u w = ∑ a, ∑ c, ∑ p, (b.repr u a * b.repr w c * Γc p a c) • b p := by
  simp only [gamL, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, Module.Basis.coord_apply, smul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun p _ => ?_
  congr 1
  ring

theorem gamL_basis (Γc : Fin n → Fin n → Fin n → ℝ) (u : E) (c : Fin n) :
    gamL b Γc u (b c) = ∑ a, ∑ p, (b.repr u a * Γc p a c) • b p := by
  classical
  rw [gamL_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    simp [Ne.symm hc']
  · simp

theorem update_basis {k : ℕ} (J : Fin k → Fin n) (l : Fin k) (p : Fin n) :
    Function.update (fun i => b (J i)) l (b p) = fun i => b (Function.update J l p i) := by
  funext i
  by_cases h : i = l
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem cons_basis {k : ℕ} (a : Fin n) (J : Fin k → Fin n) :
    (Fin.cons (b a) (fun i => b (J i)) : Fin (k + 1) → E) =
      fun i => b ((Fin.cons a J : Fin (k + 1) → Fin n) i) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp

theorem ml_update_sum {k : ℕ} (Φ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => E) ℝ) (w : Fin k → E)
    (l : Fin k) {ι : Type*} (s : Finset ι) (x : ι → ℝ) (v : ι → E) :
    Φ (Function.update w l (∑ i ∈ s, x i • v i)) =
      ∑ i ∈ s, x i * Φ (Function.update w l (v i)) := by
  classical
  have h := map_sum (Φ.toLinearMap w l) (fun i => x i • v i) s
  simp only [MultilinearMap.toLinearMap_apply, map_smul, smul_eq_mul] at h
  exact h

/-- The algebraic core of the coordinate formula for one covariant derivative. -/
theorem step_alg {k : ℕ} (s : (Fin k → Fin n) → ℝ) (s' : (Fin (k + 1) → Fin n) → ℝ)
    (ds : (Fin k → Fin n) → E →L[ℝ] ℝ) (Γc : Fin n → Fin n → Fin n → ℝ)
    (hs' : ∀ a J, s' (Fin.cons a J) =
      ds J (b a) - ∑ l, ∑ p, Γc p a (J l) * s (Function.update J l p))
    (u : E) (β : Fin k → E) :
    mlin b s' (Fin.cons u β) = ∑ J, ds J u * ∏ l, b.repr (β l) (J l) -
      ∑ l, mlin b s (Function.update β l (gamL b Γc u (β l))) := by
  classical
  let Φ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => E) ℝ :=
    mlin b (fun J => ds J u) - ∑ l, (mlin b s).compLinearMap
      (Function.update (fun _ => LinearMap.id) l (gamL b Γc u))
  have hΦ : ∀ β, Φ β = mlin b (fun J => ds J u) β -
      ∑ l, mlin b s (Function.update β l (gamL b Γc u (β l))) := by
    intro β
    simp only [Φ, _root_.sub_apply, _root_.sum_apply, MultilinearMap.compLinearMap_apply]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    funext l'
    by_cases h : l' = l
    · subst h; simp
    · simp [Function.update_of_ne h]
  have key : (mlin b s').curryLeft u = Φ := by
    refine Module.Basis.ext_multilinear (fun _ => b) fun J => ?_
    rw [hΦ, mlin_basis]
    conv_lhs => rw [← b.sum_repr u]
    rw [map_sum, _root_.sum_apply]
    simp only [map_smul, _root_.smul_apply, MultilinearMap.curryLeft_apply,
      cons_basis, mlin_basis, hs', smul_eq_mul]
    have h1 : ds J u = ∑ a, b.repr u a * ds J (b a) := by
      conv_lhs => rw [← b.sum_repr u]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    have h2 : ∀ l, mlin b s (Function.update (fun i => b (J i)) l (gamL b Γc u (b (J l)))) =
        ∑ a, b.repr u a * ∑ p, Γc p a (J l) * s (Function.update J l p) := by
      intro l
      rw [gamL_basis]
      simp only [← Finset.sum_product']
      rw [ml_update_sum]
      simp only [update_basis, mlin_basis]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [h1]
    simp only [h2]
    rw [Finset.sum_comm (f := fun l a => b.repr u a * _)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_sub, Finset.mul_sum]
  rw [← MultilinearMap.curryLeft_apply, key, hΦ, mlin_apply]


/-- The multilinear form `(v₀, v₁, v₂, v₃) ↦ B (Rq v₀ v₁ v₂) v₃`. -/
noncomputable def rmML (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (Rq : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => E) ℝ where
  toFun v := B (Rq (v 0) (v 1) (v 2)) (v 3)
  map_update_add' v i x y := by
    fin_cases i <;> simp [Fin.ext_iff]
  map_update_smul' v i a x := by
    fin_cases i <;> simp [Fin.ext_iff]

theorem rmML_apply (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (Rq : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (v : Fin 4 → E) :
    rmML B Rq v = B (Rq (v 0) (v 1) (v 2)) (v 3) := rfl

theorem prod_update_eq {k : ℕ} {β : Type*} (f : Fin k → β → ℝ) (w : Fin k → β) (l : Fin k)
    (x : β) :
    ∏ l', f l' (Function.update w l x l') =
      (∏ l' ∈ Finset.univ.erase l, f l' (w l')) * f l x := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun l' hl' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]

theorem mlin_update {k : ℕ} (s : (Fin k → Fin n) → ℝ) (w : Fin k → E) (l : Fin k) (x : E) :
    mlin b s (Function.update w l x) =
      ∑ J, s J * ((∏ l' ∈ Finset.univ.erase l, b.repr (w l') (J l')) * b.repr x (J l)) := by
  rw [mlin_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [prod_update_eq (fun l' y => b.repr y (J l'))]

end Lin

section Calc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  (b : Module.Basis (Fin n) ℝ E)

theorem fderiv_mlin {k : ℕ} (σ : (Fin k → Fin n) → E → ℝ) (om : Fin k → E → E) {z₀ : E}
    (hσ : ∀ J, DifferentiableAt ℝ (σ J) z₀) (hom : ∀ l, DifferentiableAt ℝ (om l) z₀) (u : E) :
    fderiv ℝ (fun z => mlin b (fun J => σ J z) (fun l => om l z)) z₀ u =
      ∑ J, fderiv ℝ (σ J) z₀ u * ∏ l, b.repr (om l z₀) (J l) +
      ∑ l, mlin b (fun J => σ J z₀)
        (Function.update (fun l => om l z₀) l (fderiv ℝ (om l) z₀ u)) := by
  classical
  let cf : Fin n → E →L[ℝ] ℝ := fun j => LinearMap.toContinuousLinearMap (b.coord j)
  have hcf : ∀ j x, cf j x = b.repr x j := fun j x => rfl
  have hF : (fun z => mlin b (fun J => σ J z) (fun l => om l z)) =
      fun z => ∑ J, σ J z * ∏ l, cf (J l) (om l z) := by
    funext z; rw [mlin_apply]; rfl
  have hd : HasFDerivAt (fun z => ∑ J, σ J z * ∏ l, cf (J l) (om l z)) _ z₀ :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun J _ => (hσ J).hasFDerivAt.fun_mul
      (HasFDerivAt.finsetProd (u := Finset.univ)
        fun l _ => (cf (J l)).hasFDerivAt.comp z₀ (hom l).hasFDerivAt)
  rw [hF, hd.fderiv]
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, hcf]
  simp only [mlin_update, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun J _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.mul_sum]

theorem differentiableAt_mlin {k : ℕ} (σ : (Fin k → Fin n) → E → ℝ) (om : Fin k → E → E)
    {z₀ : E} (hσ : ∀ J, DifferentiableAt ℝ (σ J) z₀) (hom : ∀ l, DifferentiableAt ℝ (om l) z₀) :
    DifferentiableAt ℝ (fun z => mlin b (fun J => σ J z) (fun l => om l z)) z₀ := by
  classical
  let cf : Fin n → E →L[ℝ] ℝ := fun j => LinearMap.toContinuousLinearMap (b.coord j)
  have hF : (fun z => mlin b (fun J => σ J z) (fun l => om l z)) =
      fun z => ∑ J, σ J z * ∏ l, cf (J l) (om l z) := by
    funext z; rw [mlin_apply]; rfl
  have hd : HasFDerivAt (fun z => ∑ J, σ J z * ∏ l, cf (J l) (om l z)) _ z₀ :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun J _ => (hσ J).hasFDerivAt.fun_mul
      (HasFDerivAt.finsetProd (u := Finset.univ)
        fun l _ => (cf (J l)).hasFDerivAt.comp z₀ (hom l).hasFDerivAt)
  rw [hF]
  exact hd.differentiableAt

end Calc

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : Flow T g c R)

variable (I) in
/-- The coordinates of tangent vectors in the chart at `x₀`. -/
noncomputable def kap (x₀ y : M) : TangentSpace I y →L[ℝ] E :=
  (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt ℝ y

theorem kap_frame {x₀ y : M} (hy : y ∈ (chartAt H x₀).source) (u : E) :
    kap I x₀ y (frameMap I x₀ y u) = u :=
  (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt_symmL
    (mem_baseSet_of_mem_chart hy) u

theorem frame_kap {x₀ y : M} (hy : y ∈ (chartAt H x₀).source) (v : TangentSpace I y) :
    frameMap I x₀ y (kap I x₀ y v) = v :=
  (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL_continuousLinearMapAt
    (mem_baseSet_of_mem_chart hy) v

/-- The chain rule through the chart at `x₀`. -/
theorem mvfderiv_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {x₀ y : M}
    (hy : y ∈ (chartAt H x₀).source) {f : E → F}
    (hf : DifferentiableAt ℝ f (extChartAt I x₀ y)) {G : M → F}
    (hG : G =ᶠ[𝓝 y] f ∘ extChartAt I x₀) (v : TangentSpace I y) :
    mvfderiv I G y v = fderiv ℝ f (extChartAt I x₀ y) (kap I x₀ y v) := by
  have h1 : mvfderiv I G y = mvfderiv I (f ∘ extChartAt I x₀) y := by
    simp only [mvfderiv]
    rw [hG.mfderiv_eq]
    rfl
  conv_lhs => rw [← frame_kap hy v]
  rw [h1, mvfderiv_comp_apply y hf.mdifferentiableAt (mdifferentiableAt_extChartAt hy),
    crl_mfderiv_frame hy (kap I x₀ y v), mvfderiv_eq_fderiv]
  rfl

variable (I) in
/-- The coordinates of a vector field in the chart at `x₀`. -/
noncomputable def coordF (x₀ : M) (Y : (y : M) → TangentSpace I y) (y : M) : E :=
  kap I x₀ y (Y y)

theorem coordF_eventuallyEq {x₀ y : M} (hy : y ∈ (chartAt H x₀).source)
    (Y : (y : M) → TangentSpace I y) :
    coordF I x₀ Y =ᶠ[𝓝 y] fun y' =>
      ((trivializationAt E (TangentSpace I : M → Type _) x₀) (TotalSpace.mk' E y' (Y y'))).2 := by
  filter_upwards [(trivializationAt E (TangentSpace I : M → Type _) x₀).open_baseSet.mem_nhds
    (mem_baseSet_of_mem_chart hy)] with y' hy'
  simp only [coordF, kap, Trivialization.continuousLinearMapAt_apply,
    Trivialization.linearMapAt_apply, hy', ite_true]

theorem coordF_contMDiffAt {x₀ y : M} (hy : y ∈ (chartAt H x₀).source)
    {Y : (y : M) → TangentSpace I y}
    (hY : ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y)) y) :
    ContMDiffAt I 𝓘(ℝ, E) ∞ (coordF I x₀ Y) y := by
  have h := ((trivializationAt E (TangentSpace I : M → Type _) x₀).contMDiffAt_section_iff
    (mem_baseSet_of_mem_chart hy)).mp hY
  exact h.congr_of_eventuallyEq (coordF_eventuallyEq hy Y)

theorem coordF_mdiffAt {x₀ y : M} (hy : y ∈ (chartAt H x₀).source)
    {Y : (y : M) → TangentSpace I y}
    (hY : MDiffAt (T% Y) y) :
    MDiffAt (coordF I x₀ Y) y := by
  have h := ((trivializationAt E (TangentSpace I : M → Type _) x₀).mdifferentiableAt_section_iff
    I Y (mem_baseSet_of_mem_chart hy)).mp hY
  exact h.congr_of_eventuallyEq (coordF_eventuallyEq hy Y)

theorem coordF_chart_diff {x₀ y : M} (hy : y ∈ (chartAt H x₀).source)
    {Y : (y : M) → TangentSpace I y}
    (hY : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y))) :
    DifferentiableAt ℝ (fun z => coordF I x₀ Y ((extChartAt I x₀).symm z)) (extChartAt I x₀ y) := by
  have hy' : y ∈ (extChartAt I x₀).source := by simpa using hy
  have hz : extChartAt I x₀ y ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hy'
  have hψ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm (extChartAt I x₀ y) :=
    (contMDiffWithinAt_extChartAt_symm_target x₀ hz).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)
  have hC : ContMDiffAt I 𝓘(ℝ, E) ∞ (coordF I x₀ Y)
      ((extChartAt I x₀).symm (extChartAt I x₀ y)) := by
    rw [(extChartAt I x₀).left_inv hy']
    exact coordF_contMDiffAt hy (hY y)
  exact (contMDiffAt_iff_contDiffAt.mp (hC.comp _ hψ)).differentiableAt (by simp)

theorem extU_slice_diff (x₀ : M) (h : smoothAlg (Vc I T x₀)) {t : ℝ} {z : E}
    (hz : (t, z) ∈ Vc I T x₀) :
    DifferentiableAt ℝ (fun z' => extU (Vc I T x₀) h.1 (t, z')) z := by
  have h1 : DifferentiableAt ℝ (extU (Vc I T x₀) h.1) (t, z) :=
    smooth_differentiableAt (isOpen_Vc x₀) h.2 hz
  exact h1.comp z ((differentiableAt_const t).prodMk differentiableAt_id)

theorem d_val_slice (x₀ : M) (k : Fin n) (h : smoothAlg (Vc I T x₀)) {t : ℝ} {z : E}
    (hz : (t, z) ∈ Vc I T x₀) :
    ((chartData b hF x₀).d k h).1 ⟨(t, z), hz⟩ =
      fderiv ℝ (fun z' => extU (Vc I T x₀) h.1 (t, z')) z (b k) := by
  rw [chartData_d_val]
  have h1 : HasFDerivAt (extU (Vc I T x₀) h.1) (fderiv ℝ (extU (Vc I T x₀) h.1) (t, z)) (t, z) :=
    (smooth_differentiableAt (isOpen_Vc x₀) h.2 hz).hasFDerivAt
  have hι : HasFDerivAt (fun z' : E => ((t, z') : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
    hasFDerivAt_prodMk_right t z
  have h2 : HasFDerivAt (fun z' => extU (Vc I T x₀) h.1 (t, z'))
      ((fderiv ℝ (extU (Vc I T x₀) h.1) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z :=
    h1.comp z hι
  rw [h2.fderiv]
  rfl

/-- The coefficients of `∇ᵐ Rm` in the chart at `x₀`, as functions of `(t, z)`. -/
noncomputable def sval (x₀ : M) (m : ℕ) (J : Fin (m + 4) → Fin n) (t : ℝ) (z : E) : ℝ :=
  extU (Vc I T x₀) ((chartData b hF x₀).N m J).1 (t, z)

/-- The Christoffel symbols in the chart at `x₀`, as functions of `(t, z)`. -/
noncomputable def Gam (x₀ : M) (t : ℝ) (z : E) (p a c : Fin n) : ℝ :=
  extU (Vc I T x₀) ((chartData b hF x₀).Γ p a c).1 (t, z)

/-- The tensor `∇ᵐ Rm` at `y`, computed in the chart at `x₀`. -/
noncomputable def Tc (x₀ : M) (m : ℕ) (t : ℝ) (y : M) (v : Fin (m + 4) → TangentSpace I y) :
    ℝ :=
  mlin b (fun J => sval b hF x₀ m J t (extChartAt I x₀ y)) (fun l => kap I x₀ y (v l))

theorem extU_mem {U : Set (ℝ × E)} (h : U → ℝ) {p : ℝ × E} (hp : p ∈ U) :
    extU U h p = h ⟨p, hp⟩ := by
  simp [extU, hp]

theorem sval_succ (x₀ : M) (m : ℕ) {t : ℝ} {z : E} (hz : (t, z) ∈ Vc I T x₀) (a : Fin n)
    (J : Fin (m + 4) → Fin n) :
    sval b hF x₀ (m + 1) (Fin.cons a J) t z =
      fderiv ℝ (fun z' => sval b hF x₀ m J t z') z (b a) -
        ∑ l, ∑ p, Gam b hF x₀ t z p a (J l) * sval b hF x₀ m (Function.update J l p) t z := by
  have hN : (chartData b hF x₀).N (m + 1) (Fin.cons a J) =
      (chartData b hF x₀).d a ((chartData b hF x₀).N m J) -
        ∑ l, ∑ p, (chartData b hF x₀).Γ p a (J l) *
          (chartData b hF x₀).N m (Function.update J l p) := by
    simp only [RFData.N, nab, cov, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ]
    rfl
  simp only [sval, Gam, extU_mem _ hz, hN]
  push_cast
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply]
  rw [d_val_slice b hF x₀ a _ hz]


/-- The flat covariant derivative of the chart at `x₀`. -/
noncomputable def flatD (x₀ : M) (Y : (y : M) → TangentSpace I y) (y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y :=
  (frameMap I x₀ y).comp (mvfderiv I (coordF I x₀ Y) y)

theorem mem_source_of_baseSet {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet) :
    x ∈ (chartAt H x₀).source := by
  rwa [TangentBundle.trivializationAt_baseSet] at hx

theorem isCov_flatD (x₀ : M) :
    IsCovariantDerivativeOn E (flatD (I := I) x₀)
      (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet := by
  constructor
  · intro X Y x hX hY hx
    have hx' := mem_source_of_baseSet hx
    have he : coordF I x₀ (X + Y) = coordF I x₀ X + coordF I x₀ Y := by
      funext y; simp only [coordF, Pi.add_apply, map_add]
    unfold flatD
    rw [he, mvfderiv_add (coordF_mdiffAt hx' hX) (coordF_mdiffAt hx' hY),
      ContinuousLinearMap.comp_add]
  · intro Y f x hY hf hx
    have hx' := mem_source_of_baseSet hx
    have he : coordF I x₀ (f • Y) = f • coordF I x₀ Y := by
      funext y; simp only [coordF, Pi.smul_apply', map_smul]
    unfold flatD
    rw [he, mvfderiv_smul hf (coordF_mdiffAt hx' hY)]
    ext v
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
    rw [show frameMap I x₀ x (coordF I x₀ Y x) = Y x from frame_kap hx' (Y x)]

variable (c) in
/-- The difference between the connection `c t` and the flat connection of the chart at `x₀`. -/
noncomputable def difC (t : ℝ) (x₀ y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y :=
  ((c t).isCovariantDerivativeOn
    (s := (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet)).difference
      (isCov_flatD x₀) y

theorem kap_cov (t : ℝ) {x₀ y : M} (hy : y ∈ (chartAt H x₀).source)
    {W : (y : M) → TangentSpace I y} (hW : MDiffAt (T% W) y) (v : TangentSpace I y) :
    kap I x₀ y ((c t) W y v) =
      mvfderiv I (coordF I x₀ W) y v + kap I x₀ y (difC c t x₀ y (W y) v) := by
  have hb := mem_baseSet_of_mem_chart (I := I) hy
  have h := IsCovariantDerivativeOn.difference_apply ((c t).isCovariantDerivativeOn
    (s := (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet)) (isCov_flatD x₀) hb hW
  have h' : (c t) W y v = flatD x₀ W y v + difC c t x₀ y (W y) v := by
    rw [difC, h]
    simp
  rw [h', map_add]
  simp only [flatD, ContinuousLinearMap.comp_apply, kap_frame hy]

variable (g) in
/-- The slice Christoffel symbols of the metric `g t` in the chart at `x₀`. -/
noncomputable def GamS (t : ℝ) (x₀ : M) (z : E) (p a e : Fin n) : ℝ :=
  ∑ l, invMat (gco b g x₀) p l (t, z) *
    chrisK (fun k f z => fderiv ℝ f z (b k)) (fun i j z => gco b g x₀ i j (t, z)) a e l z

include hF in
theorem difC_frame {t : ℝ} (ht : t ∈ Ico 0 T) {x₀ y : M} (hy : y ∈ (chartAt H x₀).source)
    (a e : Fin n) :
    kap I x₀ y (difC c t x₀ y (frameMap I x₀ y (b e)) (frameMap I x₀ y (b a))) =
      ∑ p, GamS g b t x₀ (extChartAt I x₀ y) p a e • b p := by
  classical
  let _ : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  have hsl := slice_contMDiff g (Ico 0 T) hF.sm ht
  let _ : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g t).inner, hsl, fun _ _ _ ↦ rfl⟩
  choose X hX hXe using fun j : Fin n => crl_exists_field (I := I) x₀ y hy (b j)
  have hgood : CrlGood b x₀ X y := by
    filter_upwards [(chartAt H x₀).open_source.mem_nhds hy, eventually_all.mpr hXe]
      with y' h1 h2 using ⟨h1, h2⟩
  have hXe' : MDiffAt (T% (X e)) y := (hX e y).mdifferentiableAt (by simp)
  have hflat : flatD x₀ (X e) y = 0 := by
    have hconst : coordF I x₀ (X e) =ᶠ[𝓝 y] fun _ => b e := by
      filter_upwards [hgood] with y' hy'
      simp only [coordF, hy'.2 e, kap_frame hy'.1]
    have hm : mvfderiv I (coordF I x₀ (X e)) y = 0 := by
      unfold mvfderiv
      rw [hconst.mfderiv_eq]
      simp
    simp only [flatD, hm, ContinuousLinearMap.comp_zero]
  have hd := IsCovariantDerivativeOn.difference_apply ((c t).isCovariantDerivativeOn
    (s := (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet)) (isCov_flatD x₀)
    (mem_baseSet_of_mem_chart hy) hXe'
  rw [← hgood.eq b e, ← hgood.eq b a, difC, hd, hflat, sub_zero]
  set Z := (c t) (X e) y (X a y) with hZ
  have hK : ∀ w, Inner.inner ℝ Z (X w y) =
      chrisK (fun k f z => fderiv ℝ f z (b k)) (fun i j z => gco b g x₀ i j (t, z)) a e w
        (extChartAt I x₀ y) := fun w =>
    hgood.koszul b (c t) (hF.tor t ht) (hF.met t ht) hX a e w
  have hG : ∀ q w, Inner.inner ℝ (X q y) (X w y) = gco b g x₀ q w (t, extChartAt I x₀ y) :=
    fun q w => hgood.inner_frame b q w
  set ζ := b.repr (kap I x₀ y Z) with hζ
  have hZexp : Z = ∑ q, ζ q • X q y := by
    conv_lhs => rw [← frame_kap hy Z, ← b.sum_repr (kap I x₀ y Z)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, hgood.eq b q]
  have hK' : ∀ w, ∑ q, ζ q * gco b g x₀ q w (t, extChartAt I x₀ y) =
      chrisK (fun k f z => fderiv ℝ f z (b k)) (fun i j z => gco b g x₀ i j (t, z)) a e w
        (extChartAt I x₀ y) := by
    intro w
    rw [← hK w, hZexp, sum_inner]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [inner_smul_left, hG]
    simp
  have hdet : (Matrix.of fun i j => gco b g x₀ i j (t, extChartAt I x₀ y)).det ≠ 0 :=
    det_ne_zero_of_mem b g x₀ (p := (t, extChartAt I x₀ y))
      ((extChartAt I x₀).map_source (by simpa using hy))
  conv_lhs => rw [← b.sum_repr (kap I x₀ y Z)]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [← hζ]
  simp only [GamS]
  simp_rw [← hK']
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ q, ∑ l, invMat (gco b g x₀) p l (t, extChartAt I x₀ y) *
      (ζ q * gco b g x₀ q l (t, extChartAt I x₀ y)) =
      ζ q * (if p = q then 1 else 0) := by
    intro q
    rw [← sum_invMat_mul hdet p q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [gco_symm b g x₀ q l]
    ring
  simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]


theorem frame_expand {x₀ y : M} (hy : y ∈ (chartAt H x₀).source) (w : TangentSpace I y) :
    w = ∑ e, b.repr (kap I x₀ y w) e • frameMap I x₀ y (b e) := by
  conv_lhs => rw [← frame_kap hy w, ← b.sum_repr (kap I x₀ y w)]
  rw [map_sum]
  simp only [map_smul]

include hF in
theorem kap_difC {t : ℝ} (ht : t ∈ Ico 0 T) {x₀ y : M} (hy : y ∈ (chartAt H x₀).source)
    (w v : TangentSpace I y) :
    kap I x₀ y (difC c t x₀ y w v) =
      gamL b (fun p a e => GamS g b t x₀ (extChartAt I x₀ y) p a e) (kap I x₀ y v)
        (kap I x₀ y w) := by
  rw [gamL_apply]
  conv_lhs => rw [frame_expand b hy w, frame_expand b hy v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    difC_frame b hF ht hy, Finset.smul_sum, smul_smul]

theorem Gam_eq (x₀ : M) {t : ℝ} {z : E} (hz : (t, z) ∈ Vc I T x₀) (p a e : Fin n) :
    Gam b hF x₀ t z p a e = GamS g b t x₀ z p a e := by
  have hΓ : (chartData b hF x₀).Γ p a e = ∑ l, (chartData b hF x₀).P p l *
      chrisK (chartData b hF x₀).D' (chartData b hF x₀).g a e l := rfl
  simp only [Gam, GamS, extU_mem _ hz, hΓ]
  push_cast
  simp only [Finset.sum_apply, Pi.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [chartData_P_val]
  congr 1
  simp only [chrisK, RFData.D']
  push_cast
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rw [d_val_slice b hF x₀ _ _ hz, d_val_slice b hF x₀ _ _ hz, d_val_slice b hF x₀ _ _ hz]
  have hgs : ∀ i j, (fun z' => extU (Vc I T x₀) ((chartData b hF x₀).g i j).1 (t, z')) =ᶠ[𝓝 z]
      fun z' => gco b g x₀ i j (t, z') := by
    intro i j
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz.2] with z' hz'
    have hz'' : (t, z') ∈ Vc I T x₀ := ⟨hz.1, hz'⟩
    rw [extU_mem _ hz'', chartData_g_val]
  rw [(hgs e l).fderiv_eq, (hgs a l).fderiv_eq, (hgs a e).fderiv_eq]

include hF in
/-- One covariant derivative in the chart at `x₀`, computed with arbitrary smooth fields. -/
theorem step (x₀ : M) {t : ℝ} (ht : t ∈ Ioo 0 T) {y : M} (hy : y ∈ (chartAt H x₀).source)
    (m : ℕ) (W : Fin (m + 4) → (y : M) → TangentSpace I y)
    (hW : ∀ l, ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (W l y)))
    (v : TangentSpace I y) :
    Tc b hF x₀ (m + 1) t y (Fin.cons v (fun l => W l y)) =
      mvfderiv I (fun y' => Tc b hF x₀ m t y' (fun l => W l y')) y v -
        ∑ l, Tc b hF x₀ m t y (Function.update (fun l => W l y) l ((c t) (W l) y v)) := by
  classical
  have hy' : y ∈ (extChartAt I x₀).source := by simpa using hy
  have hz₀ : extChartAt I x₀ y ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hy'
  have hVc : (t, extChartAt I x₀ y) ∈ Vc I T x₀ := ⟨ht, hz₀⟩
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  let σ : (Fin (m + 4) → Fin n) → E → ℝ := fun J z => sval b hF x₀ m J t z
  let om : Fin (m + 4) → E → E := fun l z => coordF I x₀ (W l) ((extChartAt I x₀).symm z)
  have hσ : ∀ J, DifferentiableAt ℝ (σ J) (extChartAt I x₀ y) := fun J =>
    extU_slice_diff x₀ _ hVc
  have hom : ∀ l, DifferentiableAt ℝ (om l) (extChartAt I x₀ y) := fun l =>
    coordF_chart_diff hy (hW l)
  have hom₀ : ∀ l, om l (extChartAt I x₀ y) = kap I x₀ y (W l y) := fun l =>
    congrArg (coordF I x₀ (W l)) ((extChartAt I x₀).left_inv hy')
  have hFeq : (fun y' => Tc b hF x₀ m t y' (fun l => W l y')) =ᶠ[𝓝 y]
      (fun z => mlin b (fun J => σ J z) (fun l => om l z)) ∘ extChartAt I x₀ := by
    filter_upwards [(chartAt H x₀).open_source.mem_nhds hy] with y' hy''
    have h1 : (extChartAt I x₀).symm (extChartAt I x₀ y') = y' :=
      (extChartAt I x₀).left_inv (by simpa using hy'')
    show mlin b (fun J => sval b hF x₀ m J t (extChartAt I x₀ y'))
        (fun l => coordF I x₀ (W l) y') =
      mlin b (fun J => sval b hF x₀ m J t (extChartAt I x₀ y'))
        (fun l => coordF I x₀ (W l) ((extChartAt I x₀).symm (extChartAt I x₀ y')))
    rw [h1]
  have hFd := differentiableAt_mlin b σ om hσ hom
  have hΓ : (fun p a e => Gam b hF x₀ t (extChartAt I x₀ y) p a e) =
      (fun p a e => GamS g b t x₀ (extChartAt I x₀ y) p a e) := by
    funext p a e
    exact Gam_eq b hF x₀ hVc p a e
  have hcov : ∀ l, kap I x₀ y ((c t) (W l) y v) =
      fderiv ℝ (om l) (extChartAt I x₀ y) (kap I x₀ y v) +
        gamL b (fun p a e => Gam b hF x₀ t (extChartAt I x₀ y) p a e) (kap I x₀ y v)
          (om l (extChartAt I x₀ y)) := by
    intro l
    rw [kap_cov t hy ((hW l y).mdifferentiableAt (by simp)), kap_difC b hF ht' hy, hom₀, hΓ]
    congr 1
    apply mvfderiv_chart hy (hom l)
    filter_upwards [(chartAt H x₀).open_source.mem_nhds hy] with y' hy''
    have h1 : (extChartAt I x₀).symm (extChartAt I x₀ y') = y' :=
      (extChartAt I x₀).left_inv (by simpa using hy'')
    show coordF I x₀ (W l) y' = coordF I x₀ (W l) ((extChartAt I x₀).symm (extChartAt I x₀ y'))
    rw [h1]
  have hTc_upd : ∀ l, Tc b hF x₀ m t y
      (Function.update (fun l => W l y) l ((c t) (W l) y v)) =
      mlin b (fun J => σ J (extChartAt I x₀ y))
        (Function.update (fun l => om l (extChartAt I x₀ y)) l (kap I x₀ y ((c t) (W l) y v))) := by
    intro l
    simp only [Tc]
    congr 1
    funext l'
    by_cases h : l' = l
    · subst h; simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
      exact (hom₀ l').symm
  have hLHS : Tc b hF x₀ (m + 1) t y (Fin.cons v (fun l => W l y)) =
      mlin b (fun J => sval b hF x₀ (m + 1) J t (extChartAt I x₀ y))
        (Fin.cons (kap I x₀ y v) (fun l => om l (extChartAt I x₀ y))) := by
    simp only [Tc]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
    · simp only [Fin.cons_succ]
      exact (hom₀ i).symm
  rw [hLHS, step_alg b (fun J => σ J (extChartAt I x₀ y))
    (fun J => sval b hF x₀ (m + 1) J t (extChartAt I x₀ y))
    (fun J => fderiv ℝ (σ J) (extChartAt I x₀ y))
    (fun p a e => Gam b hF x₀ t (extChartAt I x₀ y) p a e)
    (fun a J => sval_succ b hF x₀ m hVc a J) (kap I x₀ y v)
    (fun l => om l (extChartAt I x₀ y))]
  rw [mvfderiv_chart hy hFd hFeq v, fderiv_mlin b σ om hσ hom (kap I x₀ y v)]
  simp only [hTc_upd, hcov, MultilinearMap.map_update_add, Finset.sum_add_distrib]
  ring


theorem sval_cpt (x₀ : M) {t : ℝ} (ht : t ∈ Ioo 0 T) {q : M} (hq : q ∈ (chartAt H x₀).source)
    (m : ℕ) (J : Fin (m + 4) → Fin n) :
    sval b hF x₀ m J t (extChartAt I x₀ q) = ((chartData b hF x₀).N m J).1 (cpt x₀ ht hq) :=
  extU_coe _ (cpt x₀ ht hq)

theorem Tc_frame (x₀ : M) {t : ℝ} (ht : t ∈ Ioo 0 T) {q : M} (hq : q ∈ (chartAt H x₀).source)
    (m : ℕ) (J : Fin (m + 4) → Fin n) :
    Tc b hF x₀ m t q (fun l => frameMap I x₀ q (b (J l))) =
      ((chartData b hF x₀).N m J).1 (cpt x₀ ht hq) := by
  simp only [Tc, kap_frame hq]
  rw [mlin_basis, sval_cpt]

/-- `Rm` at `y`, in every chart. -/
theorem Tc_zero (x₀ : M) {t : ℝ} (ht : t ∈ Ioo 0 T) {y : M} (hy : y ∈ (chartAt H x₀).source)
    (v : Fin 4 → TangentSpace I y) :
    Tc b hF x₀ 0 t y v = rmML (bil (E := E) ((g t).inner y)) (R t y) v := by
  have hy' : y ∈ (extChartAt I x₀).source := by simpa using hy
  let Rf : M → (Fin 4 → E) → ℝ := fun q u => (g t).inner q
    (R t q (frameMap I x₀ q (u 0)) (frameMap I x₀ q (u 1)) (frameMap I x₀ q (u 2)))
    (frameMap I x₀ q (u 3))
  let Φ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => E) ℝ :=
    (rmML (bil (E := E) ((g t).inner y)) (R t y)).compLinearMap fun _ => (frameMap I x₀ y).toLinearMap
  have hs : ∀ J : Fin 4 → Fin n, sval b hF x₀ 0 J t (extChartAt I x₀ y) =
      Φ (fun l => b (J l)) := by
    intro J
    have h0 : ((chartData b hF x₀).N 0 J).1 (cpt x₀ ht hy) =
        Rf ((extChartAt I x₀).symm (extChartAt I x₀ y)) (fun l => b (J l)) :=
      chartData_N0_val b hF x₀ J (cpt x₀ ht hy)
    rw [sval_cpt b hF x₀ ht hy, h0, (extChartAt I x₀).left_inv hy']
    rfl
  have hΦ : mlin b (fun J => sval b hF x₀ 0 J t (extChartAt I x₀ y)) = Φ := by
    rw [ml_eq_mlin b Φ]
    congr 1
    funext J
    exact hs J
  simp only [Tc, hΦ, Φ]
  show rmML (bil (E := E) ((g t).inner y)) (R t y)
    (fun l => frameMap I x₀ y (kap I x₀ y (v l))) = _
  congr 1
  funext l
  exact frame_kap hy (v l)

include hF in
/-- The coordinate formula for `∇ᵐ Rm` does not depend on the chart. -/
theorem chart_indep {t : ℝ} (ht : t ∈ Ioo 0 T) (m : ℕ) :
    ∀ (x₀ y : M), y ∈ (chartAt H x₀).source → ∀ v : Fin (m + 4) → TangentSpace I y,
      Tc b hF x₀ m t y v = Tc b hF y m t y v := by
  induction m with
  | zero =>
    intro x₀ y hy v
    rw [Tc_zero b hF x₀ ht hy, Tc_zero b hF y ht (mem_chart_source H y)]
  | succ m ih =>
    intro x₀ y hy v
    choose W hW hWy using fun l : Fin (m + 4) =>
      Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (v l.succ)
    have hv : v = Fin.cons (v 0) (fun l => W l y) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
      · simp only [Fin.cons_succ, hWy]
    rw [hv, step b hF x₀ ht hy m W hW (v 0), step b hF y ht (mem_chart_source H y) m W hW (v 0)]
    congr 1
    · have heq : (fun y' => Tc b hF x₀ m t y' (fun l => W l y')) =ᶠ[𝓝 y]
          (fun y' => Tc b hF y m t y' (fun l => W l y')) := by
        filter_upwards [(chartAt H x₀).open_source.mem_nhds hy,
          (chartAt H y).open_source.mem_nhds (mem_chart_source H y)] with y' h1 h2
        rw [ih x₀ y' h1, ih y y' h2]
      simp only [mvfderiv]
      rw [heq.mfderiv_eq]
      rfl
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [ih x₀ y hy, ih y y (mem_chart_source H y)]

end Chart

section Final

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : Flow T g c R)

theorem inner_val {U : Set (ℝ × E)} {k : ℕ} (P : Fin n → Fin n → smoothAlg U)
    (S S' : Ten (smoothAlg U) n k) (q : U) :
    (inner P S S').1 q = inner (fun a b => (P a b).1 q) (fun I => (S I).1 q)
      (fun I => (S' I).1 q) := by
  simp only [inner]
  push_cast
  simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]

/-- `∇ᵐ Rm` at `q` as a multilinear form, through the preferred chart at `q`. -/
noncomputable def Sml (m : ℕ) (t : ℝ) (q : M) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (m + 4) => E) ℝ :=
  (mlin b (fun J => sval b hF q m J t (extChartAt I q q))).compLinearMap
    fun _ => (kap I q q).toLinearMap

theorem Sml_apply (m : ℕ) (t : ℝ) (q : M) (v : Fin (m + 4) → E) :
    Sml b hF m t q v = Tc b hF q m t q v := rfl

theorem gram_eq (x₀ : M) {t : ℝ} {q : M} (hq : q ∈ (chartAt H x₀).source) (a d : Fin n) :
    invMat (gco b g x₀) a d (t, extChartAt I x₀ q) =
      gramInv (bil (E := E) ((g t).inner q)) (frameBasis (I := I) b x₀ q hq) a d := by
  have hM : (Matrix.of fun i j => gco b g x₀ i j (t, extChartAt I x₀ q)) =
      Matrix.of fun i j => bil (E := E) ((g t).inner q) (frameBasis (I := I) b x₀ q hq i)
        (frameBasis (I := I) b x₀ q hq j) := by
    ext i j
    simp only [Matrix.of_apply]
    exact gco_eq_frame b g x₀ t hq i j
  simp only [invMat, gramInv]
  rw [hM]

theorem chart_inner_eq (x₀ : M) {q : M} (hq : q ∈ (chartAt H x₀).source) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (m : ℕ) :
    (inner (chartData b hF x₀).P ((chartData b hF x₀).N m) ((chartData b hF x₀).N m)).1
        (cpt x₀ ht hq) =
      inner (gramInv (bil (E := E) ((g t).inner q)) (frameBasis (I := I) b x₀ q hq))
        (fun J => Sml b hF m t q (fun l => frameBasis (I := I) b x₀ q hq (J l)))
        (fun J => Sml b hF m t q (fun l => frameBasis (I := I) b x₀ q hq (J l))) := by
  rw [inner_val]
  have hP : (fun a d => ((chartData b hF x₀).P a d).1 (cpt x₀ ht hq)) =
      gramInv (bil (E := E) ((g t).inner q)) (frameBasis (I := I) b x₀ q hq) := by
    funext a d
    rw [chartData_P_val]
    exact gram_eq b x₀ hq a d
  have hN : (fun J => ((chartData b hF x₀).N m J).1 (cpt x₀ ht hq)) =
      fun J => Sml b hF m t q (fun l => frameBasis (I := I) b x₀ q hq (J l)) := by
    funext J
    have h1 := Tc_frame b hF x₀ ht hq m J
    have h2 := chart_indep b hF ht m x₀ q hq (fun l => frameMap I x₀ q (b (J l)))
    rw [← h1, h2]
    simp only [frameBasis_apply]
    rfl
  rw [hP, hN]

end Final

end Intr

open Intr



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : Flow T g c R)

/-- The squared norm of `∇ᵐ Rm` at time `t` and point `q`. -/
noncomputable def uI (b : Module.Basis (Fin n) ℝ E) (hF : Flow T g c R) (m : ℕ) (t : ℝ) (q : M) :
    ℝ :=
  if ht : t ∈ Ioo 0 T then
    (inner (chartData b hF q).P ((chartData b hF q).N m) ((chartData b hF q).N m)).1
      (cpt q ht (mem_chart_source H q))
  else 0

/-- In every chart, `uI` is the coordinate formula. -/
theorem uI_chart (x₀ q : M) (hq : q ∈ (chartAt H x₀).source) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (m : ℕ) :
    uI b hF m t q =
      (inner (chartData b hF x₀).P ((chartData b hF x₀).N m) ((chartData b hF x₀).N m)).1
        (cpt x₀ ht hq) := by
  rw [uI, dite_eq_left ht, chart_inner_eq b hF q (mem_chart_source H q) ht m,
    chart_inner_eq b hF x₀ hq ht m]
  exact inner_basis_indep (bil (E := E) ((g t).inner q)) (fun v w => (g t).symm q v w)
    (fun v hv => (g t).pos q v hv) (Sml b hF m t q) _ _

/-- The coordinates of `∇ᵐ Rm` are bounded by its norm. -/
theorem sq_N_le_uI (x₀ q : M) (hq : q ∈ (chartAt H x₀).source) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (m : ℕ) (J : Fin (m + 4) → Fin n) :
    (((chartData b hF x₀).N m J).1 (cpt x₀ ht hq)) ^ 2 ≤
      uI b hF m t q * ∏ l, gco b g x₀ (J l) (J l) (t, extChartAt I x₀ q) := by
  rw [uI_chart b hF x₀ q hq ht m, inner_val]
  have hp : extChartAt I x₀ q ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by simpa using hq)
  have hG := gram_posDef_of_mem b g x₀ (p := (t, extChartAt I x₀ q)) hp
  have hdet : (Matrix.of fun i j => gco b g x₀ i j (t, extChartAt I x₀ q)).det ≠ 0 :=
    hG.det_pos.ne'
  have hP : (fun a d => ((chartData b hF x₀).P a d).1 (cpt x₀ ht hq)) =
      fun a d => invMat (gco b g x₀) a d (t, extChartAt I x₀ q) := by
    funext a d
    rw [chartData_P_val]
    rfl
  rw [hP]
  exact sq_le_inner (fun i j => gco b g x₀ i j (t, extChartAt I x₀ q)) _ hG
    (fun i j => sum_mul_invMat hdet i j)
    (fun I => ((chartData b hF x₀).N m I).1 (cpt x₀ ht hq)) J

/-- The norm of `Rm` is controlled by a bound on the curvature. -/
theorem uI_zero_le (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, ∀ a b d e : TangentSpace I x,
      |(g t).inner x (R t x a b d) e| ≤ C * Real.sqrt ((g t).inner x a a) *
        Real.sqrt ((g t).inner x b b) * Real.sqrt ((g t).inner x d d) *
        Real.sqrt ((g t).inner x e e))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (q : M) :
    uI b hF 0 t q ≤ (n : ℝ) ^ 4 * C ^ 2 := by
  rw [uI, dite_eq_left ht, chart_inner_eq b hF q (mem_chart_source H q) ht 0]
  have hS : Sml b hF 0 t q = rmML (bil (E := E) ((g t).inner q)) (R t q) := by
    ext v
    exact Tc_zero b hF q ht (mem_chart_source H q) v
  rw [hS]
  refine inner_le_of_bound (bil (E := E) ((g t).inner q)) (fun v w => (g t).symm q v w)
    (fun v hv => (g t).pos q v hv) _ _ C fun v => ?_
  have h := hC t ⟨ht.1.le, ht.2⟩ q (v 0) (v 1) (v 2) (v 3)
  show |(g t).inner q (R t q (v 0) (v 1) (v 2)) (v 3)| ≤
    C * ∏ l : Fin 4, Real.sqrt ((g t).inner q (v l) (v l))
  rw [Fin.prod_univ_four]
  calc _ ≤ _ := h
    _ = _ := by ring

end Shi
end Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
