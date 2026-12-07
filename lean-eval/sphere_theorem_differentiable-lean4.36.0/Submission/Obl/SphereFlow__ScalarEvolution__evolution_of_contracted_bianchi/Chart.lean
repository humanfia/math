import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap
import Submission.Obl.SphereFlow__connection_regularity
import Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi.Frame

/-!
# Covariant derivative and Hessian in the chart at its base point

Let `φ = extChartAt I x`; its derivative at `x` is the identity, and the coordinate frame at `x`
is the basis `b` itself.

* `cov_chart`: for a torsion-free metric-compatible `cov` and a smooth field `Y`,
  `∇_v Y (x) = D Ŷ (φ x) v + Σ vᵃ Yᶜ Γᵏₐ꜀ bₖ`, where `Ŷ` is the local representative of `Y` and
  `Γ` the Christoffel symbols of the metric coefficients in the chart. Proof: write `Y` near `x`
  in the coordinate frame (smooth coefficients), use additivity and the Leibniz rule, and the
  Koszul formula for coordinate frame fields (`CrlGood.koszul`).
* `hess_chart`: `Y (Y f)(x) = D²F (Y x, Y x) + DF (D Ŷ (Y x))`, `F = f ∘ φ⁻¹`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem sum_smul_aux {n : ℕ} (r s : Fin n → ℝ) (Γ : Fin n → Fin n → Fin n → ℝ) (b : Fin n → E) :
    ∑ c, r c • ∑ a, s a • ∑ k, Γ k a c • b k = ∑ a, ∑ c, ∑ k, (s a * r c * Γ k a c) • b k := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ring

variable (I) in
/-- The local representative `z ↦ dφ (Y (φ⁻¹ z))` of a vector field in the chart at `x`. -/
noncomputable def locRep (x : M) (Y : (y : M) → TangentSpace I y) (z : E) : E :=
  mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm z) (Y ((extChartAt I x).symm z))

theorem frameMap_self (x : M) (u : E) : frameMap I x x u = u := by
  have h := crl_mfderiv_frame (I := I) (mem_chart_source H x) u
  rwa [mfderiv_extChartAt_self] at h

theorem frameMap_mfderiv {x y : M} (hy : y ∈ (chartAt H x).source) (v : TangentSpace I y) :
    frameMap I x y (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y v) = v := by
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact Trivialization.symmL_continuousLinearMapAt _ (mem_baseSet_of_mem_chart hy) v

/-- A tangent vector in the coordinate frame of the chart at `x`. -/
theorem eq_sum_frame {n : ℕ} (b : Module.Basis (Fin n) ℝ E) {x y : M}
    (hy : y ∈ (chartAt H x).source) (v : TangentSpace I y) :
    v = ∑ c, b.repr (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y v) c • frameMap I x y (b c) := by
  conv_lhs => rw [← frameMap_mfderiv hy v,
    ← b.sum_repr (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y v)]
  rw [map_sum]
  simp only [map_smul]

/-- The derivative of a function at the base point of the chart. -/
theorem mvfderiv_chart_self (x : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (u : E) :
    mvfderiv I f x u = fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) u := by
  have hU : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have hfh : ContDiffOn ℝ ∞ (f ∘ (extChartAt I x).symm) (extChartAt I x).target :=
    contDiffOn_comp_extChartAt_symm x hf
  have hd : DifferentiableAt ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
    (hfh.contDiffAt (hU.mem_nhds (mem_extChartAt_target x))).differentiableAt (by simp)
  rw [mvfderiv_eq_fderiv_chart x (mem_extChartAt_source x) hd u, mfderiv_extChartAt_self]
  rfl

/-- The second derivative along a smooth vector field at the base point of the chart. -/
theorem hess_chart (x : M) {Y : (y : M) → TangentSpace I y}
    (hY : ContMDiff I I.tangent ∞ (T% Y)) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    mvfderiv I (fun y => mvfderiv I f y (Y y)) x (Y x) =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x) (Y x) (Y x)
        + fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)
          (fderiv ℝ (locRep I x Y) (extChartAt I x x) (Y x)) := by
  set φ := extChartAt I x
  set z₀ := φ x
  have hXh : ContDiffAt ℝ ∞ (locRep I x Y) z₀ := contDiffAt_chart_vectorField x (hY x)
  have hU : IsOpen φ.target := isOpen_extChartAt_target x
  have hz₀U : z₀ ∈ φ.target := mem_extChartAt_target x
  have hfh : ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target := contDiffOn_comp_extChartAt_symm x hf
  have hfhd : ∀ z ∈ φ.target, DifferentiableAt ℝ (f ∘ φ.symm) z := fun z hz =>
    (hfh.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  set g : M → ℝ := fun y => mvfderiv I f y (Y y) with hg_def
  have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := fun y =>
    Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_mvfderiv_apply (hf y) (hY y)
  have hgh : ContDiffOn ℝ ∞ (g ∘ φ.symm) φ.target := contDiffOn_comp_extChartAt_symm x hg
  have hψ : (g ∘ φ.symm) =ᶠ[𝓝 z₀] fun z => fderiv ℝ (f ∘ φ.symm) z (locRep I x Y z) := by
    filter_upwards [hU.mem_nhds hz₀U] with z hz
    have hy : φ.symm z ∈ φ.source := φ.map_target hz
    have := mvfderiv_eq_fderiv_chart x hy (by rw [φ.right_inv hz]; exact hfhd z hz)
      (Y (φ.symm z))
    simp only [Function.comp, hg_def]
    rw [this, φ.right_inv hz]
    rfl
  have hL1 : mvfderiv I g x (Y x) = fderiv ℝ (g ∘ φ.symm) z₀ (Y x) :=
    mvfderiv_chart_self x hg (Y x)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (f ∘ φ.symm)) z₀ :=
    ((hfh.contDiffAt (hU.mem_nhds hz₀U)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  rw [hL1, hψ.fderiv_eq, fderiv_clm_apply hD2 (hXh.differentiableAt (by simp))]
  have hXh0 : locRep I x Y z₀ = Y x := by
    show mfderiv I 𝓘(ℝ, E) φ (φ.symm z₀) (Y (φ.symm z₀)) = Y x
    rw [extChartAt_to_inv x, mfderiv_extChartAt_self]
    rfl
  rw [hXh0]
  have key : ∀ (A : E →L[ℝ] ℝ) (B : E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] ℝ) (v : E),
      (A.comp B + C.flip v) v = C v v + A (B v) := by
    intro A B C v
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    ring
  exact key _ _ _ _

section Cov

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Additivity of a covariant derivative on finite sums of differentiable fields. -/
theorem cov_finset_sum {ι : Type*} (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (s : Finset ι) (σ : ι → (y : M) → TangentSpace I y) {x : M}
    (hσ : ∀ i, MDiffAt (T% (σ i)) x) :
    cov (fun y => ∑ i ∈ s, σ i y) x = ∑ i ∈ s, cov (σ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun y => ∑ i ∈ (∅ : Finset ι), σ i y) = 0 := by funext y; simp
    rw [h0, cov.zero]
    simp
  | insert i s hi ih =>
    have hs : MDiffAt (T% (fun y => ∑ j ∈ s, σ j y)) x :=
      MDifferentiableAt.sum_section fun j _ => hσ j
    have h1 : (fun y => ∑ j ∈ insert i s, σ j y) = σ i + fun y => ∑ j ∈ s, σ j y := by
      funext y; simp [Finset.sum_insert hi]
    rw [h1, cov.isCovariantDerivativeOn.add (hσ i) hs (hx := Set.mem_univ _), ih, Finset.sum_insert hi]

variable (I) in
/-- The Christoffel symbols of the metric coefficients in the chart at `x`, at `x`. -/
noncomputable def chartChrist {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (x : M) (k a c : Fin n) :
    ℝ :=
  christ (fun k f z => fderiv ℝ f z (b k)) (fun a c => crlG I x (b a) (b c))
    (invMat fun a c => crlG I x (b a) (b c)) k a c (extChartAt I x x)

theorem crlG_self {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (x : M) (a c : Fin n) :
    crlG I x (b a) (b c) (extChartAt I x x) =
      (RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)).inner x (b a) (b c) := by
  rw [crlG_extChartAt (mem_chart_source H x), frameMap_self, frameMap_self]
  rfl

/-- The covariant derivative of a coordinate frame field along another, at the base point. -/
theorem cov_coordFrame (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E) {x : M} {X : Fin n → (y : M) → TangentSpace I y}
    (hX : ∀ a, ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X a y)))
    (h0 : CrlGood b x X x) (a c : Fin n) :
    cov (X c) x (X a x) = ∑ k, chartChrist I b x k a c • b k := by
  set w : TangentSpace I x := cov (X c) x (X a x) with hw
  have hXx : ∀ l, X l x = b l := fun l => by rw [h0.eq b l, frameMap_self]
  set gx := (RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)) with hgx
  let G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := bil (E := E) (gx.inner x)
  have hGs : ∀ u v, G u v = G v u := fun u v => gx.symm x u v
  have hGm : (Matrix.of fun a c => G (b a) (b c)) =
      Matrix.of fun a c => crlG I x (b a) (b c) (extChartAt I x x) := by
    ext a c
    simp only [Matrix.of_apply, crlG_self]
    rfl
  have hdet : (Matrix.of fun a c => G (b a) (b c)).det ≠ 0 := by
    have hpos := gram_posDef b G hGs (fun v hv => gx.pos x v hv)
    exact hpos.det_pos.ne'
  conv_lhs => rw [← b.sum_repr w]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [repr_eq_inv_gram b G hGs hdet w k, hGm]
  simp only [chartChrist, christ, Finset.sum_apply, Pi.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have hK := h0.koszul b cov htor hmet hX a c l
  rw [hXx l] at hK
  exact hK

/-- The covariant derivative of a smooth field at the base point of the chart. -/
theorem cov_chart (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : cov.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (x : M) {Y : (y : M) → TangentSpace I y}
    (hY : ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y))) (v : TangentSpace I x) :
    cov Y x v = fderiv ℝ (locRep I x Y) (extChartAt I x x) v
      + ∑ a, ∑ c, ∑ k, (b.repr v a * b.repr (Y x) c * chartChrist I b x k a c) • b k := by
  set φ := extChartAt I x with hφ
  -- coordinate frame fields
  choose X hX hXe using fun a : Fin n => crl_exists_field (I := I) x x (mem_chart_source H x) (b a)
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ (chartAt H x).source ∧ ∀ a, X a y = frameMap I x y (b a) := by
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x),
      eventually_all.mpr hXe] with y h1 h2 using ⟨h1, h2⟩
  have h0 : CrlGood b x X x := hnear
  have hXx : ∀ a, X a x = b a := fun a => by rw [h0.eq b a, frameMap_self]
  -- the coefficients of `Y` in the coordinate frame
  have hYh : ContDiffAt ℝ ∞ (locRep I x Y) (φ x) := contDiffAt_chart_vectorField x (hY x)
  let hc : Fin n → M → ℝ := fun c y => b.repr (mfderiv I 𝓘(ℝ, E) φ y (Y y)) c
  have hcomp : ∀ c, hc c ∘ φ.symm = fun z => (b.coord c) (locRep I x Y z) := by
    intro c; funext z; rfl
  let L : Fin n → E →L[ℝ] ℝ := fun c => LinearMap.toContinuousLinearMap (b.coord c)
  have hLd : ∀ c, HasFDerivAt (fun z => (b.coord c) (locRep I x Y z))
      ((L c).comp (fderiv ℝ (locRep I x Y) (φ x))) (φ x) := fun c =>
    (L c).hasFDerivAt.comp (φ x) (hYh.differentiableAt (by simp)).hasFDerivAt
  have hcd : ∀ c, MDiffAt (hc c) x := by
    intro c
    have h1 : MDiffAt ((hc c ∘ φ.symm) ∘ φ) x := by
      apply MDifferentiableAt.comp x _ (mdifferentiableAt_extChartAt (mem_chart_source H x))
      rw [hcomp c]
      exact (hLd c).differentiableAt.mdifferentiableAt
    apply h1.congr_of_eventuallyEq
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
    have hy' : y ∈ φ.source := by rw [hφ, extChartAt_source]; exact hy
    simp only [Function.comp, φ.left_inv hy']
  have hcD : ∀ c, mvfderiv I (hc c) x v = b.repr (fderiv ℝ (locRep I x Y) (φ x) v) c := by
    intro c
    have hd : DifferentiableAt ℝ (hc c ∘ φ.symm) (φ x) := by
      rw [hcomp c]; exact (hLd c).differentiableAt
    rw [mvfderiv_eq_fderiv_chart x (mem_extChartAt_source x) hd v, mfderiv_extChartAt_self,
      hcomp c, (hLd c).fderiv]
    rfl
  have hc0 : ∀ c, hc c x = b.repr (Y x) c := by
    intro c
    show b.repr (mfderiv I 𝓘(ℝ, E) φ x (Y x)) c = _
    rw [mfderiv_extChartAt_self]
    rfl
  -- `Y` near `x` in the coordinate frame
  let Yc : (y : M) → TangentSpace I y := fun y => ∑ c, hc c y • X c y
  have hYc : ∀ᶠ y in 𝓝 x, Y y = Yc y := by
    filter_upwards [hnear] with y hy
    rw [eq_sum_frame b hy.1 (Y y)]
    simp only [Yc, hc, hy.2]
    rfl
  have hYd : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hXd : ∀ c, MDiffAt (T% (X c)) x := fun c => (hX c x).mdifferentiableAt (by simp)
  have hsd : ∀ c, MDiffAt (T% (hc c • X c)) x := fun c => (hcd c).smul_section (hXd c)
  have hYcd : MDiffAt (T% Yc) x := MDifferentiableAt.sum_section fun c _ => hsd c
  have e1 : cov Y x = cov Yc x :=
    cov.isCovariantDerivativeOn.congr_of_eventuallyEq hYd hYcd univ_mem hYc
  have e2 : cov Yc x = ∑ c, cov (hc c • X c) x :=
    cov_finset_sum cov Finset.univ (fun c => hc c • X c) hsd
  have e3 : ∀ c, cov (hc c • X c) x v = hc c x • cov (X c) x v + mvfderiv I (hc c) x v • X c x := by
    intro c
    rw [cov.isCovariantDerivativeOn.leibniz (hXd c) (hcd c) (hx := Set.mem_univ _)]
    rfl
  have e4 : ∀ c, cov (X c) x v = ∑ a, b.repr v a • ∑ k, chartChrist I b x k a c • b k := by
    intro c
    let Lc : E →L[ℝ] E := cov (X c) x
    have h1 : Lc v = ∑ a, b.repr v a • Lc (b a) := by
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]
      simp only [map_smul]
    have h2 : ∀ a, Lc (b a) = ∑ k, chartChrist I b x k a c • b k := by
      intro a
      rw [← cov_coordFrame cov htor hmet b hX h0 a c, hXx a]
      rfl
    exact h1.trans (Finset.sum_congr rfl fun a _ => by rw [h2 a])
  rw [e1, e2, ContinuousLinearMap.sum_apply]
  simp only [e3, e4, hc0, hcD, hXx, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · exact b.sum_repr _
  · exact sum_smul_aux _ _ _ _

end Cov

end Submission.Obl.SphereFlow__ScalarEvolution__evolution_of_contracted_bianchi
