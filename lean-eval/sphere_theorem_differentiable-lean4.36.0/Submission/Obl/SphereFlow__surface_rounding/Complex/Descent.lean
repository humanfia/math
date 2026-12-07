import Submission.Obl.SphereFlow__surface_rounding.Complex.Bochner
import Submission.Obl.SphereFlow__surface_rounding.Complex.Potential
import Submission.Obl.SphereFlow__surface_rounding.Complex.Normalize
import Submission.Obl.SphereFlow__surface_rounding.Complex.DoubleCover

/-!
# The Liouville equation on a non-orientable surface

Let `(M, g₀)` be a compact connected surface of positive curvature which is not orientable
(`¬ IsoOrientable g₀ cov`). Its orientation double cover `X` (`exists_orientation_cover`) is a
compact connected Riemann surface charted by isothermal charts of `M`, with a fixed-point-free
anti-holomorphic involution `σ` whose orbits are the fibers of the projection. By Bochner's
argument `X` has genus zero (`IsoCover.genus_eq_zero`), so it carries a holomorphic map of degree
one to the Riemann sphere (`exists_degree_one`), which can be normalized to a locally univalent
`G` intertwining `σ` with the antipodal map `w ↦ -1/w̄` (`exists_antipodal_degree_one`).

The antipodal map is an isometry of the round metric, and `σ` is complex conjugation in charts,
which does not change the spherical potential (`sphPot_conj_conj`, `sphPot_chart_antipode`);
so the conformal factor `ũ` of the metric pulled back by `G` (`IsoCover.sphPotential`) is
`σ`-invariant (`IsoCover.sphPotential_antiInvolution`) and descends to a function `u` on `M`.
Near every point `u` is the conformal factor of an isothermal chart plus the spherical potential
of a locally univalent holomorphic map (`IsoCover.sphPotential_local`), so it solves the Liouville
equation `Δ₀ u = K₀ - e^{2u}` (`liouville_of_local_sphPot`): `liouville_of_not_isoOrientable`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

open Submission.Obl.constant_curvature_sphere

/-! ### The spherical potential under conjugation and the antipodal map -/

/-- The isometry `w ↦ -w` of the round metric does not change the spherical potential. -/
theorem sphPot_neg (f : ℂ → ℂ) (z : ℂ) : sphPot (fun w ↦ -f w) z = sphPot f z := by
  simp only [sphPot, deriv.fun_neg, norm_neg]

/-- Conjugating a map on both sides does not change its spherical potential. -/
theorem sphPot_conj_conj (f : ℂ → ℂ) (z : ℂ) :
    sphPot (conj ∘ f ∘ conj) (conj z) = sphPot f z := by
  unfold sphPot
  rw [deriv_conj_conj]
  simp only [Function.comp_apply, Complex.conj_conj, Complex.norm_conj]

/-- The antipodal map is an isometry of the round metric: read in the chart of the sphere at `a`
and the chart at its antipode, and followed by complex conjugation, it is `w ↦ -w` (if `a` is `0`
or `∞`) or `w ↦ -1/w`, which do not change the spherical potential. -/
theorem sphPot_chart_antipode {a : OnePoint ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hfz : f z = chartAt ℂ a a) :
    sphPot (fun w ↦ conj (chartAt ℂ (antipode a) (antipode ((chartAt ℂ a).symm (f w))))) z =
      sphPot f z := by
  induction a using OnePoint.rec with
  | infty =>
    have h : ∀ v : ℂ, conj (chartAt ℂ (antipode (OnePoint.infty : OnePoint ℂ))
        (antipode ((chartAt ℂ (OnePoint.infty : OnePoint ℂ)).symm v))) = -v := by
      intro v
      rw [antipode_infty, RS.P1.chartAt_coe, RS.P1.chartAt_infty, RS.P1.invChart_symm_apply]
      by_cases hv : v = 0
      · subst hv; simp
      · rw [RS.P1.inversion_coe hv, antipode_coe (inv_ne_zero hv), RS.P1.coeChart_apply_coe]
        simp
    simp only [h]
    exact sphPot_neg f z
  | coe a =>
    by_cases ha : a = 0
    · subst ha
      have h : ∀ v : ℂ, conj (chartAt ℂ (antipode ((0 : ℂ) : OnePoint ℂ))
          (antipode ((chartAt ℂ ((0 : ℂ) : OnePoint ℂ)).symm v))) = -v := by
        intro v
        rw [antipode_zero, RS.P1.chartAt_coe, RS.P1.chartAt_infty, RS.P1.coeChart_symm_apply]
        by_cases hv : v = 0
        · subst hv; simp
        · rw [antipode_coe hv, RS.P1.invChart_apply_coe]
          simp
      simp only [h]
      exact sphPot_neg f z
    · have h : ∀ v : ℂ, conj (chartAt ℂ (antipode (a : OnePoint ℂ))
          (antipode ((chartAt ℂ (a : OnePoint ℂ)).symm v))) = -v⁻¹ := by
        intro v
        rw [antipode_coe ha, RS.P1.chartAt_coe, RS.P1.chartAt_coe, RS.P1.coeChart_symm_apply]
        by_cases hv : v = 0
        · subst hv; simp
        · rw [antipode_coe hv, RS.P1.coeChart_apply_coe]
          simp
      simp only [h]
      rw [sphPot_neg (fun w ↦ (f w)⁻¹) z]
      refine sphPot_inv hf ?_
      rw [hfz, RS.P1.chartAt_coe, RS.P1.coeChart_apply_coe]
      exact ha

/-! ### Invariance of the spherical potential under the anti-involution -/

section Descent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}

section Invariance

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

omit [FiniteDimensional ℝ E] in
/-- If `G` intertwines the anti-involution `σ` with the antipodal map of the sphere, and `σ`
preserves the projection and the conformal factors, the spherical potential of `G` is
`σ`-invariant. -/
theorem IsoCover.sphPotential_antiInvolution {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] (P : IsoCover g₀ cov X) (σ : AntiInvolution X)
    (hproj : ∀ p, P.proj (σ.toFun p) = P.proj p)
    (hconf : ∀ p, (P.iso (σ.toFun p)).conf = (P.iso p).conf)
    {G : X → OnePoint ℂ} (hG : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω G)
    (hloc : ∀ q, deriv (chartAt ℂ (G q) ∘ G ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) ≠ 0)
    (heq : ∀ p, G (σ.toFun p) = antipode (G p)) (p : X) :
    P.sphPotential G (σ.toFun p) = P.sphPotential G p := by
  unfold IsoCover.sphPotential
  rw [hconf, hproj]
  congr 1
  have hp : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hσζ : chartAt ℂ (σ.toFun p) (σ.toFun p) = conj (chartAt ℂ p p) :=
    σ.chart_apply p p hp
  rw [hσζ]
  -- near `conj ζ`, the map read at `σ p` is the map read at `p`, conjugated and followed by the
  -- antipodal map read in the charts of the sphere
  have hev : (chartAt ℂ (G (σ.toFun p)) ∘ G ∘ (chartAt ℂ (σ.toFun p)).symm)
      =ᶠ[𝓝 (conj (chartAt ℂ p p))]
      conj ∘ (fun w ↦ conj (chartAt ℂ (antipode (G p)) (antipode ((chartAt ℂ (G p)).symm
        ((chartAt ℂ (G p) ∘ G ∘ (chartAt ℂ p).symm) w))))) ∘ conj := by
    have h1 : ∀ᶠ w in 𝓝 (chartAt ℂ p p), w ∈ (chartAt ℂ p).target :=
      (chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)
    have h2 : ∀ᶠ w in 𝓝 (chartAt ℂ p p),
        G ((chartAt ℂ p).symm w) ∈ (chartAt ℂ (G p)).source := by
      have hc : ContinuousAt (G ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) :=
        hG.continuous.continuousAt.comp ((chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p))
      apply hc.preimage_mem_nhds
      rw [Function.comp_apply, (chartAt ℂ p).left_inv hp]
      exact (chartAt ℂ (G p)).open_source.mem_nhds (mem_chart_source ℂ (G p))
    have h3 : Tendsto conj (𝓝 (conj (chartAt ℂ p p))) (𝓝 (chartAt ℂ p p)) := by
      have h := Complex.continuous_conj.tendsto (conj (chartAt ℂ p p))
      rwa [Complex.conj_conj] at h
    filter_upwards [h3.eventually (h1.and h2)] with w hw
    obtain ⟨hw1, hw2⟩ := hw
    have hr : (chartAt ℂ p).symm (conj w) ∈ (chartAt ℂ p).source := (chartAt ℂ p).map_target hw1
    have hσr := σ.mem_source p _ hr
    have hcr := σ.chart_apply p _ hr
    rw [(chartAt ℂ p).right_inv hw1, Complex.conj_conj] at hcr
    have hsymm : (chartAt ℂ (σ.toFun p)).symm w = σ.toFun ((chartAt ℂ p).symm (conj w)) := by
      have h := (chartAt ℂ (σ.toFun p)).left_inv hσr
      rwa [hcr] at h
    simp only [Function.comp_apply, Complex.conj_conj]
    rw [hsymm, heq, heq, (chartAt ℂ (G p)).left_inv hw2]
  rw [sphPot_congr hev, sphPot_conj_conj]
  refine sphPot_chart_antipode (a := G p) (f := chartAt ℂ (G p) ∘ G ∘ (chartAt ℂ p).symm)
    (differentiableAt_of_deriv_ne_zero (hloc p)) ?_
  simp only [Function.comp_apply, (chartAt ℂ p).left_inv hp]

end Invariance

/-! ### The non-orientable case of the Liouville equation -/

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The Liouville equation `Δ₀ u = K₀ - e^{2u}` on a compact connected non-orientable surface
with positive curvature: the spherical potential of the normalized degree-one map on the
orientation double cover is invariant under the deck involution and descends to `M`. -/
theorem liouville_of_not_isoOrientable (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    (hpos : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
        g₀.inner x (X x) (Y x) = 0 →
        0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))
    (hno : ¬ IsoOrientable g₀ cov) :
    ∃ u : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u ∧
      ∀ (X Y : (x : M) → TangentSpace I x),
        ContMDiff I (ModelWithCorners.tangent I) ∞ (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
        ContMDiff I (ModelWithCorners.tangent I) ∞ (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
        ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) →
          g₀.inner x (X x) (Y x) = (0 : ℝ) →
          (mvfderiv I (fun y : M => mvfderiv I u y (X y)) x (X x) -
              mvfderiv I u x (cov X x (X x))) +
            (mvfderiv I (fun y : M => mvfderiv I u y (Y y)) x (Y x) -
              mvfderiv I u x (cov Y x (Y x)))
            = g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) -
              1 * Real.exp (2 * u x) := by
  -- the orientation double cover of `M` built from a choice of isothermal charts
  let c₀ : ∀ x : M, IsothermalChart g₀ cov x := fun x ↦
    Classical.choice (exists_isothermalChart g₀ hdim hg cov hc htor hmet hpos x)
  obtain ⟨X, _, _, _, _, _, _, P, σ, hproj, hfib, hsurj, hopen, -, hconf⟩ :=
    exists_orientation_cover hdim hg c₀ hno
  -- it has genus zero, hence a degree-one map to the sphere, normalized against `σ`
  obtain ⟨F, hF, hne, hdeg⟩ := exists_degree_one (P.genus_eq_zero hdim hg hmet hpos)
  obtain ⟨G, hG, -, hloc, hanti⟩ := exists_antipodal_degree_one σ hF hne hdeg
  -- the spherical potential of `G` is `σ`-invariant, so it descends to `M`
  have hinv : ∀ p, P.sphPotential G (σ.toFun p) = P.sphPotential G p :=
    P.sphPotential_antiInvolution σ hproj hconf hG hloc hanti
  choose lift hlift using (hsurj : ∀ y, ∃ p, P.proj p = y)
  obtain ⟨u, hu⟩ : ∃ u : M → ℝ, ∀ r, u (P.proj r) = P.sphPotential G r := by
    refine ⟨fun y ↦ P.sphPotential G (lift y), fun r ↦ ?_⟩
    show P.sphPotential G (lift (P.proj r)) = P.sphPotential G r
    rcases hfib r (lift (P.proj r)) (hlift _) with h | h
    · rw [h]
    · rw [h, hinv]
  have htrans : ∀ q₁ q₂ r : X, r ∈ (chartAt ℂ q₁).source → r ∈ (chartAt ℂ q₂).source →
      ‖deriv (chartAt ℂ q₂ ∘ (chartAt ℂ q₁).symm) (chartAt ℂ q₁ r)‖ =
        Real.exp ((P.iso q₂).conf (P.proj r) - (P.iso q₁).conf (P.proj r)) :=
    fun _ _ _ hr₁ hr₂ ↦ P.norm_deriv_transition hdim hr₁ hr₂
  -- near every point, `u` is a conformal factor plus the spherical potential of a chart of `G`
  have hloc' : ∀ y : M, ∃ (x₀ : M) (C : IsothermalChart g₀ cov x₀) (φ : ℂ → ℂ),
      y ∈ C.chart.source ∧
      (∀ᶠ z in 𝓝 y, u z = C.conf z + sphPot φ (C.chart z)) ∧
      (∀ᶠ ζ in 𝓝 (C.chart y), AnalyticAt ℂ φ ζ ∧ deriv φ ζ ≠ 0) := by
    intro y
    obtain ⟨p, rfl⟩ : ∃ p, P.proj p = y := ⟨lift y, hlift y⟩
    obtain ⟨hev, han⟩ := P.sphPotential_local htrans hG hloc p
    refine ⟨P.proj p, P.iso p, chartAt ℂ (G p) ∘ G ∘ (chartAt ℂ p).symm,
      (P.iso p).mem_source, ?_, ?_⟩
    · have hW : ∀ᶠ r in 𝓝 p, (P.sphPotential G r = (P.iso p).conf (P.proj r) +
          sphPot (chartAt ℂ (G p) ∘ G ∘ (chartAt ℂ p).symm) (chartAt ℂ p r)) ∧
          r ∈ (chartAt ℂ p).source :=
        hev.and ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
      filter_upwards [hopen.image_mem_nhds hW] with z hz
      obtain ⟨r, ⟨hr1, hr2⟩, rfl⟩ := hz
      rw [hu r, hr1, P.chart_apply p r hr2]
    · rw [← P.chart_apply p p (mem_chart_source ℂ p)]
      exact han
  obtain ⟨hsmooth, hlap⟩ := liouville_of_local_sphPot hdim hg cov hc htor hmet hloc'
  exact ⟨u, hsmooth, hlap⟩

end Descent

end Submission.Obl.SphereFlow__surface_rounding.Complex
