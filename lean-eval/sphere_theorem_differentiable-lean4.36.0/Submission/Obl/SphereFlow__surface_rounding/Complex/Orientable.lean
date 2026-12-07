import Submission.Obl.SphereFlow__surface_rounding.Complex.Bochner
import Submission.Obl.SphereFlow__surface_rounding.Complex.Potential
import Submission.Obl.SphereFlow__surface_rounding.Complex.DoubleCover

/-!
# The Liouville equation on an orientable surface

If a compact connected surface `(M, g₀)` of positive curvature is orientable (`IsoOrientable`),
its oriented isothermal charts form a complex atlas (`isoAtlas`), making `M` a compact Riemann
surface charted by isothermal charts (`isoAtlasCover`). By Bochner's argument it has genus zero
(`IsoCover.genus_eq_zero`), so it carries a holomorphic map `F` of degree one to the Riemann
sphere (`exists_degree_one`), locally univalent (`deriv_chart_ne_zero_of_degree_eq_one`). The
conformal factor `u` of the pulled-back round metric (`IsoCover.sphPotential`) is near every point
the conformal factor of an isothermal chart plus the spherical potential of `F` read in that
chart (`IsoCover.sphPotential_local`), hence solves `Δ₀ u = K₀ - e^{2u}`
(`liouville_of_local_sphPot`).
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

open Submission.Obl.constant_curvature_sphere

universe uE uH u

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

variable {g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)}

/-- The Liouville equation `Δ₀ u = K₀ - e^{2u}` on a compact connected orientable surface with
positive curvature, via uniformization of the Riemann surface of isothermal charts. -/
theorem liouville_of_isoOrientable (hdim : Module.finrank ℝ E = 2)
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
    (ho : IsoOrientable g₀ cov) :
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
  obtain ⟨c, hor⟩ := ho
  -- the oriented isothermal charts make `M` a compact Riemann surface
  let _ : ChartedSpace ℂ M := isoAtlas c
  have _ : IsManifold 𝓘(ℂ) ω M := isManifold_isoAtlas hdim c hor
  let P : IsoCover g₀ cov M := isoAtlasCover c
  -- of genus zero, by Bochner's argument
  have hgen : genus M = 0 := P.genus_eq_zero hdim hg hmet hpos
  -- so it has a locally univalent holomorphic map of degree one to the Riemann sphere
  obtain ⟨F, hF, hne, hdeg⟩ := exists_degree_one hgen
  have hloc : ∀ q : M, deriv (chartAt ℂ (F q) ∘ F ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) ≠ 0 :=
    deriv_chart_ne_zero_of_degree_eq_one hF hne hdeg
  have htrans : ∀ q₁ q₂ r : M, r ∈ (chartAt ℂ q₁).source → r ∈ (chartAt ℂ q₂).source →
      ‖deriv (chartAt ℂ q₂ ∘ (chartAt ℂ q₁).symm) (chartAt ℂ q₁ r)‖ =
        Real.exp ((P.iso q₂).conf (P.proj r) - (P.iso q₁).conf (P.proj r)) :=
    fun _ _ _ hr₁ hr₂ ↦ P.norm_deriv_transition hdim hr₁ hr₂
  -- the conformal factor of the pulled-back round metric solves the Liouville equation
  obtain ⟨hsm, hlap⟩ := liouville_of_local_sphPot hdim hg cov hc htor hmet
    (u := P.sphPotential F) fun y ↦ by
      obtain ⟨h1, h2⟩ := P.sphPotential_local htrans hF hloc y
      exact ⟨y, c y, chartAt ℂ (F y) ∘ F ∘ (chartAt ℂ y).symm, (c y).mem_source, h1, h2⟩
  exact ⟨P.sphPotential F, hsm, hlap⟩

end Submission.Obl.SphereFlow__surface_rounding.Complex
