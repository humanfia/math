import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.Flow
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.NormalizedRing
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Glue
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Germ

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open LocAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {ρ : ℝ → ℝ}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : NormalizedFlow g D R ρ)

include hF in
/-- The normalized equation for metric coefficients in a fixed chart. -/
lemma normalized_gco_flow (x₀ : M) (p : ℝ × E) (hp : p ∈ dom I x₀) (i j : Fin n) :
    pd (dom I x₀) ((1 : ℝ), (0 : E)) (gco b g x₀ i j) p =
      -(ricci (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀)) i j p +
        ricci (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀)) j i p) +
          2*ρ p.1*gco b g x₀ i j p := by
  rcases p with ⟨t,y⟩
  rcases hp with ⟨ht,hy⟩
  let q := (extChartAt I x₀).symm y
  have hq : q ∈ (chartAt H x₀).source := mem_source_of_mem_target hy
  have hyq : extChartAt I x₀ q = y := (extChartAt I x₀).right_inv hy
  have h1 := pd_time_hasDerivWithinAt (isOpen_target x₀) ht hy
    ((gco_contDiffOn b g hF.sm x₀ i j).differentiableOn (by simp) _ ⟨ht,hy⟩)
  have hfuneq : (fun s => gco b g x₀ i j (s,y)) =
      fun s => (g s).inner q (frameMap I x₀ q (b i)) (frameMap I x₀ q (b j)) := by
    funext s
    rw [← hyq, gco_eq_frame b g x₀ s hq]
    simp only [frameBasis_apply]
  have h2 := hF.ev t ht q (frameMap I x₀ q (b i)) (frameMap I x₀ q (b j))
  rw [← hfuneq] at h2
  have heq := (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv _ h1 h2
  have hric (i j : Fin n) := ricInt_frame b g hF.sm D R hF.cs hF.tor hF.met hF.curv x₀ ht hq i j
  erw [heq]
  rw [← hyq]
  change -(ricInt (R t) q (frameMap I x₀ q (b i)) (frameMap I x₀ q (b j)) +
      ricInt (R t) q (frameMap I x₀ q (b j)) (frameMap I x₀ q (b i))) +
      2*ρ t*(g t).inner q (frameMap I x₀ q (b i)) (frameMap I x₀ q (b j)) = _
  rw [hric, hric, gco_eq_frame b g x₀ t hq]
  simp only [frameBasis_apply]

variable (I) in
/-- The positive-time coordinate domain. -/
noncomputable def chartDomain (x₀ : M) : Set (ℝ × E) := Ioi 0 ×ˢ (extChartAt I x₀).target

lemma chartDomain_open (x₀ : M) : IsOpen (chartDomain I x₀) :=
  isOpen_Ioi.prod (isOpen_target x₀)

lemma chartDomain_sub_dom (x₀ : M) : chartDomain I x₀ ⊆ dom I x₀ :=
  fun p hp => ⟨(show 0 < p.1 from hp.1).le, hp.2⟩

include hF in
lemma chart_g_smooth (x₀ : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (gco b g x₀ i j) (chartDomain I x₀) :=
  (gco_contDiffOn b g hF.sm x₀ i j).mono (chartDomain_sub_dom x₀)

lemma chart_g_det (x₀ : M) :
    ∀ p ∈ chartDomain I x₀, (Matrix.of fun i j => gco b g x₀ i j p).det ≠ 0 :=
  fun _ hp => det_ne_zero_of_mem b g x₀ hp.2

variable (hρ : ContDiffOn ℝ ∞ ρ (Ioi 0))

/-- The time-dependent normalization as a smooth function on the coordinate domain. -/
noncomputable def chartRho (x₀ : M) : smoothAlg (chartDomain I x₀) :=
  ⟨resU _ (fun p : ℝ × E => ρ p.1),
    resU_mem_of_contDiffOn (hρ.comp contDiffOn_fst (fun _ hp => hp.1))⟩

/-- The normalized equation in the smooth coordinate algebra. -/
lemma chart_flow (x₀ : M) (i j : Fin n) :
    dDer (chartDomain_open x₀) ((1 : ℝ),(0 : E)) (gLoc (chart_g_smooth b hF x₀) i j) =
      -(ricci (fun k => ⇑(dDer (chartDomain_open x₀) ((0 : ℝ),b k)))
        (gLoc (chart_g_smooth b hF x₀)) (PLoc (chart_g_smooth b hF x₀) (chart_g_det b x₀)) i j +
        ricci (fun k => ⇑(dDer (chartDomain_open x₀) ((0 : ℝ),b k)))
        (gLoc (chart_g_smooth b hF x₀)) (PLoc (chart_g_smooth b hF x₀) (chart_g_det b x₀)) j i) +
      2*chartRho hρ x₀*gLoc (chart_g_smooth b hF x₀) i j := by
  apply eq_of_val_eq
  rw [val_dDer, val_gLoc, ← resU_pd (chartDomain_open x₀) (chartDomain_sub_dom x₀),
    map_add, map_neg, map_add, val_ricci_loc (chartDomain_open x₀) (chartDomain_sub_dom x₀),
    val_ricci_loc (chartDomain_open x₀) (chartDomain_sub_dom x₀)]
  funext p
  change pd (dom I x₀) ((1 : ℝ),(0 : E)) (gco b g x₀ i j) p =
    -(ricci (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀)) i j p +
      ricci (Dco I b x₀) (gco b g x₀) (invMat (gco b g x₀)) j i p) +
        2*ρ p.1.1*gco b g x₀ i j p
  exact normalized_gco_flow b hF x₀ p (chartDomain_sub_dom x₀ p.2) i j

/-- A geometric normalized Ricci flow gives normalized differential-ring data
on every positive-time coordinate domain. -/
noncomputable def normalizedChartData (x₀ : M) : NormalizedRFData (smoothAlg (chartDomain I x₀)) n where
  d k := dDer (chartDomain_open x₀) ((0 : ℝ),b k)
  dt := dDer (chartDomain_open x₀) ((1 : ℝ),(0 : E))
  g := gLoc (chart_g_smooth b hF x₀)
  P := PLoc (chart_g_smooth b hF x₀) (chart_g_det b x₀)
  ρ := chartRho hρ x₀
  hd _ _ f := dDer_comm _ _ _ f
  hdt _ f := dDer_comm _ _ _ f
  hg := gLoc_symm _ (fun i j p _ => gco_symm b g x₀ i j p)
  hP := PLoc_symm _ _ (fun i j p _ => gco_symm b g x₀ i j p)
  hgP := gLoc_mul_PLoc _ _
  hPg := PLoc_mul_gLoc _ _
  hflow := chart_flow b hF hρ x₀

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
