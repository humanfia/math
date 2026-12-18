import Submission.Obl.Clifford__prescribedLocalStep.LinearEstimate
import Submission.Obl.Clifford__prescribedLocalStep.Exclusion

/-! # Interior estimates for the prescribed samples -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGraph (Scalar SmoothOdd)
open Submission.Lib.CliffordJacobi (Point Q space point_ne)
open Submission.Lib.CliffordGauge (InBall JetBounds)
open Submission.Lib.CliffordPrescribedPath (residual OnPath Detected Allowed samples)
open Submission.Lib.CliffordInterior Submission.Lib.CliffordElliptic
open Submission.Obl.Clifford__interiorJetBounds
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep.Interior

variable {H V W : Profile} {f : Scalar} {t b δ l u e : ℝ}

structure Trial (f : Scalar) (t : ℝ) (H : Profile) (δ b : ℝ) where
  amp : ℝ
  par : ℝ
  ratio : Ratios
  field : Profile
  size : 0 < amp ∧ amp ≤ b/2
  time : par ∈ Icc (0:ℝ) 1
  range : ratio ∈ box
  bound : InBall H δ field
  solves : OnPath f t H (ratio.1*amp^2) (ratio.2*amp) par (H + amp • field)

structure Probe (f : Scalar) (t : ℝ) (H : Profile) (δ b : ℝ) where
  trial : Trial f t H δ b
  dir : Profile
  bound : InBall H δ dir
  undetected : ¬ Detected f t H (trial.ratio.1*trial.amp^2) (trial.ratio.2*trial.amp)
    trial.par (H + trial.amp • trial.field) dir

variable (C : Chart H δ b)

theorem family_data (hh : Admissible H) {I : Type} (p : I → Trial f t H δ b) :
    Eqn.Family C.U (fun i => (p i).field ∘ C.q) ∧
    Ranges (b/2) (fun i => (p i).amp) (fun i => (p i).par) (fun i => (p i).ratio) ∧
    Solution C.U (law C f t) (loadTerm C f) (fun i => (p i).amp)
      (fun i => (p i).ratio) (fun i => (p i).par) (fun i => (p i).field ∘ C.q) :=
  ⟨trace_family C (fun i => (p i).bound),
    ⟨fun i => (p i).size,fun i => (p i).time,fun i => (p i).range⟩,
    fun i => solution_identity C hh (p i).size (p i).bound (p i).solves⟩

theorem estimates (hf : SmoothOdd f) (hh : Admissible H) (he : Forced f t H)
    (hb : 0 < b) {N : ℕ} (hN : Real.sqrt (scale N) ≤ b/2) :
    Traces C (samples f t H δ N) := by
  have hg : Valid C.U (b/2) (law C f t) (loadTerm C f) :=
    ⟨law_regular C hf hh he hb,fun _ hy hs => load_smooth C hf hh hy (by linarith)⟩
  intro K hk hs n
  obtain ⟨hv,hr,hsol⟩ := family_data C hh (id : Trial f t H δ b → _)
  obtain ⟨M,_,hM⟩ := UJ.bound (solution_bounds C.isOpen hg hv hr hsol n K hk hs) n le_rfl
  obtain ⟨hv',hr',hsol'⟩ := family_data C hh (Probe.trial (f := f) (t := t))
  have hw := trace_family C (V := fun a : Probe f t H δ b => a.dir) (fun a => a.bound)
  have htest := direction_bounds C.isOpen hg hv' hr' hsol' hw
    (fun a => test_identity C hh a.trial.size a.trial.bound a.bound a.undetected) n K hk hs
  obtain ⟨L,_,hL⟩ := UJ.bound htest n le_rfl
  refine ⟨max M L,?_⟩
  rintro V ⟨hV,k,e,hk',u,hu,r,ht,hcase⟩ x hx
  have ha : 0 < e ∧ e ≤ b/2 := ⟨hk'.2.2.1,hk'.2.2.2.1.trans hN⟩
  obtain ⟨a,haa,hscale⟩ := Tests.rescale hk'
  have hd : u/e ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hu.1 ha.1.le,(div_le_one ha.1).mpr hu.2⟩
  have hshift := div_mul_cancel₀ u ha.1.ne'
  rw [← hscale,← hshift] at hcase
  rcases hcase with hp | ⟨_,U,hU,hp,hn⟩
  · exact (hM ⟨e,r,(a,u/e),V,ha,ht,⟨haa,hd⟩,hV,hp⟩ x hx).trans (le_max_left _ _)
  · let trial : Trial f t H δ b := ⟨e,r,(a,u/e),U,ha,ht,⟨haa,hd⟩,hU,hp⟩
    exact (hL ⟨trial,V,hV,hn⟩ x hx).trans (le_max_right _ _)

theorem prescribedInterior (f : Scalar) (t : ℝ) (H : Profile)
    (hf : SmoothOdd f) (hh : Admissible H) (ht : Transverse H)
    (he : Submission.Lib.CliffordPrescribedPath.Forced f t H) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ N in atTop, ∀ a : ℝ, 0 < a → JetBounds (samples f t H δ N) a := by
  filter_upwards [interiorTraceTransfer H hh ht,interiorChartCover H hh ht] with δ h hc
  obtain ⟨b,hb,hcover⟩ := hc
  filter_upwards [tail_bound hb] with N hN
  exact h b hb hcover (samples f t H δ N) (fun _ hs => hs.1)
    (fun C => estimates C hf hh he hb (hN N le_rfl).2)

end Submission.Obl.Clifford__prescribedLocalStep.Interior
