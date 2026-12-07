import Submission.Obl.Weinstein__rationalFloerSpectralLevels.EndpointCluster
import Submission.Obl.Weinstein__rationalFloerSpectralLevels.GradingEdge

/-! Local grading bounds for converging families of physical configurations. -/

noncomputable section
namespace Submission.Obl.Weinstein__rationalFloerSpectralLevels

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert DiscreteSpectral
open Set Filter Module
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private def segment (a b : Configuration I M) (s : ℝ) : Configuration I M :=
  ⟨a.potential + s • (b.potential - a.potential),
    a.curvature + s • (b.curvature - a.curvature),
    a.spinor + s • (b.spinor - a.spinor)⟩

private theorem segment_self (a : Configuration I M) (s : ℝ) : segment a a s = a := by
  change Configuration.mk _ _ _ = Configuration.mk a.potential a.curvature a.spinor
  congr 1
  · ext x v
    change a.potential x v + s * (a.potential x v - a.potential x v) = a.potential x v
    ring
  · ext x v t
    change a.curvature x v t + s * (a.curvature x v t - a.curvature x v t) = a.curvature x v t
    ring
  · simp

private theorem segment_zero (a b : Configuration I M) : segment a b 0 = a := by
  change Configuration.mk _ _ _ = Configuration.mk a.potential a.curvature a.spinor
  congr 1
  · ext x v
    change a.potential x v + 0 * (b.potential x v - a.potential x v) = a.potential x v
    ring
  · ext x v t
    change a.curvature x v t + 0 * (b.curvature x v t - a.curvature x v t) = a.curvature x v t
    ring
  · simp

private theorem segment_one (a b : Configuration I M) : segment a b 1 = b := by
  change Configuration.mk _ _ _ = Configuration.mk b.potential b.curvature b.spinor
  congr 1
  · ext x v
    change a.potential x v + 1 * (b.potential x v - a.potential x v) = b.potential x v
    ring
  · ext x v t
    change a.curvature x v t + 1 * (b.curvature x v t - a.curvature x v t) = b.curvature x v t
    ring
  · simp

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

omit [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] in
private theorem resolved (r : ℝ) {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) :
    Nonempty (Resolution (operator g hu r 1)) :=
  hessian_resolution_of_weak_eigen g hu r 1 (fun e _ h => weakEigen_smooth_rep g r u 1 e hu h)

/-- Every smooth configuration has a certified grading along its straight path. -/
theorem smooth_grading_exists (r : ℝ) (u : Configuration I M)
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) : ∃ j : ℤ, HasGrading g r u j := by
  have reg := regular_hessian_square g r (fun _ => u) Prod.fst (fun _ => hu)
    ((frame_components_continuous g u.potential).comp continuous_snd)
    (hu.continuous.comp continuous_snd) continuous_fst
  obtain ⟨j,_,_,_,hj,_,_,_,_⟩ := reg.indices
  exact ⟨j,(hasGrading_iff_windowIndex g r u j).mpr hj⟩

/-- With the half-open grading convention, passing to a nearby endpoint can
only decrease the limiting degree. The decrease is bounded by the rank of
the limiting [0,1) window, and vanishes at an invertible endpoint. -/
theorem grading_nearby {X : Type*} [TopologicalSpace X] (r : ℝ)
    (u : X → Configuration I M) (hu : ∀ x, ContMDiff I 𝓘(ℝ,Spinor) ∞ (u x).spinor)
    (hB : Continuous (fun z : X × M => g.frame.components (u z.1).potential z.2))
    (hψ : Continuous (fun z : X × M => (u z.1).spinor z.2)) (x₀ : X) :
    ∀ᶠ x in 𝓝 x₀, ∀ j k : ℤ, HasGrading g r (u x₀) j → HasGrading g r (u x) k →
      k ≤ j ∧ j - k ≤ (windowRank g r (u x₀) 1 1 : ℤ) ∧
        (inGap g r (u x₀) 1 0 → j = k) := by
  let base := u x₀
  let conf (z : X × ℝ) := segment base (u z.1) z.2
  have smooth (z : X × ℝ) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (conf z).spinor :=
    (hu x₀).add ((contMDiff_const (I' := 𝓘(ℝ)) (c := z.2)).smul ((hu z.1).sub (hu x₀)))
  let op (z : X × ℝ) := operator g (smooth z) r 1
  let op₀ := operator g (hu x₀) r 1
  have eq₀ (s : ℝ) : op (x₀,s) = op₀ := by
    dsimp only [op,op₀,conf,base]
    simp only [segment_self]
  let proj (q : (X × ℝ) × M) : X × M := (q.1.1,q.2)
  have hproj : Continuous proj := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have param : Continuous (fun q : (X × ℝ) × M => q.1.2) := continuous_snd.comp continuous_fst
  have hbase := (frame_components_continuous g base.potential).comp (continuous_snd (X := X × ℝ))
  have hφbase := (hu x₀).continuous.comp (continuous_snd (X := X × ℝ))
  have hA : Continuous (fun q : (X × ℝ) × M => g.frame.components (conf q.1).potential q.2) :=
    hbase.add (param.smul ((hB.comp hproj).sub hbase))
  have hφ : Continuous (fun q : (X × ℝ) × M => (conf q.1).spinor q.2) :=
    hφbase.add (param.smul ((hψ.comp hproj).sub hφbase))
  have hcoeff : Continuous (fun q : (X × ℝ) × M => coefficients g r (conf q.1) 1 q.2) := by
    simpa only [coefficients,one_smul,one_mul,Pi.smul_apply',Pi.smul_apply] using hA.prodMk
      ((continuous_const (y := Real.sqrt (2*r))).smul hφ : Continuous (fun q : (X × ℝ) × M => Real.sqrt (2*r) • (conf q.1).spinor q.2))
  have hop : ContinuousDifference op :=
    continuous_difference_of_coefficients g (fun _ => r) (fun _ => 1) conf smooth hcoeff
  obtain ⟨w,δ,hw,_,hδ,hker,hr₁,hclose⟩ := endpoint_window_control
    (resolved g r (hu x₀)).some (operator_symmetric g (hu x₀) r 1)
  let O : Set (X × ℝ) := {p | ∀ v, ‖op p v - op₀ v‖ ≤ δ*‖v‖}
  have htube : ({x₀} : Set X) ×ˢ Icc (0:ℝ) 1 ⊆ interior O := by
    rintro ⟨x,s⟩ ⟨hx,hs⟩
    obtain hx' : x = x₀ := hx
    subst x
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ y in 𝓝 (x₀,s), ∀ v, ‖op y v - op₀ v‖ ≤ δ*‖v‖
    rw [← eq₀ s]
    exact hop (x₀,s) δ hδ
  obtain ⟨U,W,hU,_,h₀,hI,hprod⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior htube
  filter_upwards [hU.mem_nhds (h₀ (mem_singleton x₀))] with x hx
  intro j k hj hk
  have hs (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) := hclose (op (x,s))
    (operator_symmetric g (smooth (x,s)) r 1) (resolved g r (smooth (x,s))).some
    (interior_subset (hprod (show (x,s) ∈ U ×ˢ W from ⟨hx,hI hs⟩)))
  have cut (s : ℝ) (ht : s ∈ Icc (0:ℝ) 1) :
      SpectralWindows.hessianGap g r (conf (x,s)) 1 w :=
    ⟨hw,(gap_iff g (smooth _) r 1 w).mp (hs s ht).1,
      (gap_iff g (smooth _) r 1 (-w)).mp (hs s ht).2.1⟩
  have hline : Continuous (fun p : ℝ × M => ((x,p.1),p.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hstart : conf (x,0) = u x₀ := segment_zero base (u x)
  have hend : conf (x,1) = u x := segment_one base (u x)
  have hJ : HasGrading g r (conf (x,0)) j := hstart.symm ▸ hj
  have hK : HasGrading g r (conf (x,1)) k := hend.symm ▸ hk
  have pathB := hA.comp (f := fun z : ℝ × M => ((x,z.1),z.2)) hline
  have pathφ := hφ.comp (f := fun z : ℝ × M => ((x,z.1),z.2)) hline
  have diff := grading_difference_at_cut g r (fun s => conf (x,s)) (fun s => smooth (x,s))
    pathB pathφ (w := w) cut (j := j) (k := k) hJ hK
  rw [hstart,hend] at diff
  have rk₀ : windowRank g r (u x₀) 1 w = finrank ℝ (LinearMap.ker op₀) := by
    change finrank ℝ (SpectralBands.band g r (u x₀) 1 (Ico 0 w)) = _
    rw [← band_rank g (hu x₀),hker]
  have rk₁ : finrank ℝ (LinearMap.ker op₀) ≤ windowRank g r (u x₀) 1 1 := by
    change _ ≤ finrank ℝ (SpectralBands.band g r (u x₀) 1 (Ico 0 1))
    rw [← band_rank g (hu x₀)]
    exact hr₁
  have rkn : windowRank g r (u x) 1 w ≤ finrank ℝ (LinearMap.ker op₀) := by
    have hh := (hs 1 (right_mem_Icc.mpr zero_le_one)).2.2
    rw [show op (x,1) = operator g (hu x) r 1 by dsimp only [op,conf]; simp only [segment_one],
      band_rank g (hu x)] at hh
    exact hh
  refine ⟨by omega,by omega,?_⟩
  intro hg
  have hgap := (gap_iff g (hu x₀) r 1 0).mpr hg
  have he : LinearMap.ker op₀ = ⊥ := LinearMap.ker_eq_bot'.mpr fun v hv =>
    hgap v (by simpa using hv)
  have hrz : finrank ℝ (LinearMap.ker op₀) = 0 := by rw [he]; simp
  omega

end Submission.Obl.Weinstein__rationalFloerSpectralLevels
