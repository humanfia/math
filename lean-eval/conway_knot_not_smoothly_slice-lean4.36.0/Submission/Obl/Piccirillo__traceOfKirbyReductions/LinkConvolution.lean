import Submission.Obl.Piccirillo__traceOfKirbyReductions.LinkBlend
import Submission.Lib.MarkedHandles

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Filter Function Metric LeanEval.KnotTheory
open Submission.Lib.MarkedHandles Submission.Lib.ProjectedCurveSmoothing
open Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology unitInterval NNReal ContDiff

noncomputable section

/-- All blends from a regular clock to a sufficiently short convolution are
injective and have positive projected secants locally along the clock. -/
theorem regular_convolution_blends {f : ℝ → R3} (hf : RegularParameter f) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ r → ∀ t : I,
      InjOn (blend t f (mollify φ f)) (Ico 0 period) ∧
        ∀ s ∈ Ico 0 period, ∃ b > 0, ∃ m > 0, ∃ L,
          ProjectionBound (blend t f (mollify φ f)) (ball s b) L m := by
  have hc : Continuous (fun p : Unit × ℝ => f p.2) := hf.cont.comp continuous_snd
  have localP : LocallyProjected (fun _ : Unit => f) := by
    intro _ s
    obtain ⟨L,r,m,_,hr,hm,_,b⟩ := hf.bounds s
    exact ⟨univ,univ_mem,r,hr,m,hm,L,fun _ _ u hu v hv le => (b u hu v hv le).1⟩
  obtain ⟨R,hR,proj⟩ := uniform_projection_radius localP
  obtain ⟨d,hd,smooth⟩ := regular_mollifier_radius (q := fun _ : Unit => f) hc (fun _ => hf.per)
    (fun _ => hf.inj) localP
  refine ⟨min d (R/2),lt_min hd (half_pos hR),?_⟩
  intro φ small
  obtain ⟨hd',hR'⟩ := le_min_iff.mp small
  intro t
  refine ⟨(smooth φ hd' () t).1,?_⟩
  intro s hs
  obtain ⟨m,hm,L,bd⟩ := proj () s (Ico_subset_Icc_self hs)
  exact ⟨R/2,half_pos hR,m,hm,L,blend_projection (bd.mono (ball_subset_ball (half_le_self hR.le)))
    (bd.mollify hf.cont φ (by linarith)) t⟩

theorem separated_convolution_blends {f g : ℝ → R3}
    (hf : RegularParameter f) (hg : RegularParameter g) (clear : Disjoint (range f) (range g)) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ r → ∀ s t : I,
      Disjoint (range (blend s f (mollify φ f))) (range (blend t g (mollify φ g))) := by
  have fc : Continuous (fun p : Unit × ℝ => f p.2) := hf.cont.comp continuous_snd
  have gc : Continuous (fun p : Unit × ℝ => g p.2) := hg.cont.comp continuous_snd
  obtain ⟨η,hη,sep⟩ := separation_of_families (f := fun _ : Unit => f) (g := fun _ : Unit => g) fc gc
    (fun _ => clear)
  obtain ⟨r,hr,ha⟩ := mollifier_closeness_radius (q := fun _ : Unit => f) fc (show 0 < η/3 by positivity)
  obtain ⟨d,hd,hb⟩ := mollifier_closeness_radius (q := fun _ : Unit => g) gc (show 0 < η/3 by positivity)
  refine ⟨min r d,lt_min hr hd,?_⟩
  intro φ small s t
  apply disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,eq⟩
  let F := blend s f (mollify φ f)
  let G := blend t g (mollify φ g)
  obtain ⟨u,hu,au⟩ := (blend_periodic hf.per (mollify_periodic φ hf.per) s).exists_mem_Ico₀
    (mul_pos two_pos Real.pi_pos) a
  obtain ⟨v,hv,bv⟩ := (blend_periodic hg.per (mollify_periodic φ hg.per) t).exists_mem_Ico₀
    (mul_pos two_pos Real.pi_pos) b
  have same : F u = G v := au.symm.trans (eq.symm.trans bv)
  have less₁ : dist (F u) (f u) ≤ η/3 :=
    (blend_close ..).trans (ha φ (small.trans (min_le_left ..)) () u (Ico_subset_Icc_self hu))
  have less₂ : dist (G v) (g v) ≤ η/3 :=
    (blend_close ..).trans (hb φ (small.trans (min_le_right ..)) () v (Ico_subset_Icc_self hv))
  have tri := dist_triangle (f u) (F u) (g v)
  rw [dist_comm (f u) (F u),same] at tri
  rw [same] at less₁
  linarith only [tri,less₁,less₂,hη,sep () u v (Ico_subset_Icc_self hu) (Ico_subset_Icc_self hv)]

/-- One ambient isotopy carries every labelled component of a finite regular
link onto its exact convolution, with a single bound for the kernel radius. -/
theorem link_isotopy_to_convolution {ι : Type*} [Finite ι] (f : ι → ℝ → R3)
    (hf : ∀ i, RegularParameter (f i)) (apart : Pairwise fun i j => Disjoint (range (f i)) (range (f j))) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ r →
      ∃ Φ : TopAmbientIsotopy, ∀ i s, Φ.H 1 (f i s) = mollify φ (f i) s := by
  choose a ha bounds using fun i => regular_convolution_blends (hf i)
  let Pair := {p : ι × ι // p.1 ≠ p.2}
  choose b hb sep using fun p : Pair => separated_convolution_blends (hf p.val.1) (hf p.val.2) (apart p.property)
  obtain ⟨A,hA,smallA⟩ := common_positive_radius a ha
  obtain ⟨B,hB,smallB⟩ := common_positive_radius b hb
  refine ⟨min A B,lt_min hA hB,?_⟩
  intro φ small
  have hi (i) := bounds i φ ((small.trans (min_le_left ..)).trans (smallA i))
  have ht (i) := mollify_smooth φ (hf i).cont
  apply projected_link_blend_isotopy (f := f) (g := fun i => mollify φ (f i)) (fun i => (hf i).cont)
    (fun i => (ht i).continuous) (fun i => (hf i).per) (fun i => mollify_periodic φ (hf i).per)
    (fun i => ((ht i).of_le (by simp)).locallyLipschitz.sub (regular_locally_lipschitz (hf i)))
    (fun t i => (hi i t).1) (fun t i => (hi i t).2)
  intro t i j neq
  let p : Pair := ⟨(i,j),neq⟩
  exact sep p φ ((small.trans (min_le_right ..)).trans (smallB p)) t t

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
