import Submission.Lib.FramedTorusCharts
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Submission.Obl.Surgery__localizedTetrahedronTori.StaticDeformation

/-! A pair selector can use controls depending smoothly on the point of
collision. Its collision frame holds these common controls fixed while
differentiating in the spatial argument. A controlled ambient deformation
gives a compact smooth marking of this frame. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.ControlledMarking

open Submission.Lib TetrahedronIntegral FramedTorusCharts
open StaticDeletions Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

def ofFamily (g : ℝ × A → E ≃ₘ[ℝ] E)
    (hg : ContDiff ℝ ∞ (fun p : (ℝ × A) × E ↦ g p.1 p.2))
    (h₀ : ∀ a, g (0,a) = Diffeomorph.refl _ _ _)
    (hK : ∃ r < (1:ℝ), ∀ u ∈ Icc (0:ℝ) 1, ∀ a x, r < ‖x‖ → g (u,a) x = x)
    (c : E → A) (hc : ContDiff ℝ ∞ c) :
    Marking (fun x ↦ fderiv ℝ (g (1,c x)) x) where
  path z := fderiv ℝ (g (z.1,c z.2)) z.2
  smooth := by
    have h : ContDiff ℝ ∞ (Function.uncurry (fun (z : ℝ × E) (y : E) ↦ g (z.1,c z.2) y)) :=
      hg.comp (((contDiff_fst.comp contDiff_fst).prodMk
        (hc.comp (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd)
    exact h.fderiv contDiff_snd (by simp)
  invertible u _ x := by
    have h := (g (u,c x)).isInvertible_mfderiv (x := x) (by simp)
    rw [mfderiv_eq_fderiv] at h
    exact h.bijective
  start x := by
    rw [h₀]
    exact fderiv_id
  finish _ := rfl
  collar := by
    obtain ⟨r,hr,h⟩ := hK
    refine ⟨r,hr,fun u hu x hx ↦ ?_⟩
    have he : (g (u,c x) : E → E) =ᶠ[𝓝 x] id := by
      filter_upwards [continuous_norm.continuousAt (Ioi_mem_nhds hx)] with y hy
      exact h u hu (c x) y hy
    rw [he.fderiv_eq,fderiv_id]

/-- Products apply even when intermediate ambient deformations have
overlapping supports. Only their pointwise invertible frames are composed. -/
def comp {a b : E → Mat} (A : Marking a) (B : Marking b) :
    Marking (fun x ↦ (a x).comp (b x)) where
  path z := (A.path z).comp (B.path z)
  smooth := A.smooth.clm_comp B.smooth
  invertible u hu x := (A.invertible u hu x).comp (B.invertible u hu x)
  start x := by rw [A.start,B.start,ContinuousLinearMap.comp_id]
  finish x := by rw [A.finish,B.finish]
  collar := by
    obtain ⟨r,hr,ha⟩ := A.collar
    obtain ⟨s,hs,hb⟩ := B.collar
    refine ⟨max r s,max_lt hr hs,fun u hu x hx ↦ ?_⟩
    rw [ha u hu x ((le_max_left ..).trans_lt hx),hb u hu x ((le_max_right ..).trans_lt hx),
      ContinuousLinearMap.comp_id]

variable {M : TypeIPush.Model} (K : Family M)
variable (e : Space ≃ₘ[ℝ] E)

def placed (rev : Bool) (p : ℝ × (ℝ × ℝ)) : E ≃ₘ[ℝ] E :=
  (e.symm.trans (StaticDeformation.deform K rev p.2.1 p.2.2 p.1)).trans e

theorem placed_one (rev : Bool) (m b : ℝ) : placed K e rev (1,m,b) =
    (e.symm.trans (K.extDir rev m b)).trans e := by
  rw [placed,StaticDeformation.deform_one]

theorem placed_zero (rev : Bool) (p : ℝ × ℝ) : placed K e rev (0,p) = Diffeomorph.refl _ _ _ := by
  ext1 x
  simp [placed,StaticDeformation.deform_zero]

theorem smooth_placed (rev : Bool) :
    ContDiff ℝ ∞ (fun z : (ℝ × (ℝ × ℝ)) × E ↦ placed K e rev z.1 z.2) := by
  let p (z : (ℝ × (ℝ × ℝ)) × E) : BallMotion.Parameters := (z.1.2.1,z.1.2.2,z.1.1)
  have hp : ContDiff ℝ ∞ p := (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
    ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).prodMk (contDiff_fst.comp contDiff_fst))
  exact e.contDiff.comp ((StaticDeformation.smooth_deform K rev).comp
    (f := fun z ↦ (p z,e.symm z.2)) (hp.prodMk (e.symm.contDiff.comp contDiff_snd)))

theorem placed_outside (rev : Bool) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (a : ℝ × ℝ)
    {x : E} (hx : e.symm x ∉ K.carrier) : placed K e rev (u,a) x = x := by
  change e (StaticDeformation.deform K rev _ _ u (e.symm x)) = x
  rw [StaticDeformation.deform_outside K rev _ _ hu hx,e.apply_symm_apply]

/-- Both directions of an actual placed stationary chart supply the
marking at the coincident point for any smooth choice of its shared flags. -/
def stationary (rev : Bool) (c : E → ℝ × ℝ) (hc : ContDiff ℝ ∞ c)
    {r : ℝ} (hr : r < 1) (he : ∀ x ∈ K.carrier, ‖e x‖ ≤ r) :
    Marking (fun x ↦ fderiv ℝ ((e.symm.trans (K.extDir rev (c x).1 (c x).2)).trans e) x) := by
  have hK : ∀ u ∈ Icc (0:ℝ) 1, ∀ a x, r < ‖x‖ → placed K e rev (u,a) x = x := by
    intro u hu a x hx
    have h : e.symm x ∉ K.carrier := by
      intro h'
      exact hx.not_ge (e.apply_symm_apply x ▸ he _ h')
    exact placed_outside K e rev hu a h
  have m := ofFamily (placed K e rev) (smooth_placed K e rev) (placed_zero K e rev) ⟨r,hr,hK⟩ c hc
  have h₁ (p : ℝ × ℝ) : placed K e rev (1,p) = (e.symm.trans (K.extDir rev p.1 p.2)).trans e :=
    placed_one K e rev p.1 p.2
  simpa only [h₁] using m

/-- Run a fixed reference extension followed by an inverse selected
extension. Differentiation is taken after their composition, so the
second derivative is evaluated at the actual intermediate point. -/
def relative (ref : ℝ × ℝ) (p : ℝ × (ℝ × ℝ)) : E ≃ₘ[ℝ] E :=
  (placed K e false (p.1,ref)).trans (placed K e true p)

def relativeMarking (ref : ℝ × ℝ) (c : E → ℝ × ℝ) (hc : ContDiff ℝ ∞ c)
    {r : ℝ} (hr : r < 1) (he : ∀ x ∈ K.carrier, ‖e x‖ ≤ r) :
    Marking (fun x ↦ fderiv ℝ (relative K e ref (1,c x)) x) := by
  refine ofFamily (relative K e ref) ?_ ?_ ?_ c hc
  · have hf : ContDiff ℝ ∞ (fun z : (ℝ × (ℝ × ℝ)) × E ↦ placed K e false (z.1.1,ref) z.2) :=
      (smooth_placed K e false).comp (f := fun z : (ℝ × (ℝ × ℝ)) × E ↦ ((z.1.1,ref),z.2))
        (((contDiff_fst.comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd)
    change ContDiff ℝ ∞ (fun z : (ℝ × (ℝ × ℝ)) × E ↦ placed K e true z.1 (placed K e false (z.1.1,ref) z.2))
    exact (smooth_placed K e true).comp (f := fun z : (ℝ × (ℝ × ℝ)) × E ↦ (z.1,placed K e false (z.1.1,ref) z.2))
      (contDiff_fst.prodMk hf)
  · intro a
    simp only [relative,placed_zero,Diffeomorph.refl_trans]
  · refine ⟨r,hr,fun u hu a x hx ↦ ?_⟩
    have h : e.symm x ∉ K.carrier := fun h' ↦ hx.not_ge (e.apply_symm_apply x ▸ he _ h')
    change placed K e true (u,a) (placed K e false (u,ref) x) = x
    rw [placed_outside K e false hu ref h,placed_outside K e true hu a h]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.ControlledMarking
