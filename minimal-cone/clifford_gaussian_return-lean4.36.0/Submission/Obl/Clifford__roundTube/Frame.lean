import Submission.Obl.Clifford__roundTube.Disk
import Submission.Obl.Clifford__interiorJetBounds.Transfer

/-! The disk frame as the first component of the augmented frame.
The other components are constant along the disk. Uniqueness of
differentiation on the disk gives the same rank argument on its rim. -/

open CliffordGaussianReturn hiding disk
open Filter Set
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGauge Submission.Lib.CliffordRound
open Submission.Obl.Clifford__interiorJetBounds
open Submission.Obl.Clifford__radialParametrizations (dotSmooth invertible inverseCompact)
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__roundTube

structure SectionChart (H : Profile) (J : Y → X) : Prop where
  smooth : ∀ y ∈ disk, ∀ᶠ v in 𝓝 y, ContDiffAt ℝ ∞ J v
  bij : BijOn (base J) disk (Frame.base H)
  rank : ∀ y ∈ disk, Function.Injective (fderiv ℝ J y)

def embed (J : Y → X) (z : Params) : Frame.Domain := (base J z.1,z.2)
def diskCore : Set Params := disk ×ˢ {(0,1)}

variable {H : Profile} {J : Y → X} {z : Params}

theorem embed_core (hj : SectionChart H J) (hz : z ∈ diskCore) :
    embed J z ∈ Frame.core H := ⟨hj.bij.mapsTo hz.1,hz.2⟩

theorem frame_base (hj : SectionChart H J) (hz : z ∈ diskCore) :
    frame H J z = base J z.1 :=
  congrArg Prod.fst (Frame.frame_core (embed_core hj hz))

theorem smooth_embed (hj : SectionChart H J) (hy : z.1 ∈ disk) :
    ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (embed J) w := by
  filter_upwards [continuousAt_fst.eventually (hj.smooth _ hy)] with w hw
  have hb : ContDiffAt ℝ ∞ (base J) w.1 :=
    hw.prodMk (contDiffAt_const.sub dotSmooth.contDiffAt)
  exact (hb.comp w contDiffAt_fst).prodMk contDiffAt_snd

theorem embed_rank (hj : SectionChart H J) (hy : z.1 ∈ disk) :
    Function.Injective (fderiv ℝ (embed J) z) := by
  have hd := ((smooth_embed hj hy).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hf := ((hj.smooth _ hy).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h₁ := hd.fst.fst.unique (hf.comp z hasFDerivAt_fst)
  have h₂ := hd.snd.unique hasFDerivAt_snd
  intro v w e
  refine Prod.ext (hj.rank _ hy ?_) ?_
  · exact (DFunLike.congr_fun h₁ v).symm.trans
      ((congrArg (fun p : Frame.Domain => p.1.1) e).trans (DFunLike.congr_fun h₁ w))
  · exact (DFunLike.congr_fun h₂ v).symm.trans
      ((congrArg Prod.snd e).trans (DFunLike.congr_fun h₂ w))

theorem smooth_diskFrame (hh : Admissible H) (hj : SectionChart H J) :
    ∀ᶠ z in 𝓝ˢ diskCore, ContDiffAt ℝ ∞ (frame H J) z := by
  rw [eventually_nhdsSet_iff_forall]
  intro z hz
  have he := smooth_embed (z := z) hj hz.1
  have hq := (Frame.smooth_frame hh).filter_mono (nhds_le_nhdsSet (embed_core hj hz))
  filter_upwards [he,he.self_of_nhds.continuousAt.eventually hq] with w hw h
  exact (h.comp w hw).fst

theorem diskFrame_rank (hh : Admissible H) (ht : Transverse H) (hj : SectionChart H J)
    (hz : z ∈ diskCore) : Function.Injective (fderiv ℝ (frame H J) z) := by
  have hc := embed_core hj hz
  have hf := (((Frame.smooth_frame hh).self_of_nhdsSet _ hc).differentiableAt (by simp)).hasFDerivAt
  have he := ((smooth_embed (z := z) hj hz.1).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hd := hf.comp z he
  have hi : Function.Injective ((fderiv ℝ (Frame.frame H) (embed J z)).comp
      (fderiv ℝ (embed J) z)) :=
    (Frame.frame_invertible hh ht _ hc).injective.comp (embed_rank hj hz.1)
  let D : Set Params := disk ×ˢ univ
  have hm : z ∈ D := ⟨hz.1,mem_univ _⟩
  have hu : UniqueDiffOn ℝ D := disk_unique.prod uniqueDiffOn_univ
  have eq : EqOn (Frame.frame H ∘ embed J) (fun w => (frame H J w,(0,1))) D := by
    intro w hw
    have h := hj.bij.mapsTo hw.1
    exact Prod.ext rfl (Prod.ext h.2 h.1.2)
  have df := (((smooth_diskFrame hh hj).self_of_nhdsSet _ hz).differentiableAt
    (by simp)).hasFDerivAt
  have h := (hu _ hm).eq hd.hasFDerivWithinAt
    ((df.prodMk (hasFDerivAt_const ((0,1):ℝ × ℝ) z)).hasFDerivWithinAt.congr eq (eq hm))
  rw [h] at hi
  exact fun _ _ e => hi (Prod.ext e rfl)

theorem frame_core_inj (hj : SectionChart H J) : InjOn (frame H J) diskCore := by
  intro z hz w hw e
  rw [frame_base hj hz,frame_base hj hw] at e
  exact Prod.ext (hj.bij.injOn hz.1 hw.1 e)
    ((show z.2 = (0,1) from hz.2).trans (show w.2 = (0,1) from hw.2).symm)

/-- A common smooth inverse near the disk with tube coordinate 0 and scale 1. -/
theorem core_inverse (hh : Admissible H) (ht : Transverse H) (hj : SectionChart H J) :
    ∃ g : Point → Params, ∀ y ∈ disk,
      (∀ᶠ w in 𝓝 (y,(0:ℝ),(1:ℝ)), g (frame H J w) = w) ∧
      ∀ᶠ p in 𝓝 (base J y), frame H J (g p) = p ∧ ContDiffAt ℝ ∞ g p := by
  have hd : Module.finrank ℝ Point = Module.finrank ℝ Params := by
    simp [Params,Y,Point,X,E,Module.finrank_prod]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hd
  have hs := smooth_diskFrame hh hj
  have hc : IsCompact diskCore := disk_geometry.1.prod isCompact_singleton
  have hi : InjOn (e ∘ frame H J) diskCore :=
    fun _ hz _ hw h => frame_core_inj hj hz hw (e.injective h)
  have hd' (z) (hz : z ∈ diskCore) : (fderiv ℝ (e ∘ frame H J) z).IsInvertible := by
    apply invertible
    rw [fderiv_comp z e.differentiableAt
      ((hs.self_of_nhdsSet z hz).differentiableAt (by simp)),e.fderiv]
    exact e.injective.comp (diskFrame_rank hh ht hj hz)
  obtain ⟨g,hl,hr⟩ := inverseCompact hc hi
    (hs.mono fun w hw => e.contDiff.contDiffAt.comp w hw) hd'
  refine ⟨g ∘ e,fun y hy => ?_⟩
  have hm : (y,(0:ℝ),(1:ℝ)) ∈ diskCore := ⟨hy,rfl⟩
  have he : e (base J y) ∈ (e ∘ frame H J) '' diskCore :=
    ⟨_,hm,congrArg e (frame_base hj hm)⟩
  refine ⟨hl.filter_mono (nhds_le_nhdsSet hm),?_⟩
  filter_upwards [(e.continuous.tendsto _).eventually
    (hr.filter_mono (nhds_le_nhdsSet he))] with p hp
  exact ⟨e.injective hp.1,hp.2.comp p e.contDiff.contDiffAt⟩

end Submission.Obl.Clifford__roundTube
