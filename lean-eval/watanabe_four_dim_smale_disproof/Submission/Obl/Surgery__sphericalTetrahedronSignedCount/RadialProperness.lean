import Submission.Obl.Configuration__tetrahedronSignedAreaFormula.Radial
import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.TargetPaths

/-!
# Properness of the six radial extensions over good targets

A compact set of good targets gives a compact set of normalized directions.
The original properness theorem bounds all configuration coordinates. The
remaining six coordinates are recovered as lengths of the output vectors.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Set NormedSpace Topology Filter MeasureTheory Function
open Submission.Lib.TetrahedronDegree Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronSignedAreaFormula

noncomputable section

def blockTuple (y : ThickSpace) : Ambient := fun i ↦ WithLp.toLp 2 (fun j ↦ y (i,j))

def blockRadii (y : ThickSpace) (i : Fin 6) : ℝ := ‖blockTuple y i‖

def blockDirections (y : ThickSpace) : Ambient := fun i ↦ normalize (blockTuple y i)

def goodRadialTargets : Set ThickSpace :=
  {y | blockTuple y ∈ freeTargets ∧ ∀ i, blockRadii y i < 1}

theorem continuous_blockTuple : Continuous blockTuple := by
  apply continuous_pi
  intro i
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_apply (i,j))

theorem continuous_blockRadii (i : Fin 6) : Continuous (fun y ↦ blockRadii y i) :=
  ((continuous_apply i).comp continuous_blockTuple).norm

theorem isOpen_goodRadialTargets : IsOpen goodRadialTargets := by
  change IsOpen (blockTuple ⁻¹' freeTargets ∩ {y | ∀ i, blockRadii y i < 1})
  rw [Set.ofPred_forall]
  exact (isOpen_freeTargets.preimage continuous_blockTuple).inter (isOpen_iInter_of_finite
    fun i ↦ isOpen_lt (continuous_blockRadii i) continuous_const)

private theorem block_radial {p : SmoothLoop} (G : DirectionMap p) (x : ThickSpace) (i : Fin 6) :
    blockTuple (radialExtension G x) i = x (i,0) • edgeMap G i (sourceCoordinates x) := rfl

private theorem recover_radii {p : SmoothLoop} (G : DirectionMap p) {x : ThickSpace}
    (hx : x ∈ radialDomain) (i : Fin 6) : blockRadii (radialExtension G x) i = x (i,0) := by
  simp [blockRadii,block_radial,norm_smul,(edge_smooth_unit G (Submission.Obl.Configuration__tetrahedronSignedAreaFormula.interior_subset hx.1) i).2,
    abs_of_pos (hx.2 i).1]

private theorem recover_directions {p : SmoothLoop} (G : DirectionMap p) {x : ThickSpace}
    (hx : x ∈ radialDomain) :
    blockDirections (radialExtension G x) = (fun i ↦ edgeMap G i (sourceCoordinates x)) := by
  funext i
  rw [blockDirections, block_radial, normalize_smul_of_pos (hx.2 i).1, NormedSpace.normalize,
    (edge_smooth_unit G (Submission.Obl.Configuration__tetrahedronSignedAreaFormula.interior_subset hx.1) i).2, inv_one, one_smul]

/-- The radial map with source radii in (0,1) is proper over the selected
open target region. No extra collar of the configuration domain is needed. -/
theorem isCompact_radial_preimage {p : SmoothLoop} (G : DirectionMap p)
    {K : Set ThickSpace} (hK : IsCompact K) (hgood : K ⊆ goodRadialTargets) :
    IsCompact (radialDomain ∩ radialExtension G ⁻¹' K) := by
  classical
  have hdir : ContinuousOn blockDirections K := fun y hy ↦
    ((continuousAt_normalizedTuple (hgood hy).1.1).comp continuous_blockTuple.continuousAt).continuousWithinAt
  let C := {z ∈ configurationInterior | (fun e ↦ edgeMap G e z) ∈ blockDirections '' K}
  have hc : IsCompact C := isCompact_preimage G (hK.image_of_continuousOn hdir) (by
    rintro _ ⟨y,hy,rfl⟩
    exact (mem_freeTargets_iff.mp (hgood hy).1).2)
  let pack (w : ThickSpace × Total) := insertRadii (blockRadii w.1) w.2
  have hpack : Continuous pack := by
    apply continuous_pi
    rintro ⟨i,j⟩
    cases j using Fin.cases with
    | zero => exact (continuous_blockRadii i).comp continuous_fst
    | succ j => exact (PiLp.continuous_apply 2 (fun _ : Fin 18 ↦ ℝ) (finProdFinEquiv (i,j))).comp continuous_snd
  let S := pack '' (K ×ˢ C)
  have hS : IsCompact S := (hK.prod hc).image hpack
  have hSD : S ⊆ radialDomain := by
    rintro _ ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
    refine ⟨by simpa [pack,source_insertRadii] using hz.1,fun i ↦ ?_⟩
    exact ⟨norm_pos_iff.mpr ((hgood hy).1.1 i),(hgood hy).2 i⟩
  have hsmall : radialDomain ∩ radialExtension G ⁻¹' K ⊆ S := by
    rintro x ⟨hx,hKx⟩
    refine ⟨(radialExtension G x,sourceCoordinates x), ⟨hKx,hx.1,_,hKx,recover_directions G hx⟩,?_⟩
    change insertRadii (blockRadii (radialExtension G x)) (sourceCoordinates x) = x
    rw [show blockRadii (radialExtension G x) = _ from funext (recover_radii G hx)]
    exact insertRadii_source x
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hF : Continuous (fun x : S ↦ radialExtension G x.val) := continuousOn_iff_continuous_domRestrict.mp
    (fun x hx ↦ (smoothAt_radialExtension G (Submission.Obl.Configuration__tetrahedronSignedAreaFormula.interior_subset (hSD hx).1)).continuousAt.continuousWithinAt)
  have h := (hK.isClosed.preimage hF).isCompact.image continuous_subtype_val
  convert h using 1
  ext x
  exact ⟨fun hx ↦ ⟨⟨x,hsmall hx⟩,hx.2,rfl⟩,fun ⟨w, hw, he⟩ ↦ he ▸ ⟨hSD w.property,hw⟩⟩

/-- Give all six entries radius one half, retaining their directions. -/
def halfTarget (v : Ambient) : ThickSpace :=
  fun ej ↦ (1/2 : ℝ) * normalize (v ej.1) ej.2

theorem continuousOn_halfTarget : ContinuousOn halfTarget freeTargets := by
  intro v hv
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ej
  have h : ContinuousAt (fun w : Ambient ↦ normalize (w ej.1)) v :=
    (continuous_apply ej.1).continuousAt.comp (continuousAt_normalizedTuple hv.1)
  exact continuousAt_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) ej.2).continuousAt.comp h)

theorem halfTarget_good {v : Ambient} (hv : v ∈ freeTargets) : halfTarget v ∈ goodRadialTargets := by
  have he (i : Fin 6) : blockTuple (halfTarget v) i = (1/2 : ℝ) • normalize (v i) := rfl
  have hn (i : Fin 6) : ‖blockTuple (halfTarget v) i‖ = 1/2 := by
    rw [he,norm_smul,norm_normalize (hv.1 i)]
    norm_num
  constructor
  · apply mem_freeTargets_iff.mpr
    refine ⟨fun i ↦ norm_ne_zero_iff.mp (by rw [hn]; norm_num),?_⟩
    convert (mem_freeTargets_iff.mp hv).2 using 2
    funext i
    rw [he,normalize_smul_of_pos (by norm_num : (0:ℝ)<1/2)]
    change ‖normalize (v i)‖⁻¹ • normalize (v i) = normalize (v i)
    rw [norm_normalize (hv.1 i),inv_one,one_smul]
  · intro i
    change ‖blockTuple (halfTarget v) i‖ < 1
    rw [hn]
    norm_num

theorem ae_joined_radialTargets : ∃ a ∈ goodRadialTargets,
    ∀ᵐ y ∂targetMeasure 6, JoinedIn goodRadialTargets a (sphericalTarget (fun _ ↦ 1/2) y) := by
  obtain ⟨v,hv,hy⟩ := ae_joined_freeTargets
  refine ⟨halfTarget v,halfTarget_good hv,?_⟩
  filter_upwards [hy] with y h
  have h' : JoinedIn goodRadialTargets (halfTarget v) (halfTarget fun i ↦ (y i).val) :=
    (h.map continuousOn_halfTarget).mono (by rintro _ ⟨w,hw,rfl⟩; exact halfTarget_good hw)
  convert h' using 1
  funext ej
  simp [sphericalTarget,halfTarget,NormedSpace.normalize]

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
