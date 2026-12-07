-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/FaceDisks.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.RadialDisk
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.FlagLevels
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.TrianglePages

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology
open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights

open DiskRegions

variable {V : Type} [Fintype V] [DecidableEq V]

private def lastCoord (z : ℂ) : ℝ := -z.re-z.im

private noncomputable def faceGauge (P : Finset (Finset V)) (i j k : V) (z : ℂ) : ℝ :=
  max (-3*min z.re (min z.im (lastCoord z))) (-2*tripleLevel P i j k z.re z.im (lastCoord z))

omit [Fintype V] in
private theorem faceGauge_disk (P : Finset (Finset V)) (i j k : V) :
    IsDiskRegion {z | faceGauge P i j k z ≤ 1} := by
  have cl : Continuous lastCoord := Complex.continuous_re.neg.sub Complex.continuous_im
  have ht := (continuous_tripleLevel P i j k).comp (f := fun z : ℂ => (z.re,z.im,lastCoord z))
    (Complex.continuous_re.prodMk (Complex.continuous_im.prodMk cl))
  apply disk_of_homogeneous (faceGauge P i j k) ((continuous_const.mul (Complex.continuous_re.min
    (Complex.continuous_im.min cl))).max (continuous_const.mul ht))
  · intro z
    apply lt_of_lt_of_le _ (le_max_left ..)
    have ne : min (z:ℂ).re (min (z:ℂ).im (lastCoord z)) < 0 := by
      by_contra! hh
      obtain ⟨ha,hb,hc⟩ := (le_min_iff.mp hh).imp_right le_min_iff.mp
      change 0 ≤ -(z:ℂ).re - (z:ℂ).im at hc
      apply z.coe_ne_zero
      exact Complex.ext (by change _ = 0; linarith) (by change _ = 0; linarith)
    exact mul_pos_of_neg_of_neg (by norm_num : (-3:ℝ)<0) ne
  · intro r z hr
    have hl : lastCoord (r • z) = r * lastCoord z := by simp [lastCoord]; ring
    simp only [faceGauge,hl,Complex.smul_re,Complex.smul_im,smul_eq_mul,tripleLevel_smul _ _ _ _ hr,
      ← mul_min_of_nonneg _ _ hr]
    rw [mul_max_of_nonneg _ _ hr]
    congr 1 <;> ring

private noncomputable def faceParam (i j k : V) (z : ℂ) : V → ℝ :=
  threeWeights i j k (1/3+z.re) (1/3+z.im) (1/3+lastCoord z)

omit [Fintype V] in
private theorem faceParam_eq {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (z : ℂ) :
    faceParam i j k z i = 1/3+z.re ∧ faceParam i j k z j = 1/3+z.im ∧
    faceParam i j k z k = 1/3+lastCoord z := by
  simp [faceParam,threeWeights,point,Pi.add_apply,Pi.smul_apply,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]

private theorem range_of_faceParam {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {x : V → ℝ} (hx : x ∈ face {i,j,k}) : x ∈ range (faceParam i j k) := by
  let z : ℂ := ⟨x i - 1/3,x j - 1/3⟩
  have sum := mass_of_face hx
  simp [mass,ij,ik,jk] at sum
  obtain ⟨fi,fj,fk⟩ := faceParam_eq ij ik jk z
  refine ⟨z,funext (fun a => ?_)⟩
  by_cases ha : a ∈ ({i,j,k} : Finset V)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · rw [fi]; change 1/3+(x _-1/3) = _; ring
    · rw [fj]; change 1/3+(x _-1/3) = _; ring
    · rw [fk]; change 1/3+(-(x _-1/3)-(x _-1/3)) = _; linarith
  · have h := not_or.mp (by simpa only [Finset.mem_insert,Finset.mem_singleton] using ha)
    simp [faceParam,threeWeights,Pi.add_apply,point,h.1,(not_or.mp h.2).1,(not_or.mp h.2).2,hx.2 a ha]

private theorem faceParam_mem {P : Finset (Finset V)} {i j k : V} (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (z : ℂ) :
    faceParam i j k z ∈ facePiece P {i,j,k} ↔ faceGauge P i j k z ≤ 1 := by
  obtain ⟨fi,fj,fk⟩ := faceParam_eq ij ik jk z
  have simplex : faceParam i j k z ∈ face {i,j,k} ↔
      -(1/3) ≤ min z.re (min z.im (lastCoord z)) := by
    simp only [le_min_iff]
    constructor
    · intro h
      have h₁ := h.1.1 i
      have h₂ := h.1.1 j
      have h₃ := h.1.1 k
      rw [fi] at h₁
      rw [fj] at h₂
      rw [fk] at h₃
      exact ⟨by linarith,by linarith,by linarith⟩
    · rintro ⟨a,b,c⟩
      exact threeWeights_mem _ _ _ (by linarith) (by linarith) (by linarith) (by unfold lastCoord; ring)
  change (_ ∈ face _ ∧ 1/2 ≤ flagLevel P _ _) ↔ max _ _ ≤ 1
  rw [simplex,flagLevel_triple P ij ik jk,fi,fj,fk,tripleLevel_add,max_le_iff]
  exact and_congr (by constructor <;> intro h <;> linarith) (by constructor <;> intro h <;> linarith)

/-- Each closed face-center region of the barycentric half-height cut is
a disk, for every choice of primal edges. -/
theorem facePiece_disk (P : Finset (Finset V)) {t : Finset V} (ht : t.card = 3) :
    IsDiskRegion (facePiece P t) := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := Finset.card_eq_three.mp ht
  let S := {z | faceGauge P i j k z ≤ 1}
  obtain ⟨e⟩ := faceGauge_disk P i j k
  let f : S → ↑(facePiece P {i,j,k}) := fun z => ⟨faceParam i j k z.val,(faceParam_mem ij ik jk _).mpr z.property⟩
  have cf : Continuous (faceParam i j k) := by
    unfold faceParam threeWeights
    have cl : Continuous lastCoord := Complex.continuous_re.neg.sub Complex.continuous_im
    exact (((continuous_const.add Complex.continuous_re).smul continuous_const).add
      ((continuous_const.add Complex.continuous_im).smul continuous_const)).add
      ((continuous_const.add cl).smul continuous_const)
  have cont : Continuous f := (cf.comp continuous_subtype_val).subtype_mk _
  have inj : Injective f := by
    intro x y h
    have eq := congrArg (fun a : ↑(facePiece P {i,j,k}) => a.val) h
    have h₁ := congrFun eq i
    have h₂ := congrFun eq j
    change faceParam i j k x.val i = faceParam i j k y.val i at h₁
    change faceParam i j k x.val j = faceParam i j k y.val j at h₂
    rw [(faceParam_eq ij ik jk _).1,(faceParam_eq ij ik jk _).1] at h₁
    rw [(faceParam_eq ij ik jk _).2.1,(faceParam_eq ij ik jk _).2.1] at h₂
    exact Subtype.ext (Complex.ext (by linarith) (by linarith))
  have sur : Surjective f := by
    intro y
    obtain ⟨z,hz⟩ := range_of_faceParam ij ik jk y.property.1
    exact ⟨⟨z,(faceParam_mem ij ik jk z).mp (hz.symm ▸ y.property)⟩,Subtype.ext hz⟩
  have : CompactSpace S := e.compactSpace
  exact ⟨e.trans (cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj,sur⟩))⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights
