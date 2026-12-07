-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/RegularCompression.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FramedShell
import Submission.Obl.Piccirillo__existsZeroFraming

/-! A regular smooth torus and a singular exterior compressing disk whose
boundary lies in a prescribed-width longitudinal annulus. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Function Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
open scoped ContDiff

theorem regular_compression_in_solid {J : Knot} {t : Submission.Lib.MeridianModels.Tube}
    (ht : Submission.Lib.KnotTrace.IsZeroFraming J t) {U : Set R3} (openU : IsOpen U)
    (d : C(Disk,R3)) (hd : Injective d) (hu : range d ⊆ U)
    (hm : range (fun z : Square => d (includeSquare z)) = range J.curve)
    {δ : ℝ} (hδ : 0 < δ) (hπ : δ ≤ Real.pi) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ framedSolid t a ⊆ U ∧ ∃ (ρ : R3 → ℝ) (O : Set R3) (f : C(Disk,R3)) (A : C(Square × Ioo (-δ) δ,R3)),
      {x | ρ x = 0} = framedLevel t a ∧ ContDiff ℝ ∞ ρ ∧ (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) ∧ {x | ρ x = 0} ⊆ U ∧ IsOpen O ∧ O ⊆ U ∧
      range f ⊆ O ∧ IsEmbedding A ∧ O ∩ {x | ρ x = 0} = range A ∧
      (∀ p : Square × Ioo (-δ) δ, ∃ w : ℂ, ‖w‖ = a ∧
        A p = framedEval t ((Submission.Lib.RoundTubeGeometry.squareAngle p.1:ℂ),w)) ∧
      (∀ z, f (includeSquare z) = A (z,⟨0,neg_lt_zero.mpr hδ,hδ⟩)) ∧
      (∀ w, ρ (f w) = 0 ↔ ‖w.val‖ = 1) ∧
      ¬ ∃ c : C(Disk,{x | ρ x = 0}), ∀ z, (c (includeSquare z)).val = f (includeSquare z) := by
  have coreU : range J.curve ⊆ U := by
    rw [← hm]
    rintro _ ⟨z,rfl⟩
    exact hu (mem_range_self _)
  obtain ⟨k,hk,hk1,small⟩ := framedSolid_small ht openU coreU
  obtain ⟨e,mark,solid,shell,coords⟩ := chart_of_framed_tube_coordinates ht hk hk1
  let r : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have h0 : 0 < r := by change (0:ℝ) < 1/2; norm_num
  have h1 : r < 1 := by change (1:ℝ)/2 < 1; norm_num
  obtain ⟨μ,f,O,op,sub,fr,win,rim,contact,ess⟩ := proper_longitude_in_band
    e openU (solid.symm ▸ small) d hu hd (hm.trans mark.symm) r h0 h1 hδ hπ
  have hkR : k * (r:ℝ) < 1 :=
    (mul_le_of_le_one_right hk.le r.property.2).trans_lt hk1
  obtain ⟨ρ,smooth,level,regular,_⟩ := framed_regular_level ht (mul_pos hk h0) hkR
  have eqL : {x | ρ x = 0} = range (tubeShell e r) := level.trans (shell r).symm
  have levelU : {x | ρ x = 0} ⊆ U := by
    rw [eqL]
    exact range_subset_iff.mpr (fun a => small (solid ▸ tubeShell_mem_carrier e r a))
  let A := (tubeShell e r).comp (longitudeBand μ δ)
  refine ⟨k*(r:ℝ),mul_pos hk h0,hkR,(framedSolid_mono t (mul_le_of_le_one_right hk.le r.property.2)).trans small,
    ρ,O,f,A,level,smooth,regular,levelU,op,sub,fr,(tubeShell_embedding e h0).comp
    (longitudeBand_open μ hπ).isEmbedding,eqL.symm ▸ win,fun p => coords r (longitudeBand μ δ p),?_,?_,?_⟩
  · intro z
    change f (includeSquare z) = tubeShell e r (longitudeBand μ δ _)
    rw [longitudeBand_center μ hδ,rim]
  · intro w
    change f w ∈ {x | ρ x = 0} ↔ _
    rw [eqL]
    exact contact w
  · rw [eqL]
    exact ess

theorem regular_compression_in_frame {J : Knot} {t : Submission.Lib.MeridianModels.Tube}
    (ht : Submission.Lib.KnotTrace.IsZeroFraming J t) {U : Set R3} (openU : IsOpen U)
    (d : C(Disk,R3)) (hd : Injective d) (hu : range d ⊆ U)
    (hm : range (fun z : Square => d (includeSquare z)) = range J.curve)
    {δ : ℝ} (hδ : 0 < δ) (hπ : δ ≤ Real.pi) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ (ρ : R3 → ℝ) (O : Set R3) (f : C(Disk,R3)) (A : C(Square × Ioo (-δ) δ,R3)),
      ContDiff ℝ ∞ ρ ∧ (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) ∧ {x | ρ x = 0} ⊆ U ∧ IsOpen O ∧ O ⊆ U ∧
      range f ⊆ O ∧ IsEmbedding A ∧ O ∩ {x | ρ x = 0} = range A ∧
      (∀ p : Square × Ioo (-δ) δ, ∃ w : ℂ, ‖w‖ = a ∧
        A p = framedEval t ((Submission.Lib.RoundTubeGeometry.squareAngle p.1:ℂ),w)) ∧
      (∀ z, f (includeSquare z) = A (z,⟨0,neg_lt_zero.mpr hδ,hδ⟩)) ∧
      (∀ w, ρ (f w) = 0 ↔ ‖w.val‖ = 1) ∧
      ¬ ∃ c : C(Disk,{x | ρ x = 0}), ∀ z, (c (includeSquare z)).val = f (includeSquare z) := by
  obtain ⟨a, ha, h1, _, ρ, O, f, A, _, data⟩ :=
    regular_compression_in_solid ht openU d hd hu hm hδ hπ
  exact ⟨a, ha, h1, ρ, O, f, A, data⟩

theorem regular_compression {J : Knot} {U : Set R3} (openU : IsOpen U)
    (d : C(Disk,R3)) (hd : Injective d) (hu : range d ⊆ U)
    (hm : range (fun z : Square => d (includeSquare z)) = range J.curve)
    {δ : ℝ} (hδ : 0 < δ) (hπ : δ ≤ Real.pi) :
    ∃ (ρ : R3 → ℝ) (O : Set R3) (f : C(Disk,R3)) (A : C(Square × Ioo (-δ) δ,R3)),
      ContDiff ℝ ∞ ρ ∧ (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) ∧ {x | ρ x = 0} ⊆ U ∧ IsOpen O ∧ O ⊆ U ∧
      range f ⊆ O ∧ IsEmbedding A ∧ O ∩ {x | ρ x = 0} = range A ∧
      (∀ z, f (includeSquare z) = A (z,⟨0,neg_lt_zero.mpr hδ,hδ⟩)) ∧
      (∀ w, ρ (f w) = 0 ↔ ‖w.val‖ = 1) ∧
      ¬ ∃ c : C(Disk,{x | ρ x = 0}), ∀ z, (c (includeSquare z)).val = f (includeSquare z) := by
  obtain ⟨t,ht⟩ := Submission.Piccirillo.existsZeroFraming J
  obtain ⟨_,_,_,ρ,O,f,A,smooth,regular,levelU,op,sub,fr,emb,win,_,rim,contact,ess⟩ :=
    regular_compression_in_frame ht openU d hd hu hm hδ hπ
  exact ⟨ρ,O,f,A,smooth,regular,levelU,op,sub,fr,emb,win,rim,contact,ess⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
