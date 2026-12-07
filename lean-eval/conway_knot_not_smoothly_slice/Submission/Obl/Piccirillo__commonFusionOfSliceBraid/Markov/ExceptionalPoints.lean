import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.TranslationSweep
import Submission.Obl.Piccirillo__matchSplitRims.Paths

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter LeanEval.KnotTheory MeasureTheory
open Lib.OrientedPolygonMoves Lib.PolygonalMoves
open Piccirillo__matchSplitRims (NullCones sightLines nullCones_polygon)
open Piccirillo__triangleMovesOfFinitePLLinkMap (carrier)
open scoped Topology unitInterval ContDiff
noncomputable section

theorem nullCones_carrier {L : Set PLKnot} (hL : L.Finite) : NullCones (carrier L) := by
  let := hL.fintype
  apply (Piccirillo__matchSplitRims.NullCones.iUnion (S := fun P : L => P.val.image)
    (fun P => nullCones_polygon P.val)).mono
  intro x hx
  obtain ⟨P,hP⟩ := mem_iUnion.mp hx
  obtain ⟨hP,hx⟩ := mem_iUnion.mp hP
  exact mem_iUnion.mpr ⟨⟨P,hP⟩,hx⟩

/-- Almost every direction of a translation sweep misses a countable set of
points already disjoint from the original polygons. -/
theorem ae_sweep_avoids (L : Set PLKnot) (hL : L.Finite) (S : Set R3) (cnt : S.Countable)
    (away : Disjoint (carrier L) S) : ∀ᵐ v : R3, Disjoint (swept L v) S := by
  let := cnt.toEncodable
  let E (z : S) := (fun v : R3 => z.val + v) ⁻¹' sightLines z.val (carrier L)
  have zero (z : S) : volume (E z) = 0 := by
    simpa only [E,measure_preimage_add] using nullCones_carrier hL z
  have ok : ∀ᵐ v : R3, v ∉ ⋃ z : S, E z := by
    apply ae_iff.mpr
    exact measure_mono_null (fun _ h => not_not.mp h) (measure_iUnion_null zero)
  filter_upwards [ok] with v hv
  apply disjoint_left.mpr
  intro z hz hs
  obtain ⟨a,x,hx,eq⟩ := mem_iUnion.mp hz
  let c := 1-(a:ℝ)
  change x + c • v = z at eq
  have nz : c ≠ 0 := by
    rintro h
    have xz : x = z := by simpa [h] using eq
    exact disjoint_left.mp away hx (xz ▸ hs)
  apply hv
  refine mem_iUnion.mpr ⟨⟨z,hs⟩,x,hx,-c⁻¹,?_⟩
  change z + v = z + (-c⁻¹) • (x-z)
  have diff : x-z = (-c) • v := by rw [←eq,neg_smul]; abel
  simp [diff,smul_smul,nz]

/-- Compactly supported homeomorphisms smooth and regular off a closed
countable set give the full oriented polygon-pair conclusion whenever their
source link misses that set. -/
theorem finitePL_off_countable (L M : Set PLKnot) (hL : IsLink L) (hM : IsLink M)
    (h : R3 ≃ₜ R3) (K : Set R3) (hK : IsCompact K) (fix : EqOn h id Kᶜ)
    (carry : CarriesLink h L M) (S : Set R3) (cs : IsClosed S) (cnt : S.Countable)
    (miss : Disjoint (carrier L) S) (hs : ContDiffOn ℝ 1 (h : R3 → R3) Sᶜ)
    (hi : ∀ x ∉ S, DifferentiableAt ℝ (h.symm : R3 → R3) (h x)) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ CarriesLink g L M := by
  obtain ⟨r,away⟩ := translated_outside hL.1 hK
  have big : IsOpen {v : R3 | r < ‖v‖} := isOpen_lt continuous_const continuous_norm
  have dense := volume.dense_of_ae (ae_sweep_avoids L hL.1 S cnt miss)
  obtain ⟨v,hv,clear⟩ := dense.inter_open_nonempty _ big (NormedSpace.exists_lt_norm ℝ R3 r)
  have sub : swept L v ⊆ Sᶜ := disjoint_left.mp clear
  have df (x : R3) (hx : x ∈ swept L v) : DifferentiableAt ℝ (h : R3 → R3) x :=
    ((hs.differentiableOn (by decide)) x (sub hx)).differentiableAt (cs.isOpen_compl.mem_nhds (sub hx))
  apply finitePL_of_regular_sweep L M hL hM h carry v (fun x hx => fix (away v hv x hx))
    (fderiv ℝ h) ((hs.continuousOn_fderiv_of_isOpen cs.isOpen_compl le_rfl).mono sub) (fun x hx => (df x hx).hasFDerivAt)
  intro x hx
  refine ⟨fderiv ℝ h.symm (h x),fun z => ?_⟩
  have dc := (hi x (sub hx)).hasFDerivAt.comp x (df x hx).hasFDerivAt
  rw [show (h.symm : R3 → R3) ∘ h = id from funext h.symm_apply_apply] at dc
  exact congrArg (fun T : R3 →L[ℝ] R3 => T z) (dc.unique (hasFDerivAt_id x))

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
