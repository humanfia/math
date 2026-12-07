import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.ConjugateMotion
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.ExceptionalPoints
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.SpatialCircuitBraiding.CircuitCompression

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter LeanEval.KnotTheory MeasureTheory
open Lib.OrientedPolygonMoves Lib.OrientedBraidClosure Lib.PolygonalMoves
open Piccirillo__triangleMovesOfFinitePLLinkMap (carrier component_subset loop_range loop_periodic)
open Piccirillo__rectangularLinkOfGridReading (finitePL_trans finitePL_symm)
open scoped Topology unitInterval
noncomputable section

theorem carrier_isCompact {L : Set PLKnot} (hL : L.Finite) : IsCompact (carrier L) := by
  let := hL.fintype
  let f (P : L) : C(ℝ,R3) := ⟨loop P,continuous_loop P⟩
  have co := SpatialCircuitBraiding.BraidingEdge.compact_circuit_carrier f (fun P => loop_periodic P)
  simpa only [f,ContinuousMap.coe_mk,loop_range,iUnion_subtype,carrier] using co

theorem carries_of_eq_on_carrier {L M : Set PLKnot} {f g : R3 → R3}
    (c : CarriesLink f L M) (eq : EqOn g f (carrier L)) : CarriesLink g L M := by
  have lift {P Q : PLKnot} (hp : P ∈ L) (k : Carries f (loop P) (loop Q)) : Carries g (loop P) (loop Q) := by
    obtain ⟨clock,period,move⟩ := k
    exact ⟨clock,period,fun s => (eq (component_subset hp ((loop_range P) ▸ mem_range_self s))).trans (move s)⟩
  constructor
  · intro P hp
    obtain ⟨Q,hQ,move⟩ := c.1 P hp
    exact ⟨Q,hQ,lift hp move⟩
  · intro Q hQ
    obtain ⟨P,hP,move⟩ := c.2 Q hQ
    exact ⟨P,hP,lift hP move⟩

/-- A homeomorphism fixing one translated copy of a compactum has a finite PL
realization on the original compactum if it is locally PL near its entire
translation sweep. The compactum itself need not be polyhedral. -/
theorem realize_affine_sweep {C : Set R3} (hc : IsCompact C) (h : R3 ≃ₜ R3) (v : R3)
    (fix : ∀ x ∈ C, h (x+v) = x+v)
    (localPL : ∀ t x, x ∈ C → AffineGerm h (x+shift t v)) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g h C := by
  let s (a : I) := shift a v
  have cs : Continuous s := by dsimp [s,shift]; fun_prop
  obtain ⟨k,K,pl,compact,sub,off,move⟩ := relative_translation_path s cs hc (affineGerm_open h) localPL 1 0
  have eq (x) (hx : x ∈ C) : k x = x+v := by simpa [s,shift] using move x hx
  have ko : EqOn k.symm id Kᶜ := fun x hx => k.injective ((k.apply_symm_apply x).trans (off hx).symm)
  refine ⟨k.trans (h.symm.trans (k.symm.trans h)),finitePL_trans pl
    (finitePL_conjugate h k.symm (finitePL_symm pl) compact ko sub),?_⟩
  intro x hx
  have fixed : h.symm (k x) = k x := h.symm_apply_eq.mpr (by rw [eq x hx,fix x hx])
  change h (k.symm (h.symm (k x))) = h x
  rw [fixed,k.symm_apply_apply]

theorem finitePL_of_affine_sweep (L M : Set PLKnot) (finite : L.Finite)
    (h : R3 ≃ₜ R3) (carry : CarriesLink h L M) (v : R3)
    (fixed : ∀ x ∈ carrier L, h (x+v) = x+v) (localPL : ∀ x ∈ swept L v, AffineGerm h x) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ CarriesLink g L M := by
  obtain ⟨g,pl,eq⟩ := realize_affine_sweep (carrier_isCompact finite) h v fixed
    (fun a x hx => localPL _ (mem_swept hx v a))
  exact ⟨g,pl,carries_of_eq_on_carrier carry eq⟩

/-- Isolated or countably many failures of local piecewise affinity can be
avoided simultaneously by a translated sweep of the whole polygonal link. -/
theorem finitePL_off_countable_affine (L M : Set PLKnot) (finite : L.Finite) (h : R3 ≃ₜ R3)
    {K : Set R3} (hK : IsCompact K) (fix : EqOn h id Kᶜ) (carry : CarriesLink h L M)
    {S : Set R3} (cnt : S.Countable) (miss : Disjoint (carrier L) S)
    (reg : ∀ x ∉ S, AffineGerm h x) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ CarriesLink g L M := by
  obtain ⟨r,away⟩ := translated_outside finite hK
  have big : IsOpen {v : R3 | r < ‖v‖} := isOpen_lt continuous_const continuous_norm
  have dense := volume.dense_of_ae (ae_sweep_avoids L finite S cnt miss)
  obtain ⟨v,hv,clear⟩ := dense.inter_open_nonempty _ big (NormedSpace.exists_lt_norm ℝ R3 r)
  exact finitePL_of_affine_sweep L M finite h carry v (fun x hx => fix (away v hv x hx))
    (fun x hx => reg x (disjoint_left.mp clear hx))

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
