import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.ResidueArcs
import Submission.Obl.E197__balanced_arcs_of_full_model
import Submission.Obl.E197__balanced_arcs_of_stable_factor
import Submission.Obl.E197__affine_complement_of_mixed_layer_ranks
import Submission.Obl.E197__exists_flow_detecting_residue_arcs
import Submission.Obl.E197__exists_doubling_width_on_mixed_residues.Dilation
import Submission.Obl.E197__exists_doubling_width_on_mixed_residues.FibreSelection

open MeasureTheory ProbabilityTheory Set
open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs
open Submission.Obl.E197__exists_doubling_width_on_mixed_residues

theorem Submission.E197.exists_doubling_width_on_mixed_residues : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model) (X : Submission.Lib.RankedDilation.System), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → Submission.Lib.RankedDilation.Model.Maximal m e → Submission.Lib.RankedDilation.System.Retained X m e → Submission.Lib.RankedDilation.Model.Regular m → ∀ (c : Bool) (A : Set Submission.Lib.RankedDilation.Phase), Submission.Lib.RankedDilation.System.Mixed X m c A → ∃ w : X.states → ℝ, Measurable w ∧ (∀ᵐ P ∂(X.invariant : MeasureTheory.Measure X.states), 0 < w P) ∧ (∀ᵐ P ∂(X.invariant : MeasureTheory.Measure X.states), w (X.step P) = 2 * w P) := by
  intro e m X he hm _ hX hregular c A hmix
  obtain ⟨hA, hpositive, hmixed⟩ := hmix
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  obtain ⟨u, hu, hfibres⟩ := Submission.E197.exists_flow_detecting_residue_arcs e m hm
  apply width_on_fixed_fibre m X (!c) A hpositive hX.2.1.toMeasurePreserving.measurable u hu
  filter_upwards [hmixed] with P hmixedP
  obtain ⟨_, _, _, hinherits, d, i, hd, _, hfactor, hproj⟩ := hX.2.2 P
  have hlift := Submission.E197.balanced_arcs_of_full_model e d he hd (!c)
  have hvisible : BalancedArcs m P.1 (!c) := by
    rw [← hproj]
    exact Submission.E197.balanced_arcs_of_stable_factor e d m i he hd hm hfactor hregular
      (by rwa [hproj]) (!c) hlift
  have hflip := Submission.E197.affine_complement_of_mixed_layer_ranks e d m i P.1
    (X.step P).1 he hd hm hfactor hproj c A hA hpositive hmixedP hvisible (weight_step hm hX P (!c))
  filter_upwards [ae_restrict_of_ae hfibres, ae_restrict_of_ae hvisible, hmixedP, hflip]
    with s hflow harcs hs hflipS
  filter_upwards [harcs, hs.2, hflipS] with x hArc hbalanced hflipX
  exact ⟨hflow.1, hflow.2 _ (hArc hbalanced), hflipX⟩
