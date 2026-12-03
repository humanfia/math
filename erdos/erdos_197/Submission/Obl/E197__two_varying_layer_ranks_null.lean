import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.LayerHalfArcs
import Submission.Obl.E197__two_varying_layer_ranks_null.Width
import Submission.Obl.E197__two_varying_layer_ranks_null.AffineCut
import Submission.Obl.E197__half_arc_at_two_varying_ranks
import Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres
import Submission.Obl.E197__two_varying_layer_ranks_null.Persistence
import Submission.Obl.E197__stationary_half_arcs_null_on_band

open Filter MeasureTheory Set
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs

namespace Submission.Obl.E197__two_varying_layer_ranks_null

/-- The length comparison fixes the width and character. With that width at
all three sites the cut satisfies the circle-valued reflection identity. -/
theorem exists_affine_arc {m : Model} {s : Phase} (tiles : ReflectedLayers m s) :
    ∃ (γ : ℕ →₀ ℤ) (a b : ℝ), NontrivialOnConnected m γ ∧
      ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ArcAt m s x γ ((a * x + b : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨w, hw⟩ := exists_ae_eq_width_of_reflection tiles.measurable_width tiles.measurable_colour (by
    filter_upwards [tiles.reflects] with p hp hx hy hc hr
    exact (hp hx hy hc hr).1)
  have hwidth := (ae_restrict_iff' measurableSet_Ioi).mp hw
  have href : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ 2 * p.2 - p.1)
      ((volume : Measure ℝ).prod volume) volume :=
    QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun y ↦
      (volume.measurePreserving_sub_left (2 * y)).quasiMeasurePreserving)
  obtain ⟨a, b, hcut⟩ := exists_affine_cut_of_same_colour_reflection
      tiles.measurable_colour tiles.measurable_cut (by
    filter_upwards [tiles.reflects, Measure.quasiMeasurePreserving_fst.ae hwidth,
      Measure.quasiMeasurePreserving_snd.ae hwidth, href.ae hwidth] with p hp hx hy hr hxp hyp hc hrp
    exact (hp hxp hyp hc hrp).2 ((hx hxp).trans (hy hyp).symm) ((hy hyp).trans (hr hrp).symm))
  have hprofile : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      NontrivialOnConnected m (tiles.characterOfWidth w) ∧
      ArcAt m s x (tiles.characterOfWidth w) ((a * x + b : ℝ) : AddCircle (1 : ℝ)) := by
    filter_upwards [tiles.represents, hw, hcut] with x hx hxw hxf
    simpa only [hxw, hxf] using hx.2
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.mpr (by simp)
  obtain ⟨_, hγ, _⟩ := hprofile.exists
  exact ⟨tiles.characterOfWidth w, a, b, hγ, hprofile.mono fun _ h ↦ h.2⟩

end Submission.Obl.E197__two_varying_layer_ranks_null

theorem Submission.E197.two_varying_layer_ranks_null : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → Submission.Lib.RankedDilation.Model.Maximal m e → Submission.Lib.RankedDilation.Model.Regular m → Submission.Lib.RankedDilation.Model.LayerExclusion m := by
  intro e m hpart hfull _hmax hregular
  have hlayer := E197.half_arc_at_two_varying_ranks e m hpart hfull
  have htiles := E197.tile_reflections_at_jointly_stable_fibres e m hpart hfull hregular.2
  have hstationary := Obl.E197__two_varying_layer_ranks_null.ae_affine_arc_stationary hfull.1 hregular.1
  have hexclude := E197.stationary_half_arcs_null_on_band e m hpart hfull 1 4 (by norm_num) (by norm_num)
  apply measure_eq_zero_iff_ae_notMem.mpr
  change ∀ᵐ s ∂m.ordinaryHaar, ¬ (∀ᵐ x ∂ProbabilityTheory.expMeasure 1, BothVary m s x)
  filter_upwards [hlayer, htiles, hstationary, hexclude] with s hl ht hs he hvary
  obtain ⟨tiles⟩ := ht (by
    filter_upwards [hvary, hl] with x hx hclass
    exact ⟨hx, hclass hx⟩)
  obtain ⟨γ, a, b, hγ, harc⟩ := Obl.E197__two_varying_layer_ranks_null.exists_affine_arc tiles
  obtain rfl := hs γ a b harc
  apply he γ b hγ
  apply ae_restrict_of_ae_restrict_of_subset (show Ioo (1 : ℝ) 4 ⊆ Ioi 0 from
    fun _ hx ↦ zero_lt_one.trans hx.1)
  simpa only [zero_mul, zero_add] using harc
