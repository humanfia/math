import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.WideBandCells
import Submission.Obl.E197__uniform_density_for_slices_and_anchors
import Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs
import Submission.Obl.E197__two_common_ranks_null_on_wide_bands.RankErrors
import Submission.Obl.E197__affine_colour_comparisons_of_rank_accuracy
import Submission.Obl.E197__sparse_transition_marks_from_affine_tests
import Submission.Obl.E197__two_common_ranks_null_on_wide_bands.AnchorSums
import Submission.Obl.E197__two_common_ranks_null_on_wide_bands.IntervalCount
import Submission.Obl.E197__two_common_ranks_null_on_wide_bands.RankFields
import Submission.Obl.E197__two_common_ranks_null_on_wide_bands.References
import Submission.Obl.E197__two_common_ranks_null_on_wide_bands.ResidueCells

open Filter MeasureTheory Set
open Submission.Lib.RankedDilation Submission.Lib.WideBandCells

namespace Submission.Obl.E197__two_common_ranks_null_on_wide_bands

private theorem anchorOrder_of_density {e : Bool → ℕ → ℕ} {d : ℝ} (hd : 0 < d)
    (hdense : AnchorDensity e d) : UniformAnchorOrder e := by
  obtain ⟨h, hh, hbasis⟩ := exists_uniform_order_of_anchor_density hd
  refine ⟨h, hh, fun M hM v c ↦ ?_⟩
  obtain ⟨hfreq, hpair⟩ := hdense M hM v c
  exact hbasis (anchors e M v c) hfreq hpair

private theorem referencePairs_of_realizes {e : Bool → ℕ → ℕ} {m : Model}
    (hm : m.Realizes e) : HasReferencePairs m := by
  let μ : Measure m.group := m.haar.comap Subtype.val
  let : IsProbabilityMeasure μ := isProbabilityMeasure_comap_haar hm
  obtain ⟨_, _, hclosed, _, hmass, hsupport, hinvar, _⟩ := hm
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  let : CompactSpace m.group := isCompact_iff_compactSpace.mp hclosed.isCompact
  let : SecondCountableTopology (AddCircle (1 : ℝ)) := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology m.group :=
    TopologicalSpace.Subtype.secondCountableTopology (m.group : Set Phase)
  let : μ.IsAddHaarMeasure :=
    isAddHaarMeasure_comap_subgroupCoe m.group hclosed m.haar hsupport hinvar
  intro T hT R hR hfree
  exact ae_positive_reference_pairs μ hT hR hfree

private theorem graphs_on_common_intersection {e : Bool → ℕ → ℕ} {m : Model}
    (hm : m.Realizes e) (I : Set ℝ) :
    let S := common (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar
    let A := S false I ∩ S true I
    MeasurableSet A ∧ HasRankGraphs m I A := by
  let S (c : Bool) := common (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c I
  have hmeas (c : Bool) : MeasurableSet (S c) := by
    obtain ⟨_, _, hs, _⟩ := exists_measurable_commonRank hm c I
    exact hs
  refine ⟨(hmeas false).inter (hmeas true), ?_⟩
  intro c
  obtain ⟨R, hR, _, hgraph, hfree⟩ := exists_measurable_commonRank hm c I
  have sub : S false ∩ S true ⊆ S c := by
    cases c
    · exact inter_subset_left
    · exact inter_subset_right
  refine ⟨R, hR, fun p hp ↦ hgraph p (sub hp), fun v ↦ ?_⟩
  have le := Measure.map_mono (Measure.restrict_mono_set m.ordinaryHaar sub) hR
  exact le_antisymm ((Measure.le_iff'.mp le {v}).trans_eq (hfree v)) bot_le

private theorem rankErrors_mono {D : Cells} {e : Bool → ℕ → ℕ} {N : ℕ → ℝ}
    {L U η ε : ℝ} (h : D.RankErrors e N L U η) (hle : η ≤ ε) :
    D.RankErrors e N L U ε :=
  fun s hs v ↦ (h s hs v).mono fun _ hj ↦ hj.trans hle

private theorem minority_fraction {word : ℤ → Bool} {E : Set ℤ} {lo hi : ℤ} {τ : ℝ}
    (hlen : lo < hi) (hmarked : Submission.Lib.WideBandCells.MarkedChanges word E lo hi)
    (hfew : fraction lo hi E ≤ τ) (hτ : 1024 * τ ≤ 1) :
    ∃ c, fraction lo hi {i | word i = c} ≤ 5 * τ := by
  have hlen' : (0 : ℝ) < ((hi - lo : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hlen
  change (intervalCount E lo hi : ℝ) / ((hi - lo : ℤ) : ℝ) ≤ τ at hfew
  have hcnt := (div_le_iff₀ hlen').mp hfew
  have hsmall : 1024 * intervalCount E lo hi ≤ hi-lo := by
    have := mul_le_mul_of_nonneg_right hτ hlen'.le
    exact_mod_cast (show (1024 : ℝ) * intervalCount E lo hi ≤ ((hi-lo : ℤ) : ℝ) by
      linarith)
  obtain ⟨c, hc⟩ := minority_le_of_marked_changes hmarked hlen hsmall
  refine ⟨c, (div_le_iff₀ hlen').mpr ?_⟩
  have hc' : (intervalCount {i | word i = c} lo hi : ℝ) ≤ 5 * intervalCount E lo hi := by
    exact_mod_cast hc
  change (intervalCount {i | word i = c} lo hi : ℝ) ≤ 5 * τ * ((hi-lo : ℤ) : ℝ)
  linarith

private theorem false_of_dense_sparse {e : Bool → ℕ → ℕ} {N : ℕ → ℝ} {D : Cells}
    {L U d τ : ℝ} (hN : Tendsto N atTop atTop) (hdense : LowerProportions e L U d)
    (hτ : 1024 * τ ≤ 1) (hgap : 5 * τ < d) (hmarks : D.SparseMarks e N L U τ) : False := by
  let T := fun j ↦ N j / D.modulus
  have hT : Tendsto T atTop atTop :=
    hN.atTop_div_const (by exact_mod_cast D.positive)
  have hlower (c : Bool) : ∀ᶠ j in atTop,
      d ≤ fraction (cut L (T j)) (cut U (T j)) {i | D.word e i = c} := by
    simpa only [T, Cells.word, Cells.form, one_mul] using
      hT.eventually (hdense D.modulus D.positive (D.centre .base) c)
  obtain ⟨j, ⟨hlen, E, hm, he⟩, hfalse, htrue⟩ :=
    (hmarks.and ((hlower false).and (hlower true))).exists
  obtain ⟨c, hc⟩ := minority_fraction hlen hm he hτ
  cases c
  · exact hgap.not_ge (hfalse.trans hc)
  · exact hgap.not_ge (htrue.trans hc)

end Submission.Obl.E197__two_common_ranks_null_on_wide_bands

open Submission.Obl.E197__two_common_ranks_null_on_wide_bands

theorem Submission.E197.two_common_ranks_null_on_wide_bands : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → Submission.Lib.RankedDilation.Model.WideBandExclusion m := by
  intro e m he hm a b ha hab
  let t := (b / 4 - 2*a) / 4
  let L := a + t
  let U := 2*L + t
  have ht : 0 < t := by dsimp [t]; linarith
  have haL : a < L := by dsimp [L]; linarith
  have hL := ha.trans haL
  have hwide : 2*L < U := by dsimp [U]; linarith
  have hLU : L < U := by linarith
  have hUb : 4*U < b := by dsimp [U, L, t]; linarith
  obtain ⟨d, hd, hden, hanchor⟩ := uniform_density_for_slices_and_anchors e he L U hL hwide
  have horder := anchorOrder_of_density hd hanchor
  let τ := min (1/1024 : ℝ) (d/10)
  have hτpos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ : 1024 * τ ≤ 1 := by
    dsimp [τ]
    linarith [min_le_left (1/1024 : ℝ) (d/10)]
  have hgap : 5 * τ < d := by
    dsimp [τ]
    linarith [min_le_right (1/1024 : ℝ) (d/10)]
  obtain ⟨ε, hε, makeMarks⟩ :=
    sparse_transition_marks_from_affine_tests e m.scale he horder
      hm.1.1 hm.1.2.1 L U hL hLU τ hτpos
  obtain ⟨η, hη, compareColours⟩ :=
    affine_colour_comparisons_of_rank_accuracy e m.scale he horder
      hm.1.1 hm.1.2.1 L U hL hLU ε hε
  obtain ⟨θ, hθ, countErrors⟩ :=
    rankErrors_of_bandError e m he hm.1 a b L U hL haL hLU hUb
      (min η ε) (lt_min hη hε)
  let S := common (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar
  let A := S false (Ioo a b) ∩ S true (Ioo a b)
  change m.ordinaryHaar A = 0
  by_contra hA
  obtain ⟨hAm, hgraph⟩ := graphs_on_common_intersection hm.1 (Ioo a b)
  obtain ⟨D, hmass⟩ := ordered_rank_cells_of_atomless_graphs e m hm.1
    (referencePairs_of_realizes hm.1) a b ha (by linarith) A hAm (pos_iff_ne_zero.mpr hA)
    hgraph θ hθ
  have hrank := countErrors D hmass
  have hcolour := compareColours D (rankErrors_mono hrank (min_le_left _ _))
  exact false_of_dense_sparse hm.1.2.1 hden hτ hgap
    (makeMarks D (rankErrors_mono hrank (min_le_right _ _)) hcolour)
