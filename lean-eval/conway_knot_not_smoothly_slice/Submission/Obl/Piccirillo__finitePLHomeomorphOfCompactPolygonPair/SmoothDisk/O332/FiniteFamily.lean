import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.ChartTransport
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Essential
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Stability
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SupportedFamily

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
namespace SupportedSheetFamily

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.exists_uniform_local_ambient, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteFamily.lean:19-46, lib 73afa41051ce.
/-- One parameter neighborhood works for local ambient descriptions at every
source point, with injective original source patches. -/
theorem exists_uniform_local_ambient (L : List (SupportedSheetFamily A q ρ d))
    (hloc : ∀ z : Disk, ∃ U, IsOpen U ∧ z ∈ U ∧ InjOn d U) :
    ∃ V : Set A, IsOpen V ∧ (0 : A) ∈ V ∧
      ∀ z : Disk, ∃ (U : Set Disk) (H : AmbientFamily A q ρ),
        IsOpen U ∧ z ∈ U ∧ InjOn d U ∧
        ∀ a ∈ V, ∀ w ∈ U, perturb L a w = H.map a (d w) := by
  classical
  have hp (z : Disk) : ∃ (V : Set A) (U : Set Disk) (H : AmbientFamily A q ρ),
      IsOpen V ∧ (0 : A) ∈ V ∧ IsOpen U ∧ z ∈ U ∧ InjOn d U ∧
      ∀ a ∈ V, ∀ w ∈ U, perturb L a w = H.map a (d w) := by
    obtain ⟨H, hH⟩ := locally_ambient L z
    obtain ⟨V, U, hV, h0V, hU, hzU, hVU⟩ := mem_nhds_prod_iff'.mp hH
    obtain ⟨N, hN, hzN, hiN⟩ := hloc z
    exact ⟨V, U ∩ N, H, hV, h0V, hU.inter hN, ⟨hzU, hzN⟩,
      hiN.mono inter_subset_right, fun a ha w hw => hVU (show (a, w) ∈ V ×ˢ U from ⟨ha, hw.1⟩)⟩
  choose V U H hV h0V hU hzU hiU hEq using hp
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU (by
    intro z _
    exact mem_iUnion.mpr ⟨z, hzU z⟩)
  let W : Set A := ⋂ z ∈ s, V z
  refine ⟨W, isOpen_biInter_finset (fun z _ => hV z), ?_, ?_⟩
  · exact mem_iInter₂.mpr (fun z _ => h0V z)
  · intro z
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs (mem_univ z))
    exact ⟨U i, H i, hU i, hzi, hiU i,
      fun a ha w hw => hEq i a (mem_iInter₂.mp ha i hi) w hw⟩

end SupportedSheetFamily
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Filter
open scoped Topology
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
namespace SupportedSheetFamily
variable (L : List (SupportedSheetFamily A q ρ d)) {V : Set A} (hV : IsOpen V) (hm : ∀ z : Disk, ∃ (U : Set Disk) (H : AmbientFamily A q ρ), IsOpen U ∧ z ∈ U ∧ InjOn d U ∧ ∀ a ∈ V, ∀ w ∈ U, perturb L a w = H.map a (d w))
include hV hm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.continuousAt_perturb, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteFamily.lean:56-61, lib 73afa41051ce.
lemma continuousAt_perturb {a : A} (ha : a ∈ V) (z : Disk) :
    ContinuousAt (fun p : A × Disk => perturb L p.1 p.2) (a, z) := by
  obtain ⟨U, H, hU, hzU, _, hEq⟩ := hm z
  apply (H.continuous.comp (continuous_fst.prodMk (d.continuous.comp continuous_snd))).continuousAt.congr_of_eventuallyEq
  filter_upwards [(hV.prod hU).mem_nhds (show (a, z) ∈ V ×ˢ U from ⟨ha, hzU⟩)] with p hp
  exact hEq p.1 hp.1 p.2 hp.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.continuousOn_perturb, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteFamily.lean:63-64, lib 73afa41051ce.
lemma continuousOn_perturb : ContinuousOn (fun p : A × Disk => perturb L p.1 p.2) (V ×ˢ univ) :=
  fun p hp => (continuousAt_perturb L hV hm hp.1 p.2).continuousWithinAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.continuous_perturb, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteFamily.lean:66-70, lib 73afa41051ce.
lemma continuous_perturb {a : A} (ha : a ∈ V) : Continuous (perturb L a) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact (continuousAt_perturb L hV hm ha z).comp
    (continuous_const.continuousAt.prodMk continuous_id.continuousAt)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.disk, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteFamily.lean:80-81, lib 73afa41051ce.
/-- The continuous slice of the finite family. -/
def disk {a : A} (ha : a ∈ V) : C(Disk, Y) := ⟨perturb L a, continuous_perturb L hV hm ha⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.immersedCharts_disk, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteFamily.lean:83-95, lib 73afa41051ce.
lemma immersedCharts_disk (hq : IsLocalHomeomorph q) (hρ : Continuous ρ)
    (hd : ImmersedCharts q ρ d)
    (hd0 : ∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1)
    {a : A} (ha : a ∈ V) : ImmersedCharts q ρ (disk L hV hm ha) := by
  apply ImmersedCharts.of_locally_eq hq hρ
  intro z
  obtain ⟨U, H, hU, hzU, _, hEq⟩ := hm z
  let g : C(Disk, Y) := (H.map a : C(Y, Y)).comp d
  refine ⟨g, hd.map_homeomorph hq (H.map a) (H.smooth a) (H.level a), ?_, ?_⟩
  · intro w
    exact (H.level a (d w)).trans (hd0 w)
  · filter_upwards [hU.mem_nhds hzU] with w hw
    exact hEq a ha w hw

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.exists_atMostDouble_neighborhood, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteFamily.lean:97-126, lib 73afa41051ce.
/-- The no-triples property persists on a smaller parameter neighborhood. -/
theorem exists_atMostDouble_neighborhood [T2Space Y] (h0V : (0 : A) ∈ V)
    (hbase : AtMostDouble d) :
    ∃ W : Set A, IsOpen W ∧ (0 : A) ∈ W ∧ W ⊆ V ∧
      ∀ a ∈ W, AtMostDouble (perturb L a) := by
  let f : V → Disk → Y := fun a z => perturb L a z
  let a₀ : V := ⟨0, h0V⟩
  have hfc : Continuous (fun p : V × Disk => f p.1 p.2) :=
    (continuousOn_perturb L hV hm).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property, mem_univ _⟩)
  have hb : AtMostDouble (f a₀) := by
    simpa only [f, a₀, perturb_zero] using hbase
  have hi : ∀ z : Disk, ∃ U, IsOpen U ∧ z ∈ U ∧
      ∀ᶠ a in 𝓝 a₀, InjOn (f a) U := by
    intro z
    obtain ⟨U, H, hU, hzU, hiU, hEq⟩ := hm z
    refine ⟨U, hU, hzU, Eventually.of_forall ?_⟩
    intro a v hv w hw heq
    change perturb L a v = perturb L a w at heq
    rw [hEq a a.property v hv, hEq a a.property w hw] at heq
    exact hiU hv hw ((H.map a).injective heq)
  have he := eventually_atMostDouble hfc hb hi
  obtain ⟨N, hNsub, hN, h0N⟩ := mem_nhds_iff.mp he
  refine ⟨Subtype.val '' N, ?_, ⟨a₀, h0N, rfl⟩, ?_, ?_⟩
  · exact hV.isOpenEmbedding_subtypeVal.isOpenMap N hN
  · rintro _ ⟨a, ha, rfl⟩
    exact a.property
  · rintro _ ⟨a, ha, rfl⟩
    exact hNsub ha

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.exists_collision_neighborhood, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteFamily.lean:128-154, lib 73afa41051ce.
theorem exists_collision_neighborhood [T2Space Y] (h0V : (0 : A) ∈ V)
    {N : Set (Disk × Disk)} (hN : IsOpen N)
    (hcover : ∀ z w, z ≠ w → d z = d w → (z, w) ∈ N) :
    ∃ W : Set A, IsOpen W ∧ (0 : A) ∈ W ∧
      ∀ a ∈ W, ∀ z w, z ≠ w → perturb L a z = perturb L a w → (z, w) ∈ N := by
  let f : V → Disk → Y := fun a z => perturb L a z
  let a₀ : V := ⟨0, h0V⟩
  have hfc : Continuous (fun p : V × Disk => f p.1 p.2) :=
    (continuousOn_perturb L hV hm).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property, mem_univ _⟩)
  have hi : ∀ z : Disk, ∃ U, IsOpen U ∧ z ∈ U ∧
      ∀ᶠ a in 𝓝 a₀, InjOn (f a) U := by
    intro z
    obtain ⟨U, H, hU, hzU, hiU, hEq⟩ := hm z
    refine ⟨U, hU, hzU, Eventually.of_forall ?_⟩
    intro a v hv w hw heq
    change perturb L a v = perturb L a w at heq
    rw [hEq a a.property v hv, hEq a a.property w hw] at heq
    exact hiU hv hw ((H.map a).injective heq)
  have he := eventually_collisions_subset hfc hi hN (fun z w hne heq =>
    hcover z w hne (by simpa only [f, a₀, perturb_zero] using heq))
  obtain ⟨T, hTsub, hT, h0T⟩ := mem_nhds_iff.mp he
  refine ⟨Subtype.val '' T, hV.isOpenEmbedding_subtypeVal.isOpenMap T hT,
    ⟨a₀, h0T, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact hTsub ha

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.essential_disk, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteFamily.lean:156-171, lib 73afa41051ce.
/-- Contracting a small parameter radially supplies the boundary homotopy. -/
lemma essential_disk (hq : Continuous q) (hd : Essential q ρ d)
    (hd0 : ∀ z : Disk, ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1)
    {a : A} (ha : a ∈ V)
    (hseg : ∀ t : unitInterval, (t : ℝ) • a ∈ V) :
    Essential q ρ (disk L hV hm ha) := by
  let H : d.Homotopy (disk L hV hm ha) := {
    toFun := fun p => perturb L ((p.1 : ℝ) • a) p.2
    continuous_toFun := (continuousOn_perturb L hV hm).comp_continuous
      (((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk continuous_snd)
      (fun p => ⟨hseg p.1, mem_univ _⟩)
    map_zero_left := fun z => by simp
    map_one_left := fun z => by simp [disk] }
  apply (essential_iff_of_homotopy hq H ?_).mp hd
  intro t z hz
  exact (perturb_level L ((t : ℝ) • a) z).mpr ((hd0 z).mpr hz)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.SupportedSheetFamily.exists_good_ball, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/FiniteFamily.lean:174-204, lib 73afa41051ce.
omit hV hm in
/-- Every finite supported family retains all four clauses of `GoodImmersion`
on some open parameter ball. -/
theorem exists_good_ball {requireEssential : Bool} [T2Space Y] (hq : IsLocalHomeomorph q) (hρ : Continuous ρ)
    (hd : GoodImmersion q ρ d requireEssential) :
    ∃ ε > 0, ∀ a : A, ‖a‖ < ε → ∃ e : C(Disk, Y),
      (∀ z, e z = perturb L a z) ∧ GoodImmersion q ρ e requireEssential := by
  have hloc : ∀ z : Disk, ∃ U, IsOpen U ∧ z ∈ U ∧ InjOn d U := by
    intro z
    obtain ⟨C⟩ := hd.2.2.2.nonempty_chart z
    exact ⟨C.U, C.open_U, C.mem_U, C.inj_d⟩
  obtain ⟨V, hV, h0V, hm⟩ := exists_uniform_local_ambient L hloc
  obtain ⟨W, hW, h0W, hWV, hno⟩ := exists_atMostDouble_neighborhood L hV hm h0V hd.1
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW 0 h0W
  refine ⟨ε, hε, ?_⟩
  intro a ha
  have haW : a ∈ W := hεW (by simpa only [Metric.mem_ball, dist_zero_right] using ha)
  have haV := hWV haW
  let e := disk L hV hm haV
  have hseg : ∀ t : unitInterval, (t : ℝ) • a ∈ V := by
    intro t
    apply hWV
    apply hεW
    have hn : ‖(t : ℝ) • a‖ ≤ ‖a‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_left (norm_nonneg a) t.property.2
    simpa only [Metric.mem_ball, dist_zero_right] using hn.trans_lt ha
  refine ⟨e, fun _ => rfl, hno a haW, ?_, ?_, ?_⟩
  · intro z
    exact (perturb_level L a z).trans (hd.2.1 z)
  · cases requireEssential with
    | false => trivial
    | true => exact essential_disk L hV hm hq.continuous hd.2.2.1 hd.2.1 haV hseg
  · exact immersedCharts_disk L hV hm hq hρ hd.2.2.2 hd.2.1 haV

end SupportedSheetFamily
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
