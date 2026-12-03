module

-- Adapted from the supplied Submission/Erdos197/Analysis/MeasureTheory/Group/DoublingInterval.lean.

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.VectorSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.LocallyConstant.Basic

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

private def essentialJumps (function : ℝ → ℝ) : Set ℝ :=
  {point | ¬ ∃ window ∈ 𝓝 point, ∃ value : ℝ,
    ∀ᵐ time ∂(volume : Measure ℝ), time ∈ window → function time = value}

private theorem notMem_essentialJumps_affine {function : ℝ → ℝ} {scale shift point : ℝ}
    (hscale : scale ≠ 0) (hpoint : scale * point + shift ∉ essentialJumps function) :
    point ∉ essentialJumps (fun time ↦ function (scale * time + shift)) := by
  obtain ⟨window, hwindow, value, hvalue⟩ := not_not.mp hpoint
  have hmap := quasiMeasurePreserving_smul_add (volume : Measure ℝ) hscale shift
  have hcont : Continuous (fun time : ℝ ↦ scale * time + shift) := by fun_prop
  exact not_not.mpr ⟨_, hcont.continuousAt.preimage_mem_nhds hwindow, value, hmap.ae hvalue⟩

private theorem mem_essentialJumps_affine_iff {function : ℝ → ℝ} {scale shift point : ℝ}
    (hscale : scale ≠ 0) :
    point ∈ essentialJumps (fun time ↦ function (scale * time + shift)) ↔
      scale * point + shift ∈ essentialJumps function := by
  have hinverse (time : ℝ) : scale * (scale⁻¹ * time + -(scale⁻¹ * shift)) + shift = time := by
    field_simp
    ring
  refine ⟨fun hpoint ↦ not_imp_not.mp (notMem_essentialJumps_affine hscale) hpoint, ?_⟩
  intro hpoint hbad
  have hnot : point ∉ essentialJumps (fun time ↦ function (scale * time + shift)) :=
    not_not.mpr hbad
  have hback := notMem_essentialJumps_affine
    (function := fun time ↦ function (scale * time + shift)) (point := scale * point + shift)
    (scale := scale⁻¹) (shift := -(scale⁻¹ * shift)) (inv_ne_zero hscale)
  have heq : scale⁻¹ * (scale * point + shift) + -(scale⁻¹ * shift) = point := by
    field_simp
    ring
  rw [heq] at hback
  have hcontra : scale * point + shift ∉ essentialJumps function := by
    simpa only [hinverse] using hback hnot
  exact hcontra hpoint

private theorem mem_essentialJumps_fract_iff {function : ℝ → ℝ}
    (hperiodic : ∀ (time : ℝ) (offset : ℤ), function (time + offset) = function time)
    (point : ℝ) :
    Int.fract point ∈ essentialJumps function ↔ point ∈ essentialJumps function := by
  have hshift := mem_essentialJumps_affine_iff (function := function) (point := point)
    (scale := 1) (shift := (-⌊point⌋ : ℤ)) one_ne_zero
  have heq : (fun time : ℝ ↦ function (1 * time + (-⌊point⌋ : ℤ))) = function := by
    funext time
    rw [one_mul, hperiodic]
  rw [heq] at hshift
  simpa only [one_mul, Int.fract, sub_eq_add_neg, Int.cast_neg] using hshift.symm

private theorem mem_essentialJumps_or_of_double {function window : ℝ → ℝ}
    (heq : ∀ᵐ time ∂(volume : Measure ℝ), function time + function (2 * time) = window time)
    {point : ℝ} (hpoint : 2 * point ∈ essentialJumps function) :
    point ∈ essentialJumps function ∨ point ∈ essentialJumps window := by
  by_contra! hnot
  obtain ⟨region, hregion, level, hlevel⟩ := not_not.mp hnot.1
  obtain ⟨band, hband, value, hvalue⟩ := not_not.mp hnot.2
  have hbad : point ∉ essentialJumps (fun time ↦ function (2 * time + 0)) := by
    refine not_not.mpr ⟨region ∩ band, inter_mem hregion hband, value - level, ?_⟩
    filter_upwards [heq, hlevel, hvalue] with time htime hfirst hsecond hmem
    rw [add_zero]
    linarith only [htime, hfirst hmem.1, hsecond hmem.2]
  exact hbad ((mem_essentialJumps_affine_iff (by norm_num)).mpr
    (by simpa only [add_zero] using hpoint))

private theorem exists_dyadic_cell_subset_Ioo {lower upper : ℝ} (hlt : lower < upper) :
    ∃ (exponent : ℕ) (offset : ℤ),
      ∀ point ∈ Ico (0 : ℝ) 1, (point + offset) / 2 ^ exponent ∈ Ioo lower upper := by
  have hev : ∀ᶠ exponent : ℕ in atTop, 2 / (upper - lower) < (2 : ℝ) ^ exponent :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_gt_atTop (2 / (upper - lower)))
  obtain ⟨exponent, hlarge⟩ := hev.exists
  let scale : ℝ := 2 ^ exponent
  let offset : ℤ := ⌊scale * lower⌋ + 1
  have hscale : 0 < scale := by positivity
  have hwide : 2 < scale * (upper - lower) :=
    (div_lt_iff₀ (sub_pos.mpr hlt)).mp hlarge
  have hlo : scale * lower < (offset : ℝ) := by
    simpa only [offset, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (scale * lower)
  have hhi : (offset : ℝ) ≤ scale * lower + 1 := by
    simp only [offset, Int.cast_add, Int.cast_one]
    exact add_le_add_left (Int.floor_le (scale * lower)) 1
  refine ⟨exponent, offset, fun point hpoint ↦ ⟨(lt_div_iff₀ hscale).mpr ?_,
    (div_lt_iff₀ hscale).mpr ?_⟩⟩
  · rw [mul_comm lower]
    linarith only [hlo, hpoint.1]
  · rw [mul_sub] at hwide
    rw [mul_comm upper]
    linarith only [hhi, hwide, hpoint.2]

private theorem exists_essentialJump_window_of_pow {function window : ℝ → ℝ}
    (heq : ∀ᵐ time ∂(volume : Measure ℝ), function time + function (2 * time) = window time)
    {base : ℝ} (hbase : base ∉ essentialJumps function) {exponent : ℕ}
    (himage : (2 : ℝ) ^ exponent * base ∈ essentialJumps function) :
    ∃ index < exponent, (2 : ℝ) ^ index * base ∈ essentialJumps window := by
  induction exponent with
  | zero => exact (hbase (by simpa only [pow_zero, one_mul] using himage)).elim
  | succ index ih =>
    have hnext : 2 * ((2 : ℝ) ^ index * base) ∈ essentialJumps function := by
      simpa only [pow_succ', mul_assoc] using himage
    rcases mem_essentialJumps_or_of_double heq hnext with hjump | hjump
    · obtain ⟨previous, hlt, hprevious⟩ := ih hjump
      exact ⟨previous, hlt.trans (Nat.lt_succ_self _), hprevious⟩
    · exact ⟨index, Nat.lt_succ_self _, hjump⟩

private theorem finite_essentialJumps_inter_Ico_of_double {function window : ℝ → ℝ}
    (hperiodic : ∀ (time : ℝ) (offset : ℤ), function (time + offset) = function time)
    (heq : ∀ᵐ time ∂(volume : Measure ℝ), function time + function (2 * time) = window time)
    {ends : Set ℝ} (hends : ends.Finite)
    (hwindow : ∀ point ∈ essentialJumps window, Int.fract point ∈ ends)
    {lower upper : ℝ} (hlt : lower < upper)
    (hgap : Disjoint (Ioo lower upper) (essentialJumps function)) :
    (essentialJumps function ∩ Ico (0 : ℝ) 1).Finite := by
  obtain ⟨exponent, offset, hcell⟩ := exists_dyadic_cell_subset_Ioo hlt
  refine (finite_iUnion (fun index : Fin exponent ↦
    hends.image (fun point ↦ Int.fract ((2 : ℝ) ^ (exponent - index) * point)))).subset ?_
  intro point hpoint
  let base := (point + offset) / (2 : ℝ) ^ exponent
  have hbase : base ∉ essentialJumps function :=
    fun h ↦ disjoint_left.mp hgap (hcell point hpoint.2) h
  have hscale : (2 : ℝ) ^ exponent ≠ 0 := by positivity
  have hscaled : (2 : ℝ) ^ exponent * base = point + offset := by
    dsimp only [base]
    field_simp
  have hjump : (2 : ℝ) ^ exponent * base ∈ essentialJumps function := by
    rw [hscaled]
    exact (mem_essentialJumps_fract_iff hperiodic (point + offset)).mp
      (by simpa only [Int.fract_add_intCast, Int.fract_eq_self.mpr hpoint.2] using hpoint.1)
  obtain ⟨index, hindex, hj⟩ := exists_essentialJump_window_of_pow heq hbase hjump
  let middle := (2 : ℝ) ^ index * base
  have hcombine : (2 : ℝ) ^ (exponent - index) * middle = point + offset := by
    rw [← hscaled]
    dsimp only [middle]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hindex.le]
  have hreduced : Int.fract ((2 : ℝ) ^ (exponent - index) * Int.fract middle) = point := by
    have heq' : (2 : ℝ) ^ (exponent - index) * Int.fract middle =
        point + (offset - (2 : ℤ) ^ (exponent - index) * ⌊middle⌋ : ℤ) := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← Int.self_sub_floor,
        mul_sub, hcombine]
      ring
    rw [heq', Int.fract_add_intCast, Int.fract_eq_self.mpr hpoint.2]
  exact mem_iUnion.mpr ⟨⟨index, hindex⟩, Int.fract middle, hwindow _ hj, hreduced⟩

private theorem essentialJumps_inter_Ico_preimages_of_double {function window : ℝ → ℝ}
    (hperiodic : ∀ (time : ℝ) (offset : ℤ), function (time + offset) = function time)
    (heq : ∀ᵐ time ∂(volume : Measure ℝ), function time + function (2 * time) = window time)
    {ends : Set ℝ} (hends : ends.Finite)
    (hwindow : ∀ point ∈ essentialJumps window, Int.fract point ∈ ends)
    {lower upper : ℝ} (hlt : lower < upper)
    (hgap : Disjoint (Ioo lower upper) (essentialJumps function)) :
    let jumps := essentialJumps function ∩ Ico (0 : ℝ) 1
    let preimages := (fun point ↦ point / 2) '' jumps ∪ (fun point ↦ (point + 1) / 2) '' jumps
    jumps.Finite ∧ preimages ⊆ jumps ∪ ends ∧ preimages.ncard = 2 * jumps.ncard := by
  let jumps := essentialJumps function ∩ Ico (0 : ℝ) 1
  have hfinite : jumps.Finite :=
    finite_essentialJumps_inter_Ico_of_double hperiodic heq hends hwindow hlt hgap
  let left := fun point : ℝ ↦ point / 2
  let right := fun point : ℝ ↦ (point + 1) / 2
  have hleftInj : Function.Injective left := by
    intro first second heq'
    dsimp only [left] at heq'
    linarith only [heq']
  have hrightInj : Function.Injective right := by
    intro first second heq'
    dsimp only [right] at heq'
    linarith only [heq']
  have hdisjoint : Disjoint (left '' jumps) (right '' jumps) := by
    rw [disjoint_left]
    rintro _ ⟨first, hfirst, rfl⟩ ⟨second, hsecond, heq'⟩
    have hlo : 0 ≤ second := hsecond.2.1
    have hup : first < 1 := hfirst.2.2
    dsimp only [left, right] at heq'
    linarith only [heq', hlo, hup]
  have hmove {point : ℝ} (hpoint : point ∈ Ico (0 : ℝ) 1)
      (hdouble : 2 * point ∈ essentialJumps function) : point ∈ jumps ∪ ends := by
    rcases mem_essentialJumps_or_of_double heq hdouble with hjump | hend
    · exact Or.inl ⟨hjump, hpoint⟩
    · exact Or.inr (Int.fract_eq_self.mpr hpoint ▸ hwindow _ hend)
  have hsubset : left '' jumps ∪ right '' jumps ⊆ jumps ∪ ends := by
    rintro _ (⟨point, hpoint, rfl⟩ | ⟨point, hpoint, rfl⟩)
    all_goals
      have hlo : 0 ≤ point := hpoint.2.1
      have hup : point < 1 := hpoint.2.2
    · apply hmove ⟨by dsimp [left]; linarith only [hlo], by dsimp [left]; linarith only [hup]⟩
      simpa only [left, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hpoint.1
    · apply hmove ⟨by dsimp [right]; linarith only [hlo], by dsimp [right]; linarith only [hup]⟩
      have hmove' := (mem_essentialJumps_fract_iff hperiodic (point + 1)).mp
        (by simpa only [Int.fract_add_one, Int.fract_eq_self.mpr hpoint.2] using hpoint.1)
      convert hmove' using 1
      dsimp only [right]
      ring
  refine ⟨hfinite, hsubset, ?_⟩
  · rw [ncard_union_eq hdisjoint (hfinite.image left) (hfinite.image right),
      ncard_image_of_injective _ hleftInj, ncard_image_of_injective _ hrightInj, two_mul]

private theorem ae_of_periodic_of_ae_restrict_Ioo {predicate : ℝ → Prop}
    (hperiodic : ∀ (point : ℝ) (offset : ℤ), predicate (point + offset) ↔ predicate point)
    (hbase : ∀ᵐ point ∂volume.restrict (Ioo (0 : ℝ) 1), predicate point) :
    ∀ᵐ point ∂(volume : Measure ℝ), predicate point := by
  have hbase' := (ae_restrict_iff' measurableSet_Ioo).mp hbase
  have htrans : ∀ᵐ point ∂(volume : Measure ℝ), ∀ offset : ℤ,
      point + (offset : ℝ) ∈ Ioo (0 : ℝ) 1 → predicate (point + (offset : ℝ)) :=
    ae_all_iff.mpr fun offset ↦
      (measurePreserving_add_right volume (offset : ℝ)).quasiMeasurePreserving.ae hbase'
  have hne : ∀ᵐ point ∂(volume : Measure ℝ), ∀ offset : ℤ, point ≠ (offset : ℝ) :=
    ae_all_iff.mpr fun offset ↦ by simp [ae_iff]
  filter_upwards [htrans, hne] with point hpoint hpointNe
  refine (hperiodic point (-⌊point⌋)).mp (hpoint _ ?_)
  rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
  exact ⟨(Int.fract_nonneg _).lt_of_ne
    (fun heq ↦ hpointNe ⌊point⌋ (sub_eq_zero.mp heq.symm)), Int.fract_lt_one _⟩

private theorem ae_eq_const_on_Ioo_of_no_essentialJumps {lower upper : ℝ}
    {function : ℝ → ℝ} (hlt : lower < upper)
    (hgap : Disjoint (Ioo lower upper) (essentialJumps function)) :
    ∃ value : ℝ, ∀ᵐ time ∂volume.restrict (Ioo lower upper), function time = value := by
  have hlocal (center : Ioo lower upper) :
      ∃ neighborhood : Set ℝ, IsOpen neighborhood ∧ (center : ℝ) ∈ neighborhood ∧
        neighborhood ⊆ Ioo lower upper ∧
        ∃ value : ℝ, ∀ᵐ time ∂volume.restrict neighborhood, function time = value := by
    obtain ⟨window, hwindow, value, hvalue⟩ :=
      not_not.mp (show (center : ℝ) ∉ essentialJumps function from
        fun hjump ↦ disjoint_left.mp hgap center.2 hjump)
    obtain ⟨region, hsub, hopen, hcenter⟩ := mem_nhds_iff.mp hwindow
    exact ⟨region ∩ Ioo lower upper, hopen.inter isOpen_Ioo, ⟨hcenter, center.2⟩,
      inter_subset_right, value, (ae_restrict_iff' (hopen.inter isOpen_Ioo).measurableSet).mpr
        (hvalue.mono fun _ htime hmem ↦ htime (hsub hmem.1))⟩
  choose neighborhood hopen hmem hsub value hvalue using hlocal
  have hlocally : IsLocallyConstant value := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun center ↦
      ⟨Subtype.val ⁻¹' neighborhood center, (hopen center).preimage continuous_subtype_val,
        hmem center, ?_⟩
    intro other hother
    let overlap := neighborhood other ∩ neighborhood center
    have hoverlap : 0 < volume overlap :=
      ((hopen other).inter (hopen center)).measure_pos volume ⟨other, hmem other, hother⟩
    have : (ae (volume.restrict overlap)).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hoverlap.ne')
    have hfirst : ∀ᵐ time ∂volume.restrict overlap, function time = value other :=
      ae_mono (Measure.restrict_mono_set volume inter_subset_left) (hvalue other)
    have hsecond : ∀ᵐ time ∂volume.restrict overlap, function time = value center :=
      ae_mono (Measure.restrict_mono_set volume inter_subset_right) (hvalue center)
    obtain ⟨_, hfirstPoint, hsecondPoint⟩ := (hfirst.and hsecond).exists
    exact hfirstPoint.symm.trans hsecondPoint
  have : PreconnectedSpace (Ioo lower upper) := Subtype.preconnectedSpace isPreconnected_Ioo
  obtain ⟨center, hcenter⟩ := nonempty_Ioo.mpr hlt
  let common := value ⟨center, hcenter⟩
  refine ⟨common, ?_⟩
  have hcover : ⋃ center, neighborhood center = Ioo lower upper := by
    refine Subset.antisymm (iUnion_subset hsub) fun point hpoint ↦ ?_
    exact mem_iUnion.mpr ⟨⟨point, hpoint⟩, hmem ⟨point, hpoint⟩⟩
  obtain ⟨indices, hcount, hindices⟩ := TopologicalSpace.isOpen_iUnion_countable neighborhood hopen
  have := hcount.to_subtype
  have hcounted : ∀ᵐ point ∂volume.restrict (⋃ index : indices, neighborhood index),
      function point = common := (ae_restrict_iUnion_iff _ _).mpr fun index ↦
    (hvalue index).mono fun _ hpoint ↦ hpoint.trans (hlocally.apply_eq_of_preconnectedSpace _ _)
  have heq : (⋃ index : indices, neighborhood index) = Ioo lower upper := calc
    _ = ⋃ index ∈ indices, neighborhood index := by ext point; simp
    _ = _ := hindices.trans hcover
  exact heq ▸ hcounted

private theorem ae_eq_const_of_ae_eq_const_on_Ioo_add_one {function : ℝ → ℝ}
    (hperiodic : ∀ (time : ℝ) (offset : ℤ), function (time + offset) = function time)
    {base value : ℝ}
    (hinterval : ∀ᵐ time ∂volume.restrict (Ioo base (base + 1)), function time = value) :
    ∀ᵐ time ∂(volume : Measure ℝ), function time = value := by
  have hbase : ∀ᵐ time ∂volume.restrict (Ioo (0 : ℝ) 1), function (time + base) = value := by
    have hmap := (measurePreserving_add_right volume base).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioo).mp hinterval)
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hmap] with time htime hmem
    exact htime ⟨by linarith only [hmem.1], by linarith only [hmem.2]⟩
  have hall := ae_of_periodic_of_ae_restrict_Ioo (predicate := fun time ↦
    function (time + base) = value)
    (fun time offset ↦ by rw [add_right_comm time, hperiodic]) hbase
  simpa only [add_assoc, neg_add_cancel, add_zero] using
    (measurePreserving_add_right volume (-base)).quasiMeasurePreserving.ae hall

private theorem two_le_ncard_essentialJumps_inter_Ico {function : ℝ → ℝ}
    (hperiodic : ∀ (time : ℝ) (offset : ℤ), function (time + offset) = function time)
    (hnonconst : ¬ ∃ value, ∀ᵐ time ∂(volume : Measure ℝ), function time = value)
    (hfinite : (essentialJumps function ∩ Ico (0 : ℝ) 1).Finite) :
    2 ≤ (essentialJumps function ∩ Ico (0 : ℝ) 1).ncard := by
  by_contra! hsmall
  obtain ⟨base, hsub⟩ := (ncard_le_one_iff_subset_singleton hfinite).mp (by omega)
  have hgap : Disjoint (Ioo base (base + 1)) (essentialJumps function) := by
    rw [disjoint_left]
    intro point hpoint hjump
    have hb : Int.fract point = base := hsub ⟨(mem_essentialJumps_fract_iff hperiodic point).mpr
      hjump, Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hsubtraction : point - base = (⌊point⌋ : ℝ) := by
      rw [← hb, Int.self_sub_fract]
    have hpos : 0 < (⌊point⌋ : ℝ) := by linarith only [hpoint.1, hsubtraction]
    have hlt : (⌊point⌋ : ℝ) < 1 := by linarith only [hpoint.2, hsubtraction]
    exact (not_lt_of_ge (show (1 : ℤ) ≤ ⌊point⌋ by exact_mod_cast hpos)) (by exact_mod_cast hlt)
  obtain ⟨value, hvalue⟩ := ae_eq_const_on_Ioo_of_no_essentialJumps (by linarith) hgap
  exact hnonconst ⟨value, ae_eq_const_of_ae_eq_const_on_Ioo_add_one hperiodic hvalue⟩

private theorem fract_double_of_mem_Ico {point : ℝ} (hpoint : point ∈ Ico (0 : ℝ) 1) :
    Int.fract (2 * point) = if point < 1 / 2 then 2 * point else 2 * point - 1 := by
  split_ifs with hlt
  · exact Int.fract_eq_self.mpr ⟨by linarith only [hpoint.1], by linarith only [hlt]⟩
  · rw [← Int.fract_sub_one]
    exact Int.fract_eq_self.mpr ⟨by linarith only [not_lt.mp hlt], by linarith only [hpoint.2]⟩

private theorem eq_pair_thirds_of_mapsTo_fract_double {jumps : Set ℝ}
    (hcard : jumps.ncard = 2) (hsub : jumps ⊆ Ico (0 : ℝ) 1) (hzero : 0 ∉ jumps)
    (hmap : MapsTo (fun point ↦ Int.fract (2 * point)) jumps jumps) :
    jumps = {1 / 3, 2 / 3} := by
  have hfixed {point : ℝ} (hpoint : point ∈ jumps) : Int.fract (2 * point) ≠ point := by
    have hpos : 0 < point := (hsub hpoint).1.lt_of_ne (Ne.symm fun heq ↦ hzero (heq ▸ hpoint))
    rw [fract_double_of_mem_Ico (hsub hpoint)]
    split_ifs <;> linarith only [hpos, (hsub hpoint).2]
  obtain ⟨first, second, hlt, hpair⟩ : ∃ first second : ℝ, first < second ∧
      jumps = {first, second} := by
    obtain ⟨first, second, hne, heq⟩ := ncard_eq_two.mp hcard
    rcases hne.lt_or_gt with hlt | hgt
    · exact ⟨first, second, hlt, heq⟩
    · exact ⟨second, first, hgt, heq.trans (pair_comm _ _)⟩
  have hfirst : first ∈ jumps := hpair ▸ (by simp : first ∈ ({first, second} : Set ℝ))
  have hsecond : second ∈ jumps := hpair ▸ (by simp : second ∈ ({first, second} : Set ℝ))
  have hfirstDouble := hmap hfirst
  have hsecondDouble := hmap hsecond
  rw [hpair, mem_insert_iff, mem_singleton_iff] at hfirstDouble hsecondDouble
  have hdoubleFirst : Int.fract (2 * first) = second :=
    hfirstDouble.resolve_left (hfixed hfirst)
  have hdoubleSecond : Int.fract (2 * second) = first :=
    hsecondDouble.resolve_right (hfixed hsecond)
  rw [fract_double_of_mem_Ico (hsub hfirst)] at hdoubleFirst
  rw [fract_double_of_mem_Ico (hsub hsecond)] at hdoubleSecond
  split_ifs at hdoubleFirst hdoubleSecond <;> try linarith only [hlt, hdoubleFirst, hdoubleSecond]
  have hfirstEq : first = 1 / 3 := by linarith only [hdoubleFirst, hdoubleSecond]
  have hsecondEq : second = 2 / 3 := by linarith only [hdoubleFirst, hdoubleSecond]
  rw [hpair, hfirstEq, hsecondEq]

private theorem eventually_fract_notMem_Ioo_at_zero {left right : ℝ}
    (hleft : 0 < left) (hright : right < 1) (horder : left < right) :
    ∀ᶠ point : ℝ in 𝓝 0, Int.fract point ∉ Ioo left right := by
  have hnhds : Ioo (right - 1) left ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith only [hright]) hleft
  filter_upwards [hnhds] with point hpoint
  by_cases hp : 0 ≤ point
  · rw [Int.fract_eq_self.mpr ⟨hp, hpoint.2.trans (horder.trans hright)⟩]
    exact fun hmem ↦ (not_lt_of_ge hpoint.2.le) hmem.1
  · have hsum : point + 1 ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith only [hpoint.1, hleft, horder], by linarith only [not_le.mp hp]⟩
    rw [← Int.fract_add_one, Int.fract_eq_self.mpr hsum]
    exact fun hmem ↦ (not_lt_of_ge (show right ≤ point + 1 by linarith only [hpoint.1])) hmem.2

private theorem mem_fract_endpoints_of_essentialJump_Ioo {left right point : ℝ}
    (hleft : 0 ≤ left) (hright : right ≤ 1) (horder : left < right)
    (hjump : point ∈ essentialJumps (fun time ↦
      (Ioo left right).indicator (fun _ ↦ (1 : ℝ)) (Int.fract time))) :
    Int.fract point ∈ ({Int.fract left, Int.fract right} : Set ℝ) := by
  let window := fun time : ℝ ↦ (Ioo left right).indicator (fun _ ↦ (1 : ℝ)) (Int.fract time)
  have hperiodic (time : ℝ) (offset : ℤ) : window (time + offset) = window time := by
    simp only [window, Int.fract_add_intCast]
  let residue := Int.fract point
  have hres : residue ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hjump' : residue ∈ essentialJumps window :=
    (mem_essentialJumps_fract_iff hperiodic point).mpr hjump
  by_contra hnot
  change residue ∉ ({Int.fract left, Int.fract right} : Set ℝ) at hnot
  have hleftEq : Int.fract left = left := Int.fract_eq_self.mpr ⟨hleft, horder.trans_le hright⟩
  have hleftNe : residue ≠ left := fun heq ↦ hnot (by simp [heq, hleftEq])
  have hrightNe : residue ≠ right := by
    intro heq
    have heq' : Int.fract right = right := Int.fract_eq_self.mpr (heq ▸ hres)
    exact hnot (mem_insert_of_mem _ (mem_singleton_iff.mpr (heq.trans heq'.symm)))
  by_cases hzero : residue = 0
  · have hleftPos : 0 < left := hleft.lt_of_ne (hzero ▸ hleftNe)
    have hrightLt : right < 1 := hright.lt_of_ne fun heq ↦ by
      apply hnot
      rw [heq, hzero, Int.fract_one]
      simp
    rw [hzero] at hjump'
    apply hjump'
    have hnear := eventually_fract_notMem_Ioo_at_zero hleftPos hrightLt horder
    exact ⟨_, hnear, 0, ae_of_all _ (fun time htime ↦ indicator_of_notMem htime _)⟩
  have hresPos : 0 < residue := hres.1.lt_of_ne (Ne.symm hzero)
  have hresNhd : ∀ᶠ time in 𝓝 residue, time ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hresPos hres.2
  have hnear : ∀ᶠ time : ℝ in 𝓝 residue, Int.fract time = time :=
    hresNhd.mono fun time hmem ↦ Int.fract_eq_self.mpr ⟨hmem.1.le, hmem.2⟩
  have hconstant : ∀ᶠ time in 𝓝 residue, (time ∈ Ioo left right ↔ residue ∈ Ioo left right) := by
    rcases lt_or_gt_of_ne hleftNe with hlo | hlo
    · filter_upwards [Iio_mem_nhds hlo] with time htime
      exact iff_of_false (fun hmem ↦ htime.not_gt hmem.1) (fun hmem ↦ hlo.not_gt hmem.1)
    rcases lt_or_gt_of_ne hrightNe with hhi | hhi
    · filter_upwards [Ioo_mem_nhds hlo hhi] with time htime
      exact iff_of_true htime ⟨hlo, hhi⟩
    · filter_upwards [Ioi_mem_nhds hhi] with time htime
      exact iff_of_false (fun hmem ↦ htime.not_gt hmem.2) (fun hmem ↦ hhi.not_gt hmem.2)
  have hregion : ∀ᶠ time in 𝓝 residue, window time = window residue := by
    filter_upwards [hnear, hconstant] with time htimeEq htime
    simp only [window, htimeEq, Int.fract_eq_self.mpr hres, indicator_apply, htime]
  exact hjump' ⟨_, hregion, window residue, ae_of_all _ (fun _ htime ↦ htime)⟩

private theorem eq_of_ae_eq_on_open {function : ℝ → ℝ} {region : Set ℝ} {first second : ℝ}
    (hopen : IsOpen region) (hne : region.Nonempty)
    (hfirst : ∀ᵐ time ∂volume.restrict region, function time = first)
    (hsecond : ∀ᵐ time ∂volume.restrict region, function time = second) : first = second := by
  have : (ae (volume.restrict region)).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp ((hopen.measure_pos volume hne).ne'))
  obtain ⟨_, hfirst', hsecond'⟩ := (hfirst.and hsecond).exists
  exact hfirst'.symm.trans hsecond'

private theorem essentialJumps_eq_thirds_and_ends_eq_sixths_of_double {function window : ℝ → ℝ}
    (hperiodic : ∀ (time : ℝ) (offset : ℤ), function (time + offset) = function time)
    (heq : ∀ᵐ time ∂(volume : Measure ℝ), function time + function (2 * time) = window time)
    (hnonconst : ¬ ∃ value, ∀ᵐ time ∂(volume : Measure ℝ), function time = value)
    {left right lower upper : ℝ} (hgapLt : lower < upper)
    (hgap : Disjoint (Ioo lower upper) (essentialJumps function))
    (hwindow : ∀ point ∈ essentialJumps window, Int.fract point ∈ ({left, right} : Set ℝ))
    (hzero : (0 : ℝ) ∈ ({left, right} : Set ℝ) ∨ 0 ∉ essentialJumps function) :
    essentialJumps function ∩ Ico (0 : ℝ) 1 = {1 / 3, 2 / 3} ∧
      ({left, right} : Set ℝ) = {1 / 6, 5 / 6} := by
  let ends : Set ℝ := {left, right}
  let jumps := essentialJumps function ∩ Ico (0 : ℝ) 1
  let preimages := (fun point ↦ point / 2) '' jumps ∪ (fun point ↦ (point + 1) / 2) '' jumps
  have hends : ends.Finite := (finite_singleton _).insert _
  obtain ⟨hfinite, hsubset, hcardPre⟩ := essentialJumps_inter_Ico_preimages_of_double hperiodic
    heq hends hwindow hgapLt hgap
  change jumps.Finite at hfinite
  change preimages ⊆ jumps ∪ ends at hsubset
  change preimages.ncard = 2 * jumps.ncard at hcardPre
  have hupper := ncard_union_le jumps ends
  have hcardEnds : ends.ncard ≤ 2 := by simpa [ends] using ncard_insert_le left ({right} : Set ℝ)
  have hinj := ncard_le_ncard hsubset (hfinite.union hends)
  have hlower : 2 ≤ jumps.ncard := two_le_ncard_essentialJumps_inter_Ico hperiodic hnonconst hfinite
  have hsize : jumps.ncard = 2 := by omega
  have hsizeEnds : ends.ncard = 2 := by omega
  have hdisj : Disjoint jumps ends := (ncard_union_eq_iff hfinite hends).mp (by omega)
  have hpre : preimages = jumps ∪ ends := eq_of_subset_of_ncard_le hsubset (by omega)
    (hfinite.union hends)
  have hmap : MapsTo (fun point ↦ Int.fract (2 * point)) jumps jumps := by
    intro point hpoint
    have hm : point ∈ preimages := hpre ▸ (mem_union_left _ hpoint)
    rcases hm with ⟨source, hsource, rfl⟩ | ⟨source, hsource, rfl⟩
    · change Int.fract (2 * (source / 2)) ∈ jumps
      rw [show 2 * (source / 2) = source by ring, Int.fract_eq_self.mpr hsource.2]
      exact hsource
    · change Int.fract (2 * ((source + 1) / 2)) ∈ jumps
      rw [show 2 * ((source + 1) / 2) = source + 1 by ring, Int.fract_add_one,
        Int.fract_eq_self.mpr hsource.2]
      exact hsource
  have hjumpZero : 0 ∉ jumps := fun hmem ↦ hzero.elim (disjoint_left.mp hdisj hmem)
    (fun hnot ↦ hnot hmem.1)
  have hjumpEq := eq_pair_thirds_of_mapsTo_fract_double hsize inter_subset_right hjumpZero hmap
  refine ⟨hjumpEq, ?_⟩
  have hpoints : ({1 / 6, 5 / 6} : Set ℝ) ⊆ ends := by
    have hfirst : (1 / 6 : ℝ) ∈ preimages := Or.inl ⟨1 / 3, by rw [hjumpEq]; simp, by norm_num⟩
    have hsecond : (5 / 6 : ℝ) ∈ preimages := Or.inr
      ⟨2 / 3, by rw [hjumpEq]; simp, by norm_num⟩
    rw [hpre, hjumpEq] at hfirst hsecond
    exact (insert_subset_iff.mpr ⟨hfirst.resolve_left (by norm_num),
      singleton_subset_iff.mpr (hsecond.resolve_left (by norm_num))⟩)
  exact (eq_of_subset_of_ncard_le hpoints (by rw [hsizeEnds, ncard_pair (by norm_num)]) hends).symm

private theorem ae_indicator_eq_middle_third_of_essentialJumps {function : ℝ → ℝ}
    (heq : ∀ᵐ time ∂(volume : Measure ℝ), function time + function (2 * time) =
      (Ioo (1 / 6 : ℝ) (5 / 6)).indicator (fun _ ↦ (1 : ℝ)) (Int.fract time))
    (hzero : ∀ᵐ time ∂(volume : Measure ℝ), Int.fract time ∉ Ioo (1 / 6 : ℝ) (5 / 6) →
      function time = 0)
    (hjumps : essentialJumps function ∩ Ico (0 : ℝ) 1 = {1 / 3, 2 / 3}) :
    ∀ᵐ time ∂volume.restrict (Ioo (0 : ℝ) 1), function time =
      (Ioo (1 / 3 : ℝ) (2 / 3)).indicator (fun _ ↦ (1 : ℝ)) time := by
  have hnojump {time : ℝ} (hmem : time ∈ Ico (0 : ℝ) 1) (hfirst : time ≠ 1 / 3)
      (hsecond : time ≠ 2 / 3) : time ∉ essentialJumps function := by
    intro hbad
    have : time ∈ ({1 / 3, 2 / 3} : Set ℝ) := hjumps ▸ ⟨hbad, hmem⟩
    exact this.elim hfirst hsecond
  have hleftGap {time : ℝ} (htime : time ∈ Ioo (0 : ℝ) (1 / 3)) :
      time ∉ essentialJumps function :=
    hnojump ⟨htime.1.le, by linarith only [htime.2]⟩ htime.2.ne (by linarith only [htime.2])
  have hrightGap {time : ℝ} (htime : time ∈ Ioo (2 / 3 : ℝ) 1) :
      time ∉ essentialJumps function :=
    hnojump ⟨by linarith only [htime.1], htime.2⟩ (by linarith only [htime.1]) htime.1.ne'
  have hmidGap {time : ℝ} (htime : time ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
      time ∉ essentialJumps function :=
    hnojump ⟨by linarith only [htime.1], by linarith only [htime.2]⟩ htime.1.ne' htime.2.ne
  obtain ⟨leftValue, hleft⟩ := ae_eq_const_on_Ioo_of_no_essentialJumps (by norm_num)
    (disjoint_left.mpr fun _ hmem ↦ hleftGap hmem)
  obtain ⟨rightValue, hright⟩ := ae_eq_const_on_Ioo_of_no_essentialJumps (by norm_num)
    (disjoint_left.mpr fun _ hmem ↦ hrightGap hmem)
  obtain ⟨midValue, hmid⟩ := ae_eq_const_on_Ioo_of_no_essentialJumps (by norm_num)
    (disjoint_left.mpr fun _ hmem ↦ hmidGap hmem)
  have hzeroOn {lower upper : ℝ} (hsub : Ioo lower upper ⊆ Ioo 0 1)
      (houtside : Disjoint (Ioo lower upper) (Ioo (1 / 6 : ℝ) (5 / 6))) :
      ∀ᵐ time ∂volume.restrict (Ioo lower upper), function time = 0 := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hzero] with time htime hmem
    rw [Int.fract_eq_self.mpr ⟨(hsub hmem).1.le, (hsub hmem).2⟩] at htime
    exact htime (disjoint_left.mp houtside hmem)
  have hleftEq : leftValue = 0 := eq_of_ae_eq_on_open (region := Ioo (0 : ℝ) (1 / 6))
    isOpen_Ioo (nonempty_Ioo.mpr (by norm_num))
    (ae_mono (Measure.restrict_mono_set _ (Ioo_subset_Ioo_right (by norm_num))) hleft)
    (hzeroOn (Ioo_subset_Ioo_right (by norm_num))
      (disjoint_left.mpr fun _ hmem hinside ↦ hmem.2.not_gt hinside.1))
  have hrightEq : rightValue = 0 := eq_of_ae_eq_on_open (region := Ioo (5 / 6 : ℝ) 1)
    isOpen_Ioo (nonempty_Ioo.mpr (by norm_num))
    (ae_mono (Measure.restrict_mono_set _ (Ioo_subset_Ioo_left (by norm_num))) hright)
    (hzeroOn (Ioo_subset_Ioo_left (by norm_num))
      (disjoint_left.mpr fun _ hmem hinside ↦ hmem.1.not_gt hinside.2))
  rw [hleftEq] at hleft
  rw [hrightEq] at hright
  have hmidOne : ∀ᵐ time ∂volume.restrict (Ioo (1 / 3 : ℝ) (1 / 2)), function time = 1 := by
    have hmap := (quasiMeasurePreserving_smul_add (volume : Measure ℝ)
      (by norm_num : (2 : ℝ) ≠ 0) 0).ae
      ((ae_restrict_iff' measurableSet_Ioo).mp hright)
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [heq, hmap] with time htime hin hmem
    rw [smul_eq_mul, add_zero] at hin
    have hdouble := hin ⟨by linarith only [hmem.1], by linarith only [hmem.2]⟩
    rw [hdouble, add_zero, Int.fract_eq_self.mpr
      ⟨by linarith only [hmem.1], by linarith only [hmem.2]⟩, indicator_of_mem
      (show time ∈ Ioo (1 / 6 : ℝ) (5 / 6) from
        ⟨by linarith only [hmem.1], by linarith only [hmem.2]⟩)] at htime
    exact htime
  have hmidEq : midValue = 1 := eq_of_ae_eq_on_open isOpen_Ioo (nonempty_Ioo.mpr (by norm_num))
    (ae_mono (Measure.restrict_mono_set _ (Ioo_subset_Ioo_right (by norm_num))) hmid) hmidOne
  rw [hmidEq] at hmid
  have hfirstNe : ∀ᵐ time ∂(volume : Measure ℝ), time ≠ (1 / 3 : ℝ) := by simp [ae_iff]
  have hsecondNe : ∀ᵐ time ∂(volume : Measure ℝ), time ≠ (2 / 3 : ℝ) := by simp [ae_iff]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hleft,
    (ae_restrict_iff' measurableSet_Ioo).mp hright, (ae_restrict_iff' measurableSet_Ioo).mp hmid,
    hfirstNe, hsecondNe] with time htimeLeft htimeRight htimeMid hfirst hsecond hmem
  rcases lt_or_gt_of_ne hfirst with hlt | hgt
  · rw [htimeLeft ⟨hmem.1, hlt⟩, indicator_of_notMem (fun (h : time ∈ Ioo (1 / 3 : ℝ) (2 / 3)) ↦ hlt.not_gt h.1)]
  rcases lt_or_gt_of_ne hsecond with hlt | hlt
  · rw [htimeMid ⟨hgt, hlt⟩, indicator_of_mem (show time ∈ Ioo (1 / 3 : ℝ) (2 / 3) from ⟨hgt, hlt⟩)]
  · rw [htimeRight ⟨hlt, hmem.2⟩, indicator_of_notMem (fun (h : time ∈ Ioo (1 / 3 : ℝ) (2 / 3)) ↦ hlt.not_gt h.2)]

theorem eq_middle_third_of_ae_indicator_add_double_eq {source : Set ℝ} {left right : ℝ}
    (hsource : source ⊆ Ioo 0 1) (hleft : 0 ≤ left) (hright : right ≤ 1)
    (hwide : 1 / 2 < right - left) (hnarrow : right - left < 1)
    (heq : ∀ᵐ time ∂volume.restrict (Ioo (0 : ℝ) 1),
      source.indicator (fun _ ↦ (1 : ℝ)) time + source.indicator (fun _ ↦ (1 : ℝ))
        (if time < 1 / 2 then 2 * time else 2 * time - 1) =
      (Ioo left right).indicator (fun _ ↦ (1 : ℝ)) time) :
    left = 1 / 6 ∧ right = 5 / 6 ∧ source =ᵐ[volume] Ioo (1 / 3) (2 / 3) := by
  classical
  let function := fun time : ℝ ↦ source.indicator (fun _ ↦ (1 : ℝ)) (Int.fract time)
  let window := fun time : ℝ ↦ (Ioo left right).indicator (fun _ ↦ (1 : ℝ)) (Int.fract time)
  have hfPeriod (time : ℝ) (offset : ℤ) : function (time + offset) = function time := by
    simp only [function, Int.fract_add_intCast]
  have hwPeriod (time : ℝ) (offset : ℤ) : window (time + offset) = window time := by
    simp only [window, Int.fract_add_intCast]
  have heq' : ∀ᵐ time ∂(volume : Measure ℝ), function time + function (2 * time) = window time := by
    apply ae_of_periodic_of_ae_restrict_Ioo
    · intro point offset
      rw [show 2 * (point + (offset : ℝ)) = 2 * point + ((2 * offset : ℤ) : ℝ) by push_cast; ring,
        hfPeriod, hfPeriod, hwPeriod]
    filter_upwards [heq, ae_restrict_mem measurableSet_Ioo] with time htime hmem
    simpa only [function, window, Int.fract_eq_self.mpr ⟨hmem.1.le, hmem.2⟩,
      fract_double_of_mem_Ico ⟨hmem.1.le, hmem.2⟩] using htime
  have horder : left < right := by linarith only [hwide]
  obtain ⟨lower, upper, hgapLt, hgapSub, hgapWindow⟩ : ∃ lower upper : ℝ, lower < upper ∧
      Ioo lower upper ⊆ Ioo 0 1 ∧ Disjoint (Ioo lower upper) (Ioo left right) := by
    by_cases hl : 0 < left
    · exact ⟨0, left, hl, Ioo_subset_Ioo_right (horder.le.trans hright),
        disjoint_left.mpr fun _ hf hs ↦ hf.2.not_gt hs.1⟩
    · have hr : right < 1 := by linarith only [not_lt.mp hl, hleft, hnarrow]
      exact ⟨right, 1, hr, Ioo_subset_Ioo_left (hleft.trans horder.le),
        disjoint_left.mpr fun _ hf hs ↦ hf.1.not_gt hs.2⟩
  have hwindowZero {time : ℝ} (hmem : time ∈ Ioo lower upper) : window time = 0 := by
    unfold window
    rw [Int.fract_eq_self.mpr ⟨(hgapSub hmem).1.le, (hgapSub hmem).2⟩,
      indicator_of_notMem (disjoint_left.mp hgapWindow hmem)]
  have hfNonneg (time : ℝ) : 0 ≤ function time := indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hfZero : ∀ᵐ time ∂(volume : Measure ℝ), window time = 0 → function time = 0 := by
    filter_upwards [heq'] with time htime hzero
    linarith only [htime, hzero, hfNonneg time, hfNonneg (2 * time)]
  have hgap : Disjoint (Ioo lower upper) (essentialJumps function) := by
    rw [disjoint_left]
    intro point hpoint hjump
    exact hjump ⟨_, Ioo_mem_nhds hpoint.1 hpoint.2, 0,
      hfZero.mono (fun _ htime hmem ↦ htime (hwindowZero hmem))⟩
  have hnonconst : ¬ ∃ value, ∀ᵐ time ∂(volume : Measure ℝ), function time = value := by
    rintro ⟨value, hvalue⟩
    have hvalueZero : value = 0 := eq_of_ae_eq_on_open isOpen_Ioo (nonempty_Ioo.mpr hgapLt)
      (ae_restrict_of_ae hvalue) ((ae_restrict_iff' measurableSet_Ioo).mpr
        (hfZero.mono fun _ htime hmem ↦ htime (hwindowZero hmem)))
    have hwZero : ∀ᵐ time ∂(volume : Measure ℝ), window time = 0 := by
      have hmap := (quasiMeasurePreserving_smul_add (volume : Measure ℝ)
        (by norm_num : (2 : ℝ) ≠ 0) 0).ae hvalue
      filter_upwards [heq', hvalue, hmap] with time htime hval hdouble
      have hdouble' : function (2 * time) = value := by
        simpa only [smul_eq_mul, add_zero] using hdouble
      simpa only [hval, hdouble', hvalueZero, add_zero] using htime.symm
    have hwOne : ∀ᵐ time ∂volume.restrict (Ioo left right), window time = 1 := by
      apply (ae_restrict_iff' measurableSet_Ioo).mpr
      exact ae_of_all _ fun time hmem ↦ by
        unfold window
        rw [Int.fract_eq_self.mpr ⟨hleft.trans hmem.1.le, hmem.2.trans_le hright⟩,
          indicator_of_mem hmem]
    exact zero_ne_one (eq_of_ae_eq_on_open isOpen_Ioo (nonempty_Ioo.mpr horder)
      (ae_restrict_of_ae hwZero) hwOne)
  have hjumpZero : (0 : ℝ) ∈ ({Int.fract left, Int.fract right} : Set ℝ) ∨
      0 ∉ essentialJumps function := by
    rcases hleft.eq_or_lt with hlo | hlo
    · exact Or.inl (by simp [← hlo])
    rcases hright.eq_or_lt with hhi | hhi
    · exact Or.inl (by simp [hhi])
    refine Or.inr (not_not.mpr ⟨_, eventually_fract_notMem_Ioo_at_zero hlo hhi horder, 0, ?_⟩)
    filter_upwards [hfZero] with time htime houtside
    exact htime (indicator_of_notMem houtside _)
  obtain ⟨hjumps, hends⟩ := essentialJumps_eq_thirds_and_ends_eq_sixths_of_double hfPeriod
    heq' hnonconst hgapLt hgap
    (fun _ ↦ mem_fract_endpoints_of_essentialJump_Ioo hleft hright horder) hjumpZero
  have hrightLt : right < 1 := hright.lt_of_ne fun hhi ↦ by
    have : Int.fract right ∈ ({1 / 6, 5 / 6} : Set ℝ) := hends ▸ (by simp)
    norm_num [hhi] at this
  rw [Int.fract_eq_self.mpr ⟨hleft, horder.trans hrightLt⟩,
    Int.fract_eq_self.mpr ⟨hleft.trans horder.le, hrightLt⟩] at hends
  have hleftEq : left = 1 / 6 := by
    have hmem : (1 / 6 : ℝ) ∈ ({left, right} : Set ℝ) := hends ▸ (by simp)
    have hmem' : left ∈ ({1 / 6, 5 / 6} : Set ℝ) := hends ▸ (by simp)
    simp only [mem_insert_iff, mem_singleton_iff] at hmem hmem'
    rcases hmem with heqLeft | heqRight
    · exact heqLeft.symm
    · rcases hmem' with heqLeft | heqLeft <;> linarith only [heqLeft, heqRight, horder]
  have hrightEq : right = 5 / 6 := by
    have hmem : (5 / 6 : ℝ) ∈ ({left, right} : Set ℝ) := hends ▸ (by simp)
    simpa only [mem_insert_iff, mem_singleton_iff, hleftEq,
      show (5 / 6 : ℝ) ≠ 1 / 6 by norm_num, false_or, eq_comm] using hmem
  refine ⟨hleftEq, hrightEq, ?_⟩
  subst left right
  have hzero : ∀ᵐ time ∂(volume : Measure ℝ), Int.fract time ∉ Ioo (1 / 6 : ℝ) (5 / 6) →
      function time = 0 :=
    hfZero.mono fun _ htime hmem ↦ htime (indicator_of_notMem hmem _)
  have hmid := ae_indicator_eq_middle_third_of_essentialJumps heq' hzero hjumps
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hmid] with time htime
  by_cases hmem : time ∈ Ioo (0 : ℝ) 1
  · specialize htime hmem
    rw [show function time = source.indicator (fun _ ↦ (1 : ℝ)) time by
      simp only [function, Int.fract_eq_self.mpr ⟨hmem.1.le, hmem.2⟩]] at htime
    simp only [indicator_apply] at htime
    split_ifs at htime with hfirst hsecond <;> simp_all
  · exact iff_of_false (fun h ↦ hmem (hsource h)) fun h ↦
      hmem ⟨by linarith only [h.1], by linarith only [h.2]⟩

end Submission.Obl.E197__half_arc_at_two_varying_ranks
