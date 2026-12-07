/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/NativeClock.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/NativeClock.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClockedSourcePreparation
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SourceSlices
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ReferenceGeometry

/-! Genuine native-clock time witnesses charged to the full original prior. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_critical_switching_state_preparation.Pruning

noncomputable section

def originalClockLength {W : ℕ} (p : OriginalPath W) (b : Fin p.C) : ℝ :=
  ((2 : ℝ) ^ p.T (p.lev b))⁻¹

def originalClockStart {W : ℕ} (p : OriginalPath W) (b : Fin p.C) : ℝ :=
  (p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b)

theorem originalClockLength_pos {W : ℕ} (p : OriginalPath W) (b : Fin p.C) :
    0 < originalClockLength p b := by unfold originalClockLength; positivity

def nativeClockEncoding {W : ℕ} (p : OriginalPath W) (b : Fin p.C) : Incidence ≃ᵐ Incidence where
  toFun z := (z.1,(z.2-originalClockStart p b)/originalClockLength p b)
  invFun z := (z.1,originalClockStart p b+originalClockLength p b*z.2)
  left_inv := by
    rintro ⟨l,t⟩
    simp only [Prod.mk.injEq,true_and]
    field_simp [(originalClockLength_pos p b).ne']
    ring
  right_inv := by
    rintro ⟨l,t⟩
    simp only [Prod.mk.injEq,true_and]
    field_simp [(originalClockLength_pos p b).ne']
    ring
  measurable_toFun := measurable_fst.prodMk
    ((measurable_snd.sub_const _).div_const _)
  measurable_invFun := measurable_fst.prodMk
    ((measurable_snd.const_mul _).const_add _)

def nativeTrajectoryReference {W : ℕ} (p : OriginalPath W) (ω : Fin W → ℝ)
    (ν : Fin W → Measure Trajectory) (b : Fin p.C) : Measure Trajectory :=
  (ENNReal.ofReal (ω (p.world b)) * ENNReal.ofReal (originalClockLength p b)) •
    (ν (p.world b)).restrict (p.assigned b)

theorem nativeTrajectoryReference_mass {W : ℕ} (p : OriginalPath W) (ω : Fin W → ℝ)
    (ν : Fin W → Measure Trajectory) (b : Fin p.C) :
    nativeTrajectoryReference p ω ν b univ = originalReference p ω ν b := by
  rw [nativeTrajectoryReference,Measure.smul_apply,Measure.restrict_apply_univ,
    smul_eq_mul,originalReference_eq]
  rfl

section Original

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

include hp in
theorem counted_nativeClock_mem_unit (b : Fin p.C) (z : Incidence) (hz : z ∈ p.counted b) :
    nativeClockEncoding p b z ∈ univ ×ˢ Icc (0 : ℝ) 1 := by
  have ht := (hp.counted_support b z hz).2.2.1
  have hlen := originalClockLength_pos p b
  refine ⟨mem_univ _,?_,?_⟩
  · change 0 ≤ (z.2-originalClockStart p b)/originalClockLength p b
    exact div_nonneg (sub_nonneg.mpr ht.1) hlen.le
  · change (z.2-originalClockStart p b)/originalClockLength p b ≤ 1
    apply (div_le_one hlen).mpr
    have heq : (((p.bin b : ℝ)+1)/(2 : ℝ)^p.T (p.lev b)) -
        originalClockStart p b = originalClockLength p b := by
      unfold originalClockStart originalClockLength
      ring
    linarith only [ht.2,heq]

include hp in
/-- Rescaling any actual packet sublaw is dominated by the FULL original
trajectory reference times Lebesgue measure. -/
theorem native_clock_domination (b : Fin p.C)
    (hν : IsProbabilityMeasure (ν (p.world b))) (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (ω (p.world b)) • (ν (p.world b)).prod volume)
    (hsupp : ∀ᵐ z ∂ρ,z ∈ p.counted b) :
    ρ.map (nativeClockEncoding p b) ≤ (nativeTrajectoryReference p ω ν b).prod volume := by
  letI := hν
  have hassigned : ∀ᵐ z ∂ρ,z.1 ∈ p.assigned b := by
    filter_upwards [hsupp] with z hz using (hp.counted_support b z hz).2.1
  have hh := Submission.Obl.k4_horizontal_wide_interval_return.map_blockRescale_le
    (ν (p.world b)) (hp.assigned_measurable b) (originalClockStart p b)
    (originalClockLength p b) (originalClockLength_pos p b) ρ _ hρ hassigned
  change ρ.map (nativeClockEncoding p b) ≤ _ at hh
  simpa only [nativeTrajectoryReference,Measure.prod_smul_left] using hh

include hp in
/-- Any measurable actual source set inside the packet retains genuine
native-clock long rows at cost theta times its FULL original reference.
All points of G lie in that actual source set, including zero-density points. -/
theorem exists_native_clock_time_floors (b : Fin p.C)
    (hν : IsProbabilityMeasure (ν (p.world b))) (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (ω (p.world b)) • (ν (p.world b)).prod volume)
    (K : Set Incidence) (hK : MeasurableSet K) (hKb : K ⊆ p.counted b)
    (hsupp : ∀ᵐ z ∂ρ,z ∈ K) (θ : ENNReal) :
    ∃ h : Incidence → ENNReal, Measurable h ∧ (∀ z,h z ≤ 1) ∧
      ((nativeTrajectoryReference p ω ν b).prod volume).withDensity h =
        ρ.map (nativeClockEncoding p b) ∧
      ∃ G : Set Incidence, MeasurableSet G ∧
        G ⊆ (nativeClockEncoding p b).symm ⁻¹' K ∩ (univ ×ˢ Icc (0 : ℝ) 1) ∧
        ρ univ ≤ ((nativeTrajectoryReference p ω ν b).prod volume).withDensity h G +
          θ * originalReference p ω ν b ∧
        ∀ z ∈ G, θ ≤ sectionMass h G z.1 ∧ θ ≤ volume (Prod.mk z.1 ⁻¹' G) := by
  classical
  letI := hν
  let prior := nativeTrajectoryReference p ω ν b
  let e := nativeClockEncoding p b
  let μ := ρ.map e
  let K₀ := e.symm ⁻¹' K ∩ (univ ×ˢ Icc (0 : ℝ) 1)
  have hK₀ : MeasurableSet K₀ :=
    (hK.preimage e.symm.measurable).inter (MeasurableSet.univ.prod measurableSet_Icc)
  have hprior : prior univ ≠ ⊤ := by
    rw [nativeTrajectoryReference_mass,originalReference_eq]
    finiteness
  have : IsFiniteMeasure prior := ⟨lt_top_iff_ne_top.mpr hprior⟩
  have hsource : ∀ᵐ z ∂ρ,z ∈ p.counted b := by
    filter_upwards [hsupp] with z hz using hKb hz
  have hdom : μ ≤ prior.prod volume := native_clock_domination hp b hν ρ hρ hsource
  have hunit : ∀ᵐ z ∂μ,z ∈ K₀ := by
    apply (ae_map_iff e.measurable.aemeasurable hK₀).mpr
    filter_upwards [hsupp] with z hz
    exact ⟨by simpa only [mem_preimage,MeasurableEquiv.symm_apply_apply] using hz,
      counted_nativeClock_mem_unit hp b z (hKb hz)⟩
  have hmass : μ K₀ = ρ univ := by
    have hh : μ K₀ = μ univ := by
      apply measure_congr
      filter_upwards [hunit] with z hz using propext (iff_true_intro hz)
    rw [hh,Measure.map_apply e.measurable MeasurableSet.univ,preimage_univ]
  have hμfinite : μ univ ≠ ⊤ := by
    have hh : μ univ ≤ prior univ := by
      calc
        _ = μ K₀ := by rw [hmass,Measure.map_apply e.measurable MeasurableSet.univ,preimage_univ]
        _ ≤ (prior.prod volume) (univ ×ˢ Icc (0 : ℝ) 1) :=
          (hdom K₀).trans (measure_mono inter_subset_right)
        _ = prior univ := by simp [Measure.prod_prod,Real.volume_Icc]
    exact ne_top_of_le_ne_top hprior hh
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hμfinite⟩
  obtain ⟨h,hh,hbound,hrep⟩ := exists_bounded_density prior μ (C₀ := 1)
    (by simp) (by simpa only [one_smul] using hdom)
  have hsec (l : Trajectory) : sectionMass h K₀ l ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := (1 : ENNReal)) (by simp)
    simpa only [Real.volume_Icc,sub_zero,ENNReal.ofReal_one,one_mul] using
      sectionMass_le_of_subset hbound (E₀ := K₀) (T := Icc (0 : ℝ) 1)
        measurableSet_Icc inter_subset_right l
  obtain ⟨G,hG,hGK,hloss,_,htime⟩ :=
    OverlapTimePruning.exists_overlap_and_time_floors (I := Fin 0) prior hh
      (fun _ => ∅) (fun _ => MeasurableSet.empty) (fun _ => 0) θ hK₀
      (by rw [hrep]; exact measure_ne_top _ _) hsec
  refine ⟨h,hh,hbound,hrep,G,hG,hGK,?_,?_⟩
  · rw [hrep,hmass] at hloss
    rw [hrep]
    simpa only [Finset.univ_eq_empty,Finset.sum_empty,zero_add,prior,nativeTrajectoryReference_mass] using hloss
  · intro z hz
    exact ⟨htime z hz,(htime z hz).trans
      (sectionMass_le_time_volume hbound G z.1 (hG.preimage measurable_prodMk_left))⟩

end Original

section Prepared

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df qd : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df qd α e H)
    {τ : ℝ} {R U : Finset ℝ}

include ha in
theorem PreparedDensitySource.packetLaw_world_domination
    (q : PreparedDensitySource d k p a H m α S τ R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α)) :
    q.packetLaw b.2 b.1 ≤ ENNReal.ofReal (d.ω k (p.world b.1)) •
      (d.ν k (p.world b.1)).prod volume := by
  have hmem := b.2.property
  simp only [AtlasData.originalMenus,Finset.mem_filter,Finset.mem_univ,true_and] at hmem
  have hw : p.world (a.original b.2) = p.world b.1 := hmem.2.1
  have hdom := (Measure.restrict_le_self : q.packetLaw b.2 b.1 ≤ sourceSlice q.law b.2).trans
    (ha.sourceSlice_domination q.law q.dominated b.2)
  rw [hw] at hdom
  exact hdom.trans (smul_le_smul_left _ Measure.restrict_le_self)

include hp ha in
theorem PreparedDensitySource.packetLaw_actual_support
    (q : PreparedDensitySource d k p a H m α S τ R U)
    (hH : ∀ w,MeasurableSet (H w))
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α)) :
    ∀ᵐ z ∂q.packetLaw b.2 b.1,
      z ∈ (a.counted b.2 ∩ H (p.world (a.original b.2))) ∩ p.counted b.1 := by
  have hs : ∀ᵐ z ∂sourceSlice q.law b.2,
      z ∈ a.counted b.2 ∩ H (p.world (a.original b.2)) := by
    apply sourceSlice_ae q.law b.2 ((ha.counted_measurable _).inter (hH _))
    filter_upwards [q.supported] with z hz htag
    change z.2 ∈ a.counted b.2 ∩ H (p.world (a.original b.2))
    simpa only [htag] using hz
  filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem (hp.counted_measurable b.1)]
    with z hz hzb using ⟨hz,hzb⟩

include hd hp ha in
/-- A nonzero actual prepared pair keeps half of its full-reference floor
while obtaining long rows in b's OWN clock. G lies pointwise in the true
fragment/native counted intersection and H. -/
theorem PreparedDensitySource.packetLaw_native_time_floors
    (q : PreparedDensitySource d k p a H m α S τ R U)
    (hH : ∀ w,MeasurableSet (H w))
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hb : q.packetLaw b.2 b.1 univ ≠ 0) :
    let θ := ENNReal.ofReal (1 / 2 : ℝ) * densityFloorCutoff (d.N k) p.κ α m
    ∃ h : Incidence → ENNReal, Measurable h ∧ (∀ z,h z ≤ 1) ∧
      ((nativeTrajectoryReference p (d.ω k) (d.ν k) b.1).prod volume).withDensity h =
        (q.packetLaw b.2 b.1).map (nativeClockEncoding p b.1) ∧
      ∃ G : Set Incidence, MeasurableSet G ∧
        G ⊆ (nativeClockEncoding p b.1).symm ⁻¹'
          ((a.counted b.2 ∩ H (p.world (a.original b.2))) ∩ p.counted b.1) ∩
            (univ ×ˢ Icc (0 : ℝ) 1) ∧
        θ * originalReference p (d.ω k) (d.ν k) b.1 ≤
          ((nativeTrajectoryReference p (d.ω k) (d.ν k) b.1).prod volume).withDensity h G ∧
        ∀ z ∈ G, θ ≤ sectionMass h G z.1 ∧ θ ≤ volume (Prod.mk z.1 ⁻¹' G) := by
  dsimp only
  let θ := ENNReal.ofReal (1 / 2 : ℝ) * densityFloorCutoff (d.N k) p.κ α m
  let K := (a.counted b.2 ∩ H (p.world (a.original b.2))) ∩ p.counted b.1
  have hK : MeasurableSet K := ((ha.counted_measurable _).inter (hH _)).inter
    (hp.counted_measurable _)
  have hs : ∀ᵐ z ∂sourceSlice q.law b.2,
      z ∈ a.counted b.2 ∩ H (p.world (a.original b.2)) := by
    apply sourceSlice_ae q.law b.2 ((ha.counted_measurable _).inter (hH _))
    filter_upwards [q.supported] with z hz htag
    change z.2 ∈ a.counted b.2 ∩ H (p.world (a.original b.2))
    simpa only [htag] using hz
  have hsupp : ∀ᵐ z ∂q.packetLaw b.2 b.1,z ∈ K := by
    filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem (hp.counted_measurable b.1)]
      with z hz hzb using ⟨hz,hzb⟩
  have hmem := b.2.property
  simp only [AtlasData.originalMenus,Finset.mem_filter,Finset.mem_univ,true_and] at hmem
  have hw : p.world (a.original b.2) = p.world b.1 := hmem.2.1
  have hdom := (Measure.restrict_le_self : q.packetLaw b.2 b.1 ≤ sourceSlice q.law b.2).trans
    (ha.sourceSlice_domination q.law q.dominated b.2)
  rw [hw] at hdom
  have hwide : q.packetLaw b.2 b.1 ≤
      ENNReal.ofReal (d.ω k (p.world b.1)) • (d.ν k (p.world b.1)).prod volume :=
    hdom.trans (smul_le_smul_left _ Measure.restrict_le_self)
  obtain ⟨M,D,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hν : IsProbabilityMeasure (d.ν k (p.world b.1)) := ((hdata k).2.2.2.1 _).1
  obtain ⟨h,hh,hbound,hrep,G,hG,hGK,hloss,htimes⟩ :=
    exists_native_clock_time_floors hp b.1 hν (q.packetLaw b.2 b.1) hwide K hK
      Set.inter_subset_right hsupp θ
  have hfloor := (q.packetLaw_floors hp b).resolve_left hb
  have hhalf : θ * originalReference p (d.ω k) (d.ν k) b.1 +
      θ * originalReference p (d.ω k) (d.ν k) b.1 =
      densityFloorCutoff (d.N k) p.κ α m * originalReference p (d.ω k) (d.ν k) b.1 := by
    dsimp only [θ]
    rw [← add_mul,← add_mul]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsmall : θ * originalReference p (d.ω k) (d.ν k) b.1 ≤
      q.packetLaw b.2 b.1 univ := by
    apply le_trans ?_ hfloor
    change (ENNReal.ofReal (1 / 2 : ℝ) * densityFloorCutoff (d.N k) p.κ α m) * _ ≤ _
    rw [mul_assoc]
    exact (mul_le_mul' (by norm_num : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1) le_rfl).trans_eq (one_mul _)
  have hsmalltop : θ * originalReference p (d.ω k) (d.ν k) b.1 ≠ ⊤ := by
    apply ne_top_of_le_ne_top ?_ hsmall
    apply ne_top_of_le_ne_top (originalReference_ne_top (p := p)
      (fun w => ((hdata k).2.2.2.1 w).1) b.1)
    exact q.packetLaw_mass_le_reference hp b
  refine ⟨h,hh,hbound,hrep,G,hG,hGK,?_,htimes⟩
  apply ENNReal.le_of_add_le_add_right hsmalltop
  rw [hhalf]
  exact hfloor.trans hloss

end Prepared

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
