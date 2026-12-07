
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrosscutCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ImmersionCompact

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.γ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:21-22, lib 73afa41051ce.
/-- The double arc `γ = d ∘ α = d ∘ β` in `Y`. -/
def ArcData.γ (ad : ArcData d) (t : unitInterval) : Y := d (ad.α t)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.realDiameter_injective, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:24-29, lib 73afa41051ce.
theorem realDiameter_injective : Function.Injective realDiameter := by
  intro s t h
  have h1 := congrArg (fun z : Disk => ((z : ℂ)).re) h
  simp only [realDiameter_coe, Complex.ofReal_re] at h1
  apply Subtype.ext
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeArc_norm_realDiameter_eq_one_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:31-40, lib 73afa41051ce.
private theorem tubeArc_norm_realDiameter_eq_one_iff (t : unitInterval) :
    ‖(realDiameter t : ℂ)‖ = 1 ↔ t = 0 ∨ t = 1 := by
  rw [realDiameter_coe, Complex.norm_real, Real.norm_eq_abs, ← Set.Icc.coe_eq_zero,
    ← Set.Icc.coe_eq_one]
  constructor
  · intro h
    rcases (abs_eq zero_le_one).mp h with h | h
    · right; linarith
    · left; linarith
  · rintro (h | h) <;> rw [h] <;> norm_num

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeArc_im_realDiameter, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:42-44, lib 73afa41051ce.
private theorem tubeArc_im_realDiameter (t : unitInterval) :
    ((realDiameter t : Disk) : ℂ).im = 0 := by
  rw [realDiameter_coe, Complex.ofReal_im]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
namespace ArcData
variable (ad : ArcData d)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.continuous_γ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:50-50, lib 73afa41051ce.
theorem continuous_γ : Continuous ad.γ := d.continuous.comp ad.α.continuous

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.γ_eq_β, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:52-52, lib 73afa41051ce.
theorem γ_eq_β (t : unitInterval) : ad.γ t = d (ad.β t) := ad.d_αβ t

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.α_injective, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:54-57, lib 73afa41051ce.
theorem α_injective : Function.Injective ad.α := by
  intro s t h
  rw [← ad.eα_diam, ← ad.eα_diam] at h
  exact realDiameter_injective (ad.eα.injective h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.α_ne_β, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:64-68, lib 73afa41051ce.
theorem α_ne_β (s t : unitInterval) : ad.α s ≠ ad.β t := by
  intro h
  apply ad.away (realDiameter t) (tubeArc_im_realDiameter t).symm.le s
  rw [ad.eβ_diam]
  exact h.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.γ_injective, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:70-74, lib 73afa41051ce.
theorem γ_injective : Function.Injective ad.γ := by
  intro s t h
  rcases ad.partner s (ad.α t) h with h' | h'
  · exact (ad.α_injective h').symm
  · exact absurd h' (ad.α_ne_β t s)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.eq_of_d_eq_γ, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:76-78, lib 73afa41051ce.
theorem eq_of_d_eq_γ {t : unitInterval} {w : Disk} (h : d w = ad.γ t) :
    w = ad.α t ∨ w = ad.β t :=
  ad.partner t w h.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.norm_α_eq_one_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:80-82, lib 73afa41051ce.
theorem norm_α_eq_one_iff (t : unitInterval) : ‖(ad.α t : ℂ)‖ = 1 ↔ t = 0 ∨ t = 1 := by
  rw [← ad.eα_diam, ad.eα_bdry]
  exact tubeArc_norm_realDiameter_eq_one_iff t

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.eα_symm_α, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:88-89, lib 73afa41051ce.
theorem eα_symm_α (t : unitInterval) : ad.eα.symm (ad.α t) = realDiameter t := by
  rw [← ad.eα_diam, Homeomorph.symm_apply_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.eβ_symm_β, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:91-92, lib 73afa41051ce.
theorem eβ_symm_β (t : unitInterval) : ad.eβ.symm (ad.β t) = realDiameter t := by
  rw [← ad.eβ_diam, Homeomorph.symm_apply_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.mem_range_α_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:94-101, lib 73afa41051ce.
theorem mem_range_α_iff (z : Disk) : z ∈ range ad.α ↔ (ad.eα.symm z : ℂ).im = 0 := by
  rw [← mem_range_realDiameter_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, (ad.eα_symm_α t).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← ad.eα_diam, ht, Homeomorph.apply_symm_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcData.mem_range_β_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:103-110, lib 73afa41051ce.
theorem mem_range_β_iff (z : Disk) : z ∈ range ad.β ↔ (ad.eβ.symm z : ℂ).im = 0 := by
  rw [← mem_range_realDiameter_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, (ad.eβ_symm_β t).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← ad.eβ_diam, ht, Homeomorph.apply_symm_apply]

end ArcData
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.level_γ_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:114-117, lib 73afa41051ce.
/-- The arc meets the level surface exactly at its two ends. -/
theorem level_γ_iff (hd : GoodImmersion q ρ d) (ad : ArcData d) (t : unitInterval) :
    ρ (q (ad.γ t)) = 0 ↔ t = 0 ∨ t = 1 :=
  (hd.2.1 (ad.α t)).trans (ad.norm_α_eq_one_iff t)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcNbhds, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:119-133, lib 73afa41051ce.
/-- Separating neighbourhoods of the two arcs in the parameter disk. -/
structure ArcNbhds (ad : ArcData d) (Gα Gβ : Set Disk) : Prop where
  isOpen_α : IsOpen Gα
  isOpen_β : IsOpen Gβ
  α_mem : ∀ t, ad.α t ∈ Gα
  β_mem : ∀ t, ad.β t ∈ Gβ
  disjoint : Disjoint Gα Gβ
  /-- The only double points with a parameter in `Gα` are arc pairs. -/
  collide_α : ∀ z ∈ Gα, ∀ w, z ≠ w → d z = d w → ∃ t, z = ad.α t ∧ w = ad.β t
  /-- The only double points with a parameter in `Gβ` are arc pairs. -/
  collide_β : ∀ z ∈ Gβ, ∀ w, z ≠ w → d z = d w → ∃ t, z = ad.β t ∧ w = ad.α t
  /-- `Gα` misses the side `D₃`. -/
  D₃ : ∀ z : Disk, 0 ≤ (z : ℂ).im → ad.eβ z ∉ Gα
  /-- `Gβ` misses the side `D₁`. -/
  D₁ : ∀ z : Disk, (z : ℂ).im ≤ 0 → ad.eα z ∉ Gβ

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
namespace ArcNbhds
variable {ad : ArcData d} {Gα Gβ : Set Disk}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcNbhds.injOn_α, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:139-143, lib 73afa41051ce.
theorem injOn_α (hG : ArcNbhds ad Gα Gβ) : InjOn d Gα := by
  intro z hz w hw hzw
  by_contra hne
  obtain ⟨t, -, rfl⟩ := hG.collide_α z hz w hne hzw
  exact disjoint_left.mp hG.disjoint hw (hG.β_mem t)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcNbhds.injOn_β, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:145-149, lib 73afa41051ce.
theorem injOn_β (hG : ArcNbhds ad Gα Gβ) : InjOn d Gβ := by
  intro z hz w hw hzw
  by_contra hne
  obtain ⟨t, -, rfl⟩ := hG.collide_β z hz w hne hzw
  exact disjoint_left.mp hG.disjoint (hG.α_mem t) hw

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcNbhds.α_not_mem_β, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:151-152, lib 73afa41051ce.
theorem α_not_mem_β (hG : ArcNbhds ad Gα Gβ) (t : unitInterval) : ad.α t ∉ Gβ :=
  fun h => disjoint_left.mp hG.disjoint (hG.α_mem t) h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ArcNbhds.β_not_mem_α, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:154-155, lib 73afa41051ce.
theorem β_not_mem_α (hG : ArcNbhds ad Gα Gβ) (t : unitInterval) : ad.β t ∉ Gα :=
  fun h => disjoint_left.mp hG.disjoint h (hG.β_mem t)

end ArcNbhds
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeArc_exists_bad, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:159-177, lib 73afa41051ce.
/-- First parameters of the double points off the selected arcs: a compact set missing both
arcs. -/
private theorem tubeArc_exists_bad [T2Space Y] (hd : GoodImmersion q ρ d) (ad : ArcData d) :
    ∃ Bad : Set Disk, IsCompact Bad ∧ (∀ t, ad.α t ∉ Bad) ∧ (∀ t, ad.β t ∉ Bad) ∧
      ∀ z w, z ≠ w → d z = d w → z ∉ Bad → z ∈ range ad.α ∨ z ∈ range ad.β := by
  have hP : IsCompact (collisionPairs id d) := hd.2.2.2.isCompact_collisionPairs
  have : CompactSpace (collisionPairs id d) := isCompact_iff_compactSpace.mp hP
  have hA : IsClosed {zw : collisionPairs id d | zw.1.1 ∈ range ad.α ∨ zw.1.1 ∈ range ad.β}ᶜ :=
    ad.isClopen_arcs.isOpen.isClosed_compl
  refine ⟨(fun zw : collisionPairs id d => zw.1.1) ''
      {zw : collisionPairs id d | zw.1.1 ∈ range ad.α ∨ zw.1.1 ∈ range ad.β}ᶜ,
    hA.isCompact.image (continuous_fst.comp continuous_subtype_val), ?_, ?_, ?_⟩
  · rintro t ⟨zw, hzw, h⟩
    exact hzw (Or.inl ⟨t, h.symm⟩)
  · rintro t ⟨zw, hzw, h⟩
    exact hzw (Or.inr ⟨t, h.symm⟩)
  · intro z w hne hzw hz
    by_contra h
    exact hz ⟨⟨(z, w), hne, hzw⟩, h, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_arcNbhds, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/Arc.lean:179-230, lib 73afa41051ce.
/-- Separating neighbourhoods of the two arcs exist. -/
theorem exists_arcNbhds [T2Space Y] (hd : GoodImmersion q ρ d) (ad : ArcData d) :
    ∃ Gα Gβ : Set Disk, ArcNbhds ad Gα Gβ := by
  obtain ⟨Bad, hBad, hαB, hβB, hcol⟩ := tubeArc_exists_bad hd ad
  have hup : IsClosed {z : Disk | 0 ≤ (z : ℂ).im} :=
    isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)
  have hlow : IsClosed {z : Disk | (z : ℂ).im ≤ 0} :=
    isClosed_le (Complex.continuous_im.comp continuous_subtype_val) continuous_const
  have hD₃ : IsCompact (ad.eβ '' {z : Disk | 0 ≤ (z : ℂ).im}) :=
    hup.isCompact.image ad.eβ.continuous
  have hD₁ : IsCompact (ad.eα '' {z : Disk | (z : ℂ).im ≤ 0}) :=
    hlow.isCompact.image ad.eα.continuous
  have hα : IsCompact (range ad.α) := isCompact_range ad.α.continuous
  have hβ : IsCompact (range ad.β) := isCompact_range ad.β.continuous
  have hαβ : Disjoint (range ad.α) (range ad.β) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact ad.α_ne_β s t ht.symm
  obtain ⟨Sα, Sβ, hSα, hSβ, hαS, hβS, hS⟩ := SeparatedNhds.of_isCompact_isCompact hα hβ hαβ
  refine ⟨Sα \ (Bad ∪ ad.eβ '' {z : Disk | 0 ≤ (z : ℂ).im} ∪ range ad.β),
    Sβ \ (Bad ∪ ad.eα '' {z : Disk | (z : ℂ).im ≤ 0} ∪ range ad.α), ?_⟩
  exact
    { isOpen_α := hSα.sdiff ((hBad.union hD₃).union hβ).isClosed
      isOpen_β := hSβ.sdiff ((hBad.union hD₁).union hα).isClosed
      α_mem := fun t => ⟨hαS (mem_range_self t), by
        rintro ((h | ⟨z, hz, h⟩) | ⟨s, h⟩)
        · exact hαB t h
        · exact ad.away z hz t h
        · exact ad.α_ne_β t s h.symm⟩
      β_mem := fun t => ⟨hβS (mem_range_self t), by
        rintro ((h | ⟨z, hz, h⟩) | ⟨s, h⟩)
        · exact hβB t h
        · exact ad.sides_disjoint z (realDiameter t) hz (tubeArc_im_realDiameter t).symm.le
            (h.trans (ad.eβ_diam t).symm)
        · exact ad.α_ne_β s t h⟩
      disjoint := hS.mono sdiff_subset sdiff_subset
      collide_α := by
        rintro z ⟨-, hz⟩ w hne hzw
        rcases hcol z w hne hzw (fun h => hz (Or.inl (Or.inl h))) with ⟨t, rfl⟩ | h
        · rcases ad.partner t w hzw with rfl | rfl
          · exact absurd rfl hne
          · exact ⟨t, rfl, rfl⟩
        · exact absurd (Or.inr h) hz
      collide_β := by
        rintro z ⟨-, hz⟩ w hne hzw
        rcases hcol z w hne hzw (fun h => hz (Or.inl (Or.inl h))) with h | ⟨t, rfl⟩
        · exact absurd (Or.inr h) hz
        · rcases ad.partner t w ((ad.d_αβ t).trans hzw) with rfl | rfl
          · exact ⟨t, rfl, rfl⟩
          · exact absurd rfl hne
      D₃ := fun z hz h => h.2 (Or.inl (Or.inr ⟨z, hz, rfl⟩))
      D₁ := fun z hz h => h.2 (Or.inl (Or.inr ⟨z, hz, rfl⟩)) }

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
