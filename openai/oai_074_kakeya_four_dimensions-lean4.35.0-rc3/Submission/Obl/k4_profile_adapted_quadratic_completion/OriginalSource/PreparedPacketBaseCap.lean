/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/PreparedPacketBaseCap.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/PreparedPacketBaseCap.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativePacketBaseCap
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SourceSlices

/-! The prepared FULL-reference pairs inherit original native base caps. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

section Native

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df qd : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df qd α e H)
    {τ : ℝ} {R U : Finset ℝ}

include hd hp ha in
/-- The SAME actual pair law has the full original reference floor and an
original native exact-base cap. Density preparation is used at the fixed
coarser depth r0; it is not requested at a path-dependent scale. -/
theorem PreparedDensitySource.packetLaw_base_cap
    (q : PreparedDensitySource d k p a H m α S τ R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α)) {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀L : r₀ ≤ d.L) (hrb : r₀ ≤ p.r (p.lev b.1))
    (hrR : r₀ ∈ insert d.L R) :
    (q.packetLaw b.2 b.1).map basePoint ≤
      (ENNReal.ofReal (d.ω k (p.world b.1)) * ENNReal.ofReal (d.N k ^ (-d.f r₀ + τ)) *
        ENNReal.ofReal (16 * (1 + p.κ ^ 2))) • volume := by
  have hmem := b.2.property
  simp only [AtlasData.originalMenus,Finset.mem_filter,Finset.mem_univ,true_and] at hmem
  have hw : p.world (a.original b.2) = p.world b.1 := hmem.2.1
  have hdom := (Measure.restrict_le_self : q.packetLaw b.2 b.1 ≤ sourceSlice q.law b.2).trans
    (ha.sourceSlice_domination q.law q.dominated b.2)
  rw [hw] at hdom
  have hsupp : ∀ᵐ z ∂q.packetLaw b.2 b.1,z ∈ p.counted b.1 :=
    ae_restrict_mem (hp.counted_measurable _)
  have hg := (hd.2.2.2.2.2.2.2.2.2.1 k (p.world (a.original b.2)) r₀ hr₀ hr₀L).1
  have hobs : Measurable (observation (d.B k (p.world (a.original b.2))) (delta (d.N k) r₀)) :=
    Submission.Obl.k4_clean_cover_graph_atlas.measurable_obs _ _
  have hgoodSlice : ∀ᵐ z ∂sourceSlice q.law b.2,
      d.g k (p.world (a.original b.2)) r₀
        (observation (d.B k (p.world (a.original b.2))) (delta (d.N k) r₀) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f r₀ + τ)) := by
    apply sourceSlice_ae q.law b.2
      (measurableSet_le (hg.comp hobs) measurable_const)
    filter_upwards [q.pure] with z hz htag
    have hh := (hz r₀ hrR).2
    simpa only [Function.comp_apply,htag] using hh
  have hgood : ∀ᵐ z ∂q.packetLaw b.2 b.1,
      d.g k (p.world b.1) r₀
        (observation (d.B k (p.world b.1)) (delta (d.N k) r₀) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f r₀ + τ)) := by
    have hh := ae_restrict_of_ae hgoodSlice (s := p.counted b.1)
    simpa only [PreparedDensitySource.packetLaw,hw] using hh
  exact original_packet_base_cap hd hp b.1 _ _ hdom hsupp hr₀ hr₀L hrb hgood

include hd hp ha in
/-- A measurable base set supporting any nonzero prepared pair pays its
FULL original packet floor. This is the volume inequality used before
native interpolation or common-cell direction selection. -/
theorem PreparedDensitySource.packetLaw_full_reference_volume
    (q : PreparedDensitySource d k p a H m α S τ R U)
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α)) {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₀L : r₀ ≤ d.L) (hrb : r₀ ≤ p.r (p.lev b.1))
    (hrR : r₀ ∈ insert d.L R) (hb : q.packetLaw b.2 b.1 univ ≠ 0)
    (V : Set Base) (hV : MeasurableSet V)
    (hsupp : ∀ᵐ z ∂q.packetLaw b.2 b.1,basePoint z ∈ V) :
    densityFloorCutoff (d.N k) p.κ α m * originalReference p (d.ω k) (d.ν k) b.1 ≤
      (ENNReal.ofReal (d.ω k (p.world b.1)) * ENNReal.ofReal (d.N k ^ (-d.f r₀ + τ)) *
        ENNReal.ofReal (16 * (1 + p.κ ^ 2))) * volume V := by
  have hfloor := (q.packetLaw_floors hp b).resolve_left hb
  have hcap := q.packetLaw_base_cap hd hp ha b hr₀ hr₀L hrb hrR
  have hmass : (q.packetLaw b.2 b.1).map basePoint V = q.packetLaw b.2 b.1 univ := by
    rw [Measure.map_apply Submission.Obl.k4_clean_cover_graph_atlas.measurable_obsBase hV]
    apply measure_congr
    filter_upwards [hsupp] with z hz
    exact propext (iff_true_intro hz)
  calc
    _ ≤ q.packetLaw b.2 b.1 univ := hfloor
    _ = (q.packetLaw b.2 b.1).map basePoint V := hmass.symm
    _ ≤ _ := by simpa only [Measure.smul_apply,smul_eq_mul] using hcap V

end Native

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
