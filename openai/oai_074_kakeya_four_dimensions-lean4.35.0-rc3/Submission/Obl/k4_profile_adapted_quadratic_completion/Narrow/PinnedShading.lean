import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ShadingDuration
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FineCellCertificates

/-!
# S1, fine-cell certificates and the genuine shading, composed

From a retained source `ρ ≤ q.law`:
1. The S1 readable class cut `G` loses at most `K θ`.
2. The fine-cell flag of the kept classes loses at most `3 #Sl err`. Its tables carry OLD class
   floors `θ N^(-f rc - τ) |det D| / (4 Dc³)` at `Dc = ⌈N⌉^(H+1)`.
3. The genuine shading of `ρ` restricted to `G ∩ flag` has flat prior `β/2`, mass `β²/8` and
   duration `β/4`.

Every shaded point decodes to a source point in `G` and in its own label's flag. It is counted by
its fragment and lies under the prepared density ceiling at the class depth `rc`. It also has any
additional measurable property `Extra` that holds almost everywhere on `ρ`.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Obl.k4_initial_horizon_bound
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_horizon_light_cell_mass (Raw rawChart)
open Submission.Obl.k4_native_base_flattening (baseCoordinates)
open scoped ENNReal

noncomputable section

/-- The source points counted by their own fragment. -/
def countedSet {W : ℕ} {p : OriginalPath W} (a : AtlasData p) : Set (Fin a.n × Incidence) :=
  {x | x.2 ∈ a.counted x.1}

/-- The source points whose class-query world density is at most the prepared ceiling. -/
def pureCeilingSet (d : ProblemData) (k : ℕ) {p : OriginalPath (d.W k)} (a : AtlasData p)
    (rc τ : ℝ) : Set (Fin a.n × Incidence) :=
  {x | d.g k (p.world (a.original x.1)) rc
      (observation (d.B k (p.world (a.original x.1))) (delta (d.N k) rc) x.2) ≤
    ENNReal.ofReal (d.N k ^ (-d.f rc + τ))}

section Actual

variable {d : ProblemData} {S₀ η : ℝ} (hd : d.Valid S₀ η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {S τ : ℝ} {R U : Finset ℝ}

include ha in
theorem measurableSet_countedSet : MeasurableSet (countedSet a) := by
  have heq : countedSet a = ⋃ v : Fin a.n, {v} ×ˢ a.counted v := by
    ext x
    simp only [countedSet, mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun h => ⟨x.1, rfl, h⟩, fun ⟨v, hv, h⟩ => hv ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun v => (measurableSet_singleton v).prod (ha.counted_measurable v)

include hd in
theorem measurableSet_pureCeilingSet {rc : ℝ} (hrc0 : 0 ≤ rc) (hrcL : rc ≤ d.L) (τ : ℝ) :
    MeasurableSet (pureCeilingSet d k a rc τ) := by
  have heq : pureCeilingSet d k a rc τ = ⋃ v : Fin a.n, {v} ×ˢ
      {z : Incidence | d.g k (p.world (a.original v)) rc
        (observation (d.B k (p.world (a.original v))) (delta (d.N k) rc) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f rc + τ))} := by
    ext x
    simp only [pureCeilingSet, mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun h => ⟨x.1, rfl, h⟩, fun ⟨v, hv, h⟩ => hv ▸ h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun v => (measurableSet_singleton v).prod ?_
  have hg := (hd.2.2.2.2.2.2.2.2.2.1 k (p.world (a.original v)) rc hrc0 hrcL).1
  have hobs : Measurable (observation (d.B k (p.world (a.original v))) (delta (d.N k) rc)) :=
    Submission.Obl.k4_clean_cover_graph_atlas.measurable_obs _ _
  exact measurableSet_le (hg.comp hobs) measurable_const

include hd hp ha in
/-- **S1, fine-cell certificates and the genuine shading.** -/
theorem exists_pinned_certified_shading (q : PreparedDensitySource d k p a H m α S τ R U)
    (hHm : ∀ w, MeasurableSet (H w)) {j : ℕ}
    (hH : ∀ w, H w ⊆ ⋃ b ∈ {b : Fin p.C | j ≤ p.lev b ∧ p.world b = w}, p.counted b)
    {rc : ℝ} (hrc : rc ∈ insert d.L R) (hrc0 : 0 ≤ rc) (hrcL : rc ≤ d.L)
    (hjc : ∀ b : Fin p.C, p.lev b = j → p.r j ≤ rc ∧ a.deep (d.N k) d.L α b)
    (hδc4 : delta (d.N k) rc ≤ 4 * delta (d.N k) (p.r a.level))
    (hα : 0 ≤ α) {width : ℝ} (hwid : 0 < width) (K : ℕ)
    (hK : p.κ * d.N k ^ α * (2 * (d.N k ^ α * delta (d.N k) (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + d.N k ^ α * delta (d.N k) rc) /
        width + 2) ≤ K)
    {θr : ℝ} (hθr : 0 ≤ θr) (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ q.law)
    (Sl : Finset (Fin a.n × ℤ))
    (hSl : ∀ v : Fin a.n, ∀ l ∈ a.assigned v, (v, a.interceptCode v width l) ∈ Sl)
    (meshPower : ℕ) {err : ℝ≥0∞} (herr : err ≠ ⊤)
    (hflat : ∀ l ∈ Sl, ∃ raw g : Raw → ℝ, Measurable raw ∧ (∀ x, 0 ≤ raw x) ∧
      Integrable raw volume ∧
      (a.oldNativeClassLaw (d.ν k) width l).map rawChart =
        volume.withDensity (fun x => ENNReal.ofReal (raw x)) ∧
      Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
        (∀ i ∈ baseCoordinates,
          ⌊(((⌈d.N k⌉₊ ^ meshPower : ℕ) : ℝ) * x i)⌋ =
            ⌊(((⌈d.N k⌉₊ ^ meshPower : ℕ) : ℝ) * y i)⌋) → g x = g y) ∧
      Submission.Lib.K4ModelReduction.densityL1Distance volume g raw ≤ err)
    (Extra : Set (Fin a.n × Incidence)) (hExtra : MeasurableSet Extra)
    (hExtraAe : ∀ᵐ x ∂ρ, x ∈ Extra)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hbudget : ENNReal.ofReal β + ((K : ℝ≥0∞) * ENNReal.ofReal θr + 3 * Sl.card * err) ≤
      ρ univ) :
    d.N k ≤ ((⌈d.N k⌉₊ ^ (meshPower + 1) : ℕ) : ℝ) ∧
    ∃ (G : Set (Fin a.n × Incidence)) (Good : Fin a.n × ℤ → Finset (ℕ × (Fin 2 → ℤ))),
      MeasurableSet G ∧
      (∀ l ∈ Sl, ∀ cell ∈ Good l,
        ENNReal.ofReal (θr * d.N k ^ (-d.f rc - τ) *
          |(originalPlankFrame p (a.original l.1)).D.det| /
            (4 * ((⌈d.N k⌉₊ ^ (meshPower + 1) : ℕ) : ℝ) ^ 3)) ≤
          a.oldNativeClassLaw (d.ν k) width l
            (actualBaseCell (⌈d.N k⌉₊ ^ (meshPower + 1)) physicalStart physicalVelocity ⁻¹'
              {cell})) ∧
      ∃ Sh : Set (Fin a.n × Trajectory), MeasurableSet Sh ∧
      ∃ E : Set ((Fin a.n × Trajectory) × ℝ), MeasurableSet E ∧
        (∀ y ∈ E, a.clockEncoding.symm y ∈
          G ∩ fineCellFlag a width (⌈d.N k⌉₊ ^ (meshPower + 1)) Good ∩ countedSet a ∩
            pureCeilingSet d k a rc τ ∩ Extra) ∧
        E ⊆ Sh ×ˢ Icc (0 : ℝ) 1 ∧
        ENNReal.ofReal (β / 2) •
            ((a.trajectoryReference (d.ω k) (d.ν k)).prod volume).restrict E ≤
          (ρ.restrict (G ∩ fineCellFlag a width (⌈d.N k⌉₊ ^ (meshPower + 1)) Good)).map
            a.clockEncoding ∧
        ENNReal.ofReal (β ^ 2 / 8) ≤ (ENNReal.ofReal (β / 2) •
          ((a.trajectoryReference (d.ω k) (d.ν k)).prod volume).restrict E) univ ∧
        (∀ x ∈ Sh, ENNReal.ofReal (β / 4) ≤ incidenceDuration E x) ∧
        ENNReal.ofReal (β ^ 2 / 8) ≤ ((a.trajectoryReference (d.ω k) (d.ν k)).restrict Sh) univ := by
  classical
  obtain ⟨M, D, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hν : ∀ w, IsProbabilityMeasure (d.ν k w) := fun w => ((hdata k).2.2.2.1 w).1
  obtain ⟨hω0, hω1⟩ :=
    Submission.Obl.k4_balanced_native_packet_transport.FullnessMass.valid_weights hd k
  obtain ⟨G, hG, hGloss, Sb, hSb, hfloor, hmem⟩ := q.exists_class_pinned_cut hd hp ha hHm hH hrc
    hrc0 hrcL hjc hδc4 hα hwid K hK (ENNReal.ofReal θr) ρ hρ
  obtain ⟨hNDc, Good, hGoodfloor, hflagm, hflagloss⟩ := exists_fine_cell_certificate_cut_succ hd hp
    ha q ρ hρ hG hSb hθr (Real.rpow_nonneg (by linarith [hd.1 k]) _) hfloor hmem Sl hSl meshPower
    hflat
  set flag := fineCellFlag a width (⌈d.N k⌉₊ ^ (meshPower + 1)) Good with hflagdef
  set ρ' := ρ.restrict (G ∩ flag) with hρ'def
  have hρ'le : ρ' ≤ a.originalSourceLaw (d.ω k) (d.ν k) H :=
    Measure.restrict_le_self.trans (hρ.trans q.dominated)
  set Gd := G ∩ flag ∩ countedSet a ∩ pureCeilingSet d k a rc τ ∩ Extra with hGddef
  have hGd : MeasurableSet Gd :=
    (((hG.inter hflagm).inter (measurableSet_countedSet ha)).inter
      (measurableSet_pureCeilingSet hd hrc0 hrcL τ)).inter hExtra
  have hac : ρ ≪ q.law := Measure.absolutelyContinuous_of_le hρ
  have hae : ∀ᵐ x ∂ρ', x ∈ Gd := by
    filter_upwards [ae_restrict_mem (hG.inter hflagm),
      ae_restrict_of_ae (hac.ae_le q.supported), ae_restrict_of_ae (hac.ae_le q.pure),
      ae_restrict_of_ae hExtraAe] with x hxGf hxs hxp hxE
    exact ⟨⟨⟨hxGf, hxs.1⟩, (hxp rc hrc).2⟩, hxE⟩
  have hX : (K : ℝ≥0∞) * ENNReal.ofReal θr + 3 * Sl.card * err ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)) herr⟩
  have hsplit : ρ univ ≤ ρ' univ + ((K : ℝ≥0∞) * ENNReal.ofReal θr + 3 * Sl.card * err) := by
    have hcompl : (G ∩ flag)ᶜ ⊆ Gᶜ ∪ (flagᶜ ∩ G) := by
      intro x hx
      by_cases hxG : x ∈ G
      · exact Or.inr ⟨fun hf => hx ⟨hxG, hf⟩, hxG⟩
      · exact Or.inl hxG
    have hflag' : ρ (flagᶜ ∩ G) ≤ 3 * Sl.card * err := by
      rw [← Measure.restrict_apply hflagm.compl]
      exact hflagloss
    calc ρ univ = ρ (G ∩ flag) + ρ (G ∩ flag)ᶜ := (measure_add_measure_compl (hG.inter hflagm)).symm
      _ ≤ ρ' univ + (ρ Gᶜ + ρ (flagᶜ ∩ G)) := by
          rw [hρ'def, Measure.restrict_apply_univ]
          exact add_le_add le_rfl ((measure_mono hcompl).trans (measure_union_le _ _))
      _ ≤ ρ' univ + ((K : ℝ≥0∞) * ENNReal.ofReal θr + 3 * Sl.card * err) :=
          add_le_add le_rfl (add_le_add hGloss hflag')
  have hmass : ENNReal.ofReal β ≤ ρ' univ :=
    (ENNReal.add_le_add_iff_right hX).mp (hbudget.trans hsplit)
  obtain ⟨Sh, hSh, E, hE, hEgood, hEunit, hdom, hmassE, hdur, hprior⟩ :=
    exists_actual_clocked_shading_with_duration hp ha hν hω0 hω1 hHm ρ' hρ'le Gd hGd hae hβ hβ1
      hmass
  exact ⟨hNDc, G, Good, hG, hGoodfloor, Sh, hSh, E, hE, fun y hy => hEgood hy, hEunit, hdom,
    hmassE, hdur, hprior⟩

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
