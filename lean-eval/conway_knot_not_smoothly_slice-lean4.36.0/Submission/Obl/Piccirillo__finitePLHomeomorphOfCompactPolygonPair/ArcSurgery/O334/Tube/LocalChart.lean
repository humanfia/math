
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrosscutCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossings
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.SheetTopology
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Arc
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Chart
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Side

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.tubeCoords, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:31-47, lib 73afa41051ce.
/-- The normalized coordinates `(σa Re z, σb Im z, σc t)` of `ℂ × ℝ`. -/
private def tubeCoords (σa σb σc : ℝ) (ha : σa * σa = 1) (hb : σb * σb = 1) (hc : σc * σc = 1) :
    (ℂ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun p := (σa * p.1.re, σb * p.1.im, σc * p.2)
  invFun x := (Complex.equivRealProdCLM.symm (σa * x.1, σb * x.2.1), σc * x.2.2)
  left_inv p := by
    obtain ⟨z, t⟩ := p
    refine Prod.ext ?_ ?_
    · apply Complex.ext <;> simp [← mul_assoc, ha, hb]
    · simp [← mul_assoc, hc]
  right_inv x := by
    obtain ⟨a, b, c⟩ := x
    simp [← mul_assoc, ha, hb, hc]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.prodMk ?_ (by fun_prop)
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.contDiff_tubeCoords, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:49-55, lib 73afa41051ce.
private theorem contDiff_tubeCoords (σa σb σc : ℝ) (ha : σa * σa = 1) (hb : σb * σb = 1)
    (hc : σc * σc = 1) : ContDiff ℝ ∞ (tubeCoords σa σb σc ha hb hc) := by
  change ContDiff ℝ ∞ (fun p : ℂ × ℝ => (σa * p.1.re, σb * p.1.im, σc * p.2))
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · exact contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst)
  · exact contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst)
  · exact contDiff_const.mul contDiff_snd

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.contDiff_tubeCoords_symm, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:57-65, lib 73afa41051ce.
private theorem contDiff_tubeCoords_symm (σa σb σc : ℝ) (ha : σa * σa = 1) (hb : σb * σb = 1)
    (hc : σc * σc = 1) : ContDiff ℝ ∞ (tubeCoords σa σb σc ha hb hc).symm := by
  change ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ =>
    (Complex.equivRealProdCLM.symm (σa * x.1, σb * x.2.1), σc * x.2.2))
  refine ContDiff.prodMk ?_ ?_
  · refine Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk ?_ ?_)
    · exact contDiff_const.mul contDiff_fst
    · exact contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  · exact contDiff_const.mul (contDiff_snd.comp contDiff_snd)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_tubeChart_of_coords, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:71-148, lib 73afa41051ce.
omit [T2Space Y] in
/-- Assembly of a tube chart from normalized coordinates `(σa Re φ, σb Im φ, σc (φ ·).2)`. -/
private theorem exists_tubeChart_of_coords (hq : IsLocalHomeomorph q) {ad : ArcData d}
    {Gα Gβ : Set Disk} {φ : OpenPartialHomeomorph E (ℂ × ℝ)} {O₀ O : Set Y} {U V : Set Disk}
    (kind : ChartKind) {σa σb σc : ℝ} (ha : σa * σa = 1) (hb : σb * σb = 1)
    (hc : σc * σc = 1)
    (hsrc : q '' O₀ = φ.source) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφs : ContDiffOn ℝ ∞ φ.symm φ.target) (hiq : InjOn q O₀)
    (hO : IsOpen O) (hOO : O ⊆ O₀) (hU : IsOpen U) (hV : IsOpen V) (hUG : U ⊆ Gα)
    (hVG : V ⊆ Gβ) (hpre : d ⁻¹' O = U ∪ V)
    (hshα : ∀ y ∈ O, y ∈ d '' U ↔ (φ (q y)).2 = 0 ∧ kind.side 0 (σa * (φ (q y)).1.re))
    (hshβ : ∀ y ∈ O, y ∈ d '' V ↔ (φ (q y)).1.im = 0 ∧ kind.side 0 (σa * (φ (q y)).1.re))
    (hlev : ∀ y ∈ O, ρ (q y) = 0 ↔ kind.edge 0 (σa * (φ (q y)).1.re))
    (hsα : ∀ z ∈ U, (0 < σb * (φ (q (d z))).1.im ↔ (ad.eα.symm z : ℂ).im < 0) ∧
      ((φ (q (d z))).1.im = 0 ↔ (ad.eα.symm z : ℂ).im = 0))
    (hsβ : ∀ z ∈ V, (0 < σc * (φ (q (d z))).2 ↔ 0 < (ad.eβ.symm z : ℂ).im) ∧
      ((φ (q (d z))).2 = 0 ↔ (ad.eβ.symm z : ℂ).im = 0))
    (hmono : ∀ s t : unitInterval, ad.γ s ∈ O → ad.γ t ∈ O → s < t →
      σa * (φ (q (ad.γ s))).1.re < σa * (φ (q (ad.γ t))).1.re)
    {y₀ : Y} (hy₀ : y₀ ∈ O) :
    ∃ C : TubeChart q ρ d ad Gα Gβ, y₀ ∈ C.O := by
  have hσb : σb ≠ 0 := by rintro rfl; simp at hb
  have hσc : σc ≠ 0 := by rintro rfl; simp at hc
  have hsub : q '' O ⊆ φ.source := hsrc ▸ image_mono hOO
  refine ⟨
    { O := O
      U := U
      V := V
      Φ := (φ.transHomeomorph (tubeCoords σa σb σc ha hb hc)).restrOpen (q '' O)
        (hq.isOpenMap O hO)
      kind := kind
      w := 0
      isOpen_O := hO
      injOn_q := hiq.mono hOO
      source_eq := ?_
      smooth := ?_
      smooth_symm := ?_
      isOpen_U := hU
      isOpen_V := hV
      U_sub := hUG
      V_sub := hVG
      preimage_eq := hpre
      sheet_α := ?_
      sheet_β := ?_
      level := ?_
      side_α := ?_
      side_β := ?_
      mono := ?_ }, hy₀⟩
  · rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.transHomeomorph_source]
    exact inter_eq_right.mpr hsub
  · rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.transHomeomorph_source,
      OpenPartialHomeomorph.coe_restrOpen, OpenPartialHomeomorph.transHomeomorph_apply]
    exact ((contDiff_tubeCoords σa σb σc ha hb hc).comp_contDiffOn hφ).mono inter_subset_left
  · rw [OpenPartialHomeomorph.coe_restrOpen_symm,
      OpenPartialHomeomorph.transHomeomorph_symm_apply]
    refine ContDiffOn.mono ?_ (fun x hx => hx.1)
    rw [OpenPartialHomeomorph.transHomeomorph_target]
    exact hφs.comp (contDiff_tubeCoords_symm σa σb σc ha hb hc).contDiffOn (fun x hx => hx)
  · intro y hy
    rw [hshα y hy]
    change _ ↔ σc * (φ (q y)).2 = 0 ∧ kind.side 0 (σa * (φ (q y)).1.re)
    rw [mul_eq_zero, or_iff_right hσc]
  · intro y hy
    rw [hshβ y hy]
    change _ ↔ σb * (φ (q y)).1.im = 0 ∧ kind.side 0 (σa * (φ (q y)).1.re)
    rw [mul_eq_zero, or_iff_right hσb]
  · intro y hy
    exact hlev y hy
  · intro z hz
    refine ⟨(hsα z hz).1, ?_⟩
    change σb * (φ (q (d z))).1.im = 0 ↔ _
    rw [mul_eq_zero, or_iff_right hσb]
    exact (hsα z hz).2
  · intro z hz
    refine ⟨(hsβ z hz).1, ?_⟩
    change σc * (φ (q (d z))).2 = 0 ↔ _
    rw [mul_eq_zero, or_iff_right hσc]
    exact (hsβ z hz).2
  · exact hmono

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.isClosed_image_disk, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:151-153, lib 73afa41051ce.
/-- Images of closed parameter sets are closed. -/
private theorem isClosed_image_disk {K : Set Disk} (hK : IsClosed K) : IsClosed (d '' K) :=
  (hK.isCompact.image d.continuous).isClosed

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_tube_shrink, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:155-205, lib 73afa41051ce.
/-- Shrinking a crossing patch: the ambient patch is cut down (into `W`, and away from the
images of the parameters outside `U ∩ U'`, `V ∩ V'`), and the parameter patches are cut down to
the preimage of the new ambient patch. -/
private theorem exists_tube_shrink {O : Set Y} {U V : Set Disk} (hO : IsOpen O) (hU : IsOpen U)
    (hV : IsOpen V) (hdis : Disjoint U V) {W : Set Y} (hW : IsOpen W) {U' V' : Set Disk}
    (hU' : IsOpen U') (hV' : IsOpen V') :
    ∃ (O₁ : Set Y) (U₁ V₁ : Set Disk), IsOpen O₁ ∧ IsOpen U₁ ∧ IsOpen V₁ ∧
      O₁ ⊆ O ∩ W ∧ U₁ ⊆ U ∩ U' ∧ V₁ ⊆ V ∩ V' ∧ d ⁻¹' O₁ = U₁ ∪ V₁ ∧
      (∀ y ∈ O₁, y ∈ d '' U₁ ↔ y ∈ d '' U) ∧ (∀ y ∈ O₁, y ∈ d '' V₁ ↔ y ∈ d '' V) ∧
      (∀ y ∈ O ∩ W, (∀ u, d u = y → u ∈ (U ∩ U') ∪ (V ∩ V')) → y ∈ O₁) := by
  have hKc : IsClosed ((U ∩ U') ∪ (V ∩ V'))ᶜ :=
    ((hU.inter hU').union (hV.inter hV')).isClosed_compl
  set O₁ : Set Y := (O ∩ W) \ d '' ((U ∩ U') ∪ (V ∩ V'))ᶜ with hO₁
  have hO₁o : IsOpen O₁ := (hO.inter hW).sdiff (isClosed_image_disk hKc)
  have hmem : ∀ u, d u ∈ O₁ → u ∈ (U ∩ U') ∪ (V ∩ V') := by
    intro u hu
    by_contra h
    exact hu.2 ⟨u, h, rfl⟩
  refine ⟨O₁, (U ∩ U') ∩ d ⁻¹' O₁, (V ∩ V') ∩ d ⁻¹' O₁, hO₁o,
    (hU.inter hU').inter (hO₁o.preimage d.continuous),
    (hV.inter hV').inter (hO₁o.preimage d.continuous), sdiff_subset, inter_subset_left,
    inter_subset_left, ?_, ?_, ?_, ?_⟩
  · ext u
    constructor
    · intro hu
      rcases hmem u hu with h | h
      · exact Or.inl ⟨h, hu⟩
      · exact Or.inr ⟨h, hu⟩
    · rintro (h | h)
      · exact h.2
      · exact h.2
  · intro y hy
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu.1.1, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rcases hmem u hy with h | h
      · exact ⟨u, ⟨h, hy⟩, rfl⟩
      · exact absurd h.1 (disjoint_left.mp hdis hu)
  · intro y hy
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu.1.1, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rcases hmem u hy with h | h
      · exact absurd h.1 (disjoint_right.mp hdis hu)
      · exact ⟨u, ⟨h, hy⟩, rfl⟩
  · intro y hy hall
    refine ⟨hy, ?_⟩
    rintro ⟨u, hu, rfl⟩
    exact hu (hall u rfl)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_crossing_data, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:208-238, lib 73afa41051ce.
omit [T2Space Y] in
/-- The normal crossing chart at the pair `(α t₀, β t₀)`, with the interior and the boundary
cases written uniformly (the sheets are cut down to `Re ≤ 0` exactly at the ends). -/
private theorem exists_crossing_data (hn : NormalCrossings q ρ d) (ad : ArcData d)
    (t₀ : unitInterval) :
    ∃ (U V : Set Disk) (O : Set Y) (φ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen U ∧ IsOpen V ∧ ad.α t₀ ∈ U ∧ ad.β t₀ ∈ V ∧ Disjoint U V ∧
      InjOn d U ∧ InjOn d V ∧ d ⁻¹' O = U ∪ V ∧
      IsOpen O ∧ ad.γ t₀ ∈ O ∧ InjOn q O ∧ q '' O = φ.source ∧
      φ (q (ad.γ t₀)) = (0, 0) ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ O,
        (x ∈ d '' U ↔ (φ (q x)).2 = 0 ∧ ((t₀ = 0 ∨ t₀ = 1) → (φ (q x)).1.re ≤ 0)) ∧
        (x ∈ d '' V ↔ (φ (q x)).1.im = 0 ∧ ((t₀ = 0 ∨ t₀ = 1) → (φ (q x)).1.re ≤ 0))) ∧
      ((t₀ = 0 ∨ t₀ = 1) → ∀ x ∈ O, ρ (q x) = 0 ↔ (φ (q x)).1.re = 0) := by
  obtain ⟨U, V, O, φ, hU, hV, hzU, hwV, hdis, hiU, hiV, hpre, hO, hzO, hiq, hsrc, h0, hφ, hφs,
    hint, hbd⟩ := hn (ad.α t₀) (ad.β t₀) (ad.α_ne_β t₀ t₀) (ad.d_αβ t₀)
  refine ⟨U, V, O, φ, hU, hV, hzU, hwV, hdis, hiU, hiV, hpre, hO, hzO, hiq, hsrc, h0, hφ, hφs,
    ?_, ?_⟩
  · by_cases hb : t₀ = 0 ∨ t₀ = 1
    · have h1 := hbd ((ad.norm_α_eq_one_iff t₀).mpr hb)
      intro x hx
      exact ⟨(h1 x hx).1.trans (and_congr Iff.rfl (imp_iff_right hb).symm),
        (h1 x hx).2.1.trans (and_congr Iff.rfl (imp_iff_right hb).symm)⟩
    · have h1 : ‖(ad.α t₀ : ℂ)‖ < 1 :=
        lt_of_le_of_ne (mem_closedBall_zero_iff.mp (ad.α t₀).2)
          (fun h => hb ((ad.norm_α_eq_one_iff t₀).mp h))
      intro x hx
      exact ⟨(hint h1 x hx).1.trans (and_iff_left fun h => absurd h hb).symm,
        (hint h1 x hx).2.trans (and_iff_left fun h => absurd h hb).symm⟩
  · intro hb x hx
    exact ((hbd ((ad.norm_α_eq_one_iff t₀).mpr hb)) x hx).2.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.crossing_zero_α, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:241-268, lib 73afa41051ce.
omit [T2Space Y] in
/-- On the `α`-patch (inside `Gα`), the `β`-sheet equation `Im φ = 0` cuts out the arc `α`. -/
private theorem crossing_zero_α {ad : ArcData d} {Gα Gβ : Set Disk} (hG : ArcNbhds ad Gα Gβ)
    {U₀ V₀ : Set Disk} {O₀ : Set Y} {φ : OpenPartialHomeomorph E (ℂ × ℝ)} {P : Prop}
    (hpre : d ⁻¹' O₀ = U₀ ∪ V₀) (hdis : Disjoint U₀ V₀) (hiU : InjOn d U₀)
    (hsh : ∀ x ∈ O₀, (x ∈ d '' U₀ ↔ (φ (q x)).2 = 0 ∧ (P → (φ (q x)).1.re ≤ 0)) ∧
        (x ∈ d '' V₀ ↔ (φ (q x)).1.im = 0 ∧ (P → (φ (q x)).1.re ≤ 0)))
    {z : Disk} (hzU : z ∈ U₀) (hzG : z ∈ Gα) :
    (φ (q (d z))).1.im = 0 ↔ (ad.eα.symm z : ℂ).im = 0 := by
  have hzO : d z ∈ O₀ := by
    have : z ∈ d ⁻¹' O₀ := by rw [hpre]; exact Or.inl hzU
    exact this
  rw [← ad.mem_range_α_iff]
  constructor
  · intro him
    have hside := ((hsh _ hzO).1.mp ⟨z, hzU, rfl⟩).2
    obtain ⟨w, hwV, hwz⟩ := (hsh _ hzO).2.mpr ⟨him, hside⟩
    have hne : z ≠ w := fun h => disjoint_left.mp hdis hzU (h ▸ hwV)
    obtain ⟨t, rfl, -⟩ := hG.collide_α z hzG w hne hwz.symm
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    have hβ : ad.β t ∈ d ⁻¹' O₀ := by
      show d (ad.β t) ∈ O₀
      rw [← ad.d_αβ t]
      exact hzO
    rw [hpre] at hβ
    rcases hβ with hβ | hβ
    · exact absurd (hiU hzU hβ (ad.d_αβ t)) (ad.α_ne_β t t)
    · exact ((hsh _ hzO).2.mp ⟨ad.β t, hβ, (ad.d_αβ t).symm⟩).1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.crossing_zero_β, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:271-298, lib 73afa41051ce.
omit [T2Space Y] in
/-- On the `β`-patch (inside `Gβ`), the `α`-sheet equation `(φ ·).2 = 0` cuts out the arc `β`. -/
private theorem crossing_zero_β {ad : ArcData d} {Gα Gβ : Set Disk} (hG : ArcNbhds ad Gα Gβ)
    {U₀ V₀ : Set Disk} {O₀ : Set Y} {φ : OpenPartialHomeomorph E (ℂ × ℝ)} {P : Prop}
    (hpre : d ⁻¹' O₀ = U₀ ∪ V₀) (hdis : Disjoint U₀ V₀) (hiV : InjOn d V₀)
    (hsh : ∀ x ∈ O₀, (x ∈ d '' U₀ ↔ (φ (q x)).2 = 0 ∧ (P → (φ (q x)).1.re ≤ 0)) ∧
        (x ∈ d '' V₀ ↔ (φ (q x)).1.im = 0 ∧ (P → (φ (q x)).1.re ≤ 0)))
    {z : Disk} (hzV : z ∈ V₀) (hzG : z ∈ Gβ) :
    (φ (q (d z))).2 = 0 ↔ (ad.eβ.symm z : ℂ).im = 0 := by
  have hzO : d z ∈ O₀ := by
    have : z ∈ d ⁻¹' O₀ := by rw [hpre]; exact Or.inr hzV
    exact this
  rw [← ad.mem_range_β_iff]
  constructor
  · intro h2
    have hside := ((hsh _ hzO).2.mp ⟨z, hzV, rfl⟩).2
    obtain ⟨w, hwU, hwz⟩ := (hsh _ hzO).1.mpr ⟨h2, hside⟩
    have hne : z ≠ w := fun h => disjoint_left.mp hdis hwU (h ▸ hzV)
    obtain ⟨t, rfl, -⟩ := hG.collide_β z hzG w hne hwz.symm
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    have hα : ad.α t ∈ d ⁻¹' O₀ := by
      show d (ad.α t) ∈ O₀
      rw [ad.d_αβ t]
      exact hzO
    rw [hpre] at hα
    rcases hα with hα | hα
    · exact ((hsh _ hzO).1.mp ⟨ad.α t, hα, ad.d_αβ t⟩).1
    · exact absurd (hiV hα hzV (ad.d_αβ t)) (ad.α_ne_β t t)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.arc_mem_patches, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:301-312, lib 73afa41051ce.
omit [T2Space Y] in
/-- The two points of the arc over the chart lie in the two parameter patches. -/
private theorem arc_mem_patches {ad : ArcData d} {Gα Gβ : Set Disk} (hG : ArcNbhds ad Gα Gβ)
    {O : Set Y} {U V : Set Disk} (hpre : d ⁻¹' O = U ∪ V) (hUG : U ⊆ Gα) (hVG : V ⊆ Gβ)
    {s : unitInterval} (hs : ad.γ s ∈ O) : ad.α s ∈ U ∧ ad.β s ∈ V := by
  have h1 : ad.α s ∈ d ⁻¹' O := hs
  have h2 : ad.β s ∈ d ⁻¹' O := by
    show d (ad.β s) ∈ O
    rw [← ad.γ_eq_β]
    exact hs
  rw [hpre] at h1 h2
  exact ⟨h1.resolve_right (fun h => hG.α_not_mem_β s (hVG h)),
    h2.resolve_left (fun h => hG.β_not_mem_α s (hUG h))⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.eventually_exists_chart_preimage, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:315-342, lib 73afa41051ce.
omit [T2Space Y] in
/-- Points of a `q`-injective patch `O₁` with prescribed chart values near `φ (q y₀)`. -/
private theorem eventually_exists_chart_preimage (hq : IsLocalHomeomorph q) {O₀ O₁ : Set Y}
    {φ : OpenPartialHomeomorph E (ℂ × ℝ)} (hsrc : q '' O₀ = φ.source) (hO₁ : IsOpen O₁)
    (hsub : O₁ ⊆ O₀) (hi₁ : InjOn q O₁) {y₀ : Y} (hy₀ : y₀ ∈ O₁) {W : Set Y}
    (hW : W ∈ 𝓝 y₀) :
    ∀ᶠ p in 𝓝 (φ (q y₀)), ∃ y ∈ W ∩ O₁, φ (q y) = p := by
  have : Nonempty Y := ⟨y₀⟩
  have hs : q y₀ ∈ φ.source := hsrc ▸ mem_image_of_mem q (hsub hy₀)
  have ht : φ (q y₀) ∈ φ.target := φ.map_source hs
  have hinv : φ.symm (φ (q y₀)) = q y₀ := φ.left_inv hs
  have hψt : q y₀ ∈ (qChart hq hO₁ hi₁).target := mem_image_of_mem q hy₀
  have hc : ContinuousAt (fun p => (qChart hq hO₁ hi₁).symm (φ.symm p)) (φ (q y₀)) := by
    refine ContinuousAt.comp (g := (qChart hq hO₁ hi₁).symm) ?_ (φ.continuousAt_symm ht)
    rw [hinv]
    exact (qChart hq hO₁ hi₁).continuousAt_symm hψt
  have hval : (qChart hq hO₁ hi₁).symm (φ.symm (φ (q y₀))) = y₀ := by
    rw [hinv]
    exact qChart_symm_q hq hO₁ hi₁ hy₀
  have h1 : ∀ᶠ p in 𝓝 (φ (q y₀)), (qChart hq hO₁ hi₁).symm (φ.symm p) ∈ W :=
    hc.preimage_mem_nhds (by rw [hval]; exact hW)
  have h2 : ∀ᶠ p in 𝓝 (φ (q y₀)), p ∈ φ.target := φ.open_target.mem_nhds ht
  have h3 : ∀ᶠ p in 𝓝 (φ (q y₀)), φ.symm p ∈ q '' O₁ :=
    (φ.continuousAt_symm ht).preimage_mem_nhds
      (by rw [hinv]; exact (hq.isOpenMap O₁ hO₁).mem_nhds (mem_image_of_mem q hy₀))
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  refine ⟨(qChart hq hO₁ hi₁).symm (φ.symm p), ⟨hp1, qChart_symm_mem hq hO₁ hi₁ hp3⟩, ?_⟩
  rw [q_qChart_symm hq hO₁ hi₁ hp3]
  exact φ.right_inv hp2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.both_signs_near, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:345-372, lib 73afa41051ce.
omit [T2Space Y] in
/-- A function on `Y` takes both signs near `y₀` on a set `S` containing the points whose
chart values run along a curve `c` through `0` (with the function equal to the curve
parameter there). -/
private theorem both_signs_near (hq : IsLocalHomeomorph q) {O₀ O₁ : Set Y}
    {φ : OpenPartialHomeomorph E (ℂ × ℝ)} (hsrc : q '' O₀ = φ.source) (hO₁ : IsOpen O₁)
    (hsub : O₁ ⊆ O₀) (hi₁ : InjOn q O₁) {y₀ : Y} (hy₀ : y₀ ∈ O₁) (h0 : φ (q y₀) = (0, 0))
    (S : Set Y) (f : Y → ℝ) (c : ℝ → ℂ × ℝ) (hc : Continuous c) (hc0 : c 0 = (0, 0))
    (hS : ∀ y ∈ O₁, ∀ ε : ℝ, φ (q y) = c ε → y ∈ S ∧ f y = ε) :
    ∀ W ∈ 𝓝 y₀, (∃ y ∈ W ∩ S, 0 < f y) ∧ (∃ y ∈ W ∩ S, f y < 0) := by
  intro W hW
  have h := eventually_exists_chart_preimage hq hsrc hO₁ hsub hi₁ hy₀ hW
  rw [h0] at h
  have h' : ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ y ∈ W ∩ O₁, φ (q y) = c ε := by
    have ht : Tendsto c (𝓝 0) (𝓝 (0, 0)) := by
      rw [← hc0]
      exact hc.tendsto 0
    exact ht.eventually h
  constructor
  · obtain ⟨ε, ⟨y, ⟨hyW, hyO⟩, hy⟩, hε⟩ :=
      ((h'.filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
    obtain ⟨hyS, hfy⟩ := hS y hyO ε hy
    exact ⟨y, ⟨hyW, hyS⟩, by rw [hfy]; exact hε⟩
  · obtain ⟨ε, ⟨y, ⟨hyW, hyO⟩, hy⟩, hε⟩ :=
      ((h'.filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := Iio (0 : ℝ)) (a := 0))).exists
    obtain ⟨hyS, hfy⟩ := hS y hyO ε hy
    exact ⟨y, ⟨hyW, hyS⟩, by rw [hfy]; exact hε⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuousAt_chart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:375-379, lib 73afa41051ce.
omit [T2Space Y] in
/-- Continuity of the chart coordinates on the ambient patch. -/
private theorem continuousAt_chart (hq : Continuous q) {O₀ : Set Y}
    {φ : OpenPartialHomeomorph E (ℂ × ℝ)} (hsrc : q '' O₀ = φ.source) {y : Y} (hy : y ∈ O₀) :
    ContinuousAt (fun y => φ (q y)) y :=
  (φ.continuousAt (hsrc ▸ mem_image_of_mem q hy)).comp hq.continuousAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_sign_α, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:381-422, lib 73afa41051ce.
/-- **Side normalization on the `α`-sheet.** -/
private theorem exists_sign_α (hq : IsLocalHomeomorph q) {ad : ArcData d} {Gα Gβ : Set Disk}
    (hG : ArcNbhds ad Gα Gβ) {t₀ : unitInterval} {U₀ V₀ U₁ : Set Disk} {O₀ O₁ : Set Y}
    {φ : OpenPartialHomeomorph E (ℂ × ℝ)} {P : Prop}
    (hV₀ : IsOpen V₀) (hdis : Disjoint U₀ V₀) (hiU : InjOn d U₀) (hpre : d ⁻¹' O₀ = U₀ ∪ V₀)
    (hsrc : q '' O₀ = φ.source) (h0 : φ (q (ad.γ t₀)) = (0, 0))
    (hsh : ∀ x ∈ O₀, (x ∈ d '' U₀ ↔ (φ (q x)).2 = 0 ∧ (P → (φ (q x)).1.re ≤ 0)) ∧
        (x ∈ d '' V₀ ↔ (φ (q x)).1.im = 0 ∧ (P → (φ (q x)).1.re ≤ 0)))
    (hO₁ : IsOpen O₁) (hO₁₀ : O₁ ⊆ O₀) (hi₁ : InjOn q O₁) (hγ₁ : ad.γ t₀ ∈ O₁)
    (hU₁ : IsOpen U₁) (hU₁₀ : U₁ ⊆ U₀ ∩ Gα) (hαU₁ : ad.α t₀ ∈ U₁)
    (htr : ∀ y ∈ O₁, y ∈ d '' U₁ ↔ y ∈ d '' U₀) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ N ∈ 𝓝 (ad.α t₀), ∀ z ∈ N ∩ U₁,
      (0 < σ * (φ (q (d z))).1.im ↔ (ad.eα.symm z : ℂ).im < 0) := by
  have hP₀ : ad.eα (realDiameter t₀) ∈ U₁ := by rw [ad.eα_diam]; exact hαU₁
  have hemb : IsEmbedding (U₁.domRestrict d) :=
    (isEmbedding_of_two_sheet_partition d d.continuous.isClosedMap hV₀ hdis hpre hiU).comp
      (IsEmbedding.inclusion (fun z hz => (hU₁₀ hz).1))
  have hf : ContinuousOn (fun z => (fun y => (φ (q y)).1.im) (d z)) U₁ := by
    intro z hz
    have hzO : d z ∈ O₀ := by
      have : z ∈ d ⁻¹' O₀ := by rw [hpre]; exact Or.inl (hU₁₀ hz).1
      exact this
    exact (Complex.continuous_im.continuousAt.comp (continuous_fst.continuousAt.comp
      ((continuousAt_chart hq.continuous hsrc hzO).comp
        d.continuous.continuousAt))).continuousWithinAt
  have hzero : ∀ z ∈ U₁, (fun y => (φ (q y)).1.im) (d z) = 0 ↔ (ad.eα.symm z : ℂ).im = 0 :=
    fun z hz => crossing_zero_α hG hpre hdis hiU hsh (hU₁₀ hz).1 (hU₁₀ hz).2
  have hboth : ∀ W ∈ 𝓝 (d (ad.eα (realDiameter t₀))),
      (∃ y ∈ W ∩ d '' U₁, 0 < (fun y => (φ (q y)).1.im) y) ∧
      (∃ y ∈ W ∩ d '' U₁, (fun y => (φ (q y)).1.im) y < 0) := by
    rw [ad.eα_diam]
    refine both_signs_near hq hsrc hO₁ hO₁₀ hi₁ hγ₁ h0 (d '' U₁) (fun y => (φ (q y)).1.im)
      (fun ε => ((ε : ℂ) * Complex.I, (0 : ℝ))) (by fun_prop) (by simp) ?_
    intro y hy ε hyε
    refine ⟨(htr y hy).mpr ((hsh y (hO₁₀ hy)).1.mpr ⟨by rw [hyε], fun _ => ?_⟩), ?_⟩
    · rw [hyε]
      simp
    · simp only [hyε]
      simp
  obtain ⟨σ, hσ, N, hN, h⟩ := exists_side_normalization hU₁ hP₀ hemb hf hzero hboth
  rw [ad.eα_diam] at hN
  exact ⟨σ, hσ, N, hN, h⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_sign_β, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:424-467, lib 73afa41051ce.
/-- **Side normalization on the `β`-sheet.** -/
private theorem exists_sign_β (hq : IsLocalHomeomorph q) {ad : ArcData d} {Gα Gβ : Set Disk}
    (hG : ArcNbhds ad Gα Gβ) {t₀ : unitInterval} {U₀ V₀ V₁ : Set Disk} {O₀ O₁ : Set Y}
    {φ : OpenPartialHomeomorph E (ℂ × ℝ)} {P : Prop}
    (hU₀ : IsOpen U₀) (hdis : Disjoint U₀ V₀) (hiV : InjOn d V₀) (hpre : d ⁻¹' O₀ = U₀ ∪ V₀)
    (hsrc : q '' O₀ = φ.source) (h0 : φ (q (ad.γ t₀)) = (0, 0))
    (hsh : ∀ x ∈ O₀, (x ∈ d '' U₀ ↔ (φ (q x)).2 = 0 ∧ (P → (φ (q x)).1.re ≤ 0)) ∧
        (x ∈ d '' V₀ ↔ (φ (q x)).1.im = 0 ∧ (P → (φ (q x)).1.re ≤ 0)))
    (hO₁ : IsOpen O₁) (hO₁₀ : O₁ ⊆ O₀) (hi₁ : InjOn q O₁) (hγ₁ : ad.γ t₀ ∈ O₁)
    (hV₁ : IsOpen V₁) (hV₁₀ : V₁ ⊆ V₀ ∩ Gβ) (hβV₁ : ad.β t₀ ∈ V₁)
    (htr : ∀ y ∈ O₁, y ∈ d '' V₁ ↔ y ∈ d '' V₀) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ N ∈ 𝓝 (ad.β t₀), ∀ z ∈ N ∩ V₁,
      (0 < σ * (φ (q (d z))).2 ↔ (ad.eβ.symm z : ℂ).im < 0) := by
  have hP₀ : ad.eβ (realDiameter t₀) ∈ V₁ := by rw [ad.eβ_diam]; exact hβV₁
  have hpre' : d ⁻¹' O₀ = V₀ ∪ U₀ := by rw [hpre, union_comm]
  have hemb : IsEmbedding (V₁.domRestrict d) :=
    (isEmbedding_of_two_sheet_partition d d.continuous.isClosedMap hU₀ hdis.symm hpre'
      hiV).comp (IsEmbedding.inclusion (fun z hz => (hV₁₀ hz).1))
  have hf : ContinuousOn (fun z => (fun y => (φ (q y)).2) (d z)) V₁ := by
    intro z hz
    have hzO : d z ∈ O₀ := by
      have : z ∈ d ⁻¹' O₀ := by rw [hpre]; exact Or.inr (hV₁₀ hz).1
      exact this
    exact (continuous_snd.continuousAt.comp
      ((continuousAt_chart hq.continuous hsrc hzO).comp
        d.continuous.continuousAt)).continuousWithinAt
  have hzero : ∀ z ∈ V₁, (fun y => (φ (q y)).2) (d z) = 0 ↔ (ad.eβ.symm z : ℂ).im = 0 :=
    fun z hz => crossing_zero_β hG hpre hdis hiV hsh (hV₁₀ hz).1 (hV₁₀ hz).2
  have hboth : ∀ W ∈ 𝓝 (d (ad.eβ (realDiameter t₀))),
      (∃ y ∈ W ∩ d '' V₁, 0 < (fun y => (φ (q y)).2) y) ∧
      (∃ y ∈ W ∩ d '' V₁, (fun y => (φ (q y)).2) y < 0) := by
    rw [ad.eβ_diam, ← ad.γ_eq_β]
    refine both_signs_near hq hsrc hO₁ hO₁₀ hi₁ hγ₁ h0 (d '' V₁) (fun y => (φ (q y)).2)
      (fun ε => ((0 : ℂ), ε)) (by fun_prop) rfl ?_
    intro y hy ε hyε
    refine ⟨(htr y hy).mpr ((hsh y (hO₁₀ hy)).2.mpr ⟨?_, fun _ => ?_⟩), ?_⟩
    · rw [hyε]
      simp
    · rw [hyε]
      simp
    · simp only [hyε]
  obtain ⟨σ, hσ, N, hN, h⟩ := exists_side_normalization hV₁ hP₀ hemb hf hzero hboth
  rw [ad.eβ_diam] at hN
  exact ⟨σ, hσ, N, hN, h⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.strictMonoOn_or_strictAntiOn_of_injOn, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:469-505, lib 73afa41051ce.
/-- A continuous injective function on an order-connected set of parameters is strictly
monotone or strictly antitone there. -/
private theorem strictMonoOn_or_strictAntiOn_of_injOn {f : unitInterval → ℝ}
    {I : Set unitInterval} (hI : I.OrdConnected) (hc : ContinuousOn f I) (hi : InjOn f I) :
    StrictMonoOn f I ∨ StrictAntiOn f I := by
  by_cases h : ∃ a ∈ I, ∃ b ∈ I, a < b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    have big : ∀ x ∈ I, ∀ y ∈ I, StrictMonoOn f (Icc (min a x) (max b y)) ∨
        StrictAntiOn f (Icc (min a x) (max b y)) := by
      intro x hx y hy
      have hsub : Icc (min a x) (max b y) ⊆ I := hI.out (show min a x ∈ I from min_rec' (fun z => z ∈ I) ha hx) (show max b y ∈ I from max_rec' (fun z => z ∈ I) hb hy)
      exact ContinuousOn.strictMonoOn_of_injOn_Icc'
        ((min_le_left a x).trans (hab.le.trans (le_max_left b y))) (hc.mono hsub)
        (hi.mono hsub)
    have hA : ∀ x y, a ∈ Icc (min a x) (max b y) :=
      fun x y => ⟨min_le_left a x, hab.le.trans (le_max_left b y)⟩
    have hB : ∀ x y, b ∈ Icc (min a x) (max b y) :=
      fun x y => ⟨(min_le_left a x).trans hab.le, le_max_left b y⟩
    have hX : ∀ x y, x ≤ y → x ∈ Icc (min a x) (max b y) :=
      fun x y hxy => ⟨min_le_right a x, hxy.trans (le_max_right b y)⟩
    have hY : ∀ x y, x ≤ y → y ∈ Icc (min a x) (max b y) :=
      fun x y hxy => ⟨(min_le_right a x).trans hxy, le_max_right b y⟩
    have hne : f a ≠ f b := fun h => hab.ne (hi ha hb h)
    rcases lt_or_gt_of_ne hne with hfab | hfab
    · left
      intro x hx y hy hxy
      rcases big x hx y hy with h1 | h1
      · exact h1 (hX x y hxy.le) (hY x y hxy.le) hxy
      · exact absurd (h1 (hA x y) (hB x y) hab) (not_lt.mpr hfab.le)
    · right
      intro x hx y hy hxy
      rcases big x hx y hy with h1 | h1
      · exact absurd (h1 (hA x y) (hB x y) hab) (not_lt.mpr hfab.le)
      · exact h1 (hX x y hxy.le) (hY x y hxy.le) hxy
  · left
    intro x hx y hy hxy
    exact absurd ⟨x, hx, y, hy, hxy⟩ h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ordConnected_ball_unitInterval, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:507-514, lib 73afa41051ce.
/-- Balls of parameters are intervals. -/
private theorem ordConnected_ball_unitInterval (t₀ : unitInterval) (ε : ℝ) :
    (Metric.ball t₀ ε).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hx hy ⊢
  have h1 : (x : ℝ) ≤ z := hz.1
  have h2 : (z : ℝ) ≤ y := hz.2
  constructor <;> linarith [hx.1, hy.2]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_kind_sign, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:516-598, lib 73afa41051ce.
/-- The kind of the chart and the sign of the coordinate `a` along the arc: a start chart
(`a = -Re φ`) at `t₀ = 0`, a finish chart (`a = Re φ`) at `t₀ = 1`, an interior chart with
`a = ± Re φ` increasing along the arc otherwise. -/
private theorem exists_kind_sign {t₀ : unitInterval} {g : unitInterval → ℝ} {J : Set unitInterval}
    (ht₀ : t₀ ∈ J) (hd : StrictMonoOn g J ∨ StrictAntiOn g J)
    (hg0 : g t₀ = 0) (hgle : (t₀ = 0 ∨ t₀ = 1) → ∀ s ∈ J, g s ≤ 0) :
    ∃ (kind : ChartKind) (σa : ℝ), σa * σa = 1 ∧
      (∀ r : ℝ, ((t₀ = 0 ∨ t₀ = 1) → r ≤ 0) ↔ kind.side 0 (σa * r)) ∧
      (∀ r : ℝ, kind.edge 0 (σa * r) ↔ ((t₀ = 0 ∨ t₀ = 1) ∧ r = 0)) ∧
      StrictMonoOn (fun s => σa * g s) J := by
  by_cases h0 : t₀ = 0
  · subst h0
    refine ⟨.start, -1, by norm_num, fun r => ?_, fun r => ?_, ?_⟩
    · show _ ↔ (0 : ℝ) ≤ -1 * r
      constructor
      · intro h
        have := h (Or.inl rfl)
        linarith
      · intro h _
        linarith
    · show (-1 * r = 0) ↔ _
      constructor
      · intro h
        exact ⟨Or.inl rfl, by linarith⟩
      · rintro ⟨-, h⟩
        rw [h]
        ring
    · rcases hd with hm | ha
      · intro s hs t ht hst
        exfalso
        have h0t : (0 : unitInterval) < t := lt_of_le_of_lt unitInterval.nonneg' hst
        have h1 := hm ht₀ ht h0t
        have h2 := hgle (Or.inl rfl) t ht
        linarith
      · intro s hs t ht hst
        have := ha hs ht hst
        show -1 * g s < -1 * g t
        linarith
  · by_cases h1 : t₀ = 1
    · subst h1
      refine ⟨.finish, 1, by norm_num, fun r => ?_, fun r => ?_, ?_⟩
      · show _ ↔ 1 * r ≤ (0 : ℝ)
        constructor
        · intro h
          have := h (Or.inr rfl)
          linarith
        · intro h _
          linarith
      · show (1 * r = 0) ↔ _
        constructor
        · intro h
          exact ⟨Or.inr rfl, by linarith⟩
        · rintro ⟨-, h⟩
          rw [h]
          ring
      · rcases hd with hm | ha
        · intro s hs t ht hst
          have := hm hs ht hst
          show 1 * g s < 1 * g t
          linarith
        · intro s hs t ht hst
          exfalso
          have hs1 : s < 1 := lt_of_lt_of_le hst unitInterval.le_one'
          have h1 := ha hs ht₀ hs1
          have h2 := hgle (Or.inr rfl) s hs
          linarith
    · have hP : ¬ (t₀ = 0 ∨ t₀ = 1) := fun h => h.elim h0 h1
      have hside : ∀ σ r : ℝ, ((t₀ = 0 ∨ t₀ = 1) → r ≤ 0) ↔ ChartKind.interior.side 0 (σ * r) :=
        fun σ r => ⟨fun _ => trivial, fun _ h => absurd h hP⟩
      have hedge : ∀ σ r : ℝ,
          ChartKind.interior.edge 0 (σ * r) ↔ ((t₀ = 0 ∨ t₀ = 1) ∧ r = 0) :=
        fun σ r => ⟨fun h => h.elim, fun h => absurd h.1 hP⟩
      rcases hd with hm | ha
      · refine ⟨.interior, 1, by norm_num, hside 1, hedge 1, ?_⟩
        intro s hs t ht hst
        have := hm hs ht hst
        show 1 * g s < 1 * g t
        linarith
      · refine ⟨.interior, -1, by norm_num, hside (-1), hedge (-1), ?_⟩
        intro s hs t ht hst
        have := ha hs ht hst
        show -1 * g s < -1 * g t
        linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.sign_flip, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:600-613, lib 73afa41051ce.
/-- Turning the sign normalization `0 < u ↔ m < 0` around. -/
private theorem sign_flip {u m : ℝ} (h1 : 0 < u ↔ m < 0) (h0 : u = 0 ↔ m = 0) : 0 < -u ↔ 0 < m := by
  rw [neg_pos]
  constructor
  · intro hu
    rcases lt_trichotomy m 0 with hm | hm | hm
    · exact absurd (h1.mpr hm) (not_lt.mpr hu.le)
    · exact absurd (h0.mpr hm) hu.ne
    · exact hm
  · intro hm
    rcases lt_trichotomy u 0 with hu | hu | hu
    · exact hu
    · exact absurd (h0.mp hu) hm.ne'
    · exact absurd (h1.mp hu) (not_lt.mpr hm.le)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_tubeChart_of_patches, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:615-721, lib 73afa41051ce.
/-- A tube chart from normalized patches: the sign of `a` is chosen along a parameter interval
around `t₀`, and the chart is cut down over that interval (and off the level, for an interior
point). -/
private theorem exists_tubeChart_of_patches (hq : IsLocalHomeomorph q) (hρ : Continuous ρ)
    (hd : GoodImmersion q ρ d) {ad : ArcData d} {Gα Gβ : Set Disk} (hG : ArcNbhds ad Gα Gβ)
    {t₀ : unitInterval} {φ : OpenPartialHomeomorph E (ℂ × ℝ)} {O₀ O : Set Y}
    {U₀ V₀ U V : Set Disk} {σb σc : ℝ} (hb : σb * σb = 1) (hc : σc * σc = 1)
    (hsrc : q '' O₀ = φ.source) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφs : ContDiffOn ℝ ∞ φ.symm φ.target) (hiq : InjOn q O₀)
    (h0 : φ (q (ad.γ t₀)) = (0, 0))
    (hsh : ∀ x ∈ O₀,
      (x ∈ d '' U₀ ↔ (φ (q x)).2 = 0 ∧ ((t₀ = 0 ∨ t₀ = 1) → (φ (q x)).1.re ≤ 0)) ∧
      (x ∈ d '' V₀ ↔ (φ (q x)).1.im = 0 ∧ ((t₀ = 0 ∨ t₀ = 1) → (φ (q x)).1.re ≤ 0)))
    (hlev : (t₀ = 0 ∨ t₀ = 1) → ∀ x ∈ O₀, ρ (q x) = 0 ↔ (φ (q x)).1.re = 0)
    (hO : IsOpen O) (hOO : O ⊆ O₀) (hU : IsOpen U) (hV : IsOpen V) (hUU : U ⊆ U₀)
    (hVV : V ⊆ V₀) (hUG : U ⊆ Gα) (hVG : V ⊆ Gβ) (hdis : Disjoint U V)
    (hpre : d ⁻¹' O = U ∪ V)
    (htrα : ∀ y ∈ O, y ∈ d '' U ↔ y ∈ d '' U₀) (htrβ : ∀ y ∈ O, y ∈ d '' V ↔ y ∈ d '' V₀)
    (hsα : ∀ z ∈ U, (0 < σb * (φ (q (d z))).1.im ↔ (ad.eα.symm z : ℂ).im < 0) ∧
      ((φ (q (d z))).1.im = 0 ↔ (ad.eα.symm z : ℂ).im = 0))
    (hsβ : ∀ z ∈ V, (0 < σc * (φ (q (d z))).2 ↔ 0 < (ad.eβ.symm z : ℂ).im) ∧
      ((φ (q (d z))).2 = 0 ↔ (ad.eβ.symm z : ℂ).im = 0))
    (hγ : ad.γ t₀ ∈ O) :
    ∃ C : TubeChart q ρ d ad Gα Gβ, ad.γ t₀ ∈ C.O := by
  -- the arc over the chart lies on the `a`-axis
  have harc : ∀ s, ad.γ s ∈ O → (φ (q (ad.γ s))).2 = 0 ∧ (φ (q (ad.γ s))).1.im = 0 ∧
      ((t₀ = 0 ∨ t₀ = 1) → (φ (q (ad.γ s))).1.re ≤ 0) := by
    intro s hs
    obtain ⟨hαU, hβV⟩ := arc_mem_patches hG hpre hUG hVG hs
    have h1 := (hsh _ (hOO hs)).1.mp ⟨ad.α s, hUU hαU, rfl⟩
    have h2 := (hsh _ (hOO hs)).2.mp ⟨ad.β s, hVV hβV, (ad.γ_eq_β s).symm⟩
    exact ⟨h1.1, h2.1, h1.2⟩
  -- a parameter interval around `t₀` over the chart, on which `Re φ` is monotone
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hO.preimage ad.continuous_γ) t₀ hγ
  set J : Set unitInterval := Metric.ball t₀ ε with hJ
  set g : unitInterval → ℝ := fun s => (φ (q (ad.γ s))).1.re with hg
  have hgc : ContinuousOn g J := by
    intro s hs
    exact (Complex.continuous_re.continuousAt.comp (continuous_fst.continuousAt.comp
      ((continuousAt_chart hq.continuous hsrc (hOO (hball hs))).comp
        ad.continuous_γ.continuousAt))).continuousWithinAt
  have hgi : InjOn g J := by
    intro s hs t ht hst
    have hsO : ad.γ s ∈ O := hball hs
    have htO : ad.γ t ∈ O := hball ht
    obtain ⟨hs2, hs1, -⟩ := harc s hsO
    obtain ⟨ht2, ht1, -⟩ := harc t htO
    have hφeq : φ (q (ad.γ s)) = φ (q (ad.γ t)) :=
      Prod.ext (Complex.ext hst (hs1.trans ht1.symm)) (hs2.trans ht2.symm)
    have hqeq : q (ad.γ s) = q (ad.γ t) :=
      φ.injOn (hsrc ▸ mem_image_of_mem q (hOO hsO)) (hsrc ▸ mem_image_of_mem q (hOO htO)) hφeq
    exact ad.γ_injective (hiq (hOO hsO) (hOO htO) hqeq)
  have hdg := strictMonoOn_or_strictAntiOn_of_injOn (ordConnected_ball_unitInterval t₀ ε) hgc hgi
  have hg0 : g t₀ = 0 := by
    show (φ (q (ad.γ t₀))).1.re = 0
    rw [h0]
    simp
  have hgle : (t₀ = 0 ∨ t₀ = 1) → ∀ s ∈ J, g s ≤ 0 := fun hP s hs => (harc s (hball hs)).2.2 hP
  obtain ⟨kind, σa, ha, hside, hedge, hmono⟩ :=
    exists_kind_sign (Metric.mem_ball_self hε) hdg hg0 hgle
  -- final shrinking: over the parameter interval, and off the level for an interior point
  set W : Set Y := (ad.γ '' Jᶜ)ᶜ ∩ {y | (t₀ = 0 ∨ t₀ = 1) ∨ ρ (q y) ≠ 0} with hW
  have hWo : IsOpen W := by
    refine IsOpen.inter ?_ ?_
    · exact ((Metric.isOpen_ball.isClosed_compl.isCompact).image
        ad.continuous_γ).isClosed.isOpen_compl
    · exact isOpen_const.union (isOpen_ne_fun (hρ.comp hq.continuous) continuous_const)
  obtain ⟨O₃, U₃, V₃, hO₃, hU₃, hV₃, hO₃s, hU₃s, hV₃s, hpre₃, htr₃α, htr₃β, hmem₃⟩ :=
    exists_tube_shrink (d := d) hO hU hV hdis hWo isOpen_univ isOpen_univ
  have hγ₃ : ad.γ t₀ ∈ O₃ := by
    refine hmem₃ _ ⟨hγ, ?_, ?_⟩ ?_
    · rintro ⟨s, hs, hst⟩
      rw [ad.γ_injective hst] at hs
      exact hs (Metric.mem_ball_self hε)
    · by_cases hP : t₀ = 0 ∨ t₀ = 1
      · exact Or.inl hP
      · exact Or.inr (fun h => hP ((level_γ_iff hd ad t₀).mp h))
    · intro u hu
      obtain ⟨hαU, hβV⟩ := arc_mem_patches hG hpre hUG hVG hγ
      rcases ad.eq_of_d_eq_γ hu with rfl | rfl
      · exact Or.inl ⟨hαU, trivial⟩
      · exact Or.inr ⟨hβV, trivial⟩
  refine exists_tubeChart_of_coords hq kind ha hb hc hsrc hφ hφs hiq hO₃
    (fun y hy => hOO (hO₃s hy).1) hU₃ hV₃ (fun z hz => hUG (hU₃s hz).1)
    (fun z hz => hVG (hV₃s hz).1) hpre₃ ?_ ?_ ?_ (fun z hz => hsα z (hU₃s hz).1)
    (fun z hz => hsβ z (hV₃s hz).1) ?_ hγ₃
  · intro y hy
    exact (htr₃α y hy).trans ((htrα y (hO₃s hy).1).trans
      ((hsh y (hOO (hO₃s hy).1)).1.trans (and_congr Iff.rfl (hside _))))
  · intro y hy
    exact (htr₃β y hy).trans ((htrβ y (hO₃s hy).1).trans
      ((hsh y (hOO (hO₃s hy).1)).2.trans (and_congr Iff.rfl (hside _))))
  · intro y hy
    rw [hedge]
    by_cases hP : t₀ = 0 ∨ t₀ = 1
    · rw [hlev hP y (hOO (hO₃s hy).1)]
      exact ⟨fun h => ⟨hP, h⟩, fun h => h.2⟩
    · have hρy : ρ (q y) ≠ 0 := ((hO₃s hy).2.2).resolve_left hP
      exact ⟨fun h => absurd h hρy, fun h => absurd h.1 hP⟩
  · intro s t hs ht hst
    have hsJ : s ∈ J := by
      by_contra h
      exact (hO₃s hs).2.1 ⟨s, h, rfl⟩
    have htJ : t ∈ J := by
      by_contra h
      exact (hO₃s ht).2.1 ⟨t, h, rfl⟩
    exact hmono hsJ htJ hst

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_tubeChart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/LocalChart.lean:723-783, lib 73afa41051ce.
/-- **Local tube charts**: every point of the double arc lies in a normalized tube chart. -/
theorem exists_tubeChart (hq : IsLocalHomeomorph q) (hρ : Continuous ρ)
    (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d) (ad : ArcData d) {Gα Gβ : Set Disk}
    (hG : ArcNbhds ad Gα Gβ) (t₀ : unitInterval) :
    ∃ C : TubeChart q ρ d ad Gα Gβ, ad.γ t₀ ∈ C.O := by
  obtain ⟨U₀, V₀, O₀, φ, hU₀, hV₀, hαU₀, hβV₀, hdis₀, hiU₀, hiV₀, hpre₀, hO₀, hγO₀, hiq₀,
    hsrc, h0, hφ, hφs, hsh, hlev⟩ := exists_crossing_data hn ad t₀
  -- first shrinking: into the separating neighbourhoods
  obtain ⟨O₁, U₁, V₁, hO₁, hU₁, hV₁, hO₁s, hU₁s, hV₁s, hpre₁, htr₁α, htr₁β, hmem₁⟩ :=
    exists_tube_shrink (d := d) hO₀ hU₀ hV₀ hdis₀ isOpen_univ hG.isOpen_α hG.isOpen_β
  have hγ₁ : ad.γ t₀ ∈ O₁ := by
    refine hmem₁ _ ⟨hγO₀, trivial⟩ ?_
    intro u hu
    rcases ad.eq_of_d_eq_γ hu with rfl | rfl
    · exact Or.inl ⟨hαU₀, hG.α_mem t₀⟩
    · exact Or.inr ⟨hβV₀, hG.β_mem t₀⟩
  have hU₁G : U₁ ⊆ Gα := fun z hz => (hU₁s hz).2
  have hV₁G : V₁ ⊆ Gβ := fun z hz => (hV₁s hz).2
  obtain ⟨hαU₁, hβV₁⟩ := arc_mem_patches hG hpre₁ hU₁G hV₁G hγ₁
  have hO₁₀ : O₁ ⊆ O₀ := fun y hy => (hO₁s hy).1
  have hi₁ : InjOn q O₁ := hiq₀.mono hO₁₀
  -- side normalizations on the two sheets
  obtain ⟨σ₁, hσ₁, Nα, hNα, hα⟩ := exists_sign_α hq hG hV₀ hdis₀ hiU₀ hpre₀ hsrc h0 hsh hO₁
    hO₁₀ hi₁ hγ₁ hU₁ hU₁s hαU₁ htr₁α
  obtain ⟨σ₂, hσ₂, Nβ, hNβ, hβ⟩ := exists_sign_β hq hG hU₀ hdis₀ hiV₀ hpre₀ hsrc h0 hsh hO₁
    hO₁₀ hi₁ hγ₁ hV₁ hV₁s hβV₁ htr₁β
  -- second shrinking: into the neighbourhoods where the signs are normalized
  have hdis₁ : Disjoint U₁ V₁ :=
    hdis₀.mono (fun z hz => (hU₁s hz).1) (fun z hz => (hV₁s hz).1)
  obtain ⟨O₂, U₂, V₂, hO₂, hU₂, hV₂, hO₂s, hU₂s, hV₂s, hpre₂, htr₂α, htr₂β, hmem₂⟩ :=
    exists_tube_shrink (d := d) hO₁ hU₁ hV₁ hdis₁ isOpen_univ isOpen_interior isOpen_interior
  have hγ₂ : ad.γ t₀ ∈ O₂ := by
    refine hmem₂ _ ⟨hγ₁, trivial⟩ ?_
    intro u hu
    rcases ad.eq_of_d_eq_γ hu with rfl | rfl
    · exact Or.inl ⟨hαU₁, mem_interior_iff_mem_nhds.mpr hNα⟩
    · exact Or.inr ⟨hβV₁, mem_interior_iff_mem_nhds.mpr hNβ⟩
  have hσ₁b : σ₁ * σ₁ = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hσ₂c : -σ₂ * -σ₂ = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have hσ₂0 : σ₂ ≠ 0 := by rcases hσ₂ with rfl | rfl <;> norm_num
  refine exists_tubeChart_of_patches hq hρ hd hG hσ₁b hσ₂c hsrc hφ hφs hiq₀ h0 hsh hlev hO₂
    (fun y hy => hO₁₀ (hO₂s hy).1) hU₂ hV₂
    (fun z hz => (hU₁s (hU₂s hz).1).1) (fun z hz => (hV₁s (hV₂s hz).1).1)
    (fun z hz => hU₁G (hU₂s hz).1) (fun z hz => hV₁G (hV₂s hz).1)
    (hdis₁.mono (fun z hz => (hU₂s hz).1) (fun z hz => (hV₂s hz).1)) hpre₂
    (fun y hy => (htr₂α y hy).trans (htr₁α y (hO₂s hy).1))
    (fun y hy => (htr₂β y hy).trans (htr₁β y (hO₂s hy).1)) ?_ ?_ hγ₂
  · intro z hz
    have hzU₁ := (hU₂s hz).1
    have hzN : z ∈ Nα := interior_subset (hU₂s hz).2
    exact ⟨hα z ⟨hzN, hzU₁⟩,
      crossing_zero_α hG hpre₀ hdis₀ hiU₀ hsh (hU₁s hzU₁).1 (hU₁s hzU₁).2⟩
  · intro z hz
    have hzV₁ := (hV₂s hz).1
    have hzN : z ∈ Nβ := interior_subset (hV₂s hz).2
    have hz0 := crossing_zero_β hG hpre₀ hdis₀ hiV₀ hsh (hV₁s hzV₁).1 (hV₁s hzV₁).2
    refine ⟨?_, hz0⟩
    rw [neg_mul]
    refine sign_flip (hβ z ⟨hzN, hzV₁⟩) ?_
    rw [mul_eq_zero, or_iff_right hσ₂0]
    exact hz0

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

end
