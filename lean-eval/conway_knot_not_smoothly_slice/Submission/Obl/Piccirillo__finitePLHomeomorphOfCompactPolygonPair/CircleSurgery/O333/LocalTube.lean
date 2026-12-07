import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.SheetTopology
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Side

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.ltube_exists_open_trace, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/LocalTube.lean:25-30, lib 73afa41051ce.
/-- On an embedded subset `U`, every open set `S` is cut out by an open set of the target. -/
theorem ltube_exists_open_trace {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} {U S : Set X} (hf : IsEmbedding (U.domRestrict f)) (hS : IsOpen S) :
    ∃ G : Set Z, IsOpen G ∧ ∀ y ∈ U, (y ∈ S ↔ f y ∈ G) := by
  obtain ⟨G, hG, hGS⟩ := hf.isInducing.isOpen_iff.mp (hS.preimage continuous_subtype_val)
  exact ⟨G, hG, fun y hy => (Set.ext_iff.mp hGS ⟨y, hy⟩).symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.ltubeScale, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/LocalTube.lean:32-45, lib 73afa41051ce.
/-- The reflection `(ζ, t) ↦ (ζ.re + κ ζ.im i, l t)` of `ℂ × ℝ`, for signs `κ, l`. -/
noncomputable def ltubeScale (κ l : ℝ) (hκ : κ * κ = 1) (hl : l * l = 1) :
    (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (⟨v.1.re, κ * v.1.im⟩, l * v.2)
      invFun := fun v => (⟨v.1.re, κ * v.1.im⟩, l * v.2)
      map_add' := fun v w => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [mul_add]
      map_smul' := fun c v => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp <;> ring
      left_inv := fun v => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [← mul_assoc, hκ, hl]
      right_inv := fun v => by
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [← mul_assoc, hκ, hl] }

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.ltube_chart_restr, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/LocalTube.lean:50-61, lib 73afa41051ce.
/-- Post-compose a smooth chart with a linear equivalence and restrict it to an open subset of
its source. -/
theorem ltube_chart_restr (φ : OpenPartialHomeomorph E (ℂ × ℝ)) (L : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ))
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφinv : ContDiffOn ℝ ∞ φ.symm φ.target)
    {W : Set E} (hW : IsOpen W) (hWs : W ⊆ φ.source) :
    ∃ ψ : OpenPartialHomeomorph E (ℂ × ℝ), ψ.source = W ∧ (∀ v, ψ v = L (φ v)) ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target := by
  refine ⟨(φ.transHomeomorph L.toHomeomorph).restrOpen W hW, ?_, fun v => rfl, ?_, ?_⟩
  · change φ.source ∩ W = W
    exact inter_eq_right.mpr hWs
  · exact (L.contDiff.comp_contDiffOn hφ).mono inter_subset_left
  · exact hφinv.comp L.symm.contDiff.contDiffOn fun v hv => hv.1

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.exists_local_tube_chart, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/LocalTube.lean:65-234, lib 73afa41051ce.
theorem exists_local_tube_chart {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
    (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d)
    {C C' A A' P Q P' Q' : Set Disk}
    (hA : IsOpen A) (hA' : IsOpen A') (hAA' : Disjoint A A') (hCA : C ⊆ A) (hC'A' : C' ⊆ A')
    (hinjA : InjOn d A) (hinjA' : InjOn d A')
    (hcross : ∀ z ∈ A, ∀ w ∈ A', d z = d w → z ∈ C ∧ w ∈ C')
    (hpair : ∀ z ∈ C, ∃ w ∈ C', d z = d w) (hpair' : ∀ w ∈ C', ∃ z ∈ C, d z = d w)
    (hCint : ∀ z ∈ C, ‖(z : ℂ)‖ < 1)
    (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : Disjoint P Q) (hPC : Disjoint P C)
    (hQC : Disjoint Q C) (hPQC : ∀ z, z ∈ P ∨ z ∈ C ∨ z ∈ Q)
    (hCP : C ⊆ closure P) (hCQ : C ⊆ closure Q)
    (hP' : IsOpen P') (hQ' : IsOpen Q') (hPQ' : Disjoint P' Q') (hPC' : Disjoint P' C')
    (hQC' : Disjoint Q' C') (hPQC' : ∀ z, z ∈ P' ∨ z ∈ C' ∨ z ∈ Q')
    (hCP' : C' ⊆ closure P') (hCQ' : C' ⊆ closure Q')
    (p : Y) (hp : p ∈ d '' C) :
    ∃ (O : Set Y) (ψ : OpenPartialHomeomorph E (ℂ × ℝ)),
      IsOpen O ∧ p ∈ O ∧ InjOn q O ∧ q '' O = ψ.source ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ x ∈ O, (x ∈ d '' A ↔ (ψ (q x)).2 = 0) ∧ (x ∈ d '' A' ↔ (ψ (q x)).1.im = 0) ∧
        (x ∈ d '' (A ∩ P) ↔ (ψ (q x)).2 = 0 ∧ 0 < (ψ (q x)).1.im) ∧
        (x ∈ d '' (A' ∩ P') ↔ (ψ (q x)).1.im = 0 ∧ 0 < (ψ (q x)).2) := by
  obtain ⟨z, hzC, rfl⟩ := hp
  obtain ⟨w, hwC', hzw⟩ := hpair z hzC
  have hzA : z ∈ A := hCA hzC
  have hwA' : w ∈ A' := hC'A' hwC'
  have hne : z ≠ w := fun h => disjoint_left.mp hAA' hzA (h ▸ hwA')
  obtain ⟨U, V, O, φ, hU, hV, hzU, hwV, hdis, hiU, hiV, hcover, hO, hzO, hqi, hsource, -,
    hφ, hφinv, hint, -⟩ := hn z w hne hzw
  have hsh := hint (hCint z hzC)
  -- both sheets are embedded
  have hdU : IsEmbedding (U.domRestrict d) :=
    isEmbedding_of_two_sheet_partition d d.continuous.isClosedMap hV hdis hcover hiU
  have hdV : IsEmbedding (V.domRestrict d) :=
    isEmbedding_of_two_sheet_partition d d.continuous.isClosedMap hU hdis.symm
      (by rw [hcover, union_comm]) hiV
  have hmemO : ∀ y, d y ∈ O → y ∈ U ∨ y ∈ V := fun y hy => by
    have h : y ∈ d ⁻¹' O := hy
    rwa [hcover] at h
  -- first shrinking: the sheets over `O₁` lie in `A` and `A'`
  obtain ⟨G, hG, hGA⟩ := ltube_exists_open_trace hdU hA
  obtain ⟨G', hG', hGA'⟩ := ltube_exists_open_trace hdV hA'
  obtain ⟨O₁, hO₁⟩ : ∃ O₁ : Set Y, O₁ = O ∩ G ∩ G' := ⟨_, rfl⟩
  have hO₁o : IsOpen O₁ := hO₁ ▸ (hO.inter hG).inter hG'
  have hO₁O : O₁ ⊆ O := hO₁ ▸ fun x hx => hx.1.1
  have hO₁U : ∀ y ∈ U, d y ∈ O₁ → y ∈ A := fun y hy h => by
    rw [hO₁] at h
    exact (hGA y hy).mpr h.1.2
  have hO₁V : ∀ y ∈ V, d y ∈ O₁ → y ∈ A' := fun y hy h => by
    rw [hO₁] at h
    exact (hGA' y hy).mpr h.2
  have hO₁A : ∀ y ∈ A, d y ∈ O₁ → y ∈ U := fun y hy h => by
    rcases hmemO y (hO₁O h) with h' | h'
    · exact h'
    · exact absurd (hO₁V y h' h) (disjoint_left.mp hAA' hy)
  have hO₁A' : ∀ y ∈ A', d y ∈ O₁ → y ∈ V := fun y hy h => by
    rcases hmemO y (hO₁O h) with h' | h'
    · exact absurd hy (disjoint_left.mp hAA' (hO₁U y h' h))
    · exact h'
  have hpO₁ : d z ∈ O₁ := by
    rw [hO₁]
    exact ⟨⟨hzO, (hGA z hzU).mp hzA⟩, hzw ▸ (hGA' w hwV).mp hwA'⟩
  have hM : d ⁻¹' O₁ ∈ 𝓝 z := (hO₁o.preimage d.continuous).mem_nhds hpO₁
  have hM' : d ⁻¹' O₁ ∈ 𝓝 w :=
    (hO₁o.preimage d.continuous).mem_nhds (show d w ∈ O₁ from hzw ▸ hpO₁)
  -- the side sign on the first sheet
  have hsides1 : ∀ y ∈ U ∩ d ⁻¹' O₁, (φ (q (d y))).1.im ≠ 0 → y ∈ P ∪ Q := by
    rintro y ⟨hyU, hyO⟩ him
    rcases hPQC y with h | h | h
    · exact Or.inl h
    · exfalso
      obtain ⟨w', hw'C', hyw'⟩ := hpair y h
      have hw'O : d w' ∈ O := hyw' ▸ hO₁O hyO
      rcases hmemO w' hw'O with hw'U | hw'V
      · have hyw : y = w' := hiU hyU hw'U hyw'
        subst hyw
        exact disjoint_left.mp hAA' (hCA h) (hC'A' hw'C')
      · exact him ((hsh (d y) (hO₁O hyO)).2.mp ⟨w', hw'V, hyw'.symm⟩)
    · exact Or.inr h
  have hcurve1 : ∀ y ∈ U ∩ d ⁻¹' O₁, (φ (q (d y))).1.im = 0 → y ∉ P ∧ y ∉ Q := by
    rintro y ⟨hyU, hyO⟩ him
    obtain ⟨v, hvV, hvy⟩ := (hsh (d y) (hO₁O hyO)).2.mpr him
    have hvO : d v ∈ O₁ := hvy ▸ hyO
    have hyC := (hcross y (hO₁U y hyU hyO) v (hO₁V v hvV hvO) hvy.symm).1
    exact ⟨fun h => disjoint_left.mp hPC h hyC, fun h => disjoint_left.mp hQC h hyC⟩
  obtain ⟨κ, hκ, N, hN, hzN, -, hNs⟩ := side_sign hq hU hV hzU hdis hiU hcover hO hqi hsource
    (fun x hx => (hsh x hx).1) hP hQ hPQ hM hsides1 hcurve1 (hCP hzC) (hCQ hzC)
  -- the side sign on the second sheet
  have hsides2 : ∀ y ∈ V ∩ d ⁻¹' O₁, (φ (q (d y))).2 ≠ 0 → y ∈ P' ∪ Q' := by
    rintro y ⟨hyV, hyO⟩ ht
    rcases hPQC' y with h | h | h
    · exact Or.inl h
    · exfalso
      obtain ⟨z', hz'C, hz'y⟩ := hpair' y h
      have hz'O : d z' ∈ O := hz'y ▸ hO₁O hyO
      rcases hmemO z' hz'O with hz'U | hz'V
      · exact ht ((hsh (d y) (hO₁O hyO)).1.mp ⟨z', hz'U, hz'y⟩)
      · have hz'y' : z' = y := hiV hz'V hyV hz'y
        subst hz'y'
        exact disjoint_left.mp hAA' (hCA hz'C) (hC'A' h)
    · exact Or.inr h
  have hcurve2 : ∀ y ∈ V ∩ d ⁻¹' O₁, (φ (q (d y))).2 = 0 → y ∉ P' ∧ y ∉ Q' := by
    rintro y ⟨hyV, hyO⟩ ht
    obtain ⟨u, huU, huy⟩ := (hsh (d y) (hO₁O hyO)).1.mpr ht
    have huO : d u ∈ O₁ := huy ▸ hyO
    have hyC' := (hcross u (hO₁U u huU huO) y (hO₁V y hyV hyO) huy).2
    exact ⟨fun h => disjoint_left.mp hPC' h hyC', fun h => disjoint_left.mp hQC' h hyC'⟩
  obtain ⟨l, hl, N', hN', hwN', -, hN's⟩ := side_sign_snd hq hU hV hwV hdis hiV hcover hO hqi
    hsource (fun x hx => (hsh x hx).2) hP' hQ' hPQ' hM' hsides2 hcurve2 (hCP' hwC') (hCQ' hwC')
  -- second shrinking: the sheets over `O₂` lie in the side neighbourhoods `N`, `N'`
  obtain ⟨H, hH, hHN⟩ := ltube_exists_open_trace hdU hN
  obtain ⟨H', hH', hHN'⟩ := ltube_exists_open_trace hdV hN'
  obtain ⟨O₂, hO₂⟩ : ∃ O₂ : Set Y, O₂ = O₁ ∩ H ∩ H' := ⟨_, rfl⟩
  have hO₂o : IsOpen O₂ := hO₂ ▸ (hO₁o.inter hH).inter hH'
  have hO₂O₁ : O₂ ⊆ O₁ := hO₂ ▸ fun x hx => hx.1.1
  have hO₂O : O₂ ⊆ O := hO₂O₁.trans hO₁O
  have hO₂H : ∀ x ∈ O₂, x ∈ H := hO₂ ▸ fun x hx => hx.1.2
  have hO₂H' : ∀ x ∈ O₂, x ∈ H' := hO₂ ▸ fun x hx => hx.2
  have hpO₂ : d z ∈ O₂ := by
    rw [hO₂]
    exact ⟨⟨hpO₁, (hHN z hzU).mp hzN⟩, hzw ▸ (hHN' w hwV).mp hwN'⟩
  -- the reflected chart
  have hκ' : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hl' : l * l = 1 := by rcases hl with rfl | rfl <;> norm_num
  have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  have hl0 : l ≠ 0 := by rcases hl with rfl | rfl <;> norm_num
  have hW : IsOpen (q '' O₂) := hq.isOpenMap O₂ hO₂o
  have hWs : q '' O₂ ⊆ φ.source := hsource ▸ image_mono hO₂O
  obtain ⟨ψ, hψs, hψ, hψc, hψc'⟩ := ltube_chart_restr φ (ltubeScale κ l hκ' hl') hφ hφinv hW hWs
  refine ⟨O₂, ψ, hO₂o, hpO₂, hqi.mono hO₂O, hψs.symm, hψc, hψc', ?_⟩
  intro x hx
  have e1 : (ψ (q x)).1.im = κ * (φ (q x)).1.im := by rw [hψ]; rfl
  have e2 : (ψ (q x)).2 = l * (φ (q x)).2 := by rw [hψ]; rfl
  have z1 : κ * (φ (q x)).1.im = 0 ↔ (φ (q x)).1.im = 0 := by simp [hκ0]
  have z2 : l * (φ (q x)).2 = 0 ↔ (φ (q x)).2 = 0 := by simp [hl0]
  rw [e1, e2, z1, z2]
  have hxO₁ := hO₂O₁ hx
  have hxH := hO₂H x hx
  have hxH' := hO₂H' x hx
  obtain ⟨hUx, hVx⟩ := hsh x (hO₂O hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hUx]
    constructor
    · rintro ⟨y, hyA, rfl⟩
      exact ⟨y, hO₁A y hyA hxO₁, rfl⟩
    · rintro ⟨y, hyU, rfl⟩
      exact ⟨y, hO₁U y hyU hxO₁, rfl⟩
  · rw [← hVx]
    constructor
    · rintro ⟨y, hyA, rfl⟩
      exact ⟨y, hO₁A' y hyA hxO₁, rfl⟩
    · rintro ⟨y, hyV, rfl⟩
      exact ⟨y, hO₁V y hyV hxO₁, rfl⟩
  · constructor
    · rintro ⟨y, ⟨hyA, hyP⟩, rfl⟩
      have hyU := hO₁A y hyA hxO₁
      have hyN := (hHN y hyU).mpr hxH
      exact ⟨hUx.mp ⟨y, hyU, rfl⟩, (hNs y hyN).1.mp hyP⟩
    · rintro ⟨h2, him⟩
      obtain ⟨y, hyU, rfl⟩ := hUx.mpr h2
      have hyN := (hHN y hyU).mpr hxH
      exact ⟨y, ⟨hO₁U y hyU hxO₁, (hNs y hyN).1.mpr him⟩, rfl⟩
  · constructor
    · rintro ⟨y, ⟨hyA', hyP'⟩, rfl⟩
      have hyV := hO₁A' y hyA' hxO₁
      have hyN' := (hHN' y hyV).mpr hxH'
      exact ⟨hVx.mp ⟨y, hyV, rfl⟩, (hN's y hyN').1.mp hyP'⟩
    · rintro ⟨him, h2⟩
      obtain ⟨y, hyV, rfl⟩ := hVx.mpr him
      have hyN' := (hHN' y hyV).mpr hxH'
      exact ⟨y, ⟨hO₁V y hyV hxO₁, (hN's y hyN').1.mpr h2⟩, rfl⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
