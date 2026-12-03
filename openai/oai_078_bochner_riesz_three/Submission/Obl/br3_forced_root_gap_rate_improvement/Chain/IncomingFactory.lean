import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.LineCells

/-!
# The incoming-information factory

The incoming credit becomes conditional information of the candidate atom and the current
aperture given the parent's faithful observation `F = (J, local line cell)` (paper
(11.credit-information)).  The proof passes through the global line cell `G` on the incoming
grid: `I(A; D | F) ≥ I(A; D | G) - H(G | F) - H(F | G)` (`information_ge_of_two_way`); the
first term is `Chain.credit_information_of_state` with the lists `G | key` (localizer list of
the key and `lineCell_close`) and `key | G` (`exists_support_key_list`), the last two are the
line-cell lists of `Chain/LineCells`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

section TwoWay

variable {Ω X Y U V : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
  [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

theorem information_cond_swap (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → X) (D : Ω → Y)
    (F : Ω → U) (G : Ω → V) :
    information μ A D (fun ω => (G ω, F ω)) = information μ A D (fun ω => (F ω, G ω)) := by
  unfold information
  have e1 : entropy μ (fun ω => (A ω, (G ω, F ω))) = entropy μ (fun ω => (A ω, (F ω, G ω))) :=
    entropy_eq_of_maps μ Measurable.of_discrete Measurable.of_discrete
      (fun q => (q.1, q.2.2, q.2.1)) (fun q => (q.1, q.2.2, q.2.1)) (fun _ => rfl) (fun _ => rfl)
  have e2 : entropy μ (fun ω => (D ω, (G ω, F ω))) = entropy μ (fun ω => (D ω, (F ω, G ω))) :=
    entropy_eq_of_maps μ Measurable.of_discrete Measurable.of_discrete
      (fun q => (q.1, q.2.2, q.2.1)) (fun q => (q.1, q.2.2, q.2.1)) (fun _ => rfl) (fun _ => rfl)
  have e3 : entropy μ (fun ω => (G ω, F ω)) = entropy μ (fun ω => (F ω, G ω)) :=
    entropy_swap μ Measurable.of_discrete Measurable.of_discrete
  have e4 : entropy μ (fun ω => (A ω, D ω, (G ω, F ω))) =
      entropy μ (fun ω => (A ω, D ω, (F ω, G ω))) :=
    entropy_eq_of_maps μ Measurable.of_discrete Measurable.of_discrete
      (fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)) (fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1))
      (fun _ => rfl) (fun _ => rfl)
  rw [e1, e2, e3, e4]

/-- **Changing the conditioning observation.** -/
theorem information_ge_of_two_way (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → X)
    (D : Ω → Y) (F : Ω → U) (G : Ω → V) :
    information μ A D G - conditional μ G F - conditional μ F G ≤ information μ A D F := by
  have h1 := information_increment_le_dependence μ (X := A) (Y := D) (D := G) (Z := F)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have h1' : information μ G D (fun ω => (A ω, F ω)) ≤ conditional μ G F := by
    rw [information_eq_conditional]
    have hnn := conditional_nonneg μ (X := G) (Y := fun ω => (D ω, (A ω, F ω)))
      Measurable.of_discrete Measurable.of_discrete
    have hmono := conditional_monotone μ (X := G) (Y := A) (Z := F)
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    linarith
  have h2 := information_interaction μ (X := A) (Y := D) (D := F) (Z := G)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have h2a := information_nonneg μ (X := F) (Y := D) (Z := fun ω => (A ω, G ω))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have h2' : information μ F D G ≤ conditional μ F G := by
    rw [information_eq_conditional]
    have hnn := conditional_nonneg μ (X := F) (Y := fun ω => (D ω, G ω))
      Measurable.of_discrete Measurable.of_discrete
    linarith
  have h3 := information_cond_swap μ A D F G
  linarith

/-- **Data processing for the conditioned aperture.** If on the support the observation `D`
is a function of a finer observation `D'` and the conditioning `Z`, the information with
`D'` is at least the information with `D` (e.g. global apertures recovered from local covered
labels and the localizer). -/
theorem information_le_of_function {Ω' : Type*} [Fintype Ω'] [MeasurableSpace Ω']
    [MeasurableSingletonClass Ω'] (p : Ω' → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (A : Ω' → X) (D' : Ω' → U) (D : Ω' → Y) (Z : Ω' → V) (g : U → V → Y)
    (hg : ∀ ω, 0 < p ω → D ω = g (D' ω) (Z ω)) :
    information (tableMeasure p) A D Z ≤ information (tableMeasure p) A D' Z := by
  classical
  have := tableMeasure_probability p hp hpsum
  have h1 := information_comparison (tableMeasure p) (X := A) (Y := D) (D := D') (Z := Z)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  obtain ⟨ω₀, -, hω₀⟩ : ∃ ω ∈ Finset.univ, 0 < p ω := by
    by_contra hcon
    push Not at hcon
    have : (∑ ω, p ω) ≤ 0 := Finset.sum_nonpos (fun ω hω => hcon ω hω)
    linarith
  have : Nonempty Y := ⟨D ω₀⟩
  have h2 : conditional (tableMeasure p) D (fun ω => (D' ω, Z ω)) ≤ Real.log (1 : ℕ) :=
    Alignment.conditional_le_log_of_support p hp hpsum D _ (fun dz => {g dz.1 dz.2}) one_pos
      (fun ω hω => by rw [Finset.mem_singleton]; exact hg ω hω) (fun _ => by simp)
  simp only [Nat.cast_one, Real.log_one] at h2
  linarith

end TwoWay

section Factory

/-- **The incoming-information factory** (paper (11.credit-information)).  For a chain state
with geometric credit (buffered keys at depth `u - h`, frames, angle, pointwise credit `k`),
apertures of normal depth `≥ u - s`, and an augmented current law `p'` projecting to the
state's law, whose samples carry a candidate atom `A`, a localizer `tag` (with literal nominal
label), a parent cell `F` decoding to `(tag, local line cell)`, a local atom `(Vloc, Xloc)`
whose global line is `M` coarse meshes from the site at the key time and whose velocity is
`R' ε^u` from the site's:
`(k - η) ℓ - log n_Z - log(n_P(2ε^-s + 512 C² + 2)) - log(n_P(2R' + 2)) - log 324 - log n_FG
  ≤ I(A ; D | F)`, every count depending only on `C`, `M` and the tag count. -/
theorem incoming_information_factory {Tst : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : Tst.Valid B γ) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (x : ExtendedLaw Tst.system Tst.aperture Ω) (j₀ : Fin 16) {Key : Type} [DecidableEq Key]
    (key : Ω → Key) (keyGeo : Key → ℝ × (Fin 4 → ℤ)) (frame : Key → ℂ) {k η h C s : ℝ}
    (hC : 1 ≤ C) {Ntag : ℕ} (hNtag : 0 < Ntag)
    (hframe : ∀ κ, ‖frame κ‖ = 1)
    (hgeo : ∀ ω, 0 < x.probability ω →
      keyGeo (key ω) = PacketSystem.bufferedKey Tst.system C Tst.system.t
        ((Tst.system.HP - Tst.system.t) / 2 - h) j₀ (Tst.system.c (x.site ω))
        (Tst.system.W (x.site ω)) (Tst.system.Y (x.site ω)))
    (hangle : ∀ ω, 0 < x.probability ω →
      |(apertureFrame (Tst.aperture (x.label ω)) / frame (key ω)).im| ≤
        C * Tst.system.ε ^ h)
    (htag : ∀ ω₀, ((Finset.univ.filter fun ω => 0 < x.probability ω ∧
      keyGeo (key ω) = keyGeo (key ω₀)).image key).card ≤ Ntag)
    (hpoint : ∀ ω, 0 < x.probability ω →
      fiberMass x.probability
          (fun v => (normalBin (frame (key v))
              (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2))
              (Tst.system.W (x.site v)), key v))
          (normalBin (frame (key ω))
              (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2))
              (Tst.system.W (x.site ω)), key ω) ≤
        Tst.system.ε ^ (k - η) * fiberMass x.probability key (key ω))
    (hdepth : ∀ ω, 0 < x.probability ω →
      (Tst.system.HP - Tst.system.t) / 2 - s ≤ (Tst.aperture (x.label ω)).a)
    {r b : ℝ} (hr : 0 ≤ r) (hrt : r ≤ Tst.system.t) (hb : 0 ≤ b)
    (hbu : b ≤ (Tst.system.HP - Tst.system.t) / 2 - h)
    {Ω' At Jt Ft : Type} [Fintype Ω'] [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']
    [Fintype At] [MeasurableSpace At] [MeasurableSingletonClass At]
    [Fintype Jt] [DecidableEq Jt]
    [Fintype Ft] [MeasurableSpace Ft] [MeasurableSingletonClass Ft]
    (p' : Ω' → ℝ) (hp' : ∀ ω', 0 ≤ p' ω') (π : Ω' → Ω)
    (hmarg : ∀ ω, x.probability ω =
      ∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = ω), p' ω')
    (A : Ω' → At) (tag : Ω' → Jt) (F : Ω' → Ft)
    (Jlabel : Jt → Cut.LocalizerGridLabel) {qJ : ℕ} (hqJ : 0 < qJ)
    (hJfib : ∀ g, (Finset.univ.filter fun J => Jlabel J = g).card ≤ qJ)
    (Cr : Jt → ℝ) (VJ XJ : Jt → E2) (ov ox : Jt → ℤ → E2)
    (decode : Ft → Jt × (ℤ × ((ℤ × ℤ) × (ℤ × ℤ)))) (hdec : Function.Injective decode)
    (Vloc Xloc : Ω' → E2) (velA : At → ℂ) {R' : ℝ} (hR' : 0 ≤ R') (M : ℕ)
    (hsupp : ∀ ω', 0 < p' ω' →
      Jlabel (tag ω') = Cut.nominalGridLocalizerLabel Tst.system.ε r (Tst.system.ε ^ b)
        (Tst.system.c (x.site (π ω'))) (Tst.system.W (x.site (π ω')))
        (Tst.system.Y (x.site (π ω'))) ∧
      decode (F ω') = (tag ω', localCellOf Tst.system.ε Tst.system.t r (Cr (tag ω'))
        ((Tst.system.HP - Tst.system.t) / 2 - h - b) (ov (tag ω')) (ox (tag ω'))
        (Vloc ω') (Xloc ω') (Tst.system.c (x.site (π ω')))) ∧
      (Tst.system.c (x.site (π ω')) - Cr (tag ω')) / Tst.system.ε ^ r + 1 / 2 ∈
        Set.Icc (0 : ℝ) 1 ∧
      ‖globalVel Tst.system.ε b (VJ (tag ω')) (Vloc ω') - Tst.system.W (x.site (π ω'))‖ ≤
        M * (64 * (C * Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2 - h))) ∧
      ‖(globalPos Tst.system.ε r b (Cr (tag ω')) (VJ (tag ω')) (XJ (tag ω')) (Vloc ω')
          (Xloc ω') + (PacketSystem.earlierCenter Tst.system Tst.system.t
            (Tst.system.c (x.site (π ω'))) - 1 / 2) •
          globalVel Tst.system.ε b (VJ (tag ω')) (Vloc ω')) -
        (Tst.system.Y (x.site (π ω')) + (PacketSystem.earlierCenter Tst.system Tst.system.t
          (Tst.system.c (x.site (π ω'))) - Tst.system.c (x.site (π ω'))) •
          Tst.system.W (x.site (π ω')))‖ ≤
        M * (64 * (2 * C * Tst.system.ε ^ (Tst.system.t +
          ((Tst.system.HP - Tst.system.t) / 2 - h)))) ∧
      ‖planeComplex (Tst.system.W (x.site (π ω'))) - velA (A ω')‖ ≤
        R' * Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2)) :
    (k - η) * Real.log (1 / Tst.system.ε) -
        Real.log ((((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) * ((⌊224 * C⌋₊ + 2) * (⌊224 * C⌋₊ + 2)) *
          qJ * (2 * (M + 2) + 1) ^ 4 : ℕ) : ℝ) -
        Real.log (((2 * (M + 2) + 1) ^ 4 * Ntag : ℕ) *
          (2 * Tst.system.ε ^ (-s) + 512 * C ^ 2 + 2)) -
        Real.log (((2 * (M + 2) + 1) ^ 4 * Ntag : ℕ) * (2 * R' + 2)) -
        Real.log ((4 * 81 : ℕ) : ℝ) -
        Real.log ((4 * (((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) *
          ((⌊384 * C⌋₊ + 2) * (⌊384 * C⌋₊ + 2))) : ℕ) : ℝ) ≤
      information (tableMeasure p') A (fun ω' => x.label (π ω')) F := by
  classical
  have hS := hT.1
  have hε : 0 < Tst.system.ε := hS.1
  have hε1 : Tst.system.ε < 1 := hS.2.1
  have hC0 : 0 < C := by linarith
  have ht0 : 0 ≤ Tst.system.t := hr.trans hrt
  have hposπ : ∀ ω', 0 < p' ω' → 0 < x.probability (π ω') :=
    fun ω' h => pos_of_marginal hp' hmarg h
  have hcmem : ∀ O, Tst.system.c O ∈ Set.Icc (0 : ℝ) 1 :=
    fun O => (hS.2.2.2.2.2.2.2.2.2.2.2.2.2 O).1
  have hp'sum : ∑ ω', p' ω' = 1 := by
    rw [← x.total, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := π) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl (fun ω _ => (hmarg ω).symm)
  have hprob := tableMeasure_probability p' hp' hp'sum
  set ub := (Tst.system.HP - Tst.system.t) / 2 - h with hub
  have hab : ub - b + b = ub := by ring
  -- the global line cell observation
  let G : Ω' → Jt × (ℝ × (Fin 4 → ℤ)) := fun ω' =>
    (tag ω', lineCell Tst.system C ub j₀ (Tst.system.c (x.site (π ω')))
      (globalVel Tst.system.ε b (VJ (tag ω')) (Vloc ω'))
      (globalPos Tst.system.ε r b (Cr (tag ω')) (VJ (tag ω')) (XJ (tag ω')) (Vloc ω') (Xloc ω')))
  let Grange := Finset.univ.image G
  let _ : MeasurableSpace Grange := ⊤
  have : MeasurableSingletonClass Grange := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let G' : Ω' → Grange := fun ω' => ⟨G ω', Finset.mem_image_of_mem _ (Finset.mem_univ ω')⟩
  -- lineCell against the key
  have hclose : ∀ ω', 0 < p' ω' →
      (G ω').2.1 = (keyGeo (key (π ω'))).1 ∧
      ∀ i, |(G ω').2.2 i - (keyGeo (key (π ω'))).2 i| ≤ ((M + 2 : ℕ) : ℤ) := by
    intro ω' hω'
    obtain ⟨-, -, -, hv, hx, -⟩ := hsupp ω' hω'
    rw [hgeo (π ω') (hposπ ω' hω')]
    have h := lineCell_close hC0 hε j₀ (u := ub) (M := M) hv hx
    refine ⟨h.1, fun i => ?_⟩
    have := h.2 i
    push_cast
    exact this
  -- (Z | key): the localizer list and the near labels
  let JL : ℝ × (Fin 4 → ℤ) → Finset Jt := fun κg =>
    Finset.univ.filter fun J => Jlabel J ∈ localizerKeyList Tst.system.ε C r Tst.system.t ub b j₀ κg
  have hJLcard : ∀ κg, (JL κg).card ≤
      ((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) * ((⌊224 * C⌋₊ + 2) * (⌊224 * C⌋₊ + 2)) * qJ := by
    intro κg
    have h1 : (JL κg).card ≤ qJ * ((JL κg).image Jlabel).card := by
      apply Finset.card_le_mul_card_image
      intro g _
      refine le_trans (Finset.card_le_card ?_) (hJfib g)
      intro J hJ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hJ).2⟩
    have h2 : ((JL κg).image Jlabel).card ≤
        ((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) * ((⌊224 * C⌋₊ + 2) * (⌊224 * C⌋₊ + 2)) := by
      refine le_trans (Finset.card_le_card ?_) (card_localizerKeyList_le hε hε1.le hC0 hrt hbu j₀ κg)
      intro g hg
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hg
      exact (Finset.mem_filter.mp hJ).2
    calc (JL κg).card ≤ qJ * ((JL κg).image Jlabel).card := h1
      _ ≤ qJ * (((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) * ((⌊224 * C⌋₊ + 2) * (⌊224 * C⌋₊ + 2))) :=
          Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  let listZ : Key → Finset Grange := fun κ => Finset.univ.filter fun g =>
    g.1.1 ∈ JL (keyGeo κ) ∧ g.1.2 ∈ nearLabels (keyGeo κ) (M + 2)
  have hZcard : ∀ κ, (listZ κ).card ≤
      ((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) * ((⌊224 * C⌋₊ + 2) * (⌊224 * C⌋₊ + 2)) * qJ *
        (2 * (M + 2) + 1) ^ 4 := by
    intro κ
    calc (listZ κ).card ≤ (JL (keyGeo κ) ×ˢ nearLabels (keyGeo κ) (M + 2)).card := by
          apply Finset.card_le_card_of_injOn (fun g : Grange => (g.1.1, g.1.2))
          · intro g hg
            obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hg
            exact Finset.mem_product.mpr ⟨h1, h2⟩
          · intro g _ g' _ hgg
            exact Subtype.ext (Prod.ext (congrArg Prod.fst hgg) (congrArg Prod.snd hgg))
      _ ≤ _ := by
          rw [Finset.card_product, card_nearLabels]
          exact Nat.mul_le_mul_right _ (hJLcard _)
  have hZ : ∀ ω', 0 < p' ω' → G' ω' ∈ listZ (key (π ω')) := by
    intro ω' hω'
    obtain ⟨hJ, -, -, -, -, -⟩ := hsupp ω' hω'
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · show tag ω' ∈ JL (keyGeo (key (π ω')))
      rw [Finset.mem_filter, hJ, hgeo (π ω') (hposπ ω' hω')]
      exact ⟨Finset.mem_univ _, localizerLabel_mem_keyList Tst.system hε hε1 hC0 hr hrt hb j₀
        (hcmem _) _ _⟩
    · show (G ω').2 ∈ nearLabels (keyGeo (key (π ω'))) (M + 2)
      rw [mem_nearLabels]
      exact hclose ω' hω'
  -- (key | Z)
  obtain ⟨listP, hPcard, hPmem⟩ := exists_support_key_list x.probability key keyGeo htag
    (Z := Grange) (fun g => g.1.2.1) (fun g => g.1.2.2) (M + 2)
  have hP : ∀ ω', 0 < p' ω' → key (π ω') ∈ listP (G' ω') := by
    intro ω' hω'
    obtain ⟨h1, h2⟩ := hclose ω' hω'
    apply hPmem (π ω') (G' ω') (hposπ ω' hω') h1.symm
    intro i
    rw [abs_sub_comm]
    exact h2 i
  -- the credit information given the global line cell
  have hmain := credit_information_of_state hT x j₀ key keyGeo frame hC0 hframe hgeo hangle
    hpoint hdepth p' hp' π hmarg A velA hR' (fun ω' hω' => (hsupp ω' hω').2.2.2.2.2) G' listZ
    (by positivity) hZ hZcard listP (by positivity) hP hPcard
  -- the two conversions
  have hGF : conditional (tableMeasure p') G' F ≤ Real.log ((4 * 81 : ℕ) : ℝ) := by
    obtain ⟨ω₀, -, hω₀⟩ : ∃ ω ∈ Finset.univ, 0 < p' ω := by
      by_contra hcon
      push Not at hcon
      have : (∑ ω, p' ω) ≤ 0 := Finset.sum_nonpos (fun ω hω => hcon ω hω)
      linarith
    have : Nonempty Grange := ⟨G' ω₀⟩
    apply Alignment.conditional_le_log_of_support p' hp' hp'sum G' F
      (fun f => Finset.univ.filter fun g : Grange => g.1.1 = (decode f).1 ∧
        g.1.2 ∈ globalCellList Tst.system C r b (ub - b) (Cr (decode f).1) j₀ (VJ (decode f).1)
          (XJ (decode f).1) (ov (decode f).1) (ox (decode f).1) (decode f).2) (by norm_num)
    · intro ω' hω'
      obtain ⟨-, hdecF, hcl, -, -, -⟩ := hsupp ω' hω'
      rw [Finset.mem_filter, hdecF]
      refine ⟨Finset.mem_univ _, rfl, ?_⟩
      have h := globalCell_mem_list Tst.system (a := ub - b) (b := b) (r := r) hε hε1 hC0 j₀
        (VJ (tag ω')) (XJ (tag ω')) (ov (tag ω')) (ox (tag ω')) (Vloc ω') (Xloc ω')
        (hcmem _) hcl
      rw [hab] at h
      exact h
    · intro f
      refine le_trans ?_ (card_globalCellList_le Tst.system (r := r) (b := b) (a := ub - b)
        (Cr := Cr (decode f).1) hε hε1 hC ht0 j₀ (VJ (decode f).1)
        (XJ (decode f).1) (ov (decode f).1) (ox (decode f).1) (decode f).2)
      apply Finset.card_le_card_of_injOn (fun g : Grange => g.1.2)
      · intro g hg; exact (Finset.mem_filter.mp hg).2.2
      · intro g hg g' hg' hgg
        have h1 := (Finset.mem_filter.mp hg).2.1
        have h2 := (Finset.mem_filter.mp hg').2.1
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) hgg)
  have hFG : conditional (tableMeasure p') F G' ≤
      Real.log ((4 * (((⌊64 * C⌋₊ + 2) * (⌊64 * C⌋₊ + 2)) *
        ((⌊384 * C⌋₊ + 2) * (⌊384 * C⌋₊ + 2))) : ℕ) : ℝ) := by
    obtain ⟨ω₀, -, hω₀⟩ : ∃ ω ∈ Finset.univ, 0 < p' ω := by
      by_contra hcon
      push Not at hcon
      have : (∑ ω, p' ω) ≤ 0 := Finset.sum_nonpos (fun ω hω => hcon ω hω)
      linarith
    have : Nonempty Ft := ⟨F ω₀⟩
    apply Alignment.conditional_le_log_of_support p' hp' hp'sum F G'
      (fun g => Finset.univ.filter fun f : Ft => (decode f).1 = g.1.1 ∧
        (decode f).2 ∈ localCellList Tst.system C r b (ub - b) (Cr g.1.1) j₀ (VJ g.1.1)
          (XJ g.1.1) (ov g.1.1) (ox g.1.1) g.1.2) (by positivity)
    · intro ω' hω'
      obtain ⟨-, hdecF, hcl, -, -, -⟩ := hsupp ω' hω'
      rw [Finset.mem_filter, hdecF]
      refine ⟨Finset.mem_univ _, rfl, ?_⟩
      have h := localCell_mem_list Tst.system (a := ub - b) (b := b) (r := r) hε hε1 hC0 j₀
        (VJ (tag ω')) (XJ (tag ω')) (ov (tag ω')) (ox (tag ω')) (Vloc ω') (Xloc ω')
        (hcmem _) hcl
      rw [hab] at h
      exact h
    · intro g
      refine le_trans ?_ (card_localCellList_le Tst.system (b := b) (a := ub - b)
        (Cr := Cr g.1.1) hε hε1 hC0 hrt j₀ (VJ g.1.1)
        (XJ g.1.1) (ov g.1.1) (ox g.1.1) g.1.2)
      apply Finset.card_le_card_of_injOn (fun f : Ft => (decode f).2)
      · intro f hf; exact (Finset.mem_filter.mp hf).2.2
      · intro f hf f' hf' hff
        have h1 := (Finset.mem_filter.mp hf).2.1
        have h2 := (Finset.mem_filter.mp hf').2.1
        exact hdec (Prod.ext (h1.trans h2.symm) hff)
  have hconv := information_ge_of_two_way (tableMeasure p') A (fun ω' => x.label (π ω')) F G'
  refine le_trans ?_ hconv
  exact sub_le_sub (sub_le_sub hmain hGF) hFG

end Factory

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
