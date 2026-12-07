import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.PreparedStart
import Submission.Obl.br3_forced_root_gap_rate_improvement.Floor.SampleFloorCredit
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.OutputFloorBoundary

/-!
# The high-mass floor on a chain-state law

`exists_floor_law` restates the high-floor restriction with pointwise incoming credit
(`Floor.exists_high_floor_pointwise_credit_law`, adapted from o060 x0568) for extended laws of
a chain state and arbitrary key/fine label types: the restricted law lives on the same sample
space with the same site and label maps, its support lies in the old one, every sampled site
has mass at least `ε^(4 H_hi + 4) ∑ |co|²`, its deficit is at most `12 δ t`, and the credit
error grows by an arbitrary prescribed `η`.

`exists_prepared_start_floor` composes it with `exists_prepared_start`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information (fiberMass)

/-- **The floor law of a chain state.** -/
theorem exists_floor_law {γ β δ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hG : PacketGrowth γ β)
    (hδ : 0 < δ) (hδβ : δ ≤ β / 6) (hη : 0 < η) (B : ClassBounds) (hB : B.Valid) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      T.deficit γ β ≤ δ * T.system.t →
      ∀ (Ω : Type) [Fintype Ω] (x : ExtendedLaw T.system T.aperture Ω),
        x.physicalTable = T.law →
      ∀ {Key Wt : Type} [DecidableEq Key] [DecidableEq Wt] (key : Ω → Key) (fine : Ω → Wt)
        (kc α : ℝ),
        (∀ ω, 0 < x.probability ω →
          fiberMass x.probability (fun v => (fine v, key v)) (fine ω, key ω) ≤
            T.system.ε ^ (kc - α) * fiberMass x.probability key (key ω)) →
      ∃ y : ExtendedLaw T.system T.aperture Ω, y.site = x.site ∧ y.label = x.label ∧
        (∀ ω, 0 < y.probability ω → 0 < x.probability ω ∧
          T.system.ε ^ (4 * B.Hhi + 4) * (∑ i, ‖T.system.co i‖ ^ 2) ≤
            T.system.mass (x.site ω)) ∧
        (y.toTest T.rootBound).deficit γ β ≤ 12 * δ * T.system.t ∧
        (∀ ω, 0 < y.probability ω →
          fiberMass y.probability (fun v => (fine v, key v)) (fine ω, key ω) ≤
            T.system.ε ^ (kc - (α + η)) * fiberMass y.probability key (key ω)) := by
  classical
  obtain ⟨ε₀, hε₀, H⟩ := Floor.exists_high_floor_pointwise_credit_law hγ0 hγ1 hG hδ hδβ hη B hB
  refine ⟨ε₀, hε₀, ?_⟩
  intro T hT hε hdef Ω _ x hx Key Wt _ _ key fine kc α hcredit
  have hS := hT.1
  have hℓ : 0 < T.system.ℓ := PacketSystem.ℓ_pos_of_inClass hS
  -- finite ranges of the labels
  let Pr := Finset.univ.image key
  let Wr := Finset.univ.image fine
  let kr : Ω → Pr := fun ω => ⟨key ω, Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩
  let fr : Ω → Wr := fun ω => ⟨fine ω, Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩
  have hinj2 : Function.Injective (fun q : Wr × Pr => (q.1.1, q.2.1)) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (Subtype.ext hab.1) (Subtype.ext hab.2)
  have hinj1 : Function.Injective (fun q : Pr => q.1) := fun a b hab => Subtype.ext hab
  have hjoint : ∀ (p : Ω → ℝ) (ω : Ω),
      fiberMass p (fun v => (fr v, kr v)) (fr ω, kr ω) =
        fiberMass p (fun v => (fine v, key v)) (fine ω, key ω) := fun p ω =>
    (fiberMass_comp_injective p (fun v => (fr v, kr v)) _ hinj2 (fr ω, kr ω)).symm
  have hkey : ∀ (p : Ω → ℝ) (ω : Ω), fiberMass p kr (kr ω) = fiberMass p key (key ω) :=
    fun p ω => (fiberMass_comp_injective p kr _ hinj1 (kr ω)).symm
  have hendpoint : T.system.EndpointLaw
      (Submission.Lib.BR3Homogenization.FiniteObservations.table x.probability x.site x.label)
      T.aperture := by
    have : Submission.Lib.BR3Homogenization.FiniteObservations.table x.probability x.site
        x.label = T.law := hx
    rw [this]
    exact hT.2.2
  have hsat : (T.rootBound + β * T.system.t) * T.system.ℓ - δ * T.system.t * T.system.ℓ ≤
      T.system.scoreNat γ
        (Submission.Lib.BR3Homogenization.FiniteObservations.table x.probability x.site x.label)
        T.aperture := by
    have h1 : Submission.Lib.BR3Homogenization.FiniteObservations.table x.probability x.site
        x.label = T.law := hx
    rw [h1]
    have h2 : T.rootBound + β * T.system.t - T.system.scoreNat γ T.law T.aperture / T.system.ℓ
        ≤ δ * T.system.t := hdef
    have h3 : T.rootBound + β * T.system.t - δ * T.system.t ≤
        T.system.scoreNat γ T.law T.aperture / T.system.ℓ := by linarith
    rw [le_div_iff₀ hℓ] at h3
    nlinarith [h3]
  obtain ⟨q, hq, hqsum, hsupp, -, hscore, hcq⟩ := H T.system hS hε T.rootBound hT.2.1
    T.labels T.aperture Ω x.probability x.site x.label x.nonneg x.total hendpoint hsat Pr Wr kr fr
    kc α (fun ω hω => by rw [hjoint, hkey]; exact hcredit ω hω)
  let y : ExtendedLaw T.system T.aperture Ω :=
    { probability := q
      site := x.site
      label := x.label
      nonneg := hq
      total := hqsum
      support := fun ω hω => x.support ω (hsupp ω hω).1 }
  refine ⟨y, rfl, rfl, fun ω hω => hsupp ω hω, ?_, ?_⟩
  · change T.rootBound + β * T.system.t -
      T.system.scoreNat γ (Submission.Lib.BR3Homogenization.FiniteObservations.table q x.site
        x.label) T.aperture / T.system.ℓ ≤ 12 * δ * T.system.t
    have h1 := (le_div_iff₀ hℓ).mpr (show ((T.rootBound + β * T.system.t) -
      12 * δ * T.system.t) * T.system.ℓ ≤ T.system.scoreNat γ
        (Submission.Lib.BR3Homogenization.FiniteObservations.table q x.site x.label) T.aperture by
      nlinarith [hscore])
    linarith
  · intro ω hω
    have h := hcq ω hω
    rw [hjoint, hkey] at h
    exact h

/-- **The prepared start on the high-mass floor.** The floor restriction of
`exists_floor_law` followed by `exists_prepared_start`; all laws live on the state's sample
space with its site and label maps. -/
theorem exists_prepared_start_floor {γ β α κ h η : ℝ}
    (hG : PacketGrowth γ β) (hrel : CompositionRelForcedContract γ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : γ / 2 < β) (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hα : 0 < α)
    (hh : 0 < h) (hη : 0 < η) {lam : ℝ} (hlam : 0 < lam) (hlamh : lam ≤ h)
    (h2lam : lam + lam ≤ α / 4)
    (hmargin : 40 * h + 4 * η < 2 * γ * (α / 4)) {rmin : ℝ} (hrmin : 0 < rmin)
    {ηc : ℝ} (hηc : 0 < ηc) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ B : ClassBounds, B.Valid →
      ∀ C : ℝ, 1 ≤ C → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ →
        T.system.ε < ε₀ → rmin ≤ T.system.t - 2 * h → T.system.t ≤ min α (κ / 4) →
        T.rootBound = PacketSystem.rootLevel T.system γ →
        PacketSystem.RootGap T.system γ α κ → T.deficit γ β ≤ δ →
        ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
          (x : ExtendedLaw T.system T.aperture Ω), x.physicalTable = T.law →
        ∀ {Key Wt : Type} [DecidableEq Key] [DecidableEq Wt] (key : Ω → Key)
          (fine : Ω → Wt) (kc αc : ℝ),
          (∀ ω, 0 < x.probability ω →
            fiberMass x.probability (fun v => (fine v, key v)) (fine ω, key ω) ≤
              T.system.ε ^ (kc - αc) * fiberMass x.probability key (key ω)) →
        ∀ {Tm : Type} [Fintype Tm] (cT : Tm → ℝ) (VT YT : Tm → E2)
          (possible : Ω → Tm → Prop) {θ : ℝ}, θ ≤ h →
          (∀ ω i, possible ω i →
            cT i = PacketSystem.earlierCenter T.system (T.system.t - 2 * h)
              (T.system.c (x.site ω)) ∧
            ‖VT i - T.system.W (x.site ω)‖ ≤
              C * T.system.ε ^ ((T.system.HP - T.system.t) / 2) ∧
            ‖YT i + (T.system.c (x.site ω) - cT i) • VT i - T.system.Y (x.site ω)‖ ≤
              C * T.system.ε ^ ((T.system.t - 2 * h) + (T.system.HP - T.system.t) / 2 +
                h - θ)) →
        ∃ (y : ExtendedLaw T.system T.aperture Ω) (j : Fin 16) (b₀ : ℝ)
          (M : BufferedMenu T.system cT VT YT C (T.system.t - 2 * h)
            ((T.system.HP - T.system.t) / 2) j)
          (predict : Fin M.count → Fin T.labels)
          (E : Ω → Prop) (_ : DecidablePred E) (hE : 0 < y.eventMass E),
          (∃ n : ℕ, n ≤ ⌊((T.system.HP - T.system.t) / 2) / η⌋₊ ∧ b₀ = (n : ℝ) * η) ∧
          y.site = x.site ∧ y.label = x.label ∧
          (∀ ω, 0 < y.probability ω → 0 < x.probability ω ∧
            T.system.ε ^ (4 * B.Hhi + 4) * (∑ i, ‖T.system.co i‖ ^ 2) ≤
              T.system.mass (x.site ω)) ∧
          9 / (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1)) ≤ y.eventMass E ∧
          ((y.condition E hE).toTest T.rootBound).deficit γ β ≤ 1200 * δ / rmin ∧
          (∀ ω, 0 < (y.condition E hE).probability ω →
            b₀ ≤ (T.aperture (x.label ω)).b ∧ (T.aperture (x.label ω)).b ≤ b₀ + η ∧
            (T.system.HP - T.system.t) / 2 - 2 * lam ≤ (T.aperture (x.label ω)).a ∧
            (T.aperture (x.label ω)).a ≤ (T.system.HP - T.system.t) / 2 ∧
            α / 4 ≤ (T.aperture (x.label ω)).a - (T.aperture (x.label ω)).b ∧
            (∀ i, possible ω i → M.source i = M.output (x.site ω)) ∧
            apertureNormalsNear T.system.ε (4 * h) T.aperture
              (predict (M.output (x.site ω))) (x.label ω)) ∧
          (∀ ω, 0 < (y.condition E hE).probability ω →
            fiberMass (y.condition E hE).probability (fun v => (fine v, key v))
                (fine ω, key ω) ≤
              (T.system.ε ^ (kc - (αc + ηc)) *
                (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1) / 9)) *
                fiberMass (y.condition E hE).probability key (key ω)) := by
  classical
  obtain ⟨δp, hδp, Hps⟩ := exists_prepared_start hG hrel hγ0 hγ1 hβ hκ hκ3 hα hh hη hlam
    hlamh h2lam hmargin hrmin
  have hβ0 : 0 < β := by linarith
  refine ⟨min (δp * rmin / 12) (rmin * β / 6), lt_min (by positivity) (by positivity), ?_⟩
  intro δ hδ hδ₀ B hB C hC
  have hδf : 0 < δ / rmin := by positivity
  have hδfβ : δ / rmin ≤ β / 6 := by
    rw [div_le_iff₀ hrmin]
    have := hδ₀.trans (min_le_right _ _)
    linarith
  obtain ⟨εf, hεf, Hfl⟩ := exists_floor_law hγ0 hγ1 hG hδf hδfβ hηc B hB
  have hδps : 12 * δ / rmin ≤ δp := by
    rw [div_le_iff₀ hrmin]
    have := hδ₀.trans (min_le_left _ _)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)] at this
    linarith
  obtain ⟨εp, hεp, Hp⟩ := Hps (12 * δ / rmin) (by positivity) hδps B hB C hC
  refine ⟨min εf εp, lt_min hεf hεp, ?_⟩
  intro T hT hε hrt ht hcan hgap hdef Ω _ _ _ x hx Key Wt _ _ key fine kc αc hcredit Tm _
    cT VT YT possible θ hθ hprox
  have hS := hT.1
  have ht0 : 0 < T.system.t := PacketSystem.duration_pos hB hS
  have ht1 : T.system.t ≤ 1 := ht.trans ((min_le_right _ _).trans (by linarith))
  have hrt' : rmin ≤ T.system.t := by linarith
  -- the floor law
  have hdef' : T.deficit γ β ≤ δ / rmin * T.system.t := by
    refine hdef.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hrmin]
    nlinarith
  obtain ⟨y, hys, hyl, hysupp, hydef, hycred⟩ := Hfl T hT (hε.trans_le (min_le_left _ _))
    hdef' Ω x hx key fine kc αc hcredit
  -- the prepared start on the floor law
  have hTy : (y.toTest T.rootBound).Valid B γ := ExtendedLaw.toTest_valid y hS hT.2.1
  have hdefy : (y.toTest T.rootBound).deficit γ β ≤ 12 * δ / rmin := by
    refine hydef.trans ?_
    rw [show 12 * (δ / rmin) * T.system.t = (12 * δ / rmin) * T.system.t by ring]
    have : 0 ≤ 12 * δ / rmin := by positivity
    nlinarith
  obtain ⟨j, b₀, M, predict, E, hEdec, hE, hbin, hmass, hdefE, hsupp, hcredE⟩ :=
    Hp (y.toTest T.rootBound) hTy (hε.trans_le (min_le_right _ _)) hrt ht hcan hgap hdefy
      Ω y rfl key fine (Real.rpow_pos_of_pos hS.1 _).le hycred cT VT YT possible hθ
      (by rw [hys]; exact hprox)
  refine ⟨y, j, b₀, M, predict, E, hEdec, hE, hbin, hys, hyl, ?_, hmass, ?_, ?_, hcredE⟩
  · intro ω hω
    exact hysupp ω hω
  · refine hdefE.trans (le_of_eq ?_)
    ring
  · intro ω hω
    have h := hsupp ω hω
    rw [hys, hyl] at h
    exact h

/-- **The native prepared start on the high-mass floor.** The floor restriction of
`exists_floor_law`, the elongated event of the floor law from the native high-floor
positive-cut composition (`forced_elongated_event_early_output_floor`), and
`exists_prepared_start_core`; all laws live on the state's sample space with its site and
label maps. -/
theorem exists_prepared_start_native {γ β α κ h η : ℝ}
    (hG : PacketGrowth γ β) (hrel : CompositionRelHighFloorContract γ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : γ / 2 < β) (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hα : 0 < α)
    (hh : 0 < h) (hη : 0 < η) {lam : ℝ} (hlam : 0 < lam) (hlamh : lam ≤ h)
    (h2lam : lam + lam ≤ α / 4)
    (hmargin : 40 * h + 4 * η < 2 * γ * (α / 4)) {rmin : ℝ} (hrmin : 0 < rmin)
    {ηc : ℝ} (hηc : 0 < ηc) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ B : ClassBounds, B.Valid →
      ∀ C : ℝ, 1 ≤ C → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ →
        T.system.ε < ε₀ → rmin ≤ T.system.t - 2 * h → T.system.t ≤ min α (κ / 4) →
        T.rootBound = PacketSystem.rootLevel T.system γ →
        PacketSystem.RootGap T.system γ α κ → T.deficit γ β ≤ δ →
        ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
          (x : ExtendedLaw T.system T.aperture Ω), x.physicalTable = T.law →
        ∀ {Key Wt : Type} [DecidableEq Key] [DecidableEq Wt] (key : Ω → Key)
          (fine : Ω → Wt) (kc αc : ℝ),
          (∀ ω, 0 < x.probability ω →
            fiberMass x.probability (fun v => (fine v, key v)) (fine ω, key ω) ≤
              T.system.ε ^ (kc - αc) * fiberMass x.probability key (key ω)) →
        ∀ {Tm : Type} [Fintype Tm] (cT : Tm → ℝ) (VT YT : Tm → E2)
          (possible : Ω → Tm → Prop) {θ : ℝ}, θ ≤ h →
          (∀ ω i, possible ω i →
            cT i = PacketSystem.earlierCenter T.system (T.system.t - 2 * h)
              (T.system.c (x.site ω)) ∧
            ‖VT i - T.system.W (x.site ω)‖ ≤
              C * T.system.ε ^ ((T.system.HP - T.system.t) / 2) ∧
            ‖YT i + (T.system.c (x.site ω) - cT i) • VT i - T.system.Y (x.site ω)‖ ≤
              C * T.system.ε ^ ((T.system.t - 2 * h) + (T.system.HP - T.system.t) / 2 +
                h - θ)) →
        ∃ (y : ExtendedLaw T.system T.aperture Ω) (j : Fin 16) (b₀ : ℝ)
          (M : BufferedMenu T.system cT VT YT C (T.system.t - 2 * h)
            ((T.system.HP - T.system.t) / 2) j)
          (predict : Fin M.count → Fin T.labels)
          (E : Ω → Prop) (_ : DecidablePred E) (hE : 0 < y.eventMass E),
          (∃ n : ℕ, n ≤ ⌊((T.system.HP - T.system.t) / 2) / η⌋₊ ∧ b₀ = (n : ℝ) * η) ∧
          y.site = x.site ∧ y.label = x.label ∧
          (∀ ω, 0 < y.probability ω → 0 < x.probability ω ∧
            T.system.ε ^ (4 * B.Hhi + 4) * (∑ i, ‖T.system.co i‖ ^ 2) ≤
              T.system.mass (x.site ω)) ∧
          9 / (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1)) ≤ y.eventMass E ∧
          ((y.condition E hE).toTest T.rootBound).deficit γ β ≤ 1200 * δ / rmin ∧
          (∀ ω, 0 < (y.condition E hE).probability ω →
            b₀ ≤ (T.aperture (x.label ω)).b ∧ (T.aperture (x.label ω)).b ≤ b₀ + η ∧
            (T.system.HP - T.system.t) / 2 - 2 * lam ≤ (T.aperture (x.label ω)).a ∧
            (T.aperture (x.label ω)).a ≤ (T.system.HP - T.system.t) / 2 ∧
            α / 4 ≤ (T.aperture (x.label ω)).a - (T.aperture (x.label ω)).b ∧
            (∀ i, possible ω i → M.source i = M.output (x.site ω)) ∧
            apertureNormalsNear T.system.ε (4 * h) T.aperture
              (predict (M.output (x.site ω))) (x.label ω)) ∧
          (∀ ω, 0 < (y.condition E hE).probability ω →
            fiberMass (y.condition E hE).probability (fun v => (fine v, key v))
                (fine ω, key ω) ≤
              (T.system.ε ^ (kc - (αc + ηc)) *
                (128 * ((⌊((T.system.HP - T.system.t) / 2) / η⌋₊ : ℝ) + 1) / 9)) *
                fiberMass (y.condition E hE).probability key (key ω)) := by
  classical
  obtain ⟨δel, hδel, hel⟩ := forced_elongated_event_early_output_floor hγ0 hγ1 hβ hG hrel
    (α := α) (κ := κ) (h := lam) (rmin := rmin) (μ := lam) hlam hrmin hlam hκ hκ3 hα
  obtain ⟨δc, hδc, Hps⟩ := exists_prepared_start_core (α := α) hG hγ0 hγ1 hh hη hlamh hmargin
  set δp := min δel δc with hδpdef
  have hδp : 0 < δp := lt_min hδel hδc
  have hβ0 : 0 < β := by linarith
  refine ⟨min (δp * rmin / 12) (rmin * β / 6), lt_min (by positivity) (by positivity), ?_⟩
  intro δ hδ hδ₀ B hB C hC
  have hδf : 0 < δ / rmin := by positivity
  have hδfβ : δ / rmin ≤ β / 6 := by
    rw [div_le_iff₀ hrmin]
    have := hδ₀.trans (min_le_right _ _)
    linarith
  obtain ⟨εf, hεf, Hfl⟩ := exists_floor_law hγ0 hγ1 hG hδf hδfβ hηc B hB
  have hδps : 12 * δ / rmin ≤ δp := by
    rw [div_le_iff₀ hrmin]
    have := hδ₀.trans (min_le_left _ _)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)] at this
    linarith
  obtain ⟨εp, hεp, Hp⟩ := Hps (12 * δ / rmin) (by positivity)
    (hδps.trans (min_le_right _ _)) B hB C hC
  obtain ⟨εe, hεe, Hel⟩ := hel B hB (4 * B.Hhi + 4)
  refine ⟨min (min εf εp) εe, lt_min (lt_min hεf hεp) hεe, ?_⟩
  intro T hT hε hrt ht hcan hgap hdef Ω _ _ _ x hx Key Wt _ _ key fine kc αc hcredit Tm _
    cT VT YT possible θ hθ hprox
  have hS := hT.1
  have ht0 : 0 < T.system.t := PacketSystem.duration_pos hB hS
  have ht1 : T.system.t ≤ 1 := ht.trans ((min_le_right _ _).trans (by linarith))
  have hrt' : rmin ≤ T.system.t := by linarith
  -- the floor law
  have hdef' : T.deficit γ β ≤ δ / rmin * T.system.t := by
    refine hdef.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hrmin]
    nlinarith
  obtain ⟨y, hys, hyl, hysupp, hydef, hycred⟩ := Hfl T hT
    (hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hdef' Ω x hx key fine kc αc hcredit
  -- the prepared start on the floor law
  have hTy : (y.toTest T.rootBound).Valid B γ := ExtendedLaw.toTest_valid y hS hT.2.1
  have hdefy : (y.toTest T.rootBound).deficit γ β ≤ 12 * δ / rmin := by
    refine hydef.trans ?_
    rw [show 12 * (δ / rmin) * T.system.t = (12 * δ / rmin) * T.system.t by ring]
    have : 0 ≤ 12 * δ / rmin := by positivity
    nlinarith
  -- the occupied floor of the floor law and its elongated event
  have hfloorAt : (y.toTest T.rootBound).HasOutputFloorAt (4 * B.Hhi + 4) := by
    intro O l hOl
    obtain ⟨ω, hωO, hωl, hω⟩ :=
      (Submission.Lib.BR3Homogenization.FiniteObservations.table_pos_iff y.nonneg y.site
        y.label O l).mp hOl
    have h := (hysupp ω hω).2
    rw [← hωO, hys]
    exact h
  have hely := Hel (y.toTest T.rootBound) hTy (hε.trans_le (min_le_right _ _)) hfloorAt
    (show rmin ≤ T.system.t - 2 * lam by linarith) ht h2lam hcan hgap
    (hdefy.trans (hδps.trans (min_le_left _ _)))
  obtain ⟨j, b₀, M, predict, E, hEdec, hE, hbin, hmass, hdefE, hsupp, hcredE⟩ :=
    Hp (y.toTest T.rootBound) hTy (hε.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (show 2 * h ≤ T.system.t by linarith) ht1 hely hdefy
      Ω y rfl key fine (Real.rpow_pos_of_pos hS.1 _).le hycred cT VT YT possible hθ
      (by rw [hys]; exact hprox)
  refine ⟨y, j, b₀, M, predict, E, hEdec, hE, hbin, hys, hyl, ?_, hmass, ?_, ?_, hcredE⟩
  · intro ω hω
    exact hysupp ω hω
  · refine hdefE.trans (le_of_eq ?_)
    ring
  · intro ω hω
    have h := hsupp ω hω
    rw [hys, hyl] at h
    exact h

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
