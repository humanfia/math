import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.Averaging
import Submission.Lib.BR3PacketAssembly

/-!
# The faithful classical bound per localizer

* `faithful_classical_bound_fintype_on_support`: the accepted support version of
  the faithful classical bound (`BR3PacketAssembly.faithful_classical_bound_on_support`,
  stated with `Fin` carriers) for arbitrary finite particle and aperture types.
  The reindexing follows `BR3PacketAssembly.faithful_classical_bound_fintype`.
* `localizer_classical_bound`: the same bound for a finite law on any sample space,
  through its `(particle, aperture)` pushforward, in the entropy form
  `𝔼 w(G) + (H(T | G) + 2 H(C | T)) / ℓ ≤ g + γ t + κ` used by the repayment.
-/

open MeasureTheory Finset
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Transport Submission.Lib.BR3PacketCredit

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

open scoped Classical

/-- The faithful classical bound for arbitrary finite carriers, with all geometric
requirements only on the positive support. -/
theorem faithful_classical_bound_fintype_on_support (htransport : PositiveTransport)
    (gamma kappa K tau D : ℝ)
    (hgamma : 0 < gamma) (hgamma1 : gamma < 1) (hkappa : 0 < kappa)
    (htau : 0 < tau) (htauK : tau ≤ K) (hD : 1 ≤ D) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < min e0 1 →
      ∀ t L : ℝ, tau ≤ t → t ≤ L → L ≤ K →
      ∀ (I J : Type*) [Fintype I] [Fintype J],
      ∀ (p : I → J → ℝ) (mu : I → ℝ) (nu : J → ℝ)
        (V A : I → ℂ) (b a c : J → ℝ) (r z w : J → ℂ) (g : ℝ),
      (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 →
      (∀ i, mu i = ∑ j, p i j) → (∀ j, nu j = ∑ i, p i j) →
      (∀ i, 0 < mu i → ‖V i‖ ≤ D ∧ ‖A i‖ ≤ D) →
      (∀ j, 0 < nu j → 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
        c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) →
      (∀ j k, 0 < nu j → 0 < nu k → c j ≠ c k → e ^ t ≤ |c j - c k|) →
      (∀ i j, 0 < p i j →
        InRectangle (V i) (z j) (r j) (e ^ b j) (e ^ a j) ∧
        InRectangle (A i + c j • V i) (w j) (r j)
          (e ^ (b j + t)) (e ^ (a j + t))) →
      (∀ b0 a0 : ℝ, 0 ≤ b0 → b0 ≤ a0 → a0 ≤ L →
        ∀ r0 z0 w0 : ℂ, ‖r0‖ = 1 →
          ((Finset.univ.filter fun i => 0 < mu i ∧
            InRectangle (V i) z0 r0 (e ^ b0) (e ^ a0) ∧
            InRectangle (A i) w0 r0 (e ^ b0) (e ^ a0)).card : ℝ) ≤
            (1 / e) ^ (g - apertureWeight gamma b0 a0)) →
      transportScore e (fun j => apertureWeight gamma (b j) (a j)) p mu c +
        massEntropy mu / Real.log (1 / e) ≤ g + gamma * t + kappa := by
  classical
  obtain ⟨e0, he0, htr⟩ := Submission.Lib.BR3PacketAssembly.faithful_classical_bound_on_support
    htransport gamma kappa K tau D hgamma hgamma1 hkappa htau htauK hD
  refine ⟨e0, he0, ?_⟩
  intro e he heSmall t L ht htL hLK I J _ _ p mu nu V A b a c r z w g
    hp hprob hrow hcol hbounds hshape hsep hcompat hcounts
  let EI := (Fintype.equivFin I).symm
  let EJ := (Fintype.equivFin J).symm
  have hcountsFin : ∀ b0 a0 : ℝ, 0 ≤ b0 → b0 ≤ a0 → a0 ≤ L →
      ∀ r0 z0 w0 : ℂ, ‖r0‖ = 1 →
        (((rootCap e (V ∘ EI) (A ∘ EI) b0 a0 r0 z0 w0).filter
          (fun i => 0 < (mu ∘ EI) i)).card : ℝ) ≤
          (1 / e) ^ (g - apertureWeight gamma b0 a0) := by
    intro b0 a0 hb hba ha r0 z0 w0 hr
    have hmap :
        ((rootCap e (V ∘ EI) (A ∘ EI) b0 a0 r0 z0 w0).filter
          (fun i => 0 < (mu ∘ EI) i)).map EI.toEmbedding =
        Finset.univ.filter (fun i => 0 < mu i ∧
          InRectangle (V i) z0 r0 (e ^ b0) (e ^ a0) ∧
          InRectangle (A i) w0 r0 (e ^ b0) (e ^ a0)) := by
      ext i
      simp [rootCap, and_comm, and_left_comm]
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map] at hcard
    rw [hcard]
    exact hcounts b0 a0 hb hba ha r0 z0 w0 hr
  have hscore := htr e he heSmall t L ht htL hLK
    (Fintype.card I) (Fintype.card J) (fun i j => p (EI i) (EJ j))
    (mu ∘ EI) (nu ∘ EJ) (V ∘ EI) (A ∘ EI)
    (b ∘ EJ) (a ∘ EJ) (c ∘ EJ) (r ∘ EJ) (z ∘ EJ) (w ∘ EJ) g
    (fun i j => hp (EI i) (EJ j))
    (by simpa only [← EI.symm.sum_comp, ← EJ.symm.sum_comp,
      Equiv.apply_symm_apply] using hprob)
    (fun i => by simpa only [← EJ.symm.sum_comp, Equiv.apply_symm_apply,
      Function.comp_apply] using hrow (EI i))
    (fun j => by simpa only [← EI.symm.sum_comp, Equiv.apply_symm_apply,
      Function.comp_apply] using hcol (EJ j))
    (fun i hi => hbounds (EI i) hi) (fun j hj => hshape (EJ j) hj)
    (fun j k hj hk => hsep (EJ j) (EJ k) hj hk)
    (fun i j => hcompat (EI i) (EJ j)) hcountsFin
  simpa only [transportScore, tableInformation, massEntropy, Submission.Lib.BR3Transport.fiberMass,
    Function.comp_apply, Function.uncurry_apply_pair, Fintype.sum_prod_type,
    ← EI.symm.sum_comp, ← EJ.symm.sum_comp, Equiv.apply_symm_apply] using hscore

section Pushforward

variable {Ω T G S : Type*} [Fintype Ω] [Fintype T] [Fintype G] [Fintype S]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The `(particle, aperture)` pushforward table of a finite law. -/
noncomputable def pairTable (q : Ω → ℝ) (Tv : Ω → T) (Gv : Ω → G) (x : T × G) : ℝ :=
  Submission.Lib.BR3PacketFinite.Information.fiberMass q (fun ω => (Tv ω, Gv ω)) x

omit [Fintype T] [Fintype G] [Fintype S] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace G]
  [MeasurableSingletonClass G] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem pairTable_nonneg (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (Tv : Ω → T) (Gv : Ω → G)
    (x : T × G) : 0 ≤ pairTable q Tv Gv x := by
  unfold pairTable Submission.Lib.BR3PacketFinite.Information.fiberMass
  exact Finset.sum_nonneg fun ω _ => by split_ifs; exact hq ω; exact le_rfl

omit [Fintype S] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace G]
  [MeasurableSingletonClass G] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Expectations of functions of `(T, G)` are computed on the pushforward. -/
theorem sum_pairTable (q : Ω → ℝ) (Tv : Ω → T) (Gv : Ω → G) (f : T × G → ℝ) :
    ∑ x, pairTable q Tv Gv x * f x = ∑ ω, q ω * f (Tv ω, Gv ω) := by
  unfold pairTable Submission.Lib.BR3PacketFinite.Information.fiberMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_eq_single (Tv ω, Gv ω)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- Entropies of functions of `(T, G)` are computed on the pushforward. -/
theorem entropy_pairTable (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (Tv : Ω → T) (Gv : Ω → G)
    (F : T × G → S) :
    entropy (tableMeasure q) (fun ω => F (Tv ω, Gv ω)) =
      entropy (tableMeasure (pairTable q Tv Gv)) F := by
  unfold entropy
  congr 1
  apply Submission.Lib.BR3PacketAssembly.tableMeasure_map_eq_of_fibers q (pairTable q Tv Gv) hq
    (pairTable_nonneg q hq Tv Gv)
  intro s
  have h := sum_pairTable q Tv Gv (fun x => if F x = s then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  unfold Submission.Lib.BR3PacketFinite.Information.fiberMass
  rw [← h]

end Pushforward

section Localizer


/-- **Faithful classical bound for one localizer**, in entropy form, for a finite law on
any sample space with particle `T` and faithful aperture `G`. The aperture time is
`tval (cG G)` for a finite time label with an injective real value. -/
theorem localizer_classical_bound (htransport : PositiveTransport)
    (gamma kappa K tau D : ℝ)
    (hgamma : 0 < gamma) (hgamma1 : gamma < 1) (hkappa : 0 < kappa)
    (htau : 0 < tau) (htauK : tau ≤ K) (hD : 1 ≤ D) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < min e0 1 →
      ∀ t L : ℝ, tau ≤ t → t ≤ L → L ≤ K →
      ∀ {Ω T G C : Type*} [Fintype Ω] [Fintype T] [Fintype G] [Fintype C]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        [MeasurableSpace T] [MeasurableSingletonClass T]
        [MeasurableSpace G] [MeasurableSingletonClass G]
        [MeasurableSpace C] [MeasurableSingletonClass C]
      (q : Ω → ℝ), (∀ ω, 0 ≤ q ω) → ∑ ω, q ω = 1 →
      ∀ (Tv : Ω → T) (Gv : Ω → G) (cG : G → C) (tval : C → ℝ), Function.Injective tval →
      ∀ (V A : T → ℂ) (b a : G → ℝ) (r z w : G → ℂ) (g : ℝ),
      (∀ ω, 0 < q ω → ‖V (Tv ω)‖ ≤ D ∧ ‖A (Tv ω)‖ ≤ D) →
      (∀ ω, 0 < q ω → 0 ≤ b (Gv ω) ∧ b (Gv ω) ≤ a (Gv ω) ∧ a (Gv ω) + t ≤ L ∧
        tval (cG (Gv ω)) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r (Gv ω)‖ = 1) →
      (∀ ω ω', 0 < q ω → 0 < q ω' → cG (Gv ω) ≠ cG (Gv ω') →
        e ^ t ≤ |tval (cG (Gv ω)) - tval (cG (Gv ω'))|) →
      (∀ ω, 0 < q ω →
        InRectangle (V (Tv ω)) (z (Gv ω)) (r (Gv ω)) (e ^ b (Gv ω)) (e ^ a (Gv ω)) ∧
        InRectangle (A (Tv ω) + tval (cG (Gv ω)) • V (Tv ω)) (w (Gv ω)) (r (Gv ω))
          (e ^ (b (Gv ω) + t)) (e ^ (a (Gv ω) + t))) →
      (∀ b0 a0 : ℝ, 0 ≤ b0 → b0 ≤ a0 → a0 ≤ L →
        ∀ r0 z0 w0 : ℂ, ‖r0‖ = 1 →
          ((Finset.univ.filter fun i => (∃ ω, 0 < q ω ∧ Tv ω = i) ∧
            InRectangle (V i) z0 r0 (e ^ b0) (e ^ a0) ∧
            InRectangle (A i) w0 r0 (e ^ b0) (e ^ a0)).card : ℝ) ≤
            (1 / e) ^ (g - apertureWeight gamma b0 a0)) →
      (∑ ω, q ω * apertureWeight gamma (b (Gv ω)) (a (Gv ω))) +
          (conditional (tableMeasure q) Tv Gv +
            2 * conditional (tableMeasure q) (fun ω => cG (Gv ω)) Tv) / Real.log (1 / e) ≤
        g + gamma * t + kappa := by
  classical
  obtain ⟨e0, he0, hbound⟩ := faithful_classical_bound_fintype_on_support htransport
    gamma kappa K tau D hgamma hgamma1 hkappa htau htauK hD
  refine ⟨e0, he0, ?_⟩
  intro e he heSmall t L ht htL hLK Ω T G C _ _ _ _ _ _ _ _ _ _ _ _ q hq hqsum Tv Gv cG tval htval V A b a r z w g
    hbd hshape hsep hcompat hcounts
  set P := pairTable q Tv Gv with hPdef
  let p : T → G → ℝ := fun i j => P (i, j)
  have hp : ∀ i j, 0 ≤ p i j := fun i j => pairTable_nonneg q hq Tv Gv (i, j)
  have hPsum : ∑ x, P x = 1 := by
    have h := sum_pairTable q Tv Gv (fun _ => 1)
    simp only [mul_one] at h
    rw [h, hqsum]
  have hprob : (∑ i, ∑ j, p i j) = 1 := by
    rw [← hPsum, Fintype.sum_prod_type]
  -- positivity of the pushforward comes from an actual sample
  have hsample : ∀ i j, 0 < p i j → ∃ ω, 0 < q ω ∧ Tv ω = i ∧ Gv ω = j := by
    intro i j hij
    by_contra hnone
    push Not at hnone
    have h0 : p i j = 0 := by
      show Submission.Lib.BR3PacketFinite.Information.fiberMass q
        (fun ω => (Tv ω, Gv ω)) (i, j) = 0
      unfold Submission.Lib.BR3PacketFinite.Information.fiberMass
      apply Finset.sum_eq_zero
      intro ω _
      split_ifs with h
      · have hTG := Prod.mk.inj h
        rcases (hq ω).eq_or_lt with h0 | hpos
        · exact h0.symm
        · exact absurd hTG.2 (hnone ω hpos hTG.1)
      · rfl
    linarith
  have hrowpos : ∀ i, 0 < ∑ j, p i j → ∃ ω, 0 < q ω ∧ Tv ω = i := by
    intro i hi
    obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ => (0 : ℝ)) (g := fun j => p i j) (by simpa using hi)
    obtain ⟨ω, hω, hT, -⟩ := hsample i j hj
    exact ⟨ω, hω, hT⟩
  have hcolpos : ∀ j, 0 < ∑ i, p i j → ∃ ω, 0 < q ω ∧ Gv ω = j := by
    intro j hj
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ => (0 : ℝ)) (g := fun i => p i j) (by simpa using hj)
    obtain ⟨ω, hω, -, hG⟩ := hsample i j hi
    exact ⟨ω, hω, hG⟩
  have hmain := hbound e he heSmall t L ht htL hLK T G p (fun i => ∑ j, p i j)
    (fun j => ∑ i, p i j) V A b a (fun j => tval (cG j)) r z w g hp hprob
    (fun i => rfl) (fun j => rfl)
    (fun i hi => by
      obtain ⟨ω, hω, hT⟩ := hrowpos i hi
      rw [← hT]; exact hbd ω hω)
    (fun j hj => by
      obtain ⟨ω, hω, hG⟩ := hcolpos j hj
      rw [← hG]; exact hshape ω hω)
    (fun j k hj hk hne => by
      obtain ⟨ω, hω, hG⟩ := hcolpos j hj
      obtain ⟨ω', hω', hG'⟩ := hcolpos k hk
      have hc : cG (Gv ω) ≠ cG (Gv ω') := by
        rw [hG, hG']
        intro h
        exact hne (congrArg tval h)
      have := hsep ω ω' hω hω' hc
      rwa [hG, hG'] at this)
    (fun i j hij => by
      obtain ⟨ω, hω, hT, hG⟩ := hsample i j hij
      have := hcompat ω hω
      rwa [hT, hG] at this)
    (fun b0 a0 hb hba ha r0 z0 w0 hr => by
      refine le_trans ?_ (hcounts b0 a0 hb hba ha r0 z0 w0 hr)
      exact_mod_cast Finset.card_le_card (fun i hi => by
        obtain ⟨hmu, hrest⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrowpos i hmu, hrest⟩))
  -- the time may be encoded by its finite label
  have htime : transportScore e (fun j => apertureWeight gamma (b j) (a j)) p
      (fun i => ∑ j, p i j) (fun j => tval (cG j)) =
      transportScore e (fun j => apertureWeight gamma (b j) (a j)) p
        (fun i => ∑ j, p i j) cG :=
    Submission.Lib.BR3PacketAssembly.Information.transportScore_time_comp_injective
      p _ e _ cG tval htval
  rw [htime] at hmain
  have hent := Submission.Lib.BR3PacketAssembly.Information.transportScore_add_particle_entropy
    p hp hprob e (fun j => apertureWeight gamma (b j) (a j)) cG
  simp only at hent
  rw [hent] at hmain
  -- return to the original sample space
  have hw : (∑ i, ∑ j, p i j * apertureWeight gamma (b j) (a j)) =
      ∑ ω, q ω * apertureWeight gamma (b (Gv ω)) (a (Gv ω)) := by
    rw [← Fintype.sum_prod_type (f := fun x : T × G => p x.1 x.2 *
      apertureWeight gamma (b x.2) (a x.2))]
    exact sum_pairTable q Tv Gv (fun x => apertureWeight gamma (b x.2) (a x.2))
  have hμ : tableMeasure (fun x : T × G => p x.1 x.2) = tableMeasure P := rfl
  have hc1 : conditional (tableMeasure (fun x : T × G => p x.1 x.2)) Prod.fst Prod.snd =
      conditional (tableMeasure q) Tv Gv := by
    rw [hμ]
    unfold conditional
    rw [← entropy_pairTable q hq Tv Gv (fun x => (x.1, x.2)),
      ← entropy_pairTable q hq Tv Gv Prod.snd]
  have hc2 : conditional (tableMeasure (fun x : T × G => p x.1 x.2))
      (fun x => cG x.2) Prod.fst =
      conditional (tableMeasure q) (fun ω => cG (Gv ω)) Tv := by
    rw [hμ]
    unfold conditional
    rw [← entropy_pairTable q hq Tv Gv (fun x => (cG x.2, x.1)),
      ← entropy_pairTable q hq Tv Gv Prod.fst]
  rw [hw, hc1, hc2] at hmain
  exact hmain

end Localizer

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
