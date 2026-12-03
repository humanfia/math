import Submission.Lib.BR3PacketFinite.Information

/-!
Finite geometric lists can be turned into conditional-entropy costs. The list
may depend arbitrarily on its coarse label; no regularity in that label is used.
-/

open MeasureTheory ProbabilityTheory

namespace Submission.Lib.BR3PacketFinite.Information

variable {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  [Fintype S] [Fintype T] [MeasurableSingletonClass S] [MeasurableSingletonClass T]

omit [Fintype S] [MeasurableSingletonClass S] in
theorem entropy_congr_ae (μ : Measure Ω) {X Y : Ω → S} (h : X =ᵐ[μ] Y) :
    entropy μ X = entropy μ Y := by
  unfold entropy
  rw [Measure.map_congr h]

omit [Fintype S] [Fintype T] [MeasurableSingletonClass S] [MeasurableSingletonClass T] in
theorem conditional_congr_ae (μ : Measure Ω) {X X' : Ω → S} {Y Y' : Ω → T}
    (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    conditional μ X Y = conditional μ X' Y' := by
  unfold conditional
  rw [entropy_congr_ae μ (hX.prodMk hY), entropy_congr_ae μ hY]

omit [Fintype S] in
theorem entropy_const (μ : Measure Ω) [IsProbabilityMeasure μ] (s : S) :
    entropy μ (fun _ => s) = 0 := by
  unfold entropy
  rw [Measure.map_const, measure_univ, one_smul, measureEntropy_dirac]

/-- A finite observation has at most the logarithm of its alphabet as entropy. -/
theorem entropy_le_log_card (μ : Measure Ω) (X : Ω → S) :
    entropy μ X ≤ Real.log (Fintype.card S) := measureEntropy_le_log_card _

theorem conditional_le_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} (hX : Measurable X) (hY : Measurable Y) :
    conditional μ X Y ≤ entropy μ X := by
  have h := conditional_monotone μ hX hY (measurable_const : Measurable (fun _ : Ω => ()))
  have hc := conditional_comp_injective μ hX hY
    (fun y : T => (y, ())) (fun _ _ he => congrArg Prod.fst he)
  have hp := entropy_comp_injective μ hX
    (fun x : S => (x, ())) (fun _ _ he => congrArg Prod.fst he)
  simp only [Function.comp_def] at hc hp
  rw [hc] at h
  unfold conditional at h
  rw [hp, entropy_const μ ()] at h
  unfold conditional
  linarith

/-- A coarse ambiguity and its remaining fine ambiguity add their costs. -/
theorem conditional_triangle (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U : Type*} [MeasurableSpace U] [Fintype U] [MeasurableSingletonClass U]
    {X : Ω → S} {P : Ω → T} {Z : Ω → U}
    (hX : Measurable X) (hP : Measurable P) (hZ : Measurable Z) :
    conditional μ X Z ≤ conditional μ P Z +
      conditional μ X (fun ω => (P ω, Z ω)) := by
  have hchain := conditional_chain μ hX hP hZ
  have hd := entropy_comp_le μ ((hX.prodMk hP).prodMk hZ)
    (fun p : (S × T) × U => (p.1.1, p.2))
  change entropy μ (fun ω => (X ω, Z ω)) ≤
    entropy μ (fun ω => ((X ω, P ω), Z ω)) at hd
  unfold conditional at hchain ⊢
  linarith

/-- Giving an explicit code of length `N` for an observation, conditional on
the coarse label, costs at most `log N`. -/
theorem conditional_le_log_card_of_code (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} {N : ℕ} (code : Ω → Fin N)
    (hcode : Measurable code) (hY : Measurable Y)
    (decode : T → Fin N → S) (hdecode : ∀ ω, decode (Y ω) (code ω) = X ω) :
    conditional μ X Y ≤ Real.log N := by
  have hd := entropy_comp_le μ (hcode.prodMk hY)
    (fun p : Fin N × T => (decode p.2 p.1, p.2))
  change entropy μ (fun ω => (decode (Y ω) (code ω), Y ω)) ≤
    entropy μ (fun ω => (code ω, Y ω)) at hd
  simp_rw [hdecode] at hd
  have hc : conditional μ X Y ≤ conditional μ code Y := by
    unfold conditional
    linarith
  exact hc.trans ((conditional_le_entropy μ hcode hY).trans
    (by simpa using entropy_le_log_card μ code))

/-- The code only needs to recover the observation almost everywhere. -/
theorem conditional_le_log_card_of_ae_code (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} {N : ℕ} (code : Ω → Fin N)
    (hcode : Measurable code) (hY : Measurable Y)
    (decode : T → Fin N → S)
    (hdecode : (fun ω => decode (Y ω) (code ω)) =ᵐ[μ] X) :
    conditional μ X Y ≤ Real.log N := by
  rw [← conditional_congr_ae μ hdecode (Filter.EventuallyEq.rfl)]
  exact conditional_le_log_card_of_code μ code hcode hY decode (fun _ => rfl)

section FiniteSamples

variable [Fintype Ω] [MeasurableSingletonClass Ω] [Nonempty S]

open scoped Classical

/-- A list of at most `N` possible values of `X` for each `Y` is enough to
charge `log N` in conditional entropy. The lists need not vary continuously. -/
theorem conditional_le_log_of_lists (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) (list : T → Finset S) {N : ℕ}
    (hmem : ∀ ω, X ω ∈ list (Y ω))
    (hcard : ∀ y, (list y).card ≤ N) :
    conditional μ X Y ≤ Real.log N := by
  let code (ω : Ω) : Fin N :=
    Fin.castLE (by simpa using hcard (Y ω))
      ((Fintype.equivFin (list (Y ω))) ⟨X ω, hmem ω⟩)
  let decode (y : T) (k : Fin N) : S :=
    if hk : k.val < Fintype.card (list y) then
      ((Fintype.equivFin (list y)).symm ⟨k.val, hk⟩).val
    else Classical.choice (inferInstance : Nonempty S)
  apply conditional_le_log_card_of_code μ code Measurable.of_discrete
    Measurable.of_discrete decode
  intro ω
  have hk : (code ω).val < Fintype.card (list (Y ω)) :=
    ((Fintype.equivFin (list (Y ω))) ⟨X ω, hmem ω⟩).isLt
  simp only [decode, dite_eq_left hk]
  change ((Fintype.equivFin (list (Y ω))).symm
    ((Fintype.equivFin (list (Y ω))) ⟨X ω, hmem ω⟩)).val = X ω
  rw [Equiv.symm_apply_apply]

/-- The same list bound can discard null samples, as needed for tables with
zero entries and for geometry stated only on the positive support. -/
theorem conditional_le_log_of_ae_lists (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) (list : T → Finset S) {N : ℕ} (hN : 0 < N)
    (hmem : ∀ᵐ ω ∂μ, X ω ∈ list (Y ω))
    (hcard : ∀ y, (list y).card ≤ N) :
    conditional μ X Y ≤ Real.log N := by
  let code (ω : Ω) : Fin N :=
    if hm : X ω ∈ list (Y ω) then
      Fin.castLE (by simpa using hcard (Y ω))
        ((Fintype.equivFin (list (Y ω))) ⟨X ω, hm⟩)
    else ⟨0, hN⟩
  let decode (y : T) (k : Fin N) : S :=
    if hk : k.val < Fintype.card (list y) then
      ((Fintype.equivFin (list y)).symm ⟨k.val, hk⟩).val
    else Classical.choice (inferInstance : Nonempty S)
  apply conditional_le_log_card_of_ae_code μ code Measurable.of_discrete
    Measurable.of_discrete decode
  filter_upwards [hmem] with ω hm
  have hk : (code ω).val < Fintype.card (list (Y ω)) := by
    simpa only [code, dite_eq_left hm, Fin.val_castLE] using
      ((Fintype.equivFin (list (Y ω))) ⟨X ω, hm⟩).isLt
  dsimp only [decode]
  split_ifs
  simp only [code, dite_eq_left hm]
  change ((Fintype.equivFin (list (Y ω))).symm
    ((Fintype.equivFin (list (Y ω))) ⟨X ω, hm⟩)).val = X ω
  rw [Equiv.symm_apply_apply]

end FiniteSamples

end Submission.Lib.BR3PacketFinite.Information
