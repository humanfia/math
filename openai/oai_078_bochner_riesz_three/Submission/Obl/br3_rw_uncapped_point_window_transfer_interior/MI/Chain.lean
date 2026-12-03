/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/Chain.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Lib.BR3PacketFinite.Information

/-!
# Multiscale mutual information: chain rule and data processing

Finite-label consequences of the entropy API of
`Submission.Lib.BR3PacketFinite.Information` (lib contribution of x0111).

For a line label `Λ`, a point label `X` and nested coarse point labels
`pt 0, …, pt J` (the coarsest constant, each a function of the next finer one),

  `entropy Λ = conditional Λ X + mutualInformation Λ X`,
  `mutualInformation Λ (pt J) = ∑ i < J, information Λ (pt (i+1)) (pt i)`,

and each window term only decreases when the line label is replaced by a function
of the line and of the current coarse point label (`information_comp_le`). This is
the exact multiplicative transfer used for incidence counts: no uniformity of
coarse multiplicities is needed.
-/

open MeasureTheory ProbabilityTheory Real
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

variable {Ω S T U V : Type*} [MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V]
  [Fintype S] [Fintype T] [Fintype U] [Fintype V]
  [MeasurableSingletonClass S] [MeasurableSingletonClass T]
  [MeasurableSingletonClass U] [MeasurableSingletonClass V]

/-- Appending a label determined by `X` does not change the entropy of `X`. -/
theorem entropy_pair_of_det (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} (hX : Measurable X) (hY : Measurable Y)
    (f : S → T) (hf : ∀ ω, Y ω = f (X ω)) :
    entropy μ (fun ω => (X ω, Y ω)) = entropy μ X := by
  apply entropy_eq_of_maps μ (hX.prodMk hY) hX Prod.fst (fun s => (s, f s))
  · intro ω; rfl
  · intro ω; simp [hf ω]

omit [Fintype S] [Fintype T] [MeasurableSingletonClass S] [MeasurableSingletonClass T] in
/-- The entropy of a line label splits into its conditional entropy given the
point label and the mutual information. -/
theorem entropy_eq_conditional_add_mutual (μ : Measure Ω) (Λ : Ω → S) (X : Ω → T) :
    entropy μ Λ = conditional μ Λ X + mutualInformation μ Λ X := by
  unfold conditional mutualInformation
  ring

omit [Fintype S] [Fintype T] [Fintype U] [MeasurableSingletonClass S]
  [MeasurableSingletonClass T] in
/-- A constant label carries no entropy. -/
theorem entropy_const (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → U}
    (hc : ∀ ω ω', Z ω = Z ω') : entropy μ Z = 0 := by
  rcases isEmpty_or_nonempty Ω with hΩ | hne
  · exfalso
    have h := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.mpr hΩ, measure_empty] at h
    exact zero_ne_one h
  · obtain ⟨ω₀⟩ := hne
    have h1 : entropy μ Z = entropy μ (fun _ : Ω => Z ω₀) := by
      congr 1
      funext ω
      exact hc ω ω₀
    rw [h1]
    unfold entropy
    rw [Measure.map_const, measure_univ, one_smul]
    exact ProbabilityTheory.measureEntropy_dirac _

/-- A constant point label carries no mutual information. -/
theorem mutual_const (μ : Measure Ω) [IsProbabilityMeasure μ] {Λ : Ω → S} {Z : Ω → U}
    (hΛ : Measurable Λ) (hZ : Measurable Z) (hc : ∀ ω ω', Z ω = Z ω') :
    mutualInformation μ Λ Z = 0 := by
  rcases isEmpty_or_nonempty Ω with hΩ | hne
  · exfalso
    have h := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.mpr hΩ, measure_empty] at h
    exact zero_ne_one h
  · obtain ⟨ω₀⟩ := hne
    unfold mutualInformation
    rw [entropy_const μ hc, entropy_pair_of_det μ hΛ hZ (fun _ => Z ω₀)
      (fun ω => hc ω ω₀)]
    ring

/-- Conditional information of a finer label given a coarser one is the
increment of mutual information. -/
theorem information_eq_mutual_sub (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Λ : Ω → S} {Y : Ω → T} {Z : Ω → U}
    (hΛ : Measurable Λ) (hY : Measurable Y) (hZ : Measurable Z)
    (f : T → U) (hf : ∀ ω, Z ω = f (Y ω)) :
    information μ Λ Y Z = mutualInformation μ Λ Y - mutualInformation μ Λ Z := by
  have hYZ : entropy μ (fun ω => (Y ω, Z ω)) = entropy μ Y :=
    entropy_pair_of_det μ hY hZ f hf
  have hΛYZ : entropy μ (fun ω => (Λ ω, Y ω, Z ω)) = entropy μ (fun ω => (Λ ω, Y ω)) := by
    have h := entropy_pair_of_det μ (hΛ.prodMk hY) hZ (fun p : S × T => f p.2)
      (fun ω => hf ω)
    rw [← h]
    exact (entropy_assoc μ hΛ hY hZ).symm
  unfold information mutualInformation
  rw [hYZ, hΛYZ]
  ring

/-- Data processing for mutual information in the second argument. -/
theorem mutual_comp_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Λ : Ω → S} {Y : Ω → T} {Z : Ω → U}
    (hΛ : Measurable Λ) (hY : Measurable Y) (hZ : Measurable Z)
    (f : T → U) (hf : ∀ ω, Z ω = f (Y ω)) :
    mutualInformation μ Λ Z ≤ mutualInformation μ Λ Y := by
  have h := information_nonneg μ hΛ hY hZ
  rw [information_eq_mutual_sub μ hΛ hY hZ f hf] at h
  linarith

/-- Conditional data processing: replacing the first label by a function of it
and of the conditioning label cannot increase conditional information. -/
theorem information_comp_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Λ : Ω → S} {Y : Ω → T} {Z : Ω → U} {G : Ω → V}
    (hΛ : Measurable Λ) (hY : Measurable Y) (hZ : Measurable Z) (hG : Measurable G)
    (φ : S × U → V) (hφ : ∀ ω, G ω = φ (Λ ω, Z ω)) :
    information μ G Y Z ≤ information μ Λ Y Z := by
  -- the difference is a conditional information given `(G, Z)`
  have hGZ := hG.prodMk hZ
  have hnn := information_nonneg μ hΛ hY hGZ
  -- `(Λ, (G, Z))` and `(Λ, Z)` determine each other
  have e1 : entropy μ (fun ω => (Λ ω, (G ω, Z ω))) = entropy μ (fun ω => (Λ ω, Z ω)) := by
    apply entropy_eq_of_maps μ (hΛ.prodMk hGZ) (hΛ.prodMk hZ)
      (fun p : S × V × U => (p.1, p.2.2)) (fun p : S × U => (p.1, φ p, p.2))
    · intro ω; rfl
    · intro ω; simp [hφ ω]
  -- `(Λ, Y, (G, Z))` and `(Λ, Y, Z)` determine each other
  have e2 : entropy μ (fun ω => (Λ ω, Y ω, (G ω, Z ω))) =
      entropy μ (fun ω => (Λ ω, Y ω, Z ω)) := by
    apply entropy_eq_of_maps μ (hΛ.prodMk (hY.prodMk hGZ)) (hΛ.prodMk (hY.prodMk hZ))
      (fun p : S × T × V × U => (p.1, p.2.1, p.2.2.2))
      (fun p : S × T × U => (p.1, p.2.1, φ (p.1, p.2.2), p.2.2))
    · intro ω; rfl
    · intro ω; simp [hφ ω]
  -- `(Y, (G, Z))` and `(G, Y, Z)` are the same triple up to order
  have e3 : entropy μ (fun ω => (Y ω, (G ω, Z ω))) =
      entropy μ (fun ω => (G ω, Y ω, Z ω)) := by
    apply entropy_eq_of_maps μ (hY.prodMk hGZ) (hG.prodMk (hY.prodMk hZ))
      (fun p : T × V × U => (p.2.1, p.1, p.2.2))
      (fun p : V × T × U => (p.2.1, p.1, p.2.2))
    · intro ω; rfl
    · intro ω; rfl
  unfold information at hnn ⊢
  rw [e1, e2, e3] at hnn
  linarith

/-- The exact multiscale chain with zoomed window labels. The labels are
nested point labels `pt i`, `pt 0` is constant, and every window label `g i` is a
function of the line label and of `pt i`. -/
theorem mutual_ge_sum_windows (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Λ : Ω → S} (hΛ : Measurable Λ) (pt : ℕ → Ω → U) (hpt : ∀ i, Measurable (pt i))
    (g : ℕ → Ω → V) (hg : ∀ i, Measurable (g i)) (J : ℕ)
    (h0 : ∀ ω ω', pt 0 ω = pt 0 ω')
    (f : ℕ → U → U) (hf : ∀ i < J, ∀ ω, pt i ω = f i (pt (i + 1) ω))
    (φ : ℕ → S × U → V) (hφ : ∀ i < J, ∀ ω, g i ω = φ i (Λ ω, pt i ω)) :
    ∑ i ∈ Finset.range J, information μ (g i) (pt (i + 1)) (pt i) ≤
      mutualInformation μ Λ (pt J) := by
  have htel : ∀ K, K ≤ J → ∑ i ∈ Finset.range K, information μ Λ (pt (i + 1)) (pt i) =
      mutualInformation μ Λ (pt K) := by
    intro K hK
    induction K with
    | zero => simp [mutual_const μ hΛ (hpt 0) h0]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih (by omega),
        information_eq_mutual_sub μ hΛ (hpt (K + 1)) (hpt K) (f K) (hf K (by omega))]
      ring
  rw [← htel J le_rfl]
  apply Finset.sum_le_sum
  intro i hi
  exact information_comp_le μ hΛ (hpt (i + 1)) (hpt i) (hg i) (φ i)
    (hφ i (Finset.mem_range.mp hi))

/-- The entropy of a label is at most the logarithm of the size of its alphabet. -/
theorem entropy_le_log_card (μ : Measure Ω) (Λ : Ω → S) :
    entropy μ Λ ≤ Real.log (Fintype.card S) :=
  ProbabilityTheory.measureEntropy_le_log_card _

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
