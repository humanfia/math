/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CommonApertureCode.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/CommonApertureCode.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CommonApertureGeometry
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteObservations
import Submission.Lib.BR3ApertureCoherence.FiniteLawScores

namespace Submission.Obl.br3_selected_profile_affine_block_laws

set_option maxRecDepth 8192

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_particle_predictable_angle_localization

abbrev CommonApertureRefinement := (Fin 256 × Fin 256) × (Fin 256 × Fin 256)

/-- The actual finite image of a common angular cell and its exact-width
refinement. Time remains part of the label. -/
structure CommonApertureCode {N k : ℕ} (s B P : ℝ)
    (θ V W : Fin N → ℂ) (actualTime : Fin N → Fin k) where
  m : ℕ
  obs : Fin N → Fin m
  time : Fin m → Fin k
  cell : Fin m → RowCell
  refinement : Fin m → CommonApertureRefinement
  decode_injective : Function.Injective (fun j => (time j, cell j, refinement j))
  time_eq : ∀ ω, time (obs ω) = actualTime ω
  cell_eq : ∀ ω, cell (obs ω) = commonApertureCell s B P θ V W ω
  compat : ∀ ω,
    let x := cell (obs ω)
    let Q := angleFrame s θ x.1
    InRectangle (V ω) (commonApertureCoverCenter s B Q x.2.1 (refinement (obs ω)).1)
        Q B (B * s) ∧
      InRectangle (W ω) (commonApertureCoverCenter s P Q x.2.2 (refinement (obs ω)).2)
        Q P (P * s)

/-- Construct every label from the finite image of the samples, with no
cardinality assumption on the particle population. -/
noncomputable def makeCommonApertureCode {N k : ℕ} {s B P : ℝ}
    (hs : 0 < s) (hB : 0 < B) (hP : 0 < P)
    (θ V W : Fin N → ℂ) (hθ : ∀ ω, ‖θ ω‖ = 1) (time : Fin N → Fin k) :
    CommonApertureCode s B P θ V W time := by
  classical
  let cell := commonApertureCell s B P θ V W
  have hcover (ω : Fin N) := commonApertureCell_cover hs hB hP θ V W hθ (cell ω) ω rfl
  choose refinement href using hcover
  let values := univ.image (fun ω => (time ω, cell ω, refinement ω))
  let D := {v // v ∈ values}
  let E := (Fintype.equivFin D).symm
  let d (ω : Fin N) : D := ⟨(time ω, cell ω, refinement ω), mem_image.mpr ⟨ω, mem_univ _, rfl⟩⟩
  let obs := fun ω => E.symm (d ω)
  have hdecode (ω : Fin N) : E (obs ω) = d ω := E.apply_symm_apply (d ω)
  exact
    { m := Fintype.card D
      obs := obs
      time := fun j => (E j).val.1
      cell := fun j => (E j).val.2.1
      refinement := fun j => (E j).val.2.2
      decode_injective := by
        intro j l h
        apply E.injective
        apply Subtype.ext
        exact h
      time_eq := fun ω => by simp only [hdecode]; rfl
      cell_eq := fun ω => by simp only [hdecode]; rfl
      compat := fun ω => by simpa only [hdecode] using href ω }

namespace CommonApertureCode

noncomputable def frame {N k : ℕ} {s B P : ℝ} {θ V W : Fin N → ℂ}
    {time : Fin N → Fin k} (C : CommonApertureCode s B P θ V W time) (j : Fin C.m) : ℂ :=
  angleFrame s θ (C.cell j).1

noncomputable def velocityCenter {N k : ℕ} {s B P : ℝ} {θ V W : Fin N → ℂ}
    {time : Fin N → Fin k} (C : CommonApertureCode s B P θ V W time) (j : Fin C.m) : ℂ :=
  commonApertureCoverCenter s B (C.frame j) (C.cell j).2.1 (C.refinement j).1

noncomputable def positionCenter {N k : ℕ} {s B P : ℝ} {θ V W : Fin N → ℂ}
    {time : Fin N → Fin k} (C : CommonApertureCode s B P θ V W time) (j : Fin C.m) : ℂ :=
  commonApertureCoverCenter s P (C.frame j) (C.cell j).2.2 (C.refinement j).2


/-- Either original aperture predicts the ENTIRE constructed common label,
including its time and exact-width cover index, at a fixed entropy cost. -/
theorem conditional_entropy {N k M : ℕ} {s B P : ℝ} {θ V W : Fin N → ℂ}
    {time : Fin N → Fin k} (C : CommonApertureCode s B P θ V W time)
    (μ : MeasureTheory.Measure (Fin N)) [MeasureTheory.IsProbabilityMeasure μ]
    (hs : 0 < s) (hs1 : s ≤ 1) (hB : 0 < B) (hP : 0 < P)
    (hθ : ∀ ω, ‖θ ω‖ = 1) (Y : Fin N → Fin M) (originalTime : Fin M → Fin k)
    (r z w : Fin M → ℂ) (hr : ∀ j, ‖r j‖ = 1)
    (htime : ∀ᵐ ω ∂μ, time ω = originalTime (Y ω))
    (hgeom : ∀ᵐ ω ∂μ, |(r (Y ω) * star (θ ω)).im| ≤ 16 * s ∧
      InRectangle (V ω) (z (Y ω)) (r (Y ω)) B (B * s) ∧
      InRectangle (W ω) (w (Y ω)) (r (Y ω)) P (P * s)) :
    Submission.Lib.BR3PacketFinite.Information.conditional μ C.obs Y ≤
      Real.log (3543122 * 256 ^ 4 : ℕ) := by
  classical
  have : Nonempty (Fin C.m) := (MeasureTheory.nonempty_of_isProbabilityMeasure μ).map C.obs
  let spatialMenu (j : Fin M) := rowMenu s θ (r j)
    (Submission.Obl.br3_fixed_shape_cap_standardization.rescale B 0 (z j))
    (Submission.Obl.br3_fixed_shape_cap_standardization.rescale P 0 (w j))
  let menu (j : Fin M) : Finset (Fin C.m) := univ.filter (fun l =>
    C.time l = originalTime j ∧ C.cell l ∈ spatialMenu j)
  have hK : Fintype.card CommonApertureRefinement = 256 ^ 4 := by
    norm_num [CommonApertureRefinement]
  have hcard (j : Fin M) : (menu j).card ≤ 3543122 * 256 ^ 4 := by
    calc
      (menu j).card = ((menu j).image (fun l => (C.time l, C.cell l, C.refinement l))).card :=
        (card_image_of_injective _ C.decode_injective).symm
      _ ≤ ({originalTime j} ×ˢ (spatialMenu j ×ˢ (univ.image C.refinement))).card := by
        apply card_le_card
        intro x hx
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
        have hhl := (mem_filter.mp hl).2
        apply mem_product.mpr
        refine ⟨mem_singleton.mpr hhl.1, ?_⟩
        apply mem_product.mpr
        constructor
        · exact hhl.2
        · exact mem_image.mpr ⟨l, mem_univ _, rfl⟩
      _ = (spatialMenu j).card * (univ.image C.refinement).card := by
        simp only [card_product, card_singleton, one_mul]
      _ ≤ (spatialMenu j).card * 256 ^ 4 := by
        apply Nat.mul_le_mul_left
        simpa only [hK] using (card_le_univ (univ.image C.refinement))
      _ ≤ 3543122 * 256 ^ 4 := Nat.mul_le_mul_right _ (rowMenu_card _ _ _ _ _)
  apply Submission.Lib.BR3PacketFinite.Information.conditional_le_log_of_ae_lists
    μ C.obs Y menu (by positivity) _ hcard
  filter_upwards [htime, hgeom] with ω htimeω hg
  apply mem_filter.mpr
  refine ⟨mem_univ _, (C.time_eq ω).trans htimeω, ?_⟩
  rw [C.cell_eq ω]
  exact commonApertureCell_mem_menu hs hs1 hB hP θ V W hθ (hr _) ω hg.1 hg.2.1 hg.2.2

/-- The constructed common code is a genuine aperture observation on any
probability law on the samples, with the original particle coordinates. -/
noncomputable def toAperture {n N k : ℕ} {ρ b v t L : ℝ}
    (hρ : 0 < ρ) (hb : 0 ≤ b) (hv : 0 ≤ v) (hL : b + v + t ≤ L)
    (p : Fin N → ℝ) (T : Fin N → Fin n) (time : Fin N → Fin k)
    (τ : Fin k → ℝ) (V A₀ : Fin n → ℂ) (θ : Fin N → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : (∑ ω, p ω) = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) (hθ : ∀ ω, ‖θ ω‖ = 1)
    (hτ : ∀ j, τ j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j l, τ j ≠ τ l → ρ ^ t ≤ |τ j - τ l|)
    (C : CommonApertureCode (ρ ^ v) (ρ ^ b) (ρ ^ (b + t)) θ
      (fun ω => V (T ω)) (fun ω => A₀ (T ω) + τ (time ω) • V (T ω)) time) :
    ApertureData ρ t L := by
  apply apertureOfFiniteLaw p T C.obs V A₀ (fun _ => b) (fun _ => b + v)
    (fun j => τ (C.time j)) C.frame C.velocityCenter C.positionCenter hp hprob hnorm
  · intro j
    exact ⟨hb, by linarith, hL, hτ _, angleFrame_norm _ θ hθ _⟩
  · intro j l h
    exact hsep (C.time j) (C.time l) h
  · intro ω _
    simpa only [velocityCenter, positionCenter, frame, C.time_eq, Real.rpow_add hρ,
      mul_comm, mul_left_comm, mul_assoc] using C.compat ω

/-- The actual common aperture has exactly its common-observation
information score on the original finite law and physical-time code. -/
theorem toAperture_score {n N k : ℕ} {ρ b v t L γ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b) (hv : 0 ≤ v) (hL : b + v + t ≤ L)
    (p : Fin N → ℝ) (T : Fin N → Fin n) (time : Fin N → Fin k)
    (τ : Fin k → ℝ) (hinj : Function.Injective τ) (V A₀ : Fin n → ℂ) (θ : Fin N → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : (∑ ω, p ω) = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2) (hθ : ∀ ω, ‖θ ω‖ = 1)
    (hτ : ∀ j, τ j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j l, τ j ≠ τ l → ρ ^ t ≤ |τ j - τ l|)
    (C : CommonApertureCode (ρ ^ v) (ρ ^ b) (ρ ^ (b + t)) θ
      (fun ω => V (T ω)) (fun ω => A₀ (T ω) + τ (time ω) • V (T ω)) time) :
    (C.toAperture hρ hb hv hL p T time τ V A₀ θ hp hprob hnorm hθ hτ hsep).score γ =
      apertureWeight γ b (b + v) -
        Submission.Lib.BR3PacketFinite.Information.mutualInformation
          (Submission.Lib.BR3PacketFinite.Information.tableMeasure p) T C.obs / Real.log (1 / ρ) +
        2 * Submission.Lib.BR3PacketFinite.Information.conditional
          (Submission.Lib.BR3PacketFinite.Information.tableMeasure p) time T / Real.log (1 / ρ) := by
  have hshape (j : Fin C.m) : 0 ≤ b ∧ b ≤ b + v ∧ b + v + t ≤ L ∧
      τ (C.time j) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖C.frame j‖ = 1 :=
    ⟨hb, by linarith, hL, hτ _, angleFrame_norm _ θ hθ _⟩
  have hsep' (j l : Fin C.m) (hjl : τ (C.time j) ≠ τ (C.time l)) :
      ρ ^ t ≤ |τ (C.time j) - τ (C.time l)| := hsep _ _ hjl
  have hcompat (ω : Fin N) (_ : 0 < p ω) :
      InRectangle (V (T ω)) (C.velocityCenter (C.obs ω)) (C.frame (C.obs ω))
        (ρ ^ b) (ρ ^ (b + v)) ∧
      InRectangle (A₀ (T ω) + τ (C.time (C.obs ω)) • V (T ω))
        (C.positionCenter (C.obs ω)) (C.frame (C.obs ω))
        (ρ ^ (b + t)) (ρ ^ (b + v + t)) := by
    simpa only [velocityCenter, positionCenter, frame, C.time_eq, Real.rpow_add hρ,
      mul_comm, mul_left_comm, mul_assoc] using C.compat ω
  have hh := Submission.Lib.BR3ApertureCoherence.apertureOfFiniteLaw_information_score
    (γ := γ) hρ hρ1 p T C.obs C.time τ hinj V A₀ (fun _ => b) (fun _ => b + v)
    C.frame C.velocityCenter C.positionCenter hp hprob hnorm hshape hsep' hcompat
  have hmean : (∑ ω, p ω * apertureWeight γ b (b + v)) = apertureWeight γ b (b + v) := by
    rw [← sum_mul, hprob, one_mul]
  rw [hmean, show C.time ∘ C.obs = time from funext C.time_eq] at hh
  exact hh

end CommonApertureCode

end Submission.Obl.br3_selected_profile_affine_block_laws
