-- Adapted from: here:o163
-- Own code of x0596, developed in Submission/Obl/br3_eps_regular_pin_chart/CloudLaws.lean.
import Mathlib
import Submission.Lib.BR3PacketScore.ScoreLogSum

set_option linter.unusedSectionVars false

/-!
# Actual laws of retained pin clouds

The finite sample space keeps the fine-line label. Quantization sums the actual
weights of all its preimages. A restriction is normalized by its actual mass;
the estimates below explicitly pay the ratio between the old and retained mass.
-/

namespace Submission.Lib.BR3CloudSelection

open Finset
open Submission.Lib.BR3PacketScore (fiberSum sum_eq_sum_fiberSum fiberSum_nonneg)

section Push

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- The actual normalized pushforward of a finite, possibly nonuniform law. -/
noncomputable def normalizedPush (A : Finset X) (f : X → Y) (p : X → ℝ) (y : Y) : ℝ :=
  fiberSum A f p y / ∑ x ∈ A, p x

theorem normalizedPush_nonneg (A : Finset X) (f : X → Y) (p : X → ℝ)
    (hp : ∀ x ∈ A, 0 ≤ p x) (y : Y) : 0 ≤ normalizedPush A f p y :=
  div_nonneg (fiberSum_nonneg hp y) (sum_nonneg hp)

/-- Every quantization fiber is summed, so total mass is preserved. -/
theorem sum_normalizedPush (A : Finset X) (f : X → Y) (p : X → ℝ)
    (hA : 0 < ∑ x ∈ A, p x) :
    ∑ y ∈ A.image f, normalizedPush A f p y = 1 := by
  simp only [normalizedPush, ← sum_div, ← sum_eq_sum_fiberSum]
  exact div_self hA.ne'

/-- An event in the quantized law has exactly its original preimage mass. -/
theorem sum_normalizedPush_filter (A : Finset X) (f : X → Y) (p : X → ℝ)
    (V : Y → Prop) [DecidablePred V] :
    ∑ y ∈ (A.image f).filter V, normalizedPush A f p y =
      (∑ x ∈ A.filter (fun x => V (f x)), p x) / ∑ x ∈ A, p x := by
  simp only [normalizedPush, ← sum_div]
  congr 1
  unfold fiberSum
  rw [sum_fiberwise_eq_sum_filter]
  congr 1
  ext x
  simp only [mem_filter]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · exact fun h => ⟨h.1, mem_image_of_mem f h.1, h.2⟩

/-- Conditioning costs the reciprocal of the actual retained fraction. -/
theorem normalizedPush_event_le (A B : Finset X) (f : X → Y) (p : X → ℝ)
    (hp : ∀ x ∈ A, 0 ≤ p x) (hBA : B ⊆ A)
    {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C)
    (hB : 0 < ∑ x ∈ B, p x)
    (hret : θ * (∑ x ∈ A, p x) ≤ ∑ x ∈ B, p x)
    (V : Y → Prop) [DecidablePred V]
    (hbound : (∑ x ∈ A.filter (fun x => V (f x)), p x) ≤
      C * ∑ x ∈ A, p x) :
    ∑ y ∈ (B.image f).filter V, normalizedPush B f p y ≤ C / θ := by
  rw [sum_normalizedPush_filter, div_le_iff₀ hB]
  have hsub : (∑ x ∈ B.filter (fun x => V (f x)), p x) ≤
      ∑ x ∈ A.filter (fun x => V (f x)), p x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hBA)
      (fun x hx _ => hp x (mem_filter.mp hx).1)
  have hcost := mul_le_mul_of_nonneg_left hret (div_nonneg hC hθ.le)
  have heq : C / θ * (θ * ∑ x ∈ A, p x) = C * ∑ x ∈ A, p x := by
    field_simp
  rw [heq] at hcost
  exact hsub.trans (hbound.trans hcost)

end Push

section Clouds

variable {L E F : Type*} [DecidableEq L] [DecidableEq E] [DecidableEq F]

/-- Weighted mass of a family of clouds; a point assigned to two fine lines
has two different incidence labels. -/
noncomputable def cloudMass (W : Finset L) (Q : L → Finset E) (w : L → ℝ) : ℝ :=
  ∑ l ∈ W, w l * (Q l).card

/-- Support of the actual pushforward of the labeled cloud family. -/
noncomputable def cloudSupport (W : Finset L) (Q : L → Finset E) (f : L → E → F) :
    Finset F := (W.sigma Q).image (fun lx => f lx.1 lx.2)

/-- The actual cloud law, mixing the fine lines with their retained masses. -/
noncomputable def cloudPush (W : Finset L) (Q : L → Finset E)
    (w : L → ℝ) (f : L → E → F) : F → ℝ :=
  normalizedPush (W.sigma Q) (fun lx => f lx.1 lx.2) (fun lx => w lx.1)

theorem cloudMass_eq_sum_labels (W : Finset L) (Q : L → Finset E) (w : L → ℝ) :
    cloudMass W Q w = ∑ lx ∈ W.sigma Q, w lx.1 := by
  simp [cloudMass, sum_sigma, mul_comm]

theorem cloudPush_nonneg (W : Finset L) (Q : L → Finset E)
    (w : L → ℝ) (f : L → E → F) (hw : ∀ l ∈ W, 0 ≤ w l) (y : F) :
    0 ≤ cloudPush W Q w f y := by
  apply normalizedPush_nonneg
  intro lx hlx
  exact hw lx.1 (mem_sigma.mp hlx).1

theorem sum_cloudPush (W : Finset L) (Q : L → Finset E)
    (w : L → ℝ) (f : L → E → F) (hM : 0 < cloudMass W Q w) :
    ∑ y ∈ cloudSupport W Q f, cloudPush W Q w f y = 1 := by
  apply sum_normalizedPush
  rwa [← cloudMass_eq_sum_labels]

/-- Whole-line mixing preserves the own exponent of every input cloud.
A later restriction to `S l` pays its actual total weighted retention `θ`.
The chart or quantization map may depend on the fine line. -/
theorem cloudPush_event_le (W : Finset L) (Q S : L → Finset E)
    (w : L → ℝ) (f : L → E → F) (hw : ∀ l ∈ W, 0 ≤ w l)
    (hSQ : ∀ l ∈ W, S l ⊆ Q l)
    {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C)
    (hM : 0 < cloudMass W S w) (hret : θ * cloudMass W Q w ≤ cloudMass W S w)
    (V : F → Prop) [DecidablePred V]
    (hbound : ∀ l ∈ W,
      (((Q l).filter (fun x => V (f l x))).card : ℝ) ≤ C * (Q l).card) :
    ∑ y ∈ (cloudSupport W S f).filter V, cloudPush W S w f y ≤ C / θ := by
  apply normalizedPush_event_le (W.sigma Q) (W.sigma S)
    (fun lx => f lx.1 lx.2) (fun lx => w lx.1)
  · intro lx hlx
    exact hw lx.1 (mem_sigma.mp hlx).1
  · intro lx hlx
    obtain ⟨hl, hx⟩ := mem_sigma.mp hlx
    exact mem_sigma.mpr ⟨hl, hSQ lx.1 hl hx⟩
  · exact hθ
  · exact hC
  · rwa [← cloudMass_eq_sum_labels]
  · simpa only [← cloudMass_eq_sum_labels] using hret
  · have heq : (W.sigma Q).filter (fun lx => V (f lx.1 lx.2)) =
        W.sigma (fun l => (Q l).filter (fun x => V (f l x))) := by
      ext lx
      simp only [mem_filter, mem_sigma]
      tauto
    rw [heq, sum_sigma]
    simp only [sum_const, nsmul_eq_mul]
    calc
      _ ≤ ∑ l ∈ W, w l * (C * (Q l).card) := by
        apply sum_le_sum
        intro l hl
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hbound l hl) (hw l hl)
      _ = C * ∑ lx ∈ W.sigma Q, w lx.1 := by
        rw [← cloudMass_eq_sum_labels]
        unfold cloudMass
        rw [mul_sum]
        apply sum_congr rfl
        intro l _
        ring

/-- In power notation the cloud tolerance and conditioning loss add. -/
theorem cloudPush_event_rpow (W : Finset L) (Q S : L → Finset E)
    (w : L → ℝ) (f : L → E → F) (hw : ∀ l ∈ W, 0 ≤ w l)
    (hSQ : ∀ l ∈ W, S l ⊆ Q l) {ρ τ α B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hM : 0 < cloudMass W S w)
    (hret : ρ ^ α * cloudMass W Q w ≤ cloudMass W S w)
    (V : F → Prop) [DecidablePred V]
    (hbound : ∀ l ∈ W,
      (((Q l).filter (fun x => V (f l x))).card : ℝ) ≤
        (ρ ^ (-τ) * B) * (Q l).card) :
    ∑ y ∈ (cloudSupport W S f).filter V, cloudPush W S w f y ≤
      ρ ^ (-τ - α) * B := by
  have h := cloudPush_event_le W Q S w f hw hSQ
    (Real.rpow_pos_of_pos hρ α) (mul_nonneg (Real.rpow_nonneg hρ.le _) hB)
    hM hret V hbound
  convert h using 1
  rw [Real.rpow_sub hρ]
  ring

end Clouds

end Submission.Lib.BR3CloudSelection
