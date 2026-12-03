import Submission.Obl.br3_regular_iterated_sumset_saturation.Grid
import Submission.Obl.br3_regular_iterated_sumset_saturation.EntropyAssembly

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

open Finset
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Entropy of an integer observation bounds the size of any finite set supporting it. -/
theorem rpow_card_ge_of_entropy {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (S : Ω → ℤ) (T : Finset ℤ) (hT : T.Nonempty) (hsupport : ∀ ω, S ω ∈ T)
    (a : ℝ) (hentropy : a * Real.log 2 ≤ Obs.ent P S) :
    (2 : ℝ) ^ a ≤ (T.card : ℝ) := by
  have hcard : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hupper : Obs.ent P S ≤ Real.log (T.card : ℝ) := by
    apply Obs.ent_le_log_of_card hP hP1 S
    exact_mod_cast card_le_card (show (univ.filter (fun ω => 0 < P ω)).image S ⊆ T from by
      intro z hz
      obtain ⟨ω, _, rfl⟩ := mem_image.mp hz
      exact hsupport ω)
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply (Real.le_log_iff_exp_le hcard).mp
  simpa only [mul_comm] using hentropy.trans hupper

/-- The block entropy loss and the one initial block are absorbed by the two
errors allowed in the cardinality exponent. -/
theorem rpow_card_ge_of_block_increments {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (S : Ω → ℤ) (T : Finset ℤ) (hT : T.Nonempty) (hsupport : ∀ ω, S ω ∈ T)
    (m l : ℕ) (H : Finset ℕ) (hH : H ⊆ range l)
    (e K : ℝ) (he : 0 < e) (he1 : e < 1)
    (hK : K ≤ e * m * Real.log 2) (hdepth : 1 ≤ e * l)
    (hgood : ∀ j ∈ H, j ≠ 0 →
      (m : ℝ) * Real.log 2 - K ≤
        Obs.condEnt P (fun ω => blockIndex m l j (S ω))
          (fun ω => blockIndex m l (j - 1) (S ω))) :
    (2 : ℝ) ^ ((1 - e) * m * H.card - e * m * l) ≤ (T.card : ℝ) := by
  let F : ℕ → Ω → ℤ := fun j ω => blockIndex m l j (S ω)
  let L : ℝ := (1 - e) * m * Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hlocal : ∀ j ∈ H, j ≠ 0 → L ≤ Obs.condEnt P (F j) (F (j - 1)) := by
    intro j hj hj0
    have hjgood := hgood j hj hj0
    change L ≤ Obs.condEnt P (fun ω => blockIndex m l j (S ω))
      (fun ω => blockIndex m l (j - 1) (S ω))
    dsimp only [L]
    nlinarith only [hK, hjgood]
  have hent := entropy_ge_selected_increments P hP hP1 F
    (fun k j hkj ω ω' h => blockIndex_nested m l k j hkj h) l H hH L hL hlocal
  have hFl : F l = S := by
    funext ω
    exact blockIndex_terminal m l (S ω)
  rw [hFl] at hent
  have hbudget : L ≤ e * m * l * Real.log 2 := by
    have hcoefficient : 1 - e ≤ e * l := by linarith only [hdepth, he]
    have hm := mul_le_mul_of_nonneg_right hcoefficient
      (show 0 ≤ (m : ℝ) * Real.log 2 by positivity)
    dsimp only [L]
    nlinarith only [hm]
  apply rpow_card_ge_of_entropy P hP hP1 S T hT hsupport
  calc
    ((1 - e) * m * H.card - e * m * l) * Real.log 2
        ≤ (H.card : ℝ) * L - L := by dsimp only [L] at hbudget ⊢; nlinarith only [hbudget]
    _ ≤ Obs.ent P S := hent

end Submission.Obl.br3_regular_iterated_sumset_saturation
