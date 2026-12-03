/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicObservation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicCells
import Submission.Obl.br3_selected_profile_affine_block_laws.NestedTime
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsCongruence

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization
open Submission.Obl.br3_particle_predictable_angle_localization
open Submission.Obl.br3_isotropic_uniform_rate_gap

variable {n m : ℕ}

noncomputable def anisotropicPrefix (N : ℕ) (s : ℝ) (c : Fin m → ℝ) (R : Fin m → ℂ)
    (j : Fin m) : ℤ × (ℤ × ℤ) :=
  (dyadicTimeCell N (c j), gridIndex (16 * s) (R j))

noncomputable def anisotropicObservationDecode (N : ℕ) (s X : ℝ)
    (V A : Fin n → ℂ) (R : Fin m → ℂ) (i : Fin n) (q : ℤ × (ℤ × ℤ)) :
    (ℤ × (ℤ × ℤ)) × CoarseCell :=
  (q, anisotropicCell s X (dyadicTimeWidth N) ((q.1 : ℝ) / (2 : ℝ) ^ N)
    (angleFrame s R q.2) (V i) (A i))

noncomputable def anisotropicObservationRaw (N : ℕ) (s X : ℝ)
    (V A : Fin n → ℂ) (c : Fin m → ℝ) (R : Fin m → ℂ) (ω : Fin n × Fin m) :
    (ℤ × (ℤ × ℤ)) × CoarseCell :=
  anisotropicObservationDecode N s X V A R ω.1 (anisotropicPrefix N s c R ω.2)

noncomputable def anisotropicObservationAlphabet (N : ℕ) (s X : ℝ)
    (V A : Fin n → ℂ) (c : Fin m → ℝ) (R : Fin m → ℂ) :
    Finset ((ℤ × (ℤ × ℤ)) × CoarseCell) := by
  classical
  exact univ.image (anisotropicObservationRaw N s X V A c R)

abbrev AnisotropicObservation (N : ℕ) (s X : ℝ)
    (V A : Fin n → ℂ) (c : Fin m → ℝ) (R : Fin m → ℂ) :=
  ↥(anisotropicObservationAlphabet N s X V A c R)

local instance anisotropicObservationDecidableEq (N : ℕ) (s X : ℝ)
    (V A : Fin n → ℂ) (c : Fin m → ℝ) (R : Fin m → ℂ) :
    DecidableEq (AnisotropicObservation N s X V A c R) :=
  fun x y => decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm

noncomputable def anisotropicObservation (N : ℕ) (s X : ℝ)
    (V A : Fin n → ℂ) (c : Fin m → ℝ) (R : Fin m → ℂ) (ω : Fin n × Fin m) :
    AnisotropicObservation N s X V A c R := by
  classical
  exact ⟨anisotropicObservationRaw N s X V A c R ω, mem_image_of_mem _ (mem_univ ω)⟩

/-- Given the particle, the new localizer has exactly the partition of
its actual coarse time and angular prefix. -/
theorem anisotropicObservation_partition (N : ℕ) (s X : ℝ)
    (V A : Fin n → ℂ) (c : Fin m → ℝ) (R : Fin m → ℂ) (ω ω' : Fin n × Fin m) :
    (ω'.1, anisotropicObservation N s X V A c R ω') =
        (ω.1, anisotropicObservation N s X V A c R ω) ↔
      (ω'.1, anisotropicPrefix N s c R ω'.2) = (ω.1, anisotropicPrefix N s c R ω.2) := by
  constructor
  · intro h
    have hi := congrArg Prod.fst h
    have hp := congrArg (fun z => z.2.val.1) h
    exact Prod.ext hi hp
  · intro h
    have hi := congrArg Prod.fst h
    have hp := congrArg Prod.snd h
    exact Prod.ext hi (Subtype.ext (congrArg₂ (anisotropicObservationDecode N s X V A R) hi hp))

/-- The only conditional cost of the anisotropic localizer is the
ACTUAL angular prefix, conditioned on the original particle and time. -/
theorem anisotropicObservation_condEnt_eq (N : ℕ) (s X : ℝ)
    (V A : Fin n → ℂ) (c : Fin m → ℝ) (R : Fin m → ℂ) (p : Fin n × Fin m → ℝ) :
    Obs.condEnt p (anisotropicObservation N s X V A c R)
      (fun ω => (ω.1, dyadicTimeCell N (c ω.2))) =
    Obs.condEnt p (fun ω => gridIndex (16 * s) (R ω.2))
      (fun ω => (ω.1, dyadicTimeCell N (c ω.2))) := by
  unfold Obs.condEnt
  congr 1
  refine Obs.ent_congr p _ _ ?_
  intro ω ω'
  constructor
  · intro h
    have hJ := congrArg Prod.fst h
    have hbase := congrArg Prod.snd h
    exact Prod.ext (congrArg (fun q => q.val.1.2) hJ) hbase
  · intro h
    have hR := congrArg Prod.fst h
    have hbase := congrArg Prod.snd h
    have hi := congrArg Prod.fst hbase
    have htime := congrArg Prod.snd hbase
    have hprefix : anisotropicPrefix N s c R ω'.2 = anisotropicPrefix N s c R ω.2 :=
      Prod.ext htime hR
    refine Prod.ext ?_ hbase
    apply Subtype.ext
    exact congrArg₂ (anisotropicObservationDecode N s X V A R) hi hprefix

noncomputable def anisotropicObservationList (N : ℕ) (s X : ℝ)
    (V A : Fin n → ℂ) (c : Fin m → ℝ) (R z w : Fin m → ℂ) (j : Fin m) :
    Finset (AnisotropicObservation N s X V A c R) := by
  classical
  exact univ.filter fun q => q.val.1 = anisotropicPrefix N s c R j ∧
    q.val.2 ∈ anisotropicCellMenu s X (dyadicTimeWidth N) (c j) (dyadicTimeRep N (c j))
      (angleFrame s R (gridIndex (16 * s) (R j))) (z j) (w j)

theorem anisotropicObservationList_card (N : ℕ) (s X : ℝ)
    (V A : Fin n → ℂ) (c : Fin m → ℝ) (R z w : Fin m → ℂ) (j : Fin m) :
    (anisotropicObservationList N s X V A c R z w j).card ≤ 515 ^ 4 := by
  classical
  have hh := card_le_card_of_injOn
    (s := anisotropicObservationList N s X V A c R z w j)
    (t := anisotropicCellMenu s X (dyadicTimeWidth N) (c j) (dyadicTimeRep N (c j))
      (angleFrame s R (gridIndex (16 * s) (R j))) (z j) (w j))
    (fun q : AnisotropicObservation N s X V A c R => q.val.2)
    (fun q hq => (mem_filter.mp hq).2.2) (by
      intro q hq q' hq' heq
      apply Subtype.ext
      exact Prod.ext ((mem_filter.mp hq).2.1.trans (mem_filter.mp hq').2.1.symm) heq)
  exact hh.trans_eq (anisotropicCellMenu_card _ _ _ _ _ _ _ _)

theorem anisotropicObservation_mem_list {s X Y U : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hX : 0 < X) (N : ℕ) (V A : Fin n → ℂ) (c : Fin m → ℝ)
    (R z w : Fin m → ℂ) (hR : ∀ j, ‖R j‖ = 1)
    (hYX : Y ≤ X * s) (hUP : U ≤ dyadicTimeWidth N)
    (ω : Fin n × Fin m)
    (hcompat : InRectangle (V ω.1) (z ω.2) (R ω.2) X Y ∧
      InRectangle (A ω.1 + c ω.2 • V ω.1) (w ω.2) (R ω.2) (X * U) (Y * U)) :
    anisotropicObservation N s X V A c R ω ∈ anisotropicObservationList N s X V A c R z w ω.2 := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _, rfl, ?_⟩
  have htime := dyadicTimeRep_bounds N (c ω.2)
  have hshift : |dyadicTimeRep N (c ω.2) - c ω.2| ≤ dyadicTimeWidth N :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hrr : R ω.2 * star (R ω.2) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hR ω.2]
    norm_num
  have hsin : |(R ω.2 * star (R ω.2)).im| ≤ 16 * s := by
    rw [hrr]
    simp only [Complex.one_im, abs_zero]
    positivity
  have hangle := angleFrame_sine (hR ω.2) hsin (angleFrame_close hs R ω.2)
  exact anisotropicCell_mem_menu hs hs1 hX (dyadicTimeWidth_pos N)
    (angleFrame_norm s R hR _) (hR ω.2) hangle hYX hUP hshift hcompat.1 hcompat.2

/-- The earlier anisotropic aperture has bounded ambiguity given the
final label, independently of both finite alphabets and precision. -/
theorem anisotropicObservation_condEnt_le {s X Y U : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hX : 0 < X) (N : ℕ) (V A : Fin n → ℂ) (c : Fin m → ℝ)
    (R z w : Fin m → ℂ) (hR : ∀ j, ‖R j‖ = 1)
    (hYX : Y ≤ X * s) (hUP : U ≤ dyadicTimeWidth N)
    (p : Fin n × Fin m → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hcompat : ∀ ω, 0 < p ω →
      InRectangle (V ω.1) (z ω.2) (R ω.2) X Y ∧
      InRectangle (A ω.1 + c ω.2 • V ω.1) (w ω.2) (R ω.2) (X * U) (Y * U)) :
    Obs.condEnt p (anisotropicObservation N s X V A c R) Prod.snd ≤ Real.log (515 ^ 4 : ℕ) := by
  classical
  have hh := Obs.condEnt_le_log_of_card hp (anisotropicObservation N s X V A c R) Prod.snd
    (N := (515 ^ 4 : ℕ)) (by
      intro ω hω
      have hsub : (univ.filter (fun ω' => 0 < p ω' ∧ ω'.2 = ω.2)).image
          (anisotropicObservation N s X V A c R) ⊆ anisotropicObservationList N s X V A c R z w ω.2 := by
        intro q hq
        obtain ⟨ω', hω', rfl⟩ := mem_image.mp hq
        have hω' := (mem_filter.mp hω').2
        rw [← hω'.2]
        exact anisotropicObservation_mem_list hs hs1 hX N V A c R z w hR hYX hUP ω' (hcompat ω' hω'.1)
      exact_mod_cast (card_le_card hsub).trans (anisotropicObservationList_card N s X V A c R z w ω.2))
  simpa only [hp1, mul_one] using hh

end Submission.Obl.br3_selected_profile_affine_block_laws
