import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedClassSites
import Submission.Obl.br3_critical_packet_forced_root_reduction.IsotropicRowCredit
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.CurrentIsotropicRows

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketPreparation
open Submission.Lib.BR3PacketFinite.Information (fiberMass)

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r 0 floorPower C Q E Kenergy H)

/-- Actual outgoing geometric credit of the canonical isotropic law.
The law is the current mixture of the literal prepared retained classes;
its fine index is the next test's own absolute natural velocity bin. -/
theorem prepared_isotropic_row_credit (hS : S.InClass B)
    {γ K h R' : ℝ} (hd : S.t - r = 2 * h) (hR' : 0 ≤ R')
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ)
    {Bₑ : ClassBounds} (hearlier : (F.earlierSystem color).InClass Bₑ)
    (hroot : S.RootBoundedS γ K)
    (shift : GeometricIndex S r 0 → Fin 16)
    (off : GeometricIndex S r 0 → Fin 4 → ℝ) {q : ℕ}
    (π : (GeometricIndex S r 0 × Fin q) → ℝ) (hπ : ∀ j, 0 ≤ π j)
    (whole : ∀ j : GeometricIndex S r 0 × Fin q, Finset (Fin (F.roots j.1).n))
    (lev : GeometricIndex S r 0 × Fin q → ℕ) (b : ℕ)
    {N : ℕ} (p : Fin (Fintype.card F.EarlierIndex) → Fin N → ℝ)
    (ap : Fin N → Aperture) (hp : (F.earlierSystem color).EndpointLaw p ap)
    (hrow : ∀ O, (∑ a, p O a) = ∑ a : Fin q, π ((F.earlierRoot O).1, a) *
      (@ite ℝ ((F.earlierRoot O).2 ∈ FiberSubdivision.subclass 2 (whole ((F.earlierRoot O).1, a))
          (PacketSystem.atomCell (F.localSystem (F.earlierRoot O).1)
            (F.preparedWidth R' (F.earlierRoot O).1) (shift (F.earlierRoot O).1)
            (off (F.earlierRoot O).1))
          (PacketSystem.cellBin (F.localSystem (F.earlierRoot O).1) LinearIsometry.id
            (fun q => geometricVelocity S r 0 (F.earlierRoot O).1 q))
          (lev ((F.earlierRoot O).1, a)) b) (Classical.propDecidable _)
        (1 / ((FiberSubdivision.subclass 2 (whole ((F.earlierRoot O).1, a))
          (PacketSystem.atomCell (F.localSystem (F.earlierRoot O).1)
            (F.preparedWidth R' (F.earlierRoot O).1) (shift (F.earlierRoot O).1)
            (off (F.earlierRoot O).1))
          (PacketSystem.cellBin (F.localSystem (F.earlierRoot O).1) LinearIsometry.id
            (fun q => geometricVelocity S r 0 (F.earlierRoot O).1 q))
          (lev ((F.earlierRoot O).1, a)) b).card : ℝ)) 0)) :
    IsotropicGeometricCredit ⟨F.earlierSystem color, K, N, p, ap⟩
      ((b : ℝ) * Real.log 2 / S.ℓ) (Real.log 2 / S.ℓ) h (64 * (2 * R' + 1)) := by
  classical
  let T : ScoreTest := ⟨F.earlierSystem color, K, N, p, ap⟩
  let ret := fun j : GeometricIndex S r 0 × Fin q => FiberSubdivision.subclass 2 (whole j)
    (PacketSystem.atomCell (F.localSystem j.1) (F.preparedWidth R' j.1) (shift j.1) (off j.1))
    (PacketSystem.cellBin (F.localSystem j.1) LinearIsometry.id
      (fun q => geometricVelocity S r 0 j.1 q)) (lev j) b
  let cls := fun j : GeometricIndex S r 0 × Fin q => F.classSites j.1 (ret j)
  let coarse := F.preparedCoarseKey R' shift off
  have hT : T.Valid Bₑ γ := ⟨hearlier,
    (PacketSystem.rootBoundedS_of_sameInput (F.earlierSystem_sameInput color)).mpr hroot, hp⟩
  have hrow' : (fun O => ∑ a, T.law O a) = Cell.classMixture π cls := by
    funext O
    have h0 : (∑ a, p O a) = ∑ a : Fin q, π ((F.earlierRoot O).1, a) *
        @ite ℝ ((F.earlierRoot O).2 ∈ ret ((F.earlierRoot O).1, a))
          (Classical.propDecidable _) (1 / ((ret ((F.earlierRoot O).1, a)).card : ℝ)) 0 := hrow O
    have h01 : (∑ a, p O a) = ∑ a : Fin q, π ((F.earlierRoot O).1, a) *
        (if (F.earlierRoot O).2 ∈ ret ((F.earlierRoot O).1, a) then
          1 / ((ret ((F.earlierRoot O).1, a)).card : ℝ) else 0) := by
      convert h0 using 1
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> first | rfl | contradiction
    have hh := F.physical_rows_eq_class_mixture π ret O
    change (∑ a, p O a) = Cell.classMixture π cls O
    rw [h01, hh]
    unfold Cell.classMixture
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [cls]
    split_ifs <;> simp only [mul_one, mul_zero]
  have hell := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have he : 0 ≤ S.ε := hS.1.le
  have hlogε : Real.log S.ε = -S.ℓ := by simp [PacketSystem.ℓ, one_div]
  have hfactor : S.ε ^ ((b : ℝ) * Real.log 2 / S.ℓ - Real.log 2 / S.ℓ) =
      2 / (2 : ℝ) ^ b := by
    apply Real.log_injOn_pos (Real.rpow_pos_of_pos hS.1
      ((b : ℝ) * Real.log 2 / S.ℓ - Real.log 2 / S.ℓ))
      (show (0 : ℝ) < 2 / (2 : ℝ) ^ b by positivity)
    rw [Real.log_rpow hS.1, Real.log_div (by norm_num) (by positivity), Real.log_pow, hlogε]
    field_simp [hell.ne']
    ring
  apply isotropicGeometry_of_row_credit hT coarse
    (fun k => geometricAnchor S r 0 k.1)
    (F.preparedCoarseVelocity R' shift off) (F.preparedCoarsePosition R' shift off)
  · intro O _
    have hg := F.prepared_earlier_geometry hS hd hR' color shift off O
    change |geometricAnchor S r 0 (F.earlierRoot O).1 - (F.earlierSystem color).c O| ≤
        (64 * (2 * R' + 1)) * S.ε ^ r ∧
      ‖(F.earlierSystem color).W O - F.preparedCoarseVelocity R' shift off (coarse O)‖ ≤
        (64 * (2 * R' + 1)) * S.ε ^ ((S.HP - r) / 2 - h) ∧
      ‖(F.earlierSystem color).Y O +
          (geometricAnchor S r 0 (F.earlierRoot O).1 - (F.earlierSystem color).c O) •
            (F.earlierSystem color).W O - F.preparedCoarsePosition R' shift off (coarse O)‖ ≤
        (64 * (2 * R' + 1)) * S.ε ^ ((S.HP - r) / 2 + r - h)
    rw [← hg.1, sub_self, abs_zero, zero_smul, add_zero]
    exact ⟨by positivity, hg.2.1, hg.2.2⟩
  · intro O _
    change fiberMass (fun O => ∑ a, T.law O a)
        (fun O => (F.earlierFineIndex color O, coarse O))
        (F.earlierFineIndex color O, coarse O) ≤
      S.ε ^ ((b : ℝ) * Real.log 2 / S.ℓ - Real.log 2 / S.ℓ) *
        fiberMass (fun O => ∑ a, T.law O a) coarse (coarse O)
    rw [hrow', hfactor]
    exact Cell.classMixture_credit π hπ cls coarse (F.earlierFineIndex color)
      (by positivity) (fun j O hO =>
        F.preparedClassSites_ratio hS R' color shift off j.1 (whole j) (lev j) b O hO) _ _

end GeometricCutFamily

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
