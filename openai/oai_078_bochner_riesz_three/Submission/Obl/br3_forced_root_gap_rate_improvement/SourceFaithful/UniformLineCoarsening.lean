-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/UniformLineCoarsening.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.LineCoarseningPrecision
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.NativeLineGeometry

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace PacketSystem

/-- Actual uniform faithful source-line coarsening, for either isotropic
or elongated widths. The literal native compatibility and candidate
velocity/transport filters supply every geometry and list premise. Both
finite encodings and the resampling law are constructed. Its precision
precedes every physical system, clock-dependent grid offset and full
stochastic sample law. -/
theorem exists_uniform_line_coarsening {Cv K η : ℝ}
    (hCv : 0 ≤ Cv) (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (S : PacketSystem) (B : ClassBounds),
      S.InClass B → S.ε < min ε₀ 1 →
      ∀ b a θ : ℝ, b ≤ a → 0 ≤ θ → θ ≤ η / 8 →
      ∀ {Ω D : Type} [Fintype Ω] [Fintype D]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        [MeasurableSpace D] [MeasurableSingletonClass D]
        (p : Ω → ℝ) (site : Ω → Fin S.m) (atom : Ω → Fin S.n) (oldD : Ω → D)
        (aperture : D → Aperture) (ov ox : ℤ → E2),
        (∀ ω, 0 ≤ p ω) → (∑ ω, p ω) = 1 →
        (∀ ω, 0 < p ω → S.Compat (site ω) (aperture (oldD ω))) →
        (∀ ω, 0 < p ω → b ≤ (aperture (oldD ω)).b ∧ a ≤ (aperture (oldD ω)).a) →
        (∀ ω, 0 < p ω → ‖S.V (atom ω) - S.W (site ω)‖ ≤ Cv * S.ε ^ a) →
        (∀ ω, 0 < p ω →
          ‖S.Y (site ω) - S.X (atom ω) - (S.c (site ω) - (1 / 2 : ℝ)) • S.V (atom ω)‖ ≤
            K * S.ε ^ (-θ) * (S.ε ^ (a + S.t) / 2)) →
        let clock := fun ω => S.box (S.c (site ω))
        let position := fun ω => S.X (atom ω) +
          (S.boxCenter (clock ω) - (1 / 2 : ℝ)) • S.V (atom ω)
        let key := fun ω => Cut.lineGridKey (S.ε ^ a) (S.ε ^ (a + S.t) / 2)
          (ov (clock ω)) (ox (clock ω)) (S.V (atom ω)) (position ω)
        ∃ (NF NG : ℕ) (cellDecode : Fin NF → ℤ × ((ℤ × ℤ) × (ℤ × ℤ)))
          (F : Ω → Fin NF) (decode : Fin NG → ℤ × Cut.RootNormalLabel) (Y : Ω → Fin NG),
          Function.Injective cellDecode ∧
          (∀ ω, cellDecode (F ω) = (clock ω, key ω)) ∧
          Function.Injective decode ∧ Function.Surjective Y ∧
          (∀ ω, decode (Y ω) = (clock ω, Cut.lineNormalLabel (S.ε ^ b) (S.ε ^ a)
            (S.ε ^ (b + S.t) / 2) (S.ε ^ (a + S.t) / 2)
            (ov (clock ω)) (ox (clock ω)) (aperture (oldD ω)).U (key ω))) ∧
          conditional (tableMeasure p) Y oldD ≤ η * S.ℓ ∧
          let q := Submission.Lib.BR3PacketAssembly.resampledTable p F Y
          ∀ z : Ω × Fin NG, 0 < q z →
            (decode z.2).1 = clock z.1 ∧
            InRect (decode z.2).2.1
              (Cut.lineNormalVelocity (S.ε ^ b) (S.ε ^ a) (decode z.2).2)
              (2 * S.ε ^ b) (2 * S.ε ^ a) (S.V (atom z.1)) ∧
            InRect (decode z.2).2.1
              (Cut.lineNormalPosition (S.ε ^ (b + S.t) / 2) (S.ε ^ (a + S.t) / 2) (decode z.2).2)
              (2 * (S.ε ^ (b + S.t) / 2)) (2 * (S.ε ^ (a + S.t) / 2))
              (S.X (atom z.1) + (S.boxCenter (decode z.2).1 - (1 / 2 : ℝ)) • S.V (atom z.1)) := by
  classical
  obtain ⟨ε₀, hε₀, hprecision⟩ := Cut.exists_line_coarsening_entropy_precision
    (K := K + Cv + 2) (by positivity) hη
  refine ⟨ε₀, hε₀, ?_⟩
  intro S B hS hsmall b a θ hba hθ hθη Ω D _ _ _ _ _ _
    p site atom oldD aperture ov ox hp hsum hcomp hdepth hnear htransport
  dsimp only
  let clock (ω : Ω) := S.box (S.c (site ω))
  let position (ω : Ω) := S.X (atom ω) + (S.boxCenter (clock ω) - (1 / 2 : ℝ)) • S.V (atom ω)
  let Av := S.ε ^ a
  let Bv := S.ε ^ b
  let Ax := S.ε ^ (a + S.t) / 2
  let Bx := S.ε ^ (b + S.t) / 2
  let key (ω : Ω) := Cut.lineGridKey Av Ax (ov (clock ω)) (ox (clock ω)) (S.V (atom ω)) (position ω)
  let rawCell (ω : Ω) := (clock ω, key ω)
  let cells := Finset.univ.image rawCell
  let Cell := {c // c ∈ cells}
  let enc : Fin (Fintype.card Cell) ≃ Cell := (Fintype.equivFin Cell).symm
  let cellDecode (j : Fin (Fintype.card Cell)) := (enc j).val
  let F (ω : Ω) := enc.symm ⟨rawCell ω, Finset.mem_image_of_mem rawCell (Finset.mem_univ _)⟩
  have hFdecode (ω : Ω) : cellDecode (F ω) = rawCell ω := by
    change (enc (enc.symm ⟨rawCell ω, _⟩)).val = rawCell ω
    rw [Equiv.apply_symm_apply]
  have hFinj : Function.Injective cellDecode := fun _ _ hh => enc.injective (Subtype.ext hh)
  have hcell (ω ω' : Ω) (_ : 0 < p ω) (_ : 0 < p ω') (hh : F ω = F ω') :
      clock ω = clock ω' ∧ key ω = key ω' := by
    have he : rawCell ω = rawCell ω' := by rw [← hFdecode, ← hFdecode, hh]
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  have htime (O : Fin S.m) : S.c O ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hS with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsites⟩
    exact (hsites O).1
  have hAv : 0 < Av := Real.rpow_pos_of_pos hS.1 _
  have hAx : 0 < Ax := div_pos (Real.rpow_pos_of_pos hS.1 _) (by norm_num)
  have hAvBv : Av ≤ Bv := Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hba
  have hAxBx : Ax ≤ Bx := div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le (by linarith : b + S.t ≤ a + S.t)) (by norm_num)
  let T := S.ε ^ (-θ)
  let C := K * T + Cv + 2
  have hT : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS.1 hS.2.1.le (by linarith)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hCK : C ≤ (K + Cv + 2) * S.ε ^ (-θ) := by dsimp only [C, T] at *; nlinarith
  have hclock (ω : Ω) (hω : 0 < p ω) : clock ω = (aperture (oldD ω)).k := (hcomp ω hω).1
  have hgeometry (ω : Ω) (hω : 0 < p ω) :
      InRect (aperture (oldD ω)).U (aperture (oldD ω)).z (C * Bv) (C * Av) (S.V (atom ω)) ∧
      InRect (aperture (oldD ω)).U (aperture (oldD ω)).w (C * Bx) (C * Ax) (position ω) := by
    have hh := candidate_line_coarsening_rectangles hS.1 hS.2.1.le (htime (site ω)) (hcomp ω hω)
      hba (hdepth ω hω).1 (hdepth ω hω).2 hCv (show 0 ≤ K * T by positivity)
      (hnear ω hω) (htransport ω hω)
    simpa only [C, T, Bv, Av, Bx, Ax, position, hclock ω hω] using hh
  obtain ⟨NG, decode, Y, hinj, hsurj, hY, hent, hfaith⟩ := Cut.exists_faithful_line_coarsening
    p hp hsum oldD F (fun ω => S.V (atom ω)) position clock
    (fun d => (aperture d).k) ov ox (fun d => (aperture d).U)
    (fun d => (aperture d).z) (fun d => (aperture d).w)
    hAv hAx hAvBv hAxBx hC hclock hcell hgeometry
  have hent' : conditional (tableMeasure p) Y oldD ≤ η * S.ℓ :=
    hent.trans (hprecision S.ε hS.1 hsmall θ C hθ hθη hC hCK)
  refine ⟨Fintype.card Cell, NG, cellDecode, F, decode, Y, hFinj, hFdecode, hinj, hsurj, hY, hent', ?_⟩
  intro z hz
  obtain ⟨ht, hv, hx⟩ := hfaith z hz
  refine ⟨ht, hv, ?_⟩
  simpa only [Bx, Ax, position, ht] using hx

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
