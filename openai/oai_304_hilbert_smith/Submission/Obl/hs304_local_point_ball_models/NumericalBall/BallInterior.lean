-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/BallInterior.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.BallSupportGeometry

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_bounded
open SupportCalc

noncomputable section

local instance ballInteriorT2 (n : ℕ) : T2Space (TestSpace.closedBall n).top := by
  change T2Space ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  infer_instance

/-- Coordinate support induction on the ball gives the full interior vanishing. -/
theorem ballInterior_supportVanishing (n : ℕ) (z : (TestSpace.closedBall n).top)
    (hz : z.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (I : InjectiveResolution (realConstant (TestSpace.closedBall n).top)) :
    VanishOff I.cochainComplex (puncturedOpen (TestSpace.closedBall n).top z) n ⊤ := by
  have hbase : ∀ V, BallAdmissible n z 0 V → ∀ (p q : ℤ), p + 1 = q → 1 ≤ q →
      ∀ s : (I.cochainComplex.X q).obj.obj (op V), IsCocycle I.cochainComplex s →
        ∃ u : (I.cochainComplex.X p).obj.obj (op V),
          (I.cochainComplex.d p q).hom.app (op V) u = s := by
    intro V hV p q hpq hq s hs
    obtain ⟨hj, sPos, sNeg, hd, hp, hn, rfl⟩ := hV
    exact ballOrthant_openAcyclic n z sPos sNeg I p q hpq hq s hs
  have hinj : ∀ V V' (h : V' ≤ V), BallAdmissible n z 0 V → BallAdmissible n z 0 V' →
      ∀ s : (I.cochainComplex.X 0).obj.obj (op V), IsCocycle I.cochainComplex s →
        (I.cochainComplex.X 0).obj.map (homOfLE h).op s = 0 → s = 0 := by
    intro V V' h hV hV' s hs hzero
    obtain ⟨r, hr⟩ := constant_of_isPreconnected (constantResolution_unit I)
      (ballAdmissible_isPreconnected n z 0 V hV) s hs
    rw [hr, res_smul, res_res] at hzero
    rcases smul_eq_zero.mp hzero with hr0 | he0
    · rw [hr, hr0, zero_smul]
    · exact ((constantResolution_unit I).nonzero V'
        (ballAdmissible_nonempty n z hz 0 V' hV') he0).elim
  have hsurj : ∀ V V' (h : V' ≤ V), BallAdmissible n z 0 V → BallAdmissible n z 0 V' →
      ∀ s' : (I.cochainComplex.X 0).obj.obj (op V'), IsCocycle I.cochainComplex s' →
        ∃ s : (I.cochainComplex.X 0).obj.obj (op V), IsCocycle I.cochainComplex s ∧
          (I.cochainComplex.X 0).obj.map (homOfLE h).op s = s' := by
    intro V V' h hV hV' s' hs'
    obtain ⟨r, hr⟩ := constant_of_isPreconnected (constantResolution_unit I)
      (ballAdmissible_isPreconnected n z 0 V' hV') s' hs'
    refine ⟨r • (I.cochainComplex.X 0).obj.map (homOfLE (le_top : V ≤ ⊤)).op
      (resolutionUnit I), isCocycle_smul r
        (isCocycle_res _ (constantResolution_unit I).cocycle), ?_⟩
    rw [res_smul, res_res, hr]
  have h := (supports_induction (constantResolution_flasque I).flasque
    (ballPositive n z) (ballNegative n z) (ball_halves_disjoint n z)
    (BallAdmissible n z) (ballAdmissible_halves n z) (ballAdmissible_mono n z)
    (constantResolution_flasque I).neg hbase hinj hsurj n ⊤ (ballAdmissible_top n z)).1
  rwa [ball_coordOpens_top] at h

/-- The concrete supported-primitive interface for an interior point, in every degree
different from the ball dimension. -/
theorem ballInteriorResolution_supported_primitive (n : ℕ) (z : (TestSpace.closedBall n).top)
    (hz : z.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (I : InjectiveResolution (realConstant (TestSpace.closedBall n).top))
    (t : ℤ) (ht : t ≠ (n : ℤ)) :
    ∀ s : (I.cochainComplex.X t).obj.obj (op ⊤),
      (I.cochainComplex.d t (t + 1)).hom.app (op ⊤) s = 0 →
      (I.cochainComplex.X t).obj.map
        (homOfLE (le_top : puncturedOpen (TestSpace.closedBall n).top z ≤ ⊤)).op s = 0 →
      ∃ u : (I.cochainComplex.X (t - 1)).obj.obj (op ⊤),
        (I.cochainComplex.d (t - 1) t).hom.app (op ⊤) u = s ∧
        (I.cochainComplex.X (t - 1)).obj.map
          (homOfLE (le_top : puncturedOpen (TestSpace.closedBall n).top z ≤ ⊤)).op u = 0 := by
  intro s hs hsupp
  have hsOn : VanishesOn I.cochainComplex (puncturedOpen (TestSpace.closedBall n).top z) s := by
    have h := congrArg ((I.cochainComplex.X t).obj.map (homOfLE
      (inf_le_right : (⊤ : Opens (TestSpace.closedBall n).top) ⊓
        puncturedOpen (TestSpace.closedBall n).top z ≤
          puncturedOpen (TestSpace.closedBall n).top z)).op) hsupp
    rw [res_res, map_zero] at h
    exact h
  obtain ⟨u, hu, hdu⟩ := ballInterior_supportVanishing n z hz I (t - 1) t (by ring) ht s hsOn
    (isCocycle_of_d_succ hs)
  refine ⟨u, hdu, ?_⟩
  exact hu.res_eq_zero (le_top : puncturedOpen (TestSpace.closedBall n).top z ≤ ⊤) le_rfl

end

end Submission.Obl.hs304_local_point_ball_models.NumericalBall
