import Submission.P2M.Context_9df8ce369ed04f0484d8fba6941739fe
import Submission.Theorems.Thm_Geometry_Equichordal_complex_circle_iff_exists_unique_laurent_parameter
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_iff_unique_radial
import Mathlib.Tactic
                                                                                           
                                                                           
                     

open Geometry.Equichordal

private lemma circleDirection_circle (t : ℂ) (ht : t ≠ 0) :
    (complexCircleDirection t).1 ^ 2 + (complexCircleDirection t).2 ^ 2 = 1 := by
  dsimp [complexCircleDirection]
  field_simp [ht, Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma signedAffine_sum (b r : ℂ) (d : ℂ × ℂ) :
    signedAffineSource b r d + signedAffineTarget b r d = d := by
  apply Prod.ext <;> dsimp [signedAffineSource, signedAffineTarget] <;> ring

theorem _root_.P2M_Sol_cc53c98da9d24fa581921c3e91949e8b.solution (b : ℂ) (p q : ℂ × ℂ) :
    CartesianAffineRelation b p q ↔
      ∃! z : ℂ × ℂˣ, affineRelationParam b z = (p, q) := by
  constructor
  · intro h
    obtain ⟨hc, r, ⟨hp, hq⟩, hr⟩ := (cartesian_affine_iff_unique_radial b p q).mp h
    obtain ⟨t, ht, htu⟩ :=
      (complex_circle_iff_exists_unique_laurent_parameter (p.1 + q.1) (p.2 + q.2)).mp hc
    refine ⟨(r, t), ?_, ?_⟩
    · dsimp [affineRelationParam]
      rw [ht, ← hp, ← hq]
    · rintro ⟨s, v⟩ hparam
      have hdir : complexCircleDirection (v : ℂ) = (p.1 + q.1, p.2 + q.2) := by
        have hsum := congrArg (fun pq : (ℂ × ℂ) × (ℂ × ℂ) => pq.1 + pq.2) hparam
        change signedAffineSource b s (complexCircleDirection (v : ℂ)) +
          signedAffineTarget b s (complexCircleDirection (v : ℂ)) = p + q at hsum
        rw [signedAffine_sum] at hsum
        exact hsum
      have hv := htu v hdir
      have hs : s = r := by
        apply hr s
        have hp' := congrArg Prod.fst hparam
        have hq' := congrArg Prod.snd hparam
        dsimp [affineRelationParam] at hp' hq'
        rw [hdir] at hp' hq'
        exact ⟨hp'.symm, hq'.symm⟩
      exact Prod.ext hs hv
  · rintro ⟨⟨r, t⟩, heq, _⟩
    have hc := circleDirection_circle (t : ℂ) t.ne_zero
    have hp := congrArg Prod.fst heq
    have hq := congrArg Prod.snd heq
    dsimp [affineRelationParam] at hp hq
    rw [← hp, ← hq]
    constructor
    · dsimp [signedAffineSource, signedAffineTarget]
      convert hc using 1 <;> ring
    · dsimp [signedAffineSource, signedAffineTarget]
      ring

