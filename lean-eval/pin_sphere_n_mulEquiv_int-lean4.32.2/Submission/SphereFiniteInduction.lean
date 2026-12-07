import Submission.SphereFiniteRestrict

open scoped unitInterval

noncomputable section

namespace Submission.SphereFiniteInduction

open Submission.SphereRegularApprox

variable {m : ℕ}

/-- Once loops with a singleton antipode fiber have been identified as
generator powers, every loop with finite antipode fiber is a generator power.
The proof is strong induction on the fiber cardinality, using a plateau cut
for the induction step and antipode avoidance for the empty fiber. -/
theorem exists_zpow_of_finite_antipode_fiber
    (g : HomotopyGroup (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (hsingleton :
      ∀ (p : GenLoop (Fin (m + 1)) (UnitSphere m)
          (SphereGenerator.canonicalBasepoint m))
        (hfinite :
          {t | p t =
            -(SphereGenerator.canonicalBasepoint m)}.Finite),
        hfinite.toFinset.card = 1 →
          ∃ z : ℤ, (Quotient.mk' p :
            HomotopyGroup (Fin (m + 1)) (UnitSphere m)
              (SphereGenerator.canonicalBasepoint m)) = g ^ z)
    (q : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (hfinite :
      {t | q t =
        -(SphereGenerator.canonicalBasepoint m)}.Finite) :
    ∃ z : ℤ, (Quotient.mk' q :
      HomotopyGroup (Fin (m + 1)) (UnitSphere m)
        (SphereGenerator.canonicalBasepoint m)) = g ^ z := by
  let P : ℕ → Prop := fun k =>
    ∀ (p : GenLoop (Fin (m + 1)) (UnitSphere m)
        (SphereGenerator.canonicalBasepoint m))
      (hp :
        {t | p t =
          -(SphereGenerator.canonicalBasepoint m)}.Finite),
      hp.toFinset.card = k →
        ∃ z : ℤ, (Quotient.mk' p :
          HomotopyGroup (Fin (m + 1)) (UnitSphere m)
            (SphereGenerator.canonicalBasepoint m)) = g ^ z
  apply (Nat.strong_induction_on hfinite.toFinset.card
    (p := P) ?_) q hfinite rfl
  intro k ih p hp hpk
  by_cases hk0 : k = 0
  · have havoid :
        ∀ t, p t ≠ -(SphereGenerator.canonicalBasepoint m) := by
      intro t ht
      have hmem : t ∈ hp.toFinset := by
        simpa using ht
      have hpos : 0 < hp.toFinset.card :=
        Finset.card_pos.mpr ⟨t, hmem⟩
      omega
    refine ⟨0, ?_⟩
    rw [zpow_zero]
    exact
      (SphereAvoidance.homotopy_class_eq_const_of_avoids_antipode
        p havoid).trans HomotopyGroup.one_def.symm
  by_cases hk1 : k = 1
  · exact hsingleton p hp (hpk.trans hk1)
  have hk2 : 2 ≤ k := by omega
  have hcard2 : 2 ≤ hp.toFinset.card := by
    simpa only [hpk] using hk2
  obtain ⟨pLeft, pRight, hsplit,
      ⟨hLeft, hLeftCard⟩, ⟨hRight, hRightCard⟩⟩ :=
    SphereFiniteRestrict.exists_restrictions_with_smaller_fibers
      p hp.toFinset (fun t => by simp) hcard2
  have hLeftLt : hLeft.toFinset.card < k := by
    simpa only [hpk] using hLeftCard
  have hRightLt : hRight.toFinset.card < k := by
    simpa only [hpk] using hRightCard
  obtain ⟨zLeft, hzLeft⟩ :=
    ih hLeft.toFinset.card hLeftLt pLeft hLeft rfl
  obtain ⟨zRight, hzRight⟩ :=
    ih hRight.toFinset.card hRightLt pRight hRight rfl
  refine ⟨zRight + zLeft, ?_⟩
  calc
    (Quotient.mk' p :
        HomotopyGroup (Fin (m + 1)) (UnitSphere m)
          (SphereGenerator.canonicalBasepoint m)) =
        Quotient.mk'
          (GenLoop.transAt
            (Classical.arbitrary (Fin (m + 1))) pLeft pRight) :=
      Quotient.sound hsplit
    _ = g ^ zRight * g ^ zLeft := by
      rw [← hzRight, ← hzLeft]
      exact HomotopyGroup.mul_spec.symm
    _ = g ^ (zRight + zLeft) := (zpow_add g zRight zLeft).symm

end Submission.SphereFiniteInduction
