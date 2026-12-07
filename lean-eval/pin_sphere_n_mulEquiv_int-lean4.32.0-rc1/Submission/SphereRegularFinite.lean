import Submission.SphereFiniteRestrict
import Submission.SphereRegularRestrict

open scoped unitInterval

noncomputable section

namespace Submission.SphereRegularFinite

open Set
open Submission.SphereFiniteCut
open Submission.SphereRegularApprox

variable {m : ℕ}

/-- One finite-fiber cut, strengthened with preservation of transverse local
models on both affine restrictions. -/
theorem exists_regular_restrictions_with_smaller_fibers
    (q : GenLoop (Fin (m + 1)) (SphereRegularApprox.UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (F : Finset (Cube m))
    (hfiber : ∀ t, t ∈ F ↔
      q t = -(SphereGenerator.canonicalBasepoint m))
    (hcard : 2 ≤ F.card)
    (hregular : SphereRegularLocal.HasRegularAntipode q) :
    ∃ pLeft pRight :
        GenLoop (Fin (m + 1)) (SphereRegularApprox.UnitSphere m)
          (SphereGenerator.canonicalBasepoint m),
      GenLoop.Homotopic q
        (GenLoop.transAt (Classical.arbitrary (Fin (m + 1)))
          pLeft pRight) ∧
      (∃ hLeft :
          {t | pLeft t =
            -(SphereGenerator.canonicalBasepoint m)}.Finite,
        hLeft.toFinset.card < F.card ∧
          SphereRegularLocal.HasRegularAntipode pLeft) ∧
      (∃ hRight :
          {t | pRight t =
            -(SphereGenerator.canonicalBasepoint m)}.Finite,
        hRight.toFinset.card < F.card ∧
          SphereRegularLocal.HasRegularAntipode pRight) := by
  classical
  obtain ⟨i, c, hc0, hc1, d, hdq, hcut, hpreserve,
      hleftCard, hrightCard, _⟩ :=
    exists_separating_plateau q F hfiber hcard
  let q' := SpherePlateau.genLoop d q
  let pLeft :=
    SphereSplit.leftGenLoop q' i c hc0 hc1 hcut
  let pRight :=
    SphereSplit.rightGenLoop q' i c hc0 hc1 hcut
  have hregular' :
      SphereRegularLocal.HasRegularAntipode q' :=
    SphereRegularLocal.plateau_hasRegularAntipode d q hregular
  have hregularLeft :
      SphereRegularLocal.HasRegularAntipode pLeft :=
    SphereRegularRestrict.leftGenLoop_hasRegularAntipode
      q' i c hc0 hc1 hcut hregular'
  have hregularRight :
      SphereRegularLocal.HasRegularAntipode pRight :=
    SphereRegularRestrict.rightGenLoop_hasRegularAntipode
      q' i c hc0 hc1 hcut hregular'
  have hsplit :
      GenLoop.Homotopic q'
        (GenLoop.transAt i pLeft pRight) :=
    SphereSplit.homotopic_transAt_restrictions
      q' i c hc0 hc1 hcut
  have hleftSet :
      {t | pLeft t =
          -(SphereGenerator.canonicalBasepoint m)} =
        SphereSplit.leftCube i c hc0 hc1 ⁻¹'
          (↑F : Set (Cube m)) := by
    ext t
    change
      q' (SphereSplit.leftCube i c hc0 hc1 t) =
          -(SphereGenerator.canonicalBasepoint m) ↔
        SphereSplit.leftCube i c hc0 hc1 t ∈ F
    exact (hpreserve _).trans (hfiber _).symm
  have hrightSet :
      {t | pRight t =
          -(SphereGenerator.canonicalBasepoint m)} =
        SphereSplit.rightCube i c hc0 hc1 ⁻¹'
          (↑F : Set (Cube m)) := by
    ext t
    change
      q' (SphereSplit.rightCube i c hc0 hc1 t) =
          -(SphereGenerator.canonicalBasepoint m) ↔
        SphereSplit.rightCube i c hc0 hc1 t ∈ F
    exact (hpreserve _).trans (hfiber _).symm
  have hLeft :
      {t | pLeft t =
        -(SphereGenerator.canonicalBasepoint m)}.Finite := by
    rw [hleftSet]
    exact F.finite_toSet.preimage
      (SphereFiniteRestrict.leftCube_injective i c hc0 hc1).injOn
  have hRight :
      {t | pRight t =
        -(SphereGenerator.canonicalBasepoint m)}.Finite := by
    rw [hrightSet]
    exact F.finite_toSet.preimage
      (SphereFiniteRestrict.rightCube_injective i c hc0 hc1).injOn
  have hLeftLe :
      hLeft.toFinset.card ≤
        (F.filter fun t => (t i : ℝ) < c).card := by
    apply Finset.card_le_card_of_injOn
      (SphereSplit.leftCube i c hc0 hc1)
    · intro t ht
      have htroot :
          pLeft t =
            -(SphereGenerator.canonicalBasepoint m) := by
        simpa using ht
      have hq'root :
          q' (SphereSplit.leftCube i c hc0 hc1 t) =
            -(SphereGenerator.canonicalBasepoint m) :=
        htroot
      have hqroot :=
        (hpreserve
          (SphereSplit.leftCube i c hc0 hc1 t)).mp hq'root
      have hmem :
          SphereSplit.leftCube i c hc0 hc1 t ∈ F :=
        (hfiber _).mpr hqroot
      apply Finset.mem_filter.mpr
      refine ⟨hmem, lt_of_le_of_ne
        (SphereFiniteRestrict.leftCube_coordinate_le
          i c hc0 hc1 t) ?_⟩
      intro heq
      have hsouth := hcut
        (SphereSplit.leftCube i c hc0 hc1 t) heq
      exact canonicalBasepoint_ne_neg m
        (hsouth.symm.trans hq'root)
    · exact
        (SphereFiniteRestrict.leftCube_injective
          i c hc0 hc1).injOn
  have hRightLe :
      hRight.toFinset.card ≤
        (F.filter fun t => c < (t i : ℝ)).card := by
    apply Finset.card_le_card_of_injOn
      (SphereSplit.rightCube i c hc0 hc1)
    · intro t ht
      have htroot :
          pRight t =
            -(SphereGenerator.canonicalBasepoint m) := by
        simpa using ht
      have hq'root :
          q' (SphereSplit.rightCube i c hc0 hc1 t) =
            -(SphereGenerator.canonicalBasepoint m) :=
        htroot
      have hqroot :=
        (hpreserve
          (SphereSplit.rightCube i c hc0 hc1 t)).mp hq'root
      have hmem :
          SphereSplit.rightCube i c hc0 hc1 t ∈ F :=
        (hfiber _).mpr hqroot
      apply Finset.mem_filter.mpr
      refine ⟨hmem, lt_of_le_of_ne
        (SphereFiniteRestrict.rightCube_coordinate_ge
          i c hc0 hc1 t) ?_⟩
      intro heq
      have hsouth := hcut
        (SphereSplit.rightCube i c hc0 hc1 t) heq.symm
      exact canonicalBasepoint_ne_neg m
        (hsouth.symm.trans hq'root)
    · exact
        (SphereFiniteRestrict.rightCube_injective
          i c hc0 hc1).injOn
  have hclass :
      GenLoop.Homotopic q
        (GenLoop.transAt
          (Classical.arbitrary (Fin (m + 1))) pLeft pRight) := by
    exact hdq.trans <|
      hsplit.trans <|
        Quotient.exact
          (HomotopyGroup.transAt_indep
            (Classical.arbitrary (Fin (m + 1))) pLeft pRight)
  exact ⟨pLeft, pRight, hclass,
    ⟨hLeft, hLeftLe.trans_lt hleftCard, hregularLeft⟩,
    ⟨hRight, hRightLe.trans_lt hrightCard, hregularRight⟩⟩

/-- Strong induction on a finite transverse antipode fiber.  The singleton
case now needs to classify only loops carrying the regular local models
preserved by the induction step. -/
theorem exists_zpow_of_finite_regular_antipode_fiber
    (g : HomotopyGroup (Fin (m + 1))
      (SphereRegularApprox.UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (hsingleton :
      ∀ (p : GenLoop (Fin (m + 1))
          (SphereRegularApprox.UnitSphere m)
          (SphereGenerator.canonicalBasepoint m))
        (hfinite :
          {t | p t =
            -(SphereGenerator.canonicalBasepoint m)}.Finite),
        hfinite.toFinset.card = 1 →
        SphereRegularLocal.HasRegularAntipode p →
          ∃ z : ℤ, (Quotient.mk' p :
            HomotopyGroup (Fin (m + 1))
              (SphereRegularApprox.UnitSphere m)
              (SphereGenerator.canonicalBasepoint m)) = g ^ z)
    (q : GenLoop (Fin (m + 1)) (SphereRegularApprox.UnitSphere m)
      (SphereGenerator.canonicalBasepoint m))
    (hfinite :
      {t | q t =
        -(SphereGenerator.canonicalBasepoint m)}.Finite)
    (hregular : SphereRegularLocal.HasRegularAntipode q) :
    ∃ z : ℤ, (Quotient.mk' q :
      HomotopyGroup (Fin (m + 1)) (SphereRegularApprox.UnitSphere m)
        (SphereGenerator.canonicalBasepoint m)) = g ^ z := by
  let P : ℕ → Prop := fun k =>
    ∀ (p : GenLoop (Fin (m + 1))
        (SphereRegularApprox.UnitSphere m)
        (SphereGenerator.canonicalBasepoint m))
      (hp :
        {t | p t =
          -(SphereGenerator.canonicalBasepoint m)}.Finite),
      hp.toFinset.card = k →
      SphereRegularLocal.HasRegularAntipode p →
        ∃ z : ℤ, (Quotient.mk' p :
          HomotopyGroup (Fin (m + 1))
            (SphereRegularApprox.UnitSphere m)
            (SphereGenerator.canonicalBasepoint m)) = g ^ z
  apply (Nat.strong_induction_on hfinite.toFinset.card
    (p := P) ?_) q hfinite rfl hregular
  intro k ih p hp hpk hpregular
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
  · exact hsingleton p hp (hpk.trans hk1) hpregular
  have hk2 : 2 ≤ k := by omega
  have hcard2 : 2 ≤ hp.toFinset.card := by
    simpa only [hpk] using hk2
  obtain ⟨pLeft, pRight, hsplit,
      ⟨hLeft, hLeftCard, hLeftRegular⟩,
      ⟨hRight, hRightCard, hRightRegular⟩⟩ :=
    exists_regular_restrictions_with_smaller_fibers
      p hp.toFinset (fun t => by simp) hcard2 hpregular
  have hLeftLt : hLeft.toFinset.card < k := by
    simpa only [hpk] using hLeftCard
  have hRightLt : hRight.toFinset.card < k := by
    simpa only [hpk] using hRightCard
  obtain ⟨zLeft, hzLeft⟩ :=
    ih hLeft.toFinset.card hLeftLt pLeft hLeft rfl hLeftRegular
  obtain ⟨zRight, hzRight⟩ :=
    ih hRight.toFinset.card hRightLt pRight hRight rfl hRightRegular
  refine ⟨zRight + zLeft, ?_⟩
  calc
    (Quotient.mk' p :
        HomotopyGroup (Fin (m + 1))
          (SphereRegularApprox.UnitSphere m)
          (SphereGenerator.canonicalBasepoint m)) =
        Quotient.mk'
          (GenLoop.transAt
            (Classical.arbitrary (Fin (m + 1))) pLeft pRight) :=
      Quotient.sound hsplit
    _ = g ^ zRight * g ^ zLeft := by
      rw [← hzRight, ← hzLeft]
      exact HomotopyGroup.mul_spec.symm
    _ = g ^ (zRight + zLeft) :=
      (zpow_add g zRight zLeft).symm

end Submission.SphereRegularFinite
