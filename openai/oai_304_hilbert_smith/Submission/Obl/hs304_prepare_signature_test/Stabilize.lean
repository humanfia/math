import Mathlib

/-!
# Stabilizing the local action to dimension `2n+3`

The frozen local action `T` on `O ⊆ ℝⁿ` is moved to the open set
`W = O × ℝ^(n+3)`, regarded as an open subset of `ℝ^(2n+3)` through a linear
identification, acting on the first factor only. The action is then reindexed
by `2`, so that every element acts as the square of a homeomorphism; since
`ℤ_p` is a domain of characteristic zero this keeps faithfulness.

The construction follows x0003's `Stabilization.lean`, `LocalAction.lean` and
`Reindex.lean` (o004, branch x0003, namespace `Submission.Obl.hs304_local_exclusion`),
rewritten here to land directly in `ℝ^(2n+3)`.
-/

namespace Submission.Obl.hs304_prepare_signature_test

open Set Topology

/-- The linear identification `ℝ^(2n+3) ≃ ℝⁿ × ℝ^(n+3)`. -/
noncomputable def splitEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n + 3)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 3)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finCongr (by omega : 2 * n + 3 = n + (n + 3)))).toContinuousLinearEquiv.trans
    EuclideanSpace.finAddEquivProd

/-- The stabilized domain `O × ℝ^(n+3)` inside `ℝ^(2n+3)`. -/
def stabDomain {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (2 * n + 3))) :=
  {x | (splitEquiv n x).1 ∈ O}

theorem isOpen_stabDomain {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) :
    IsOpen (stabDomain O) :=
  hO.preimage (continuous_fst.comp (splitEquiv n).continuous)

theorem stabDomain_eq_image {n : ℕ} (O : Set (EuclideanSpace ℝ (Fin n))) :
    stabDomain O = (splitEquiv n).symm '' (O ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (n + 3))))) := by
  rw [ContinuousLinearEquiv.image_symm_eq_preimage]
  ext x
  simp [stabDomain]

theorem isConnected_stabDomain {n : ℕ} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : IsConnected O) : IsConnected (stabDomain O) := by
  rw [stabDomain_eq_image]
  exact (hO.prod isConnected_univ).image _ (splitEquiv n).symm.continuous.continuousOn

section Action

variable {n p : ℕ} [Fact p.Prime] {O : Set (EuclideanSpace ℝ (Fin n))}
  {T : PadicInt p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- The point of the stabilized domain with coordinates `(T a u, v)`, where `(u, v)`
are the coordinates of `w`. -/
noncomputable def stabMove (hmaps : ∀ a, MapsTo (T a) O O) (a : PadicInt p)
    (w : stabDomain O) : stabDomain O :=
  ⟨(splitEquiv n).symm (T a (splitEquiv n w.1).1, (splitEquiv n w.1).2), by
    change (splitEquiv n ((splitEquiv n).symm (T a (splitEquiv n w.1).1,
      (splitEquiv n w.1).2))).1 ∈ O
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hmaps a w.2⟩

theorem splitEquiv_stabMove (hmaps : ∀ a, MapsTo (T a) O O) (a : PadicInt p)
    (w : stabDomain O) :
    splitEquiv n (stabMove hmaps a w : EuclideanSpace ℝ (Fin (2 * n + 3))) =
      (T a (splitEquiv n w.1).1, (splitEquiv n w.1).2) := by
  simp [stabMove]

/-- The stabilized local action, acting on the first factor only. -/
noncomputable abbrev stabAddAction (hmaps : ∀ a, MapsTo (T a) O O)
    (hzero : ∀ x ∈ O, T 0 x = x) (hadd : ∀ a b, ∀ x ∈ O, T (a + b) x = T a (T b x)) :
    AddAction (PadicInt p) (stabDomain O) where
  vadd := stabMove hmaps
  zero_vadd w := by
    apply Subtype.ext
    change (splitEquiv n).symm (T 0 (splitEquiv n w.1).1, (splitEquiv n w.1).2) = w.1
    rw [hzero _ w.2]
    exact (splitEquiv n).symm_apply_apply w.1
  add_vadd a b w := by
    apply Subtype.ext
    change (splitEquiv n).symm (T (a + b) (splitEquiv n w.1).1, (splitEquiv n w.1).2) =
      (splitEquiv n).symm (T a (splitEquiv n (stabMove hmaps b w).1).1,
        (splitEquiv n (stabMove hmaps b w).1).2)
    rw [splitEquiv_stabMove, hadd _ _ _ w.2]

theorem continuous_stabMove (hmaps : ∀ a, MapsTo (T a) O O)
    (hcont : ContinuousOn (fun q : PadicInt p × EuclideanSpace ℝ (Fin n) => T q.1 q.2)
      (univ ×ˢ O)) :
    Continuous (fun q : PadicInt p × stabDomain O => stabMove hmaps q.1 q.2) := by
  apply Continuous.subtype_mk
  apply (splitEquiv n).symm.continuous.comp
  refine Continuous.prodMk ?_ ?_
  · exact hcont.comp_continuous
      (continuous_fst.prodMk ((continuous_fst.comp (splitEquiv n).continuous).comp
        (continuous_subtype_val.comp continuous_snd)))
      (fun q => ⟨mem_univ _, q.2.2⟩)
  · exact (continuous_snd.comp (splitEquiv n).continuous).comp
      (continuous_subtype_val.comp continuous_snd)

theorem continuousVAdd_stabAddAction (hmaps : ∀ a, MapsTo (T a) O O)
    (hzero : ∀ x ∈ O, T 0 x = x) (hadd : ∀ a b, ∀ x ∈ O, T (a + b) x = T a (T b x))
    (hcont : ContinuousOn (fun q : PadicInt p × EuclideanSpace ℝ (Fin n) => T q.1 q.2)
      (univ ×ˢ O)) :
    @ContinuousVAdd (PadicInt p) (stabDomain O)
      (stabAddAction hmaps hzero hadd).toVAdd inferInstance inferInstance :=
  @ContinuousVAdd.mk _ _ (stabAddAction hmaps hzero hadd).toVAdd _ _
    (continuous_stabMove hmaps hcont)

/-- Faithfulness of the stabilized action, with an explicit moved point. -/
theorem stabMove_faithful (hmaps : ∀ a, MapsTo (T a) O O)
    (hfaith : ∀ a : PadicInt p, a ≠ 0 → ∃ x ∈ O, T a x ≠ x) (a : PadicInt p) (ha : a ≠ 0) :
    ∃ w : stabDomain O, stabMove hmaps a w ≠ w := by
  obtain ⟨x, hx, hmove⟩ := hfaith a ha
  let w : stabDomain O := ⟨(splitEquiv n).symm (x, 0), by
    change (splitEquiv n ((splitEquiv n).symm (x, 0))).1 ∈ O
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hx⟩
  refine ⟨w, fun h => hmove ?_⟩
  have h1 := congrArg (fun v : stabDomain O => (splitEquiv n v.1).1) h
  simp only [splitEquiv_stabMove] at h1
  simpa [w] using h1

/-- The stabilized action reindexed by `2`. -/
noncomputable abbrev doubledAddAction (hmaps : ∀ a, MapsTo (T a) O O)
    (hzero : ∀ x ∈ O, T 0 x = x) (hadd : ∀ a b, ∀ x ∈ O, T (a + b) x = T a (T b x)) :
    AddAction (PadicInt p) (stabDomain O) :=
  @AddAction.compHom (PadicInt p) (PadicInt p) (stabDomain O) _
    (stabAddAction hmaps hzero hadd) _ (AddMonoidHom.mulLeft 2)

theorem doubledAddAction_vadd (hmaps : ∀ a, MapsTo (T a) O O)
    (hzero : ∀ x ∈ O, T 0 x = x) (hadd : ∀ a b, ∀ x ∈ O, T (a + b) x = T a (T b x))
    (b : PadicInt p) (w : stabDomain O) :
    (doubledAddAction hmaps hzero hadd).vadd b w = stabMove hmaps (2 * b) w := rfl

end Action

/-- **The stabilized chart.** A faithful local `ℤ_p`-action on a connected open
`O ⊆ ℝⁿ` gives a faithful continuous action on a connected open `W ⊆ ℝ^(2n+3)`
in which every element acts as the square of a homeomorphism of `W`. -/
theorem exists_stabilized_chart (n p : ℕ) [Fact p.Prime] (O : Set (EuclideanSpace ℝ (Fin n)))
    (T : PadicInt p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hO : IsOpen O) (hconn : IsConnected O) (hmaps : ∀ a, Set.MapsTo (T a) O O)
    (hzero : ∀ x ∈ O, T 0 x = x) (hadd : ∀ a b, ∀ x ∈ O, T (a + b) x = T a (T b x))
    (hcont : ContinuousOn (fun q : PadicInt p × EuclideanSpace ℝ (Fin n) => T q.1 q.2)
      (Set.univ ×ˢ O))
    (hfaith : ∀ a : PadicInt p, a ≠ 0 → ∃ x ∈ O, T a x ≠ x) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin (2 * n + 3)))) (_hW : IsOpen W), IsConnected W ∧
      ∃ A : AddAction (PadicInt p) W,
        @ContinuousVAdd (PadicInt p) W A.toVAdd inferInstance inferInstance ∧
        (∀ b : PadicInt p, b ≠ 0 → ∃ x : W, A.vadd b x ≠ x) ∧
        (∀ b : PadicInt p, ∃ r : W ≃ₜ W, ∀ x : W, r (r x) = A.vadd b x) := by
  refine ⟨stabDomain O, isOpen_stabDomain hO, isConnected_stabDomain hconn,
    doubledAddAction hmaps hzero hadd, ?_, ?_, ?_⟩
  · let _ := stabAddAction hmaps hzero hadd
    have : ContinuousVAdd (PadicInt p) (stabDomain O) :=
      continuousVAdd_stabAddAction hmaps hzero hadd hcont
    exact AddAction.continuousVAdd_compHom
      (f := AddMonoidHom.mulLeft (2 : PadicInt p)) (continuous_const.mul continuous_id)
  · intro b hb
    have h2b : (2 : PadicInt p) * b ≠ 0 := mul_ne_zero two_ne_zero hb
    exact stabMove_faithful hmaps hfaith _ h2b
  · intro b
    let _ := stabAddAction hmaps hzero hadd
    have : ContinuousVAdd (PadicInt p) (stabDomain O) :=
      continuousVAdd_stabAddAction hmaps hzero hadd hcont
    refine ⟨Homeomorph.vadd b, fun x => ?_⟩
    rw [doubledAddAction_vadd]
    change b +ᵥ (b +ᵥ x) = stabMove hmaps (2 * b) x
    rw [← add_vadd, ← two_mul]
    rfl

end Submission.Obl.hs304_prepare_signature_test
