import Submission.SOStable

/-!
# Completeness of the stable `SO` loop class

For `m ≥ 3`, equality of the `ZMod 2` classes defined in `SOStable` is not
only necessary for based homotopy: it is sufficient.  This is the continuous
homotopy adapter obtained directly from the injectivity of `wHom`.
-/

noncomputable section

open scoped unitInterval

namespace Submission

set_option autoImplicit false

/-- In the stable range, equal `basedClassZ2` values give a based path homotopy. -/
theorem basedHomotopic_of_basedClassZ2_eq {m : ℕ} (hm : 3 ≤ m)
    {alpha beta : Path (1 : SOGroup m) 1}
    (hclass : basedClassZ2 alpha = basedClassZ2 beta) :
    alpha.Homotopic beta := by
  unfold basedClassZ2 at hclass
  have hw :
      wHom m (FundamentalGroup.fromPath ⟦alpha⟧) =
        wHom m (FundamentalGroup.fromPath ⟦beta⟧) := by
    exact Multiplicative.toAdd.injective hclass
  have hpi :
      FundamentalGroup.fromPath ⟦alpha⟧ =
        FundamentalGroup.fromPath ⟦beta⟧ :=
    (wHom_bijective hm).1 hw
  exact Quotient.exact (congrArg FundamentalGroup.toPath hpi)

/-- Equality of free-loop classes yields a based homotopy after translating
both loops to the identity. -/
theorem freeToBased_homotopic_of_loopClassZ2_eq {m : ℕ} (hm : 3 ≤ m)
    {gamma delta : C(I, SOGroup m)}
    (hgamma : gamma 0 = gamma 1) (hdelta : delta 0 = delta 1)
    (hclass : loopClassZ2 gamma hgamma = loopClassZ2 delta hdelta) :
    (freeToBased gamma hgamma).Homotopic (freeToBased delta hdelta) := by
  exact basedHomotopic_of_basedClassZ2_eq hm hclass

/-- In the stable range, equality of `loopClassZ2` is sufficient for a
homotopy through free loops.  The based homotopy is translated along an
arbitrary path between the two moving basepoints. -/
theorem exists_loopHomotopy_of_loopClassZ2_eq {m : ℕ} (hm : 3 ≤ m)
    {gamma delta : C(I, SOGroup m)}
    (hgamma : gamma 0 = gamma 1) (hdelta : delta 0 = delta 1)
    (hclass : loopClassZ2 gamma hgamma = loopClassZ2 delta hdelta) :
    ∃ H : ContinuousMap.Homotopy gamma delta,
      ∀ s, H (s, 0) = H (s, 1) := by
  obtain ⟨Hb⟩ := freeToBased_homotopic_of_loopClassZ2_eq
    hm hgamma hdelta hclass
  let c : Path (gamma 0) (delta 0) :=
    PathConnectedSpace.somePath (gamma 0) (delta 0)
  let H : ContinuousMap.Homotopy gamma delta :=
    { toFun := fun q => Hb q * c q.1
      continuous_toFun := Hb.continuous.mul
        (c.continuous.comp continuous_fst)
      map_zero_left := by
        intro t
        show Hb (0, t) * c 0 = gamma t
        rw [Hb.apply_zero, c.source]
        change gamma t * (gamma 0)⁻¹ * gamma 0 = gamma t
        group
      map_one_left := by
        intro t
        show Hb (1, t) * c 1 = delta t
        rw [Hb.apply_one, c.target]
        change delta t * (delta 0)⁻¹ * delta 0 = delta t
        group }
  refine ⟨H, ?_⟩
  intro s
  change Hb (s, 0) * c s = Hb (s, 1) * c s
  have hzero := Hb.eq_fst s (show (0 : I) ∈ ({0, 1} : Set I) by simp)
  have hone := Hb.eq_fst s (show (1 : I) ∈ ({0, 1} : Set I) by simp)
  rw [hzero, hone]
  congr 1
  change (freeToBased gamma hgamma) 0 = (freeToBased gamma hgamma) 1
  rw [(freeToBased gamma hgamma).source,
    (freeToBased gamma hgamma).target]

end Submission
