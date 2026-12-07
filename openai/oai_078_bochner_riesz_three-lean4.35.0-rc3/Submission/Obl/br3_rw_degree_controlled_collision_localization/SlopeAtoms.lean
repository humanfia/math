/- Adapted from LOT o169/x0619, SlopeAtoms.lean. -/
import Submission.Obl.br3_rw_degree_controlled_collision_localization.Collision
import Submission.Lib.BR3AffineGain.Affine.SamplingGeometry

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

/-- Upper population control in each original incident pencil bounds every
slope atom, also after conditioning on an arbitrary nonempty point subset. -/
theorem slopeAtom_le {ρ η s d h : ℝ} {P Q : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hcfg : ExactConfiguration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hρh : ρ ≤ h) (hQP : Q ⊆ P) (hQ : Q.Nonempty) (k : ℤ) :
    incidenceAtom Q m T (slopeTag h) k ≤ 4 * ρ ^ (-η) * h ^ s := by
  classical
  have hh : 0 < h := hρ.trans_le hρh
  have hC : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (neg_nonpos.mpr hη)
  have h4 : (4 * h) ^ s ≤ 4 * h ^ s := by
    rw [Real.mul_rpow (by norm_num) hh.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hh.le s)
    calc
      (4 : ℝ) ^ s ≤ (4 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      _ = 4 := Real.rpow_one _
  apply incidenceAtom_le_of_fiber_counts Q m T (slopeTag h) k hQ hcfg.2.2.2.2.1
  intro x hx
  have hxP := hQP hx
  have hsub : (T x).filter (fun l => slopeTag h l = k) ⊆
      (T x).filter (fun l => (k : ℝ) * h ≤ l 0 ∧ l 0 ≤ ((k : ℝ) + 1) * h) := by
    intro l hl
    obtain ⟨hlT, hlk⟩ := Finset.mem_filter.mp hl
    have hlo := Int.floor_le (l 0 / h)
    have hhi := Int.lt_floor_add_one (l 0 / h)
    change ⌊l 0 / h⌋ = k at hlk
    rw [hlk] at hlo hhi
    exact Finset.mem_filter.mpr ⟨hlT, (le_div_iff₀ hh).mp hlo,
      ((div_lt_iff₀ hh).mp hhi).le⟩
  have hcount := Submission.Lib.BR3AffineGain.Affine.Sampling.slope_interval_count_le
    hρ hs hC (hcfg.toIncidence.point_bound x hxP).1
    (hcfg.toIncidence.incident x hxP) (hcfg.toIncidence.line_nc x hxP)
    ((k : ℝ) * h) (((k : ℝ) + 1) * h)
  have heq : |((k : ℝ) + 1) * h - (k : ℝ) * h| = h := by
    rw [show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring, abs_of_pos hh]
  rw [heq, max_eq_right hρh, (hcfg.2.2.2.2.2 x hxP).1] at hcount
  calc
    _ ≤ (((T x).filter
        (fun l => (k : ℝ) * h ≤ l 0 ∧ l 0 ≤ ((k : ℝ) + 1) * h)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ ρ ^ (-η) * (4 * h) ^ s * m := hcount
    _ ≤ ρ ^ (-η) * (4 * h ^ s) * m := by
      gcongr
    _ = _ := by ring

theorem slopeCollision_le {ρ η s d h : ℝ} {P Q : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hcfg : ExactConfiguration ρ η s d P m T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hρh : ρ ≤ h) (hQP : Q ⊆ P) (hQ : Q.Nonempty) :
    incidenceCollision Q m T (slopeTag h) ≤ 4 * ρ ^ (-η) * h ^ s := by
  apply incidenceCollision_le_atom_cap Q m T (slopeTag h) hQ hcfg.2.2.2.2.1
    (fun x hx => (hcfg.2.2.2.2.2 x (hQP hx)).1)
  exact fun k _ => slopeAtom_le hcfg hρ hρ1 hη hs hs1 hρh hQP hQ k

end Submission.Obl.br3_rw_degree_controlled_collision_localization
