import Mathlib
import Submission.Obl.hs304_integral_em_odd_existence.Cells.PushOff
import Submission.Obl.hs304_sphere_telescope_lower_connectivity

/-!
# One attaching step and the homotopy groups

For `X` with `(k+1)`-balls attached:
* maps of cubes of dimension `d ≤ k` into `Attach φ` that send the boundary into `X` deform rel
  boundary into `X` (surjectivity on `π_d`);
* homotopies of dimension `d + 1 ≤ k` deform as well (injectivity on `π_d`);
* a cube map whose boundary-collapse is an attaching map becomes nullhomotopic rel boundary.
-/

namespace Submission.Obl.hs304_integral_em_odd_existence

open scoped unitInterval Topology
open Submission.Lib.HS304LocalInterfaces
open Submission.Obl.hs304_sphere_telescope_lower_connectivity

noncomputable section

namespace Attach

variable {X : Type*} [TopologicalSpace X] {A : Type*} {k : ℕ} (φ : A → C(Sphere k, X))

/-- The push-off lemma, with the values on `Z` recorded. -/
theorem exists_lift_rel {P : Type*} [MetricSpace P] [CompactSpace P]
    (hP : dimH (Set.univ : Set P) < (k + 1 : ℕ)) (g : C(P, Attach φ)) (Z : Set P)
    (hZ : ∀ z ∈ Z, g z ∈ Set.range (ι φ)) :
    ∃ g' : C(P, X), (∀ z ∈ Z, ι φ (g' z) = g z) ∧
      g.HomotopicRel ((ι φ).comp g') Z := by
  obtain ⟨g', hg'⟩ := pushOff φ hP g Z hZ
  exact ⟨g', fun z hz => (hg'.fst_eq_snd hz).symm, hg'⟩

theorem dimH_cube_lt {d : ℕ} (hd : d ≤ k) :
    dimH (Set.univ : Set (Fin d → I)) < (k + 1 : ℕ) :=
  lt_of_le_of_lt (dimH_univ_cube_le d) (by exact_mod_cast Nat.lt_succ_of_le hd)

theorem dimH_interval_cube_lt {d : ℕ} (hd : d + 1 ≤ k) :
    dimH (Set.univ : Set (I × (Fin d → I))) < (k + 1 : ℕ) :=
  lt_of_le_of_lt (dimH_univ_interval_prod_cube_le d) (by exact_mod_cast Nat.lt_succ_of_le hd)

/-- Surjectivity on `π_d` for `d ≤ k`. -/
theorem exists_cube_lift {d : ℕ} (hd : d ≤ k) (x : X) (γ : C(Fin d → I, Attach φ))
    (hγ : ∀ s ∈ Cube.boundary (Fin d), γ s = ι φ x) :
    ∃ γ₀ : C(Fin d → I, X), (∀ s ∈ Cube.boundary (Fin d), γ₀ s = x) ∧
      ((ι φ).comp γ₀).HomotopicRel γ (Cube.boundary (Fin d)) := by
  obtain ⟨g', hZ, hh⟩ := exists_lift_rel φ (dimH_cube_lt hd) γ (Cube.boundary (Fin d))
    (fun z hz => ⟨x, (hγ z hz).symm⟩)
  refine ⟨g', fun s hs => ι_injective φ ((hZ s hs).trans (hγ s hs)), hh.symm⟩

/-- Injectivity on `π_d` for `d + 1 ≤ k`. -/
theorem exists_homotopy_lift {d : ℕ} (hd : d + 1 ≤ k) (γ₁ γ₂ : C(Fin d → I, X))
    (H : C(I × (Fin d → I), Attach φ))
    (h0 : ∀ s, H (0, s) = ι φ (γ₁ s)) (h1 : ∀ s, H (1, s) = ι φ (γ₂ s))
    (hb : ∀ t, ∀ s ∈ Cube.boundary (Fin d), H (t, s) = ι φ (γ₁ s)) :
    ∃ H' : C(I × (Fin d → I), X), (∀ s, H' (0, s) = γ₁ s) ∧ (∀ s, H' (1, s) = γ₂ s) ∧
      (∀ t, ∀ s ∈ Cube.boundary (Fin d), H' (t, s) = γ₁ s) := by
  let Z : Set (I × (Fin d → I)) := {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Cube.boundary (Fin d)}
  have hZ : ∀ z ∈ Z, H z ∈ Set.range (ι φ) := by
    rintro ⟨t, s⟩ (h | h | h)
    · simp only at h; subst h; exact ⟨_, (h0 s).symm⟩
    · simp only at h; subst h; exact ⟨_, (h1 s).symm⟩
    · exact ⟨_, (hb t s h).symm⟩
  obtain ⟨H', hH', -⟩ := exists_lift_rel φ (dimH_interval_cube_lt hd) H Z hZ
  refine ⟨H', fun s => ?_, fun s => ?_, fun t s hs => ?_⟩
  · exact ι_injective φ ((hH' (0, s) (Or.inl rfl)).trans (h0 s))
  · exact ι_injective φ ((hH' (1, s) (Or.inr (Or.inl rfl))).trans (h1 s))
  · exact ι_injective φ ((hH' (t, s) (Or.inr (Or.inr hs))).trans (hb t s hs))

/-- A cube map whose boundary collapse is an attaching map dies in `Attach φ`. -/
theorem cube_kill (hk : 0 < k) (x : X) (γ : C(Fin k → I, X)) (a : A)
    (ha : ∀ s, φ a (cubeSphereQuotient k s) = γ s)
    (hγ : ∀ s ∈ Cube.boundary (Fin k), γ s = x) :
    ((ι φ).comp γ).HomotopicRel (ContinuousMap.const _ (ι φ x)) (Cube.boundary (Fin k)) := by
  let q : C(Fin k → I, Sphere k) := cubeSphereQuotient k
  let c : Sphere k := cubeSpherePoint k
  have hmem : ∀ (t : I) (s : Fin k → I),
      (1 - (t : ℝ)) • ((q s : Sphere k) : Eu k) + (t : ℝ) • ((c : Sphere k) : Eu k) ∈
        Metric.closedBall (0 : Eu k) 1 := by
    intro t s
    exact (convex_closedBall (0 : Eu k) 1)
      (le_of_eq (q s).2) (le_of_eq c.2) (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  have h0 : (0 : Fin k → I) ∈ Cube.boundary (Fin k) := ⟨⟨0, hk⟩, Or.inl rfl⟩
  have hc : φ a c = x := by
    have := ha 0
    rw [cubeSphereQuotient_boundary k 0 h0] at this
    exact this.trans (hγ 0 h0)
  refine ⟨{
    toFun := fun p => cell φ a ⟨(1 - (p.1 : ℝ)) • ((q p.2 : Sphere k) : Eu k) +
        (p.1 : ℝ) • ((c : Sphere k) : Eu k), hmem p.1 p.2⟩
    continuous_toFun := by
      apply (cell φ a).continuous.comp
      apply Continuous.subtype_mk
      have hq : Continuous fun p : I × (Fin k → I) => ((q p.2 : Sphere k) : Eu k) := by
        fun_prop
      have ht : Continuous fun p : I × (Fin k → I) => ((p.1 : I) : ℝ) := by fun_prop
      exact ((continuous_const.sub ht).smul hq).add (ht.smul continuous_const)
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro s
    simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero,
      ContinuousMap.comp_apply]
    rw [← ha s, ← cell_sphere]
    rfl
  · intro s
    simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add,
      ContinuousMap.const_apply]
    rw [← hc, ← cell_sphere]
    rfl
  · intro t s hs
    simp only [ContinuousMap.comp_apply]
    have hqs : q s = c := cubeSphereQuotient_boundary k s hs
    change cell φ a ⟨(1 - (t : ℝ)) • ((q s : Sphere k) : Eu k) +
        (t : ℝ) • ((c : Sphere k) : Eu k), hmem t s⟩ = ι φ (γ s)
    have hv : (1 - (t : ℝ)) • ((q s : Sphere k) : Eu k) + (t : ℝ) • ((c : Sphere k) : Eu k) =
        ((c : Sphere k) : Eu k) := by
      rw [hqs, ← add_smul, sub_add_cancel, one_smul]
    have hcell : cell φ a ⟨(1 - (t : ℝ)) • ((q s : Sphere k) : Eu k) +
        (t : ℝ) • ((c : Sphere k) : Eu k), hmem t s⟩ = cell φ a (sphereToBall k c) := by
      congr 1
      exact Subtype.ext hv
    rw [hcell, cell_sphere, hc, hγ s hs]

end Attach

end

end Submission.Obl.hs304_integral_em_odd_existence
