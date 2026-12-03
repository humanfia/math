import Submission.Obl.br3_rw_degree_controlled_collision_localization.Interfaces

/- Adapted from LOT o169/x0619, Collision.lean. Definitions and retained-law
inequalities are imported from accepted BR3TwoSided. -/
set_option autoImplicit false
namespace Submission.Obl.br3_rw_degree_controlled_collision_localization
open scoped BigOperators

theorem incidenceAtom_nonneg {X Y K : Type*} [DecidableEq K]
    (P : Finset X) (m : ℕ) (T : X → Finset Y) (tag : Y → K) (k : K) :
    0 ≤ incidenceAtom P m T tag k :=
  Submission.Lib.BR3TwoSided.incidenceLaw_nonneg P m T tag k

theorem incidenceCollision_nonneg {X Y K : Type*} [DecidableEq Y] [DecidableEq K]
    (P : Finset X) (m : ℕ) (T : X → Finset Y) (tag : Y → K) :
    0 ≤ incidenceCollision P m T tag :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem incidenceAtom_le_of_fiber_counts {X Y K : Type*} [DecidableEq K]
    (P : Finset X) (m : ℕ) (T : X → Finset Y) (tag : Y → K) (k : K)
    (hP : P.Nonempty) (hm : 0 < m) {M : ℝ}
    (hcount : ∀ x ∈ P, (((T x).filter (fun l => tag l = k)).card : ℝ) ≤ M * m) :
    incidenceAtom P m T tag k ≤ M := by
  classical
  have hden : 0 < (P.card : ℝ) * m :=
    mul_pos (Nat.cast_pos.mpr hP.card_pos) (Nat.cast_pos.mpr hm)
  apply (div_le_iff₀ hden).mpr
  calc
    _ ≤ ∑ _x ∈ P, M * (m : ℝ) := Finset.sum_le_sum hcount
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

theorem incidenceSpace_card {X Y : Type*} (P : Finset X) (m : ℕ)
    (T : X → Finset Y) (hm : ∀ x ∈ P, (T x).card = m) :
    (P.sigma T).card = P.card * m := by
  rw [Finset.card_sigma]
  simp only [Finset.sum_congr rfl hm, Finset.sum_const, smul_eq_mul]

theorem incidenceSpace_filter_card {X Y K : Type*} [DecidableEq K]
    (P : Finset X) (T : X → Finset Y) (tag : Y → K) (k : K) :
    ((P.sigma T).filter (fun p => tag p.2 = k)).card =
      ∑ x ∈ P, ((T x).filter (fun l => tag l = k)).card := by
  classical
  rw [Finset.filter_sigma, Finset.card_sigma]

theorem incidenceSpace_image {X Y K : Type*} [DecidableEq Y] [DecidableEq K]
    (P : Finset X) (T : X → Finset Y) (tag : Y → K) :
    (P.sigma T).image (fun p => tag p.2) = (P.biUnion T).image tag := by
  classical
  ext k
  simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨x, l⟩, ⟨hx, hl⟩, htag⟩
    exact ⟨l, ⟨x, hx, hl⟩, htag⟩
  · rintro ⟨l, ⟨x, hx, hl⟩, htag⟩
    exact ⟨⟨x, l⟩, ⟨hx, hl⟩, htag⟩

theorem incidenceAtom_sum {X Y K : Type*} [DecidableEq Y] [DecidableEq K]
    (P : Finset X) (m : ℕ) (T : X → Finset Y) (tag : Y → K)
    (hP : P.Nonempty) (hm : 0 < m) (hcard : ∀ x ∈ P, (T x).card = m) :
    ∑ k ∈ (P.biUnion T).image tag, incidenceAtom P m T tag k = 1 := by
  classical
  exact Submission.Lib.BR3TwoSided.incidenceLaw_total P m T tag
    ((P.biUnion T).image tag) hP hm hcard
    (fun x hx l hl => Finset.mem_image_of_mem tag (Finset.mem_biUnion.mpr ⟨x, hx, hl⟩))

/-- Collision is bounded by the largest atom of a probability law. -/
theorem incidenceCollision_le_atom_cap {X Y K : Type*} [DecidableEq Y] [DecidableEq K]
    (P : Finset X) (m : ℕ) (T : X → Finset Y) (tag : Y → K)
    (hP : P.Nonempty) (hm : 0 < m) (hcard : ∀ x ∈ P, (T x).card = m)
    {M : ℝ} (hcap : ∀ k ∈ (P.biUnion T).image tag, incidenceAtom P m T tag k ≤ M) :
    incidenceCollision P m T tag ≤ M := by
  calc
    _ ≤ ∑ k ∈ (P.biUnion T).image tag, M * incidenceAtom P m T tag k := by
      apply Finset.sum_le_sum
      intro k hk
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hcap k hk)
        (incidenceAtom_nonneg P m T tag k)
    _ = M := by rw [← Finset.mul_sum, incidenceAtom_sum P m T tag hP hm hcard, mul_one]


end Submission.Obl.br3_rw_degree_controlled_collision_localization
