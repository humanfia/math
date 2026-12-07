import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsEntropy

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- Nested scalar grids with an arbitrary positive integer base. -/
noncomputable def scalarPrefix (M k : ℕ) (x : ℝ) : ℤ := ⌊(M : ℝ) ^ k * x⌋

/-- A fine prefix determines every coarser prefix exactly, even for negative coordinates. -/
theorem scalarPrefix_div {M : ℕ} (hM : 0 < M) {k l : ℕ} (hkl : k ≤ l) (x : ℝ) :
    scalarPrefix M l x / ((M ^ (l - k) : ℕ) : ℤ) = scalarPrefix M k x := by
  have hmul : (M : ℝ) ^ l * x = (M ^ (l - k) : ℕ) * ((M : ℝ) ^ k * x) := by
    rw [Nat.cast_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkl]
  unfold scalarPrefix
  rw [hmul]
  exact Int.natCast_mul_floor_div_cancel (pow_pos hM _).ne' _

theorem scalarPrefix_nested {M : ℕ} (hM : 0 < M) {k l : ℕ} (hkl : k ≤ l)
    {x y : ℝ} (h : scalarPrefix M l x = scalarPrefix M l y) :
    scalarPrefix M k x = scalarPrefix M k y := by
  rw [← scalarPrefix_div hM hkl x, ← scalarPrefix_div hM hkl y, h]

/-- The next digit has exactly M possible integer locations in a fixed parent. -/
theorem scalarPrefix_child_mem {M : ℕ} (hM : 0 < M) (k : ℕ) (x : ℝ) :
    scalarPrefix M (k + 1) x ∈
      Ico ((M : ℤ) * scalarPrefix M k x) ((M : ℤ) * scalarPrefix M k x + M) := by
  have hm : (0 : ℤ) < M := by exact_mod_cast hM
  have hd : scalarPrefix M (k + 1) x / (M : ℤ) = scalarPrefix M k x := by
    simpa using scalarPrefix_div hM (show k ≤ k + 1 by omega) x
  have hlo := Int.ediv_mul_le (scalarPrefix M (k + 1) x) hm.ne'
  have hhi := Int.emod_lt_of_pos (scalarPrefix M (k + 1) x) hm
  have hsum := Int.emod_add_mul_ediv (scalarPrefix M (k + 1) x) (M : ℤ)
  rw [hd] at hlo hsum
  exact mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩

/-- A grid observation in finitely many real coordinates. -/
noncomputable def vectorPrefix {d : ℕ} (M k : ℕ) (x : Fin d → ℝ) : Fin d → ℤ :=
  fun j => scalarPrefix M k (x j)

theorem vectorPrefix_div {d M : ℕ} (hM : 0 < M) {k l : ℕ} (hkl : k ≤ l)
    (x : Fin d → ℝ) :
    (fun j => vectorPrefix M l x j / ((M ^ (l - k) : ℕ) : ℤ)) = vectorPrefix M k x := by
  funext j
  exact scalarPrefix_div hM hkl (x j)

theorem vectorPrefix_nested {d M : ℕ} (hM : 0 < M) {k l : ℕ} (hkl : k ≤ l)
    {x y : Fin d → ℝ} (h : vectorPrefix M l x = vectorPrefix M l y) :
    vectorPrefix M k x = vectorPrefix M k y := by
  funext j
  exact scalarPrefix_nested hM hkl (congrFun h j)

/-- A parent cell contains at most M^d child cells, irrespective of how many
finite sample points occupy them. -/
theorem vectorPrefix_branching {Ω : Type*} {d M : ℕ} (hM : 0 < M)
    (k : ℕ) (S : Finset Ω) (X : Ω → Fin d → ℝ) (a : Fin d → ℤ) :
    ((S.filter (fun ω => vectorPrefix M k (X ω) = a)).image
      (fun ω => vectorPrefix M (k + 1) (X ω))).card ≤ M ^ d := by
  classical
  let boxes : Fin d → Finset ℤ := fun j => Ico ((M : ℤ) * a j) ((M : ℤ) * a j + M)
  have hsub : (S.filter (fun ω => vectorPrefix M k (X ω) = a)).image
      (fun ω => vectorPrefix M (k + 1) (X ω)) ⊆ Fintype.piFinset boxes := by
    intro v hv
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro j
    have hh := scalarPrefix_child_mem hM k (X ω j)
    change vectorPrefix M (k + 1) (X ω) j ∈
      Ico ((M : ℤ) * vectorPrefix M k (X ω) j)
        ((M : ℤ) * vectorPrefix M k (X ω) j + M) at hh
    rw [(mem_filter.mp hω).2] at hh
    exact hh
  calc
    _ ≤ (Fintype.piFinset boxes).card := card_le_card hsub
    _ = M ^ d := by
      simp only [boxes, Fintype.card_piFinset, Int.card_Ico, add_sub_cancel_left,
        Int.toNat_natCast, prod_const, card_univ, Fintype.card_fin]

/-- A coordinatewise cell prefix has at most d log M new entropy per step. -/
theorem vectorPrefix_condEnt_le {Ω : Type*} [Fintype Ω] {d M : ℕ} (hM : 0 < M)
    (k : ℕ) (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (X : Ω → Fin d → ℝ) :
    Obs.condEnt P (fun ω => vectorPrefix M (k + 1) (X ω))
      (fun ω => vectorPrefix M k (X ω)) ≤ d * Real.log M := by
  classical
  have hcard (ω : Ω) (hω : 0 < P ω) :
      (((univ.filter (fun ω' => 0 < P ω' ∧ vectorPrefix M k (X ω') =
        vectorPrefix M k (X ω))).image (fun ω' => vectorPrefix M (k + 1) (X ω'))).card : ℝ) ≤
        (M : ℝ) ^ d := by
    have hs : univ.filter (fun ω' => 0 < P ω' ∧ vectorPrefix M k (X ω') =
        vectorPrefix M k (X ω)) ⊆
        univ.filter (fun ω' => vectorPrefix M k (X ω') = vectorPrefix M k (X ω)) := by
      intro ω' hω'
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω').2.2⟩
    have hh := (card_le_card (image_subset_image hs)).trans
      (vectorPrefix_branching hM k univ X (vectorPrefix M k (X ω)))
    exact_mod_cast hh
  have hh := Obs.condEnt_le_log_of_card hP
    (fun ω => vectorPrefix M (k + 1) (X ω)) (fun ω => vectorPrefix M k (X ω)) hcard
  rw [hP1, mul_one, Real.log_pow] at hh
  exact hh

end Submission.Obl.br3_isotropic_uniform_rate_gap
