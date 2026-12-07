import Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.ArrangementCells

-- Adapted from the mesh in o022, branch split/s012, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/MeshChains.lean.

noncomputable section

open Set LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.CellTriangulation

open Classical

section
variable (T : Arrangement)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.IsChn, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Chains.lean:27-29, lib 73afa41051ce.
/-- A chain of representatives: pairwise comparable in the cell order. -/
def IsChn (S : Finset R3) : Prop :=
  (↑S : Set R3) ⊆ B T ∧ ∀ a ∈ S, ∀ b ∈ S, a ∈ Dc T b ∨ b ∈ Dc T a

end

section
variable (T : Arrangement)
variable {T}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.IsChn.mono, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Chains.lean:33-34, lib 73afa41051ce.
theorem IsChn.mono {S S' : Finset R3} (h : IsChn T S) (hS' : S' ⊆ S) : IsChn T S' :=
  ⟨fun _ hx => h.1 (hS' hx), fun a ha b hb => h.2 a (hS' ha) b (hS' hb)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.exists_top, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Chains.lean:36-59, lib 73afa41051ce.
/-- A nonempty chain has a top element. -/
theorem exists_top {S : Finset R3} (hS : IsChn T S) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ s ∈ S, s ∈ Dc T m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert a S haS ih =>
    rcases S.eq_empty_or_nonempty with hS0 | hS0
    · subst hS0
      refine ⟨a, Finset.mem_insert_self _ _, fun s hs => ?_⟩
      rw [Finset.mem_insert] at hs
      rcases hs with rfl | hs
      · exact self_mem_Dc _
      · exact absurd hs (Finset.notMem_empty s)
    · obtain ⟨m, hm, hmax⟩ := ih (hS.mono (Finset.subset_insert _ _)) hS0
      rcases hS.2 a (Finset.mem_insert_self _ _) m (Finset.mem_insert_of_mem hm) with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun s hs => ?_⟩
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact ham
        · exact hmax s hs
      · refine ⟨a, Finset.mem_insert_self _ _, fun s hs => ?_⟩
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact self_mem_Dc _
        · exact Dc_subset_of_mem_Dc hma (hmax s hs)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.affine_sum, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Chains.lean:61-71, lib 73afa41051ce.
/-- Evaluation of an affine functional on a finite combination with total weight one. -/
theorem affine_sum (φ : R3 →ᵃ[ℝ] ℝ) (S : Finset R3) (w : R3 → ℝ) (hw : ∑ s ∈ S, w s = 1) :
    φ (∑ s ∈ S, w s • s) = ∑ s ∈ S, w s * φ s := by
  have hφ : ∀ y, φ y = φ.linear y + φ 0 := fun y => by
    have := φ.map_vadd 0 y
    simpa using this
  rw [hφ (∑ s ∈ S, w s • s), map_sum]
  simp_rw [map_smul, smul_eq_mul]
  rw [show ∑ s ∈ S, w s * φ s = ∑ s ∈ S, (w s * φ.linear s + w s * φ 0) from
    Finset.sum_congr rfl (fun s _ => by rw [hφ s]; ring)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.sum_mem_Cc_top, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Chains.lean:73-93, lib 73afa41051ce.
/-- A positive combination of points of the closed cell of `m`, with positive weight on `m`,
lies in the open cell of `m`. -/
theorem sum_mem_Cc_top {S : Finset R3} {m : R3} (hmS : m ∈ S) (htop : ∀ s ∈ S, s ∈ Dc T m)
    {w : R3 → ℝ} (hw : ∀ s ∈ S, 0 < w s) (hw1 : ∑ s ∈ S, w s = 1) :
    ∑ s ∈ S, w s • s ∈ Cc T m := by
  classical
  intro φ hφ
  rw [affine_sum φ S w hw1]
  by_cases h : 0 ≤ φ m
  · simp only [h, iff_true]
    exact Finset.sum_nonneg (fun s hs => mul_nonneg (hw s hs).le (htop s hs φ hφ h))
  · simp only [h, iff_false, not_le]
    have hle : ∀ s ∈ S, φ s ≤ 0 := fun s hs =>
      neg_apply_nonneg.1 (htop s hs (-φ) (neg_mem_Arr hφ) (neg_apply_nonneg.2 (not_le.1 h).le))
    rw [← Finset.add_sum_erase S _ hmS]
    have h1 : w m * φ m < 0 := mul_neg_of_pos_of_neg (hw m hmS) (not_le.1 h)
    have h2 : ∑ s ∈ S.erase m, w s * φ s ≤ 0 := Finset.sum_nonpos (fun s hs => by
      have := (hw s (Finset.mem_of_mem_erase hs)).le
      have := hle s (Finset.mem_of_mem_erase hs)
      nlinarith)
    linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.rest_notMem_Cc, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Chains.lean:95-109, lib 73afa41051ce.
/-- A positive combination of a chain below `m` but avoiding `m` is outside the open cell
of `m`. -/
theorem rest_notMem_Cc {S : Finset R3} (hS : IsChn T S) {m : R3} (hmS : m ∈ S)
    {v : R3 → ℝ} (hv : ∀ s ∈ S.erase m, 0 < v s) (hv1 : ∑ s ∈ S.erase m, v s = 1) :
    ∑ s ∈ S.erase m, v s • s ∉ Cc T m := by
  intro hmem
  have hne : (S.erase m).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hv1
    exact zero_ne_one hv1
  obtain ⟨m₂, hm₂, htop₂⟩ := exists_top (hS.mono (Finset.erase_subset _ _)) hne
  have h₂ := sum_mem_Cc_top hm₂ htop₂ hv hv1
  have := eq_of_mem_Cc_of_mem_Cc (hS.1 hmS) (hS.1 (Finset.mem_of_mem_erase hm₂)) hmem h₂
  exact Finset.ne_of_mem_erase hm₂ this.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.peel, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Chains.lean:111-130, lib 73afa41051ce.
/-- Peeling off the top vertex of a positive combination. -/
theorem peel {S : Finset R3} {m : R3} (hmS : m ∈ S) {w : R3 → ℝ} (hw : ∀ s ∈ S, 0 < w s)
    (hw1 : ∑ s ∈ S, w s = 1) (hne : (S.erase m).Nonempty) :
    w m < 1 ∧ ∑ s ∈ S.erase m, w s / (1 - w m) = 1 ∧
      ∑ s ∈ S, w s • s = w m • m + (1 - w m) • ∑ s ∈ S.erase m, (w s / (1 - w m)) • s := by
  have hsum : ∑ s ∈ S.erase m, w s = 1 - w m := by
    rw [← hw1, ← Finset.add_sum_erase S w hmS]
    ring
  have hpos : 0 < ∑ s ∈ S.erase m, w s :=
    Finset.sum_pos (fun s hs => hw s (Finset.mem_of_mem_erase hs)) hne
  have hlt : w m < 1 := by linarith
  have h1 : (1 - w m) ≠ 0 := by linarith
  refine ⟨hlt, ?_, ?_⟩
  · rw [← Finset.sum_div, hsum, div_self h1]
  · rw [Finset.smul_sum, ← Finset.add_sum_erase S _ hmS]
    congr 1
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [smul_smul]
    congr 1
    field_simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.not_lt_of_combo_eq, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Chains.lean:132-154, lib 73afa41051ce.
/-- If `y` is outside the open cell of `m` while `y'` is in its closed cell, the weight of `m`
in `a • m + (1 - a) • y = a' • m + (1 - a') • y'` cannot be smaller on the left. -/
theorem not_lt_of_combo_eq {m y y' : R3} {a a' : ℝ} (hy' : y' ∈ Dc T m) (hyC : y ∉ Cc T m)
    (ha1 : a < 1) (ha' : a' ≤ 1) (h : a • m + (1 - a) • y = a' • m + (1 - a') • y') :
    ¬ a < a' := by
  intro hlt
  apply hyC
  have h1 : (1 - a) ≠ 0 := by linarith
  have hyeq : y = ((a' - a) / (1 - a)) • m + (1 - (a' - a) / (1 - a)) • y' := by
    apply smul_right_injective R3 h1
    simp only [smul_add, smul_smul]
    have e1 : (1 - a) * ((a' - a) / (1 - a)) = a' - a := by field_simp
    have e2 : (1 - a) * (1 - (a' - a) / (1 - a)) = 1 - a' := by field_simp; ring
    rw [e1, e2]
    have h' : (1 - a) • y = a' • m + (1 - a') • y' - a • m := by
      rw [← h]
      abel
    rw [h', sub_smul a' a m]
    abel
  rw [hyeq]
  have h2 : 0 < 1 - a := by linarith
  exact combo_mem_Cc (self_mem_Cc m) hy' (div_pos (by linarith) h2)
    (by rw [div_le_one h2]; linarith)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.chain_unique, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Chains.lean:156-271, lib 73afa41051ce.
/-- Uniqueness of positive barycentric representations over chains. -/
theorem chain_unique : ∀ (k : ℕ) (S S' : Finset R3), S.card ≤ k →
    IsChn T S → IsChn T S' → ∀ (w w' : R3 → ℝ), (∀ s ∈ S, 0 < w s) → (∀ s ∈ S', 0 < w' s) →
    ∑ s ∈ S, w s = 1 → ∑ s ∈ S', w' s = 1 →
    ∑ s ∈ S, w s • s = ∑ s ∈ S', w' s • s → S = S' ∧ ∀ s ∈ S, w s = w' s := by
  classical
  intro k
  induction k with
  | zero =>
    intro S S' hk hS hS' w w' hw hw' h1 h1' heq
    have : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hk)
    subst this
    simp at h1
  | succ k ih =>
    intro S S' hk hS hS' w w' hw hw' h1 h1' heq
    have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      simp at h1
    have hS'ne : S'.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      simp at h1'
    obtain ⟨m, hmS, htop⟩ := exists_top hS hSne
    obtain ⟨m', hmS', htop'⟩ := exists_top hS' hS'ne
    have hxm : ∑ s ∈ S, w s • s ∈ Cc T m := sum_mem_Cc_top hmS htop hw h1
    have hxm' : ∑ s ∈ S, w s • s ∈ Cc T m' := by
      rw [heq]
      exact sum_mem_Cc_top hmS' htop' hw' h1'
    have hmm' : m = m' := eq_of_mem_Cc_of_mem_Cc (hS.1 hmS) (hS'.1 hmS') hxm hxm'
    subst hmm'
    -- the case of a singleton chain
    have single : ∀ (U : Finset R3) (u : R3 → ℝ), m ∈ U → (∀ s ∈ U, 0 < u s) →
        ∑ s ∈ U, u s = 1 → ¬ (U.erase m).Nonempty → U = {m} ∧ u m = 1 ∧
          ∑ s ∈ U, u s • s = m := by
      intro U u hmU hu hu1 hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hU : U = {m} := by
        rw [← Finset.insert_erase hmU, hne]
        rfl
      subst hU
      rw [Finset.sum_singleton] at hu1
      refine ⟨rfl, hu1, ?_⟩
      rw [Finset.sum_singleton, hu1, one_smul]
    by_cases hne : (S.erase m).Nonempty <;> by_cases hne' : (S'.erase m).Nonempty
    · -- both chains continue below the top
      obtain ⟨hlt, hv1, hdec⟩ := peel hmS hw h1 hne
      obtain ⟨hlt', hv1', hdec'⟩ := peel hmS' hw' h1' hne'
      set y := ∑ s ∈ S.erase m, (w s / (1 - w m)) • s with hy
      set y' := ∑ s ∈ S'.erase m, (w' s / (1 - w' m)) • s with hy'
      have hv : ∀ s ∈ S.erase m, 0 < w s / (1 - w m) := fun s hs =>
        div_pos (hw s (Finset.mem_of_mem_erase hs)) (by linarith)
      have hv' : ∀ s ∈ S'.erase m, 0 < w' s / (1 - w' m) := fun s hs =>
        div_pos (hw' s (Finset.mem_of_mem_erase hs)) (by linarith)
      have hyC : y ∉ Cc T m := rest_notMem_Cc hS hmS hv hv1
      have hyC' : y' ∉ Cc T m := rest_notMem_Cc hS' hmS' hv' hv1'
      have hyD : y ∈ Dc T m := (Dc_convex m).sum_mem (fun s hs => (hv s hs).le) hv1
        (fun s hs => htop s (Finset.mem_of_mem_erase hs))
      have hyD' : y' ∈ Dc T m := (Dc_convex m).sum_mem (fun s hs => (hv' s hs).le) hv1'
        (fun s hs => htop' s (Finset.mem_of_mem_erase hs))
      have hcomb : w m • m + (1 - w m) • y = w' m • m + (1 - w' m) • y' := by
        rw [← hdec, ← hdec', heq]
      have hle1 := not_lt_of_combo_eq hyD' hyC hlt hlt'.le hcomb
      have hle2 := not_lt_of_combo_eq hyD hyC' hlt' hlt.le hcomb.symm
      have hwm : w m = w' m := le_antisymm (not_lt.1 hle2) (not_lt.1 hle1)
      have hyy : y = y' := by
        rw [← hwm] at hcomb
        have h0 : (1 - w m) ≠ 0 := by linarith
        exact smul_right_injective R3 h0 (add_left_cancel hcomb)
      have hcard : (S.erase m).card ≤ k := by
        rw [Finset.card_erase_of_mem hmS]
        omega
      rw [← hwm] at hv' hv1' hy'
      obtain ⟨hSS, hww⟩ := ih (S.erase m) (S'.erase m) hcard
        (hS.mono (Finset.erase_subset _ _)) (hS'.mono (Finset.erase_subset _ _))
        (fun s => w s / (1 - w m)) (fun s => w' s / (1 - w m)) hv hv' hv1 hv1'
        (by rw [← hy, ← hy', hyy])
      refine ⟨?_, fun s hs => ?_⟩
      · rw [← Finset.insert_erase hmS, ← Finset.insert_erase hmS', hSS]
      · by_cases hsm : s = m
        · rw [hsm, hwm]
        · have := hww s (Finset.mem_erase.2 ⟨hsm, hs⟩)
          have h0 : (1 - w m) ≠ 0 := by linarith
          simpa [div_left_inj₀ h0] using this
    · -- the right chain is the singleton
      exfalso
      obtain ⟨hlt, hv1, hdec⟩ := peel hmS hw h1 hne
      obtain ⟨-, hu1, hx'⟩ := single S' w' hmS' hw' h1' hne'
      have hv : ∀ s ∈ S.erase m, 0 < w s / (1 - w m) := fun s hs =>
        div_pos (hw s (Finset.mem_of_mem_erase hs)) (by linarith)
      have hyC := rest_notMem_Cc hS hmS hv hv1
      have hcomb : w m • m + (1 - w m) • ∑ s ∈ S.erase m, (w s / (1 - w m)) • s =
          (1 : ℝ) • m + ((1 : ℝ) - 1) • m := by
        rw [← hdec, heq, hx']
        simp
      exact not_lt_of_combo_eq (self_mem_Dc m) hyC hlt le_rfl hcomb hlt
    · -- the left chain is the singleton
      exfalso
      obtain ⟨hlt', hv1', hdec'⟩ := peel hmS' hw' h1' hne'
      obtain ⟨-, hu1, hx⟩ := single S w hmS hw h1 hne
      have hv' : ∀ s ∈ S'.erase m, 0 < w' s / (1 - w' m) := fun s hs =>
        div_pos (hw' s (Finset.mem_of_mem_erase hs)) (by linarith)
      have hyC' := rest_notMem_Cc hS' hmS' hv' hv1'
      have hcomb : w' m • m + (1 - w' m) • ∑ s ∈ S'.erase m, (w' s / (1 - w' m)) • s =
          (1 : ℝ) • m + ((1 : ℝ) - 1) • m := by
        rw [← hdec', ← heq, hx]
        simp
      exact not_lt_of_combo_eq (self_mem_Dc m) hyC' hlt' le_rfl hcomb hlt'
    · -- both chains are the singleton
      obtain ⟨hU, hu1, -⟩ := single S w hmS hw h1 hne
      obtain ⟨hU', hu1', -⟩ := single S' w' hmS' hw' h1' hne'
      refine ⟨hU.trans hU'.symm, fun s hs => ?_⟩
      rw [hU, Finset.mem_singleton] at hs
      rw [hs, hu1, hu1']

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.chain_affineIndependent, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Chains.lean:273-337, lib 73afa41051ce.
/-- Chains are affinely independent. -/
theorem chain_affineIndependent {S : Finset R3} (hS : IsChn T S) :
    AffineIndependent ℝ ((↑) : S → R3) := by
  classical
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w1 w2 hw1 hw2 heq
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
    Finset.affineCombination_eq_linear_combination _ _ _ hw2] at heq
  set M : ℝ := ∑ i : S, (|w1 i| + |w2 i|) + 1 with hM
  have hMb : ∀ i : S, |w1 i| + |w2 i| < M := by
    intro i
    have : |w1 i| + |w2 i| ≤ ∑ j : S, (|w1 j| + |w2 j|) :=
      Finset.single_le_sum (f := fun j : S => |w1 j| + |w2 j|)
        (fun j _ => by positivity) (Finset.mem_univ i)
    linarith
  have hM0 : 0 < M := by
    have : 0 ≤ ∑ j : S, (|w1 j| + |w2 j|) := Finset.sum_nonneg (fun j _ => by positivity)
    linarith
  set c : ℝ := 1 + (S.card : ℝ) * M with hc
  have hc0 : 0 < c := by positivity
  let W : (S → ℝ) → R3 → ℝ := fun w x => if h : x ∈ S then (w ⟨x, h⟩ + M) / c else 0
  have hWval : ∀ (w : S → ℝ) (i : S), W w i = (w i + M) / c := by
    intro w i
    simp [W, i.2]
  have hWpos : ∀ w : S → ℝ, (∀ i, |w i| < M) → ∀ s ∈ S, 0 < W w s := by
    intro w hw s hs
    have := hWval w ⟨s, hs⟩
    simp only at this
    rw [this]
    have h1 := hw ⟨s, hs⟩
    have h2 := neg_abs_le (w ⟨s, hs⟩)
    apply div_pos _ hc0
    linarith
  have hWsum : ∀ w : S → ℝ, ∑ i, w i = 1 → ∑ s ∈ S, W w s = 1 := by
    intro w hw
    rw [← Finset.sum_coe_sort S (W w)]
    simp_rw [hWval]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hw]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [hc]
    field_simp
  have hWvec : ∀ w : S → ℝ, ∑ s ∈ S, W w s • s =
      c⁻¹ • (∑ i, w i • (i : R3) + M • ∑ i : S, (i : R3)) := by
    intro w
    rw [← Finset.sum_coe_sort S (fun s => W w s • s)]
    simp_rw [hWval]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [div_eq_inv_mul, ← smul_smul, add_smul, smul_add]
  have hpos1 : ∀ i, |w1 i| < M := fun i => by
    have := hMb i
    have := abs_nonneg (w2 i)
    linarith
  have hpos2 : ∀ i, |w2 i| < M := fun i => by
    have := hMb i
    have := abs_nonneg (w1 i)
    linarith
  obtain ⟨-, hWeq⟩ := chain_unique S.card S S le_rfl hS hS (W w1) (W w2)
    (hWpos w1 hpos1) (hWpos w2 hpos2) (hWsum w1 hw1) (hWsum w2 hw2)
    (by rw [hWvec, hWvec, heq])
  funext i
  have := hWeq i i.2
  rw [hWval, hWval] at this
  have := (div_left_inj₀ hc0.ne').1 this
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.chain_hull_inter, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Chains.lean:339-383, lib 73afa41051ce.
/-- The hulls of two chains meet in the hull of their common vertices. -/
theorem chain_hull_inter {S S' : Finset R3} (hS : IsChn T S) (hS' : IsChn T S') :
    convexHull ℝ (↑S : Set R3) ∩ convexHull ℝ (↑S' : Set R3) =
      convexHull ℝ (↑(S ∩ S') : Set R3) := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hx, hx'⟩
    rw [Finset.mem_convexHull] at hx hx'
    obtain ⟨w, hw0, hw1, hwx⟩ := hx
    obtain ⟨w', hw0', hw1', hwx'⟩ := hx'
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hwx
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1'] at hwx'
    simp only [id] at hwx hwx'
    set Sp := S.filter (fun s => 0 < w s) with hSp
    set Sq := S'.filter (fun s => 0 < w' s) with hSq
    have hsum : ∑ s ∈ Sp, w s = 1 := by
      rw [hSp, Finset.sum_filter_of_ne (fun s hs hne => lt_of_le_of_ne (hw0 s hs) hne.symm)]
      exact hw1
    have hsum' : ∑ s ∈ Sq, w' s = 1 := by
      rw [hSq, Finset.sum_filter_of_ne (fun s hs hne => lt_of_le_of_ne (hw0' s hs) hne.symm)]
      exact hw1'
    have hvec : ∑ s ∈ Sp, w s • s = x := by
      rw [hSp, Finset.sum_filter_of_ne (fun s hs hne => lt_of_le_of_ne (hw0 s hs)
        (fun h => hne (by rw [← h, zero_smul])))]
      exact hwx
    have hvec' : ∑ s ∈ Sq, w' s • s = x := by
      rw [hSq, Finset.sum_filter_of_ne (fun s hs hne => lt_of_le_of_ne (hw0' s hs)
        (fun h => hne (by rw [← h, zero_smul])))]
      exact hwx'
    have hpos : ∀ s ∈ Sp, 0 < w s := fun s hs => (Finset.mem_filter.1 hs).2
    have hpos' : ∀ s ∈ Sq, 0 < w' s := fun s hs => (Finset.mem_filter.1 hs).2
    obtain ⟨hEq, -⟩ := chain_unique Sp.card Sp Sq le_rfl
      (hS.mono (Finset.filter_subset _ _)) (hS'.mono (Finset.filter_subset _ _))
      w w' hpos hpos' hsum hsum' (by rw [hvec, hvec'])
    have hsub : Sp ⊆ S ∩ S' := by
      intro s hs
      refine Finset.mem_inter.2 ⟨Finset.mem_of_mem_filter s hs, ?_⟩
      rw [hEq] at hs
      exact Finset.mem_of_mem_filter s hs
    rw [← hvec]
    refine convexHull_mono (Finset.coe_subset.2 hsub) ?_
    exact (convex_convexHull ℝ _).sum_mem (fun s hs => (hpos s hs).le) hsum
      (fun s hs => subset_convexHull ℝ _ (Finset.mem_coe.2 hs))
  · exact subset_inter (convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_left))
      (convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_right))

end

end Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.CellTriangulation
