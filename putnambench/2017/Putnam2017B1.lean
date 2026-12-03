import Mathlib

open Topology Filter

private def putnam_2017_b1_line (v w : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {p | ∃ t : ℝ, p = v + t • w}

private lemma putnam_2017_b1_line_add_smul_mem_of_mem {v w q : Fin 2 → ℝ}
    (hq : q ∈ putnam_2017_b1_line v w) (a : ℝ) :
    q + a • w ∈ putnam_2017_b1_line v w := by
  rcases hq with ⟨t, rfl⟩
  refine ⟨t + a, ?_⟩
  ext i
  simp
  ring

private lemma putnam_2017_b1_line_eq_of_mem {v w q : Fin 2 → ℝ}
    (hq : q ∈ putnam_2017_b1_line v w) :
    putnam_2017_b1_line v w = putnam_2017_b1_line q w := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    rcases hq with ⟨s, rfl⟩
    refine ⟨t - s, ?_⟩
    ext i
    simp
    ring
  · rintro ⟨t, rfl⟩
    rcases hq with ⟨s, rfl⟩
    refine ⟨s + t, ?_⟩
    ext i
    simp
    ring

private lemma putnam_2017_b1_line_eq_of_smul_dir {q w1 w2 : Fin 2 → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hw : w1 = a • w2) :
    putnam_2017_b1_line q w1 = putnam_2017_b1_line q w2 := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t * a, ?_⟩
    ext i
    simp [hw]
    ring
  · rintro ⟨s, rfl⟩
    refine ⟨s / a, ?_⟩
    ext i
    simp [hw, div_eq_mul_inv]
    ring_nf
    field_simp [ha]

private def putnam_2017_b1_e0 : Fin 2 → ℝ := ![1, 0]

private def putnam_2017_b1_e1 : Fin 2 → ℝ := ![0, 1]

private lemma putnam_2017_b1_exists_not_mem_span_singleton (w : Fin 2 → ℝ) :
    ∃ u : Fin 2 → ℝ, u ∉ (ℝ ∙ w : Submodule ℝ (Fin 2 → ℝ)) := by
  by_cases h0 : w 0 = 0
  · refine ⟨putnam_2017_b1_e0, ?_⟩
    intro hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨a, ha⟩
    have hcoord := congrArg (fun x : Fin 2 → ℝ => x 0) ha
    simp [putnam_2017_b1_e0, h0] at hcoord
  · refine ⟨putnam_2017_b1_e1, ?_⟩
    intro hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨a, ha⟩
    have hcoord0 := congrArg (fun x : Fin 2 → ℝ => x 0) ha
    have hcoord1 := congrArg (fun x : Fin 2 → ℝ => x 1) ha
    simp [putnam_2017_b1_e1] at hcoord0 hcoord1
    rcases hcoord0 with ha0 | hw0
    · rw [ha0] at hcoord1
      norm_num at hcoord1
    · exact h0 hw0

private lemma putnam_2017_b1_not_mem_line_add_smul_of_not_mem_span {v w u : Fin 2 → ℝ}
    {c : ℝ} (hc : c ≠ 0)
    (hu : u ∉ (ℝ ∙ w : Submodule ℝ (Fin 2 → ℝ))) :
    v + c • u ∉ putnam_2017_b1_line v w := by
  intro hp
  rcases hp with ⟨t, ht⟩
  apply hu
  rw [Submodule.mem_span_singleton]
  refine ⟨c⁻¹ * t, ?_⟩
  have hcu : c • u = t • w := by
    have h := congrArg (fun x : Fin 2 → ℝ => x - v) ht
    simpa using h
  calc
    (c⁻¹ * t) • w = c⁻¹ • (t • w) := by simp [smul_smul]
    _ = c⁻¹ • (c • u) := by rw [hcu]
    _ = u := by simp [smul_smul, hc]

private lemma putnam_2017_b1_line_base_mem_of_two_offsets_mem {v w q u : Fin 2 → ℝ}
    (h1 : q + u ∈ putnam_2017_b1_line v w)
    (h2 : q + (2 : ℝ) • u ∈ putnam_2017_b1_line v w) :
    q ∈ putnam_2017_b1_line v w := by
  rcases h1 with ⟨t1, ht1⟩
  rcases h2 with ⟨t2, ht2⟩
  refine ⟨2 * t1 - t2, ?_⟩
  ext i
  have h1i := congrArg (fun x : Fin 2 → ℝ => x i) ht1
  have h2i := congrArg (fun x : Fin 2 → ℝ => x i) ht2
  simp at h1i h2i ⊢
  nlinarith

private lemma putnam_2017_b1_basis_coord_two {w : Fin 2 → (Fin 2 → ℝ)}
    (hlin : LinearIndependent ℝ w) (x : Fin 2 → ℝ) :
    x = ((basisOfLinearIndependentOfCardEqFinrank hlin (by simp) :
        Module.Basis (Fin 2) ℝ (Fin 2 → ℝ)).repr x 0) • w 0 +
      ((basisOfLinearIndependentOfCardEqFinrank hlin (by simp) :
        Module.Basis (Fin 2) ℝ (Fin 2 → ℝ)).repr x 1) • w 1 := by
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by simp)
  have h := b.sum_repr x
  rw [Fin.sum_univ_two] at h
  simpa [b] using h.symm

private lemma putnam_2017_b1_inter_of_lambda_one_property {L1 L2 : Set (Fin 2 → ℝ)}
    (hprop : ∀ lambda : ℝ, lambda ≠ 0 → ∀ P, (P ∉ L1 ∧ P ∉ L2) →
      ∃ A1 A2, A1 ∈ L1 ∧ A2 ∈ L2 ∧ (A2 - P = lambda • (A1 - P)))
    {P : Fin 2 → ℝ} (hP1 : P ∉ L1) (hP2 : P ∉ L2) :
    L1 ∩ L2 ≠ ∅ := by
  rcases hprop 1 one_ne_zero P ⟨hP1, hP2⟩ with
    ⟨A1, A2, hA1, hA2, hvec⟩
  have hAeq : A2 = A1 := by
    ext i
    have hi := congrArg (fun y : Fin 2 → ℝ => y i) hvec
    simp at hi
    nlinarith
  have hA1L2 : A1 ∈ L2 := by
    simpa [hAeq] using hA2
  exact Set.nonempty_iff_ne_empty.mp ⟨A1, ⟨hA1, hA1L2⟩⟩

/--
Let $L_1$ and $L_2$ be distinct lines in the plane. Prove that $L_1$ and $L_2$ intersect if and only if, for every real number $\lambda \neq 0$ and every point $P$ not on $L_1$ or $L_2$, there exist points $A_1$ on $L_1$ and $A_2$ on $L_2$ such that $\overrightarrow{PA_2}=\lambda \overrightarrow{PA_1}$.
-/
theorem putnam_2017_b1
  (lines : Set (Set (Fin 2 → ℝ)))
  (L1 L2 : Set (Fin 2 → ℝ))
  (L1L2lines : L1 ∈ lines ∧ L2 ∈ lines)
  (L1L2distinct : L1 ≠ L2)
  (hlines : lines = {L | ∃ v w : Fin 2 → ℝ, w ≠ 0 ∧ L = {p | ∃ t : ℝ, p = v + t • w}}) :
  L1 ∩ L2 ≠ ∅ ↔ (∀ lambda : ℝ, lambda ≠ 0 →
    ∀ P, (P ∉ L1 ∧ P ∉ L2) → ∃ A1 A2, A1 ∈ L1 ∧ A2 ∈ L2 ∧ (A2 - P = lambda • (A1 - P))) :=
by
  classical
  have hL1mem : L1 ∈ ({L | ∃ v w : Fin 2 → ℝ, w ≠ 0 ∧
      L = {p | ∃ t : ℝ, p = v + t • w}} : Set (Set (Fin 2 → ℝ))) := by
    simpa [hlines] using L1L2lines.1
  have hL2mem : L2 ∈ ({L | ∃ v w : Fin 2 → ℝ, w ≠ 0 ∧
      L = {p | ∃ t : ℝ, p = v + t • w}} : Set (Set (Fin 2 → ℝ))) := by
    simpa [hlines] using L1L2lines.2
  rcases hL1mem with ⟨v1, w1, hw1, hL1⟩
  rcases hL2mem with ⟨v2, w2, hw2, hL2⟩
  change L1 = putnam_2017_b1_line v1 w1 at hL1
  change L2 = putnam_2017_b1_line v2 w2 at hL2
  constructor
  · intro hinter
    rcases Set.nonempty_iff_ne_empty.mpr hinter with ⟨Q, hQ⟩
    have hQ1 : Q ∈ putnam_2017_b1_line v1 w1 := by
      simpa [hL1] using hQ.1
    have hQ2 : Q ∈ putnam_2017_b1_line v2 w2 := by
      simpa [hL2] using hQ.2
    let dirs : Fin 2 → (Fin 2 → ℝ) := ![w1, w2]
    have hlin : LinearIndependent ℝ dirs := by
      rw [linearIndependent_fin2]
      constructor
      · simpa [dirs] using hw2
      · intro a hdep
        have hdep' : a • w2 = w1 := by
          simpa [dirs] using hdep
        have ha : a ≠ 0 := by
          intro ha0
          apply hw1
          calc
            w1 = a • w2 := hdep'.symm
            _ = 0 := by simp [ha0]
        have hsame : L1 = L2 := by
          calc
            L1 = putnam_2017_b1_line v1 w1 := hL1
            _ = putnam_2017_b1_line Q w1 := putnam_2017_b1_line_eq_of_mem hQ1
            _ = putnam_2017_b1_line Q w2 := putnam_2017_b1_line_eq_of_smul_dir ha hdep'.symm
            _ = putnam_2017_b1_line v2 w2 := (putnam_2017_b1_line_eq_of_mem hQ2).symm
            _ = L2 := hL2.symm
        exact L1L2distinct hsame
    intro lambda hlambda P _hP
    let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hlin (by simp)
    let x : Fin 2 → ℝ := (lambda - 1) • (Q - P)
    let c0 : ℝ := b.repr x 0
    let c1 : ℝ := b.repr x 1
    refine ⟨Q + (-(c0 / lambda)) • w1, Q + c1 • w2, ?_, ?_, ?_⟩
    · have hmem := putnam_2017_b1_line_add_smul_mem_of_mem hQ1 (-(c0 / lambda))
      simpa [hL1] using hmem
    · have hmem := putnam_2017_b1_line_add_smul_mem_of_mem hQ2 c1
      simpa [hL2] using hmem
    · have hx : x = c0 • w1 + c1 • w2 := by
        have hbasis := putnam_2017_b1_basis_coord_two (w := dirs) hlin x
        simpa [b, c0, c1, dirs] using hbasis
      ext i
      have hxi := congrArg (fun y : Fin 2 → ℝ => y i) hx
      simp [x] at hxi ⊢
      field_simp [hlambda]
      nlinarith
  · intro hprop
    have hv1L1 : v1 ∈ L1 := by
      rw [hL1]
      exact ⟨0, by simp⟩
    rcases putnam_2017_b1_exists_not_mem_span_singleton w1 with ⟨u, hu⟩
    let P1 : Fin 2 → ℝ := v1 + u
    let P2 : Fin 2 → ℝ := v1 + (2 : ℝ) • u
    have hP1notL1 : P1 ∉ L1 := by
      rw [hL1]
      simpa [P1, one_smul] using
        (putnam_2017_b1_not_mem_line_add_smul_of_not_mem_span (v := v1) (w := w1)
          (u := u) (c := 1) one_ne_zero hu)
    have hP2notL1 : P2 ∉ L1 := by
      rw [hL1]
      simpa [P2] using
        (putnam_2017_b1_not_mem_line_add_smul_of_not_mem_span (v := v1) (w := w1)
          (u := u) (c := 2) (by norm_num) hu)
    by_cases hP1L2 : P1 ∈ L2
    · by_cases hP2L2 : P2 ∈ L2
      · have hP1line : v1 + u ∈ putnam_2017_b1_line v2 w2 := by
          simpa [hL2, P1] using hP1L2
        have hP2line : v1 + (2 : ℝ) • u ∈ putnam_2017_b1_line v2 w2 := by
          simpa [hL2, P2] using hP2L2
        have hv1L2line := putnam_2017_b1_line_base_mem_of_two_offsets_mem hP1line hP2line
        have hv1L2 : v1 ∈ L2 := by
          simpa [hL2] using hv1L2line
        exact Set.nonempty_iff_ne_empty.mp ⟨v1, ⟨hv1L1, hv1L2⟩⟩
      · exact putnam_2017_b1_inter_of_lambda_one_property hprop hP2notL1 hP2L2
    · exact putnam_2017_b1_inter_of_lambda_one_property hprop hP1notL1 hP1L2
