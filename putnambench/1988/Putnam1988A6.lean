import Mathlib

open Set Filter Topology

private lemma putnam_1988_a6_linearIndepOn_of_encard_eq
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} {evecs t : Set V}
    (hind : ∀ sevecs : Fin n → V,
      (Set.range sevecs ⊆ evecs ∧ (Set.range sevecs).encard = n) →
        LinearIndependent F sevecs)
    (htsub : t ⊆ evecs) (htcard : t.encard = n) :
    LinearIndepOn F id t := by
  classical
  have htfin : t.Finite := Set.finite_of_encard_eq_coe htcard
  haveI : Fintype t := htfin.fintype
  have htcard_nat : t.toFinset.card = n := by
    apply ENat.coe_inj.mp
    calc
      (t.toFinset.card : ℕ∞) = t.encard := by
        rw [Set.encard_eq_coe_toFinset_card]
      _ = (n : ℕ∞) := htcard
  have htcard_type : Fintype.card t = n := by
    rw [← Set.toFinset_card t]
    exact htcard_nat
  let e : t ≃ Fin n := Fintype.equivFinOfCardEq htcard_type
  let sevecs : Fin n → V := fun i => ((e.symm i : t) : V)
  have hrange : Set.range sevecs = t := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property
    · intro hx
      refine ⟨e ⟨x, hx⟩, ?_⟩
      simp [sevecs]
  have hli := hind sevecs ⟨by simpa [hrange] using htsub, by simpa [hrange] using htcard⟩
  exact hli.linearIndepOn_id' hrange

private lemma putnam_1988_a6_basis_eigen_coeff_eq_zero
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι F V) (A : Module.End F V)
    (lam : ι → F) (x : V) (μ : F)
    (hA : ∀ i, A (b i) = lam i • b i)
    (hx : A x = μ • x) (i : ι) :
    (b.repr x i) * (lam i - μ) = 0 := by
  have hsumA : A x = ∑ j, (b.repr x j) • A (b j) := by
    calc
      A x = A (∑ j, (b.repr x j) • b j) := by rw [b.sum_repr]
      _ = ∑ j, (b.repr x j) • A (b j) := by simp only [map_sum, map_smul]
  have hrel : ∑ j, ((b.repr x j) * (lam j - μ)) • b j = 0 := by
    calc
      ∑ j, ((b.repr x j) * (lam j - μ)) • b j
          = ∑ j, ((b.repr x j) * lam j) • b j -
              ∑ j, ((b.repr x j) * μ) • b j := by
              simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
      _ = ∑ j, (b.repr x j) • (lam j • b j) -
              μ • (∑ j, (b.repr x j) • b j) := by
              congr 1
              · apply Finset.sum_congr rfl
                intro j _
                rw [smul_smul]
              · rw [Finset.smul_sum]
                apply Finset.sum_congr rfl
                intro j _
                rw [smul_smul]
                congr 1
                ring
      _ = ∑ j, (b.repr x j) • A (b j) - μ • x := by
              simp only [hA, b.sum_repr]
      _ = A x - μ • x := by rw [hsumA]
      _ = 0 := by rw [hx, sub_self]
  exact Fintype.linearIndependent_iff.mp b.linearIndependent
    (fun j => (b.repr x j) * (lam j - μ)) hrel i

abbrev putnam_1988_a6_solution : Prop := True
-- True
/--
If a linear transformation $A$ on an $n$-dimensional vector space has $n+1$ eigenvectors such that any $n$ of them are linearly independent, does it follow that $A$ is a scalar multiple of the identity? Prove your answer.
-/
theorem putnam_1988_a6
: (∀ (F V : Type*) (_ : Field F) (_ : AddCommGroup V) (_ : Module F V) (_ : FiniteDimensional F V) (n : ℕ) (A : Module.End F V) (evecs : Set V), (n = Module.finrank F V ∧ evecs ⊆ {v : V | ∃ f : F, A.HasEigenvector f v} ∧ evecs.encard = n + 1 ∧ (∀ sevecs : Fin n → V, (Set.range sevecs ⊆ evecs ∧ (Set.range sevecs).encard = n) → LinearIndependent F sevecs)) → (∃ c : F, A = c • LinearMap.id)) ↔ putnam_1988_a6_solution :=
by
  rw [putnam_1988_a6_solution]
  constructor
  · intro _
    trivial
  · intro _ F V instF instAdd instModule instFiniteDim n A evecs h
    letI : Field F := instF
    letI : AddCommGroup V := instAdd
    letI : Module F V := instModule
    letI : FiniteDimensional F V := instFiniteDim
    classical
    rcases h with ⟨hn, hevecs, hcard, hind⟩
    have hnonempty : evecs.Nonempty := by
      rw [← Set.encard_ne_zero]
      rw [hcard]
      exact_mod_cast (Nat.succ_ne_zero n)
    obtain ⟨w, hwS⟩ := hnonempty
    obtain ⟨μ, hμw⟩ := hevecs hwS
    let B : Set V := evecs \ {w}
    have hBsub : B ⊆ evecs := Set.diff_subset
    have hBcard_add : B.encard + 1 = evecs.encard := by
      simpa [B] using (Set.encard_diff_singleton_add_one hwS)
    have hBcard : B.encard = (n : ℕ∞) := by
      apply WithTop.add_right_cancel (show (1 : ℕ∞) ≠ ⊤ by simp)
      calc
        B.encard + 1 = evecs.encard := hBcard_add
        _ = (n : ℕ∞) + 1 := by simpa [ENat.coe_add] using hcard
    have hBfin : B.Finite := Set.finite_of_encard_eq_coe hBcard
    haveI : Fintype B := hBfin.fintype
    have hBcard_nat : B.toFinset.card = n := by
      apply ENat.coe_inj.mp
      calc
        (B.toFinset.card : ℕ∞) = B.encard := by
          rw [Set.encard_eq_coe_toFinset_card]
        _ = (n : ℕ∞) := hBcard
    have hBcard_finrank : B.toFinset.card = Module.finrank F V := hBcard_nat.trans hn
    have hBcard_type : Fintype.card B = Module.finrank F V := by
      rw [← Set.toFinset_card B]
      exact hBcard_finrank
    have hBli : LinearIndepOn F id B :=
      putnam_1988_a6_linearIndepOn_of_encard_eq hind hBsub hBcard
    have hBspan : Submodule.span F (Set.range (fun b : B => (b : V))) = ⊤ :=
      hBli.linearIndependent.span_eq_top_of_card_eq_finrank' hBcard_type
    refine ⟨μ, ?_⟩
    apply LinearMap.ext_on_range hBspan
    intro b
    haveI : Nonempty B := ⟨b⟩
    let basisB : Module.Basis B F V :=
      setBasisOfLinearIndependentOfCardEqFinrank hBli.linearIndependent hBcard_finrank
    have hbasis_apply : ∀ i : B, basisB i = (i : V) := by
      intro i
      simp [basisB]
    let lam : B → F := fun i => Classical.choose (hevecs i.property.1)
    have hlam : ∀ i : B, A.HasEigenvector (lam i) (i : V) := by
      intro i
      exact Classical.choose_spec (hevecs i.property.1)
    have hA_basis : ∀ i : B, A (basisB i) = lam i • basisB i := by
      intro i
      simpa [hbasis_apply i] using (hlam i).apply_eq_smul
    have hw_not_B : w ∉ B := by
      simp [B]
    have hw_not_rest : w ∉ B \ {(b : V)} := by
      exact fun hx => hw_not_B hx.1
    have hCsub : insert w (B \ {(b : V)}) ⊆ evecs := by
      intro x hx
      rcases hx with rfl | hxrest
      · exact hwS
      · exact hxrest.1.1
    have hrest_card_add : (B \ {(b : V)}).encard + 1 = B.encard := by
      simpa using (Set.encard_diff_singleton_add_one b.property)
    have hCcard : (insert w (B \ {(b : V)})).encard = (n : ℕ∞) := by
      calc
        (insert w (B \ {(b : V)})).encard = (B \ {(b : V)}).encard + 1 :=
          Set.encard_insert_of_notMem hw_not_rest
        _ = B.encard := hrest_card_add
        _ = (n : ℕ∞) := hBcard
    have hCli : LinearIndepOn F id (insert w (B \ {(b : V)})) :=
      putnam_1988_a6_linearIndepOn_of_encard_eq hind hCsub hCcard
    have hw_not_span : w ∉ Submodule.span F (B \ {(b : V)}) := by
      have hnot := hCli.notMem_span_of_insert (i := w) (s := B \ {(b : V)}) hw_not_rest
      simpa using hnot
    have himage : basisB '' (Set.univ \ {b}) = B \ {(b : V)} := by
      ext x
      simp [hbasis_apply]
    have hcoeff_ne : basisB.repr w b ≠ 0 := by
      intro hzero
      have hsupp : ↑(basisB.repr w).support ⊆ (Set.univ \ {b}) := by
        intro j hj
        constructor
        · exact Set.mem_univ _
        · intro hjb
          apply (Finsupp.mem_support_iff.mp hj)
          rw [hjb]
          exact hzero
      have hw_mem_idx : w ∈ Submodule.span F (basisB '' (Set.univ \ {b})) := by
        rw [Module.Basis.mem_span_image basisB]
        exact hsupp
      have hw_mem_rest : w ∈ Submodule.span F (B \ {(b : V)}) := by
        simpa [himage] using hw_mem_idx
      exact hw_not_span hw_mem_rest
    have hcoord :=
      putnam_1988_a6_basis_eigen_coeff_eq_zero basisB A lam w μ hA_basis hμw.apply_eq_smul b
    have hlam_eq : lam b = μ := by
      have hdiff : lam b - μ = 0 := (mul_eq_zero.mp hcoord).resolve_left hcoeff_ne
      exact sub_eq_zero.mp hdiff
    have hAb : A (b : V) = μ • (b : V) := by
      calc
        A (b : V) = lam b • (b : V) := (hlam b).apply_eq_smul
        _ = μ • (b : V) := by rw [hlam_eq]
    simpa using hAb
