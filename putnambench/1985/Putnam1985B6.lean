import Mathlib

open Set Filter Topology Real Polynomial Function

/--
Let $G$ be a finite set of real $n\times n$ matrices $\{M_i\}$, $1 \leq i \leq r$, which form a group under matrix
multiplication. Suppose that $\sum_{i=1}^r \mathrm{tr}(M_i)=0$, where $\mathrm{tr}(A)$ denotes the trace of the matrix $A$. Prove that $\sum_{i=1}^r M_i$ is the $n \times n$ zero matrix.
-/
theorem putnam_1985_b6
(n : ℕ)
(npos : n > 0)
(G : Finset (Matrix (Fin n) (Fin n) ℝ))
(groupG : (∀ g ∈ G, ∀ h ∈ G, g * h ∈ G) ∧ 1 ∈ G ∧ (∀ g ∈ G, ∃ h ∈ G, g * h = 1))
(hG : ∑ M ∈ G, Matrix.trace M = 0)
: (∑ M ∈ G, M = 0) :=
by
  classical
  have _ : n > 0 := npos
  let S : Matrix (Fin n) (Fin n) ℝ := ∑ M ∈ G, M
  have hcard_pos : 0 < G.card := Finset.card_pos.mpr ⟨1, groupG.2.1⟩
  have hcard_ne : (G.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard_pos)
  have hleft_sum (g : Matrix (Fin n) (Fin n) ℝ) (hg : g ∈ G) :
      ∑ M ∈ G, g * M = ∑ M ∈ G, M := by
    rcases groupG.2.2 g hg with ⟨h, hhG, hgh⟩
    have hhg : h * g = 1 := (mul_eq_one_comm.mp hgh)
    refine Finset.sum_nbij' (s := G) (t := G) (f := fun M => g * M) (g := fun M => M)
      (i := fun M => g * M) (j := fun M => h * M) ?_ ?_ ?_ ?_ ?_
    · intro M hM
      exact groupG.1 g hg M hM
    · intro M hM
      exact groupG.1 h hhG M hM
    · intro M hM
      calc
        h * (g * M) = (h * g) * M := by rw [← Matrix.mul_assoc]
        _ = M := by rw [hhg, Matrix.one_mul]
    · intro M hM
      calc
        g * (h * M) = (g * h) * M := by rw [← Matrix.mul_assoc]
        _ = M := by rw [hgh, Matrix.one_mul]
    · intro M hM
      rfl
  have hleft (g : Matrix (Fin n) (Fin n) ℝ) (hg : g ∈ G) : g * S = S := by
    dsimp [S]
    calc
      g * (∑ M ∈ G, M) = ∑ M ∈ G, g * M := by
        rw [Finset.mul_sum]
      _ = ∑ M ∈ G, M := hleft_sum g hg
  have hSsq : S * S = (G.card : ℝ) • S := by
    calc
      S * S = (∑ M ∈ G, M) * S := by rfl
      _ = ∑ M ∈ G, M * S := by
        rw [Finset.sum_mul]
      _ = ∑ M ∈ G, S := by
        refine Finset.sum_congr rfl ?_
        intro M hM
        exact hleft M hM
      _ = (G.card : ℝ) • S := by
        ext i j
        simp [Matrix.smul_apply]
  have htraceS : Matrix.trace S = 0 := by
    dsimp [S]
    rw [Matrix.trace_sum]
    exact hG
  let P : Matrix (Fin n) (Fin n) ℝ := ((G.card : ℝ)⁻¹) • S
  have hPidem_mat : P * P = P := by
    dsimp [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, hSsq]
    simp [smul_smul, hcard_ne]
  have hPtrace : Matrix.trace P = 0 := by
    dsimp [P]
    rw [Matrix.trace_smul, htraceS, smul_zero]
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' P
  have hfidem : IsIdempotentElem f := by
    change f * f = f
    simpa [f, Matrix.toLin'_mul, Module.End.mul_eq_comp] using
      congrArg (fun A => Matrix.toLin' A) hPidem_mat
  have hfin_cast : (Module.finrank ℝ (LinearMap.range f) : ℝ) = 0 := by
    rw [← LinearMap.IsProj.trace
      (LinearMap.IsIdempotentElem.isProj_range f hfidem)]
    simpa [f] using hPtrace
  have hfin_nat : Module.finrank ℝ (LinearMap.range f) = 0 := by
    exact_mod_cast hfin_cast
  have hfzero : f = 0 := by
    exact (LinearMap.range_eq_bot).mp
      ((Submodule.finrank_eq_zero (S := LinearMap.range f)).mp hfin_nat)
  have hPzero : P = 0 := by
    apply Matrix.toLin'.injective
    simpa [f] using hfzero
  have hrecover : (G.card : ℝ) • P = S := by
    dsimp [P]
    rw [smul_smul, mul_inv_cancel₀ hcard_ne, one_smul]
  calc
    (∑ M ∈ G, M) = S := rfl
    _ = (G.card : ℝ) • P := hrecover.symm
    _ = 0 := by rw [hPzero, smul_zero]
