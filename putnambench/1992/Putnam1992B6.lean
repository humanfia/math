import Mathlib

open Topology Filter Nat Function Polynomial

/--
Let $M$ be a set of real $n \times n$ matrices such that
\begin{itemize}
\item[(i)] $I \in M$, where $I$ is the $n \times n$ identity matrix;
\item[(ii)] if $A \in M$ and $B \in M$, then either $AB \in M$ or $-AB \in M$, but not both;
\item[(iii)] if $A \in M$ and $B \in M$, then either $AB = BA$ or $AB = -BA$;
\item[(iv)] if $A \in M$ and $A \neq I$, there is at least one $B \in M$ such that $AB = -BA$.
\end{itemize}
Prove that $M$ contains at most $n^2$ matrices.
-/
theorem putnam_1992_b6
  (n : ℕ)
  (npos : 0 < n)
  (M : Set (Matrix (Fin n) (Fin n) ℝ))
  (h1 : 1 ∈ M)
  (h2 : ∀ A ∈ M, ∀ B ∈ M, Xor' (A * B ∈ M) (-A * B ∈ M))
  (h3 : ∀ A ∈ M, ∀ B ∈ M, (A * B = B * A) ∨ (A * B = -B * A))
  (h4 : ∀ A ∈ M, A ≠ 1 → ∃ B ∈ M, A * B = -B * A) :
  M.encard ≤ n ^ 2 :=
by
  classical
  let Mat := Matrix (Fin n) (Fin n) ℝ
  have no_neg_mem : ∀ A : Mat, A ∈ M → -A ∉ M := by
    intro A hA hnegA
    have hx : Xor' (A ∈ M) (-A ∈ M) := by
      simpa using h2 A hA (1 : Mat) h1
    rcases hx with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact hnot hnegA
    · exact hnot hA
  have no_zero_mem : (0 : Mat) ∉ M := by
    intro h0
    exact (no_neg_mem (0 : Mat) h0) (by simpa using h0)
  have central_eq_one :
      ∀ C : Mat, C ∈ M → (∀ B : Mat, B ∈ M → C * B = B * C) → C = 1 := by
    intro C hC hcomm
    by_contra hCne
    obtain ⟨B, hB, hanti⟩ := h4 C hC hCne
    have hself : C * B = -(C * B) := by
      calc
        C * B = -B * C := hanti
        _ = -(B * C) := by rw [Matrix.neg_mul]
        _ = -(C * B) := by rw [hcomm B hB]
    have hCBzero : C * B = 0 := by
      ext i j
      change (C * B) i j = (0 : ℝ)
      have hij : (C * B) i j = -((C * B) i j) := by
        simpa using congrArg (fun X : Mat => X i j) hself
      linarith
    have hzeroM : (0 : Mat) ∈ M := by
      rcases h2 C hC B hB with ⟨hmem, _⟩ | ⟨hmem, _⟩
      · simpa [hCBzero] using hmem
      · have hnegzero : (-C) * B = (0 : Mat) := by
          rw [Matrix.neg_mul, hCBzero, neg_zero]
        simpa [hnegzero] using hmem
    exact no_zero_mem hzeroM
  have sq_comm :
      ∀ A : Mat, A ∈ M → ∀ B : Mat, B ∈ M → (A * A) * B = B * (A * A) := by
    intro A hA B hB
    rcases h3 A hA B hB with hcomm | hanti
    · calc
        (A * A) * B = A * (A * B) := by rw [Matrix.mul_assoc]
        _ = A * (B * A) := by rw [hcomm]
        _ = (A * B) * A := by rw [Matrix.mul_assoc]
        _ = (B * A) * A := by rw [hcomm]
        _ = B * (A * A) := by rw [Matrix.mul_assoc]
    · calc
        (A * A) * B = A * (A * B) := by rw [Matrix.mul_assoc]
        _ = A * ((-B) * A) := by rw [hanti]
        _ = (A * (-B)) * A := by rw [Matrix.mul_assoc]
        _ = (-(A * B)) * A := by rw [Matrix.mul_neg]
        _ = (-((-B) * A)) * A := by rw [hanti]
        _ = (B * A) * A := by
          have hneg : -((-B) * A) = B * A := by
            rw [Matrix.neg_mul]
            simp
          rw [hneg]
        _ = B * (A * A) := by rw [Matrix.mul_assoc]
  have square_eq_one_or_neg_one :
      ∀ A : Mat, A ∈ M → A * A = 1 ∨ A * A = -1 := by
    intro A hA
    have hcentral_sq : ∀ B : Mat, B ∈ M → (A * A) * B = B * (A * A) :=
      sq_comm A hA
    rcases h2 A hA A hA with ⟨hmem, _⟩ | ⟨hmem, _⟩
    · exact Or.inl (central_eq_one (A * A) hmem hcentral_sq)
    · have hmem' : -(A * A) ∈ M := by
        simpa [Matrix.neg_mul] using hmem
      have hcentral_neg : ∀ B : Mat, B ∈ M → (-(A * A)) * B = B * (-(A * A)) := by
        intro B hB
        calc
          (-(A * A)) * B = -((A * A) * B) := by rw [Matrix.neg_mul]
          _ = -(B * (A * A)) := by rw [hcentral_sq B hB]
          _ = B * (-(A * A)) := by rw [Matrix.mul_neg]
      have hneg_eq_one : -(A * A) = (1 : Mat) :=
        central_eq_one (-(A * A)) hmem' hcentral_neg
      exact Or.inr (by simpa using congrArg Neg.neg hneg_eq_one)
  have trace_eq_zero_of_ne_one :
      ∀ A : Mat, A ∈ M → A ≠ 1 → A.trace = 0 := by
    intro A hA hAne
    obtain ⟨B, hB, hanti⟩ := h4 A hA hAne
    have hmul : A * (B * B) = -(B * A * B) := by
      calc
        A * (B * B) = (A * B) * B := by rw [Matrix.mul_assoc]
        _ = ((-B) * A) * B := by rw [hanti]
        _ = (-(B * A)) * B := by rw [Matrix.neg_mul]
        _ = -((B * A) * B) := by rw [Matrix.neg_mul]
        _ = -(B * A * B) := by rw [Matrix.mul_assoc]
    rcases square_eq_one_or_neg_one B hB with hBsq | hBsq
    · have hAeq : A = -(B * A * B) := by
        calc
          A = A * (1 : Mat) := by rw [Matrix.mul_one]
          _ = A * (B * B) := by rw [hBsq]
          _ = -(B * A * B) := hmul
      have hcycle : (B * A * B).trace = A.trace := by
        calc
          (B * A * B).trace = (B * B * A).trace := Matrix.trace_mul_cycle B A B
          _ = ((1 : Mat) * A).trace := by rw [hBsq]
          _ = A.trace := by rw [Matrix.one_mul]
      have hself : A.trace = -A.trace := by
        calc
          A.trace = (-(B * A * B)).trace := congrArg Matrix.trace hAeq
          _ = -(B * A * B).trace := by rw [Matrix.trace_neg]
          _ = -A.trace := by rw [hcycle]
      linarith
    · have hAeq : A = B * A * B := by
        have hneg : -A = -(B * A * B) := by
          calc
            -A = A * (-1 : Mat) := by
              rw [Matrix.mul_neg, Matrix.mul_one]
            _ = A * (B * B) := by rw [hBsq]
            _ = -(B * A * B) := hmul
        exact neg_inj.mp hneg
      have hcycle : (B * A * B).trace = -A.trace := by
        calc
          (B * A * B).trace = (B * B * A).trace := Matrix.trace_mul_cycle B A B
          _ = ((-1 : Mat) * A).trace := by rw [hBsq]
          _ = (-A).trace := by rw [Matrix.neg_mul, Matrix.one_mul]
          _ = -A.trace := by rw [Matrix.trace_neg]
      have hself : A.trace = -A.trace := by
        calc
          A.trace = (B * A * B).trace := congrArg Matrix.trace hAeq
          _ = -A.trace := hcycle
      linarith
  have product_ne_one :
      ∀ A : Mat, A ∈ M → ∀ B : Mat, B ∈ M → A ≠ B → A * B ≠ 1 := by
    intro A hA B hB hABne hprod
    rcases square_eq_one_or_neg_one A hA with hAsq | hAsq
    · have hB_eq_A : B = A := by
        calc
          B = (1 : Mat) * B := by rw [Matrix.one_mul]
          _ = (A * A) * B := by rw [hAsq]
          _ = A * (A * B) := by rw [Matrix.mul_assoc]
          _ = A * (1 : Mat) := by rw [hprod]
          _ = A := by rw [Matrix.mul_one]
      exact hABne hB_eq_A.symm
    · have hB_eq_negA : B = -A := by
        have hnegB_eq_A : -B = A := by
          calc
            -B = (-1 : Mat) * B := by rw [Matrix.neg_mul, Matrix.one_mul]
            _ = (A * A) * B := by rw [hAsq]
            _ = A * (A * B) := by rw [Matrix.mul_assoc]
            _ = A * (1 : Mat) := by rw [hprod]
            _ = A := by rw [Matrix.mul_one]
        exact neg_eq_iff_eq_neg.mp hnegB_eq_A
      exact (no_neg_mem A hA) (by simpa [hB_eq_negA] using hB)
  have neg_product_ne_one :
      ∀ A : Mat, A ∈ M → ∀ B : Mat, B ∈ M → A ≠ B → -(A * B) ≠ 1 := by
    intro A hA B hB hABne hprod
    have hprod' : A * B = (-1 : Mat) := by
      simpa using congrArg Neg.neg hprod
    rcases square_eq_one_or_neg_one A hA with hAsq | hAsq
    · have hB_eq_negA : B = -A := by
        calc
          B = (1 : Mat) * B := by rw [Matrix.one_mul]
          _ = (A * A) * B := by rw [hAsq]
          _ = A * (A * B) := by rw [Matrix.mul_assoc]
          _ = A * (-1 : Mat) := by rw [hprod']
          _ = -A := by rw [Matrix.mul_neg, Matrix.mul_one]
      exact (no_neg_mem A hA) (by simpa [hB_eq_negA] using hB)
    · have hB_eq_A : B = A := by
        have hnegB_eq_negA : -B = -A := by
          calc
            -B = (-1 : Mat) * B := by rw [Matrix.neg_mul, Matrix.one_mul]
            _ = (A * A) * B := by rw [hAsq]
            _ = A * (A * B) := by rw [Matrix.mul_assoc]
            _ = A * (-1 : Mat) := by rw [hprod']
            _ = -A := by rw [Matrix.mul_neg, Matrix.mul_one]
        exact neg_inj.mp hnegB_eq_negA
      exact hABne hB_eq_A.symm
  have trace_mul_eq_zero_of_ne :
      ∀ A : Mat, A ∈ M → ∀ B : Mat, B ∈ M → A ≠ B → (A * B).trace = 0 := by
    intro A hA B hB hABne
    rcases h2 A hA B hB with ⟨hmem, _⟩ | ⟨hmem, _⟩
    · exact trace_eq_zero_of_ne_one (A * B) hmem
        (product_ne_one A hA B hB hABne)
    · have hmem' : -(A * B) ∈ M := by
        simpa [Matrix.neg_mul] using hmem
      have htrneg : (-(A * B)).trace = 0 :=
        trace_eq_zero_of_ne_one (-(A * B)) hmem'
          (neg_product_ne_one A hA B hB hABne)
      have hnegtr : -((A * B).trace) = 0 := by
        simpa [Matrix.trace_neg] using htrneg
      linarith
  have trace_sq_ne_zero : ∀ A : Mat, A ∈ M → (A * A).trace ≠ 0 := by
    intro A hA
    have hnR : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt npos)
    rcases square_eq_one_or_neg_one A hA with hAsq | hAsq
    · have htr : (A * A).trace = (n : ℝ) := by
        rw [hAsq, Matrix.trace_one]
        simp [Fintype.card_fin]
      simpa [htr] using hnR
    · have htr : (A * A).trace = -(n : ℝ) := by
        rw [hAsq, Matrix.trace_neg, Matrix.trace_one]
        simp [Fintype.card_fin]
      simpa [htr] using (neg_ne_zero.mpr hnR)
  have hlin : LinearIndepOn ℝ (fun A : Mat => A) M := by
    change LinearIndependent ℝ (fun A : M => (A : Mat))
    rw [linearIndependent_iff']
    intro s g hsum A hAins
    have htrace_sum :
        ∑ X ∈ s, g X * (((X : Mat) * (A : Mat)).trace) = 0 := by
      let T : Mat →ₗ[ℝ] ℝ :=
        (Matrix.traceLinearMap (Fin n) ℝ ℝ).comp (LinearMap.mulRight ℝ (A : Mat))
      have hT := congrArg T hsum
      simpa [T] using hT
    have hsingle :
        ∑ X ∈ s, g X * (((X : Mat) * (A : Mat)).trace) =
          g A * (((A : Mat) * (A : Mat)).trace) := by
      exact Finset.sum_eq_single_of_mem A hAins (by
        intro B hBins hBAne
        have hvalne : (B : Mat) ≠ (A : Mat) := by
          intro hval
          exact hBAne (Subtype.ext hval)
        have htr :
            (((B : Mat) * (A : Mat)).trace) = 0 :=
          trace_mul_eq_zero_of_ne (B : Mat) B.property (A : Mat) A.property hvalne
        simp [htr])
    have hcoef_mul : g A * (((A : Mat) * (A : Mat)).trace) = 0 := by
      rw [← hsingle]
      exact htrace_sum
    have hdiag : (((A : Mat) * (A : Mat)).trace) ≠ 0 :=
      trace_sq_ne_zero (A : Mat) A.property
    rcases mul_eq_zero.mp hcoef_mul with hg | hbad
    · exact hg
    · exact (hdiag hbad).elim
  have henc : M.encard ≤ Cardinal.toENat (Module.rank ℝ Mat) :=
    hlin.encard_le_toENat_rank
  have hrank : Cardinal.toENat (Module.rank ℝ Mat) = (n ^ 2 : ℕ∞) := by
    have hfinrank : Module.finrank ℝ Mat = n ^ 2 := by
      rw [Module.finrank_matrix]
      simp [Fintype.card_fin, pow_two]
    have hrank_eq : Module.rank ℝ Mat = (n ^ 2 : Cardinal) := by
      rw [← Module.finrank_eq_rank ℝ Mat, hfinrank]
      norm_num
    rw [hrank_eq]
    simp
  exact henc.trans_eq hrank
