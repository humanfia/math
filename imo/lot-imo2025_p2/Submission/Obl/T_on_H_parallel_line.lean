import Mathlib
import ChallengeDeps
import Submission.Obl.CD_on_line_MN
import Submission.Obl.P_linear_relations
import Submission.Obl.P_norm_relation
import Submission.Obl.vector_parallel_assembly
set_option linter.unusedVariables false

/-!
# `Submission.T_on_H_parallel_line`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.T_on_H_parallel_line`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/T_on_H_parallel_line/`
belong to this obligation.
-/

theorem Submission.T_on_H_parallel_line : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)], ∀ {M N A B C D P E F H : Pt} {Ω Γ : EuclideanGeometry.Sphere Pt}, Ω.center = M → Γ.center = N → Ω.radius < Γ.radius → A ∈ (Ω ∩ Γ : Set Pt) → B ∈ (Ω ∩ Γ : Set Pt) → A ≠ B → M ≠ N → C ∈ (line[ℝ, M, N] ∩ Ω : Set Pt) → D ∈ (line[ℝ, M, N] ∩ Γ : Set Pt) → List.Sbtw ℝ [C, M, N, D] → (hACD : AffineIndependent ℝ ![A, C, D]) → P = Affine.Simplex.circumcenter (⟨![A, C, D], hACD⟩ : Affine.Triangle ℝ Pt) → E ∈ (line[ℝ, A, P] ∩ Ω : Set Pt) → E ≠ A → F ∈ (line[ℝ, A, P] ∩ Γ : Set Pt) → F ≠ A → (hPMN : AffineIndependent ℝ ![P, M, N]) → H = Affine.Triangle.orthocenter (⟨![P, M, N], hPMN⟩ : Affine.Triangle ℝ Pt) → ∃ lam : ℝ, ((N -ᵥ A) +ᵥ M) -ᵥ H = lam • (P -ᵥ A) := by
  intro V Pt _ _ _ _ _ M N A B C D P E F H Ω Γ
    hΩc hΓc hRlt hA hB hAB hMN hC hD hSbtw hACD hP hE hEA hF hFA hPMN hH
  -- ### basic facts about the circles and the point A
  have hAΩ : A ∈ (Ω : Set Pt) := hA.1
  have hAΓ : A ∈ (Γ : Set Pt) := hA.2
  have hBΩ : B ∈ (Ω : Set Pt) := hB.1
  have hAΩd : dist A M = Ω.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hAΩ
    rwa [hΩc] at h
  have hAΓd : dist A N = Γ.radius := by
    have h := EuclideanGeometry.mem_sphere.mp hAΓ
    rwa [hΓc] at h
  -- `Ω.radius > 0`: otherwise `A = B = M`.
  have hr0 : 0 ≤ Ω.radius := EuclideanGeometry.Sphere.radius_nonneg_of_mem hAΩ
  have hrne : Ω.radius ≠ 0 := by
    intro h0
    have hAM : A = M := by
      have h := EuclideanGeometry.mem_sphere.mp hAΩ
      rw [hΩc, h0, dist_eq_zero] at h
      exact h
    have hBM : B = M := by
      have h := EuclideanGeometry.mem_sphere.mp hBΩ
      rw [hΩc, h0, dist_eq_zero] at h
      exact h
    exact hAB (hAM.trans hBM.symm)
  have hr : 0 < Ω.radius := lt_of_le_of_ne hr0 (Ne.symm hrne)
  -- ### notation: vectors from `M`
  let n : V := N -ᵥ M
  let a : V := A -ᵥ M
  let p : V := P -ᵥ M
  let d : ℝ := ‖n‖
  let O : Pt := Affine.Simplex.circumcenter (⟨![P, M, N], hPMN⟩ : Affine.Triangle ℝ Pt)
  let o : V := O -ᵥ M
  have hn : n = N -ᵥ M := rfl
  have ha : a = A -ᵥ M := rfl
  have hp : p = P -ᵥ M := rfl
  have hd : d = ‖n‖ := rfl
  have ho : o = O -ᵥ M := rfl
  -- ### the two norms of `a`
  have ha_norm : ‖a‖ = Ω.radius := by
    dsimp only [a]
    rw [← dist_eq_norm_vsub V]
    exact hAΩd
  have han_norm : ‖a - n‖ = Γ.radius := by
    dsimp only [a, n]
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V]
    exact hAΓd
  -- ### (1): `a·n = (r² + d² - R²)/2`
  have han : inner ℝ a n = (Ω.radius ^ 2 + d ^ 2 - Γ.radius ^ 2) / 2 := by
    have h1 : inner ℝ a a = Ω.radius ^ 2 := by
      rw [real_inner_self_eq_norm_sq, ha_norm]
    have h2 : inner ℝ (a - n) (a - n) = Γ.radius ^ 2 := by
      rw [real_inner_self_eq_norm_sq, han_norm]
    have h3 : inner ℝ n n = d ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
    rw [real_inner_sub_sub_self] at h2
    rw [h1, h3] at h2
    linarith
  -- ### `n` and `p` are linearly independent, from `P, M, N` affinely independent
  have hn_zero : n ≠ 0 := by
    intro h0
    have := congrArg (fun v : V => v +ᵥ M) h0
    simp only [zero_vadd, hn, vsub_vadd] at this
    exact hMN this.symm
  have hLI_pn : LinearIndependent ℝ ![p, n] := by
    have hbase := (affineIndependent_iff_linearIndependent_vsub ℝ ![P, M, N] (1 : Fin 3)).mp hPMN
    let f : Fin 2 → {x : Fin 3 // x ≠ 1} := ![⟨0, by decide⟩, ⟨2, by decide⟩]
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have hcomp := hbase.comp f hf
    have hfun : (fun i : Fin 2 => ![P, M, N] ↑(f i) -ᵥ ![P, M, N] (1 : Fin 3)) = ![p, n] := by
      funext i
      fin_cases i <;> simp [f, hp, hn]
    exact hfun ▸ hcomp
  -- ### Step 4: `H` in terms of the circumcentre `O` of `PMN`
  have hcirc : ∀ i : Fin 3,
      dist (![P, M, N] i) O = (⟨![P, M, N], hPMN⟩ : Affine.Triangle ℝ Pt).circumradius := by
    intro i
    exact Affine.Simplex.dist_circumcenter_eq_circumradius
      (⟨![P, M, N], hPMN⟩ : Affine.Triangle ℝ Pt) i
  have hOM : dist M O = dist N O := (hcirc 1).trans (hcirc 2).symm
  have hOP : dist M O = dist P O := (hcirc 1).trans (hcirc 0).symm
  have hdistM : dist M O = ‖o‖ := by
    rw [dist_eq_norm_vsub V, ← neg_vsub_eq_vsub_rev O M, norm_neg]
  have hdistN : dist N O = ‖n - o‖ := by
    rw [dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right N O M]
  have hdistP : dist P O = ‖p - o‖ := by
    rw [dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right P O M]
  -- `o·n = d²/2`
  have hon : inner ℝ o n = d ^ 2 / 2 := by
    have h : ‖o‖ = ‖n - o‖ := by rw [← hdistM, hOM, hdistN]
    have hsq : ‖o‖ ^ 2 = ‖n - o‖ ^ 2 := by rw [h]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hsq
    rw [real_inner_sub_sub_self] at hsq
    have hn2 : inner ℝ n n = d ^ 2 := by rw [real_inner_self_eq_norm_sq]
    rw [hn2] at hsq
    rw [real_inner_comm n o]
    linarith
  -- `o·p = ‖p‖²/2`
  have hop : inner ℝ o p = inner ℝ p p / 2 := by
    have h : ‖o‖ = ‖p - o‖ := by rw [← hdistM, hOP, hdistP]
    have hsq : ‖o‖ ^ 2 = ‖p - o‖ ^ 2 := by rw [h]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hsq
    rw [real_inner_sub_sub_self] at hsq
    rw [real_inner_comm p o]
    linarith
  -- Sylvester: `H - O` is the sum of the vectors from `O` to the vertices
  have hSyl : H -ᵥ O = ∑ i : Fin 3, ((![P, M, N] i) -ᵥ O) := by
    have h := Affine.Triangle.orthocenter_vsub_circumcenter_eq_sum_vsub
      (⟨![P, M, N], hPMN⟩ : Affine.Triangle ℝ Pt)
    rw [← hH] at h
    exact h
  have hsum : (∑ i : Fin 3, ((![P, M, N] i) -ᵥ O)) = (p - o) + (-o) + (n - o) := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    rw [show P -ᵥ O = p - o by dsimp only [p, o]; rw [vsub_sub_vsub_cancel_right]]
    rw [show M -ᵥ O = -o by dsimp only [o]; rw [neg_vsub_eq_vsub_rev]]
    rw [show N -ᵥ O = n - o by dsimp only [n, o]; rw [vsub_sub_vsub_cancel_right]]
  have hHvec : H -ᵥ M = p + n - (2 : ℝ) • o := by
    have hHM : H -ᵥ M = (H -ᵥ O) + (O -ᵥ M) := (vsub_add_vsub_cancel H O M).symm
    rw [hHM, hSyl, hsum]
    dsimp only [o] at *
    rw [two_smul ℝ]
    abel
  -- ### Step 1: the positions of `C` and `D` (child `CD_on_line_MN`)
  have hCD := Submission.CD_on_line_MN hΩc hΓc hMN hC hD hSbtw
  -- ### Step 2: the two linear relations for `P` (child `P_linear_relations`)
  have hPlin := Submission.P_linear_relations hΩc hΓc hRlt hA hMN hC hD hSbtw hACD hP
    hCD.1 hCD.2
  -- ### Step 3: the norm of `P` (child `P_norm_relation`)
  have hPnorm := Submission.P_norm_relation hΩc hΓc hRlt hA hMN hC hD hSbtw hACD
    hPlin.1 hPlin.2
  -- ### Step 5: the assembly (child `vector_parallel_assembly`)
  obtain ⟨lam, hlam⟩ :=
    Submission.vector_parallel_assembly a n p o Ω.radius Γ.radius d hd hr hRlt han
      hPlin.1 hPlin.2 hPnorm hon hop hLI_pn
  -- ### conclude
  have hTH : ((N -ᵥ A) +ᵥ M) -ᵥ H = (2 : ℝ) • o - p - a := by
    have hNA : N -ᵥ A = n - a := by
      dsimp only [n, a]
      rw [vsub_sub_vsub_cancel_right]
    rw [hNA, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev H M, hHvec]
    rw [two_smul ℝ]
    abel
  have hPA : P -ᵥ A = p - a := by
    dsimp only [p, a]
    rw [vsub_sub_vsub_cancel_right]
  exact ⟨lam, by rw [hTH, hPA]; exact hlam⟩
