import Submission.Obl.Mazur__x1_18_rational_abscissas.Predecessors
namespace Submission.Obl.Mazur__x1_18_rational_abscissas
noncomputable section
open MvPolynomial Height
variable {K : Type*} [Field K] [CharZero K]
private def quadratic (a b c : K) : MvPolynomial (Fin 2) K :=
  C a * X 0 ^ 2 + C b * (X 0 * X 1) + C c * X 1 ^ 2
omit [CharZero K] in
private theorem quadratic_homogeneous (a b c : K) : (quadratic a b c).IsHomogeneous 2 := by
  have h0 := isHomogeneous_X K (0 : Fin 2)
  have h1 := isHomogeneous_X K (1 : Fin 2)
  exact (((h0.pow 2).C_mul a).add ((h0.mul h1).C_mul b)).add ((h1.pow 2).C_mul c)
/-- The two defining cubics have homogeneous Bézout relations with X⁵ and Z⁵. -/
theorem quotient_height [AdmissibleAbsValues K] (b : K) (hb : b ≠ 0) :
    ∃ C : ℝ, ∀ x : K, 3 * logHeight₁ x ≤ logHeight₁ (quotientX b x) + C := by
  let q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) K := fun ij ↦
    ![![quadratic 1 0 0, quadratic 1 b (b^2/3)],
      ![quadratic 0 (-3/b^3) (1/b^2), quadratic (-1/b^3) ((b-9)/(3*b^3)) (-2/b^2)]]
      ij.1 ij.2
  have hq : ∀ i, (q i).IsHomogeneous 2 := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> apply quadratic_homogeneous
  let p : Fin 2 → MvPolynomial (Fin 2) K := ![
    X 0 ^ 3 + 3 * X 0 ^ 2 * X 1 + C (3*b) * X 0 * X 1 ^ 2 + C (b^2) * X 1 ^ 3,
    -3 * X 0 ^ 2 * X 1]
  obtain ⟨c,hc⟩ := logHeight_eval_ge' (N := 3) hq
  refine ⟨max (-c) 0, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [quotientX]
  have hrel (k : Fin 2) :
      ∑ j, (q (k,j)).eval ![x,1] * (p j).eval ![x,1] = (![x,1] k) ^ (2+3) := by
    fin_cases k <;> simp [Fin.sum_univ_two, q, p, quadratic, map_ofNat] <;> field_simp [hb] <;> ring
  have hcoords : (fun j ↦ (p j).eval ![x,1]) = (-3*x^2) • ![quotientX b x,1] := by
    funext j
    fin_cases j <;> simp [p,Pi.smul_apply,smul_eq_mul,quotientX,map_ofNat]
    field_simp [hx]
    ring
  have hg := hc p hrel
  rw [hcoords,logHeight_smul_eq_logHeight _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)),
    ← logHeight₁_eq_logHeight, ← logHeight₁_eq_logHeight] at hg
  norm_num at hg
  linarith [le_max_left (-c) 0]
/-- A backward-invariant set for a map that expands a Northcott height has bounded height. -/
theorem finite_of_expanding_preimages {α : Type*} (height : α → ℝ) [Northcott height]
    (S : Set α) (F : α → α) (C : ℝ)
    (hpre : ∀ y ∈ S, ∃ x ∈ S, F x = y ∧ 9 * height x ≤ height y + C) :
    S.Finite := by
  classical
  apply (Northcott.finite_le (h := height) (C/8)).subset
  intro y hy
  change height y ≤ C/8
  by_contra! hlarge
  let T := {x : α | x ∈ S ∧ height x ≤ height y}
  have hfin : T.Finite :=
    (Northcott.finite_le (h := height) (height y)).subset fun _ hx ↦ hx.2
  let : Finite T := hfin
  have pred (u : T) : ∃ x : T, F x = (u : α) ∧ height x < height y := by
    obtain ⟨x,hx,he,hle⟩ := hpre u u.property.1
    have hlt : height x < height y := by linarith [u.property.2]
    exact ⟨⟨x,hx,hlt.le⟩,he,hlt⟩
  choose g hg hlt using pred
  have hinj : Function.Injective g := by
    intro u v huv
    exact Subtype.ext ((hg u).symm.trans ((congrArg (fun w : T ↦ F w.val) huv).trans (hg v)))
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective hinj (⟨y,hy,le_rfl⟩ : T)
  have hl := hlt u
  rw [hu] at hl
  exact lt_irrefl _ hl
/-- For the two cubic quotient maps, alternating preimages force finiteness. -/
theorem finite_alternating_values [NumberField K] (S T : Set K)
    (hs : S ⊆ quotientX (-2) '' T) (ht : T ⊆ quotientX 3 '' S) : S.Finite := by
  obtain ⟨a,ha⟩ := quotient_height (-2 : K) (by norm_num)
  obtain ⟨b,hb⟩ := quotient_height (3 : K) (by norm_num)
  apply finite_of_expanding_preimages logHeight₁ S (quotientX (-2) ∘ quotientX 3) (a+3*b)
  intro y hy
  obtain ⟨t,ht',rfl⟩ := hs hy
  obtain ⟨x,hx,rfl⟩ := ht ht'
  exact ⟨x,hx,rfl,by linarith [ha (quotientX 3 x),hb x]⟩
end
end Submission.Obl.Mazur__x1_18_rational_abscissas
