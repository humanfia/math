import Submission.Obl.Surgery__localizedTetrahedronTori.PagePair
import Submission.Obl.Surgery__localizedTetrahedronTori.DrilledPages

/-! Cartesian coordinates for the thickened punctured three-ball. They
identify the two complete type-II point-pushing bodies with the drilled
pages used in the six simultaneous link homotopies. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalPageCoordinates

open Submission.Lib.TetrahedronIntegral TypeIISurface CoherentDeletions PageRadial
open LinkedSpines PageHeights DrilledPages Set
open scoped ContDiff Manifold

noncomputable section

abbrev P := ℝ × V

def coordinatesLinear : P ≃ₗ[ℝ] E where
  toFun z := pt z.2.fst.re z.2.fst.im z.2.snd z.1
  invFun x := (x 3,WithLp.toLp 2 ((⟨x 0,x 1⟩ : ℂ),x 2))
  left_inv z := by
    rcases z with ⟨h,⟨⟨a,b⟩,c⟩⟩
    rfl
  right_inv x := by ext k; fin_cases k <;> rfl
  map_add' x y := by ext k; fin_cases k <;> rfl
  map_smul' c x := by
    ext k
    fin_cases k
    · change (c • x.2.fst).re = c * x.2.fst.re
      simp
    · change (c • x.2.fst).im = c * x.2.fst.im
      simp
    · rfl
    · rfl

def coordinates : P ≃L[ℝ] E := coordinatesLinear.toContinuousLinearEquiv

theorem real_coords (h : ℝ) (x : V) :
    coordinates (h,x) = pt x.fst.re x.fst.im x.snd h := rfl

theorem euclidean_norm (a b c : ℝ) : ‖pt a b c 0‖ ^ 2 = a^2+b^2+c^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
  simp [pt]

theorem keep_norm (b : Bool) (z : P) :
    ‖keep b (coordinates z)‖ = if b then ‖z.2.fst‖ else ‖z.2‖ := by
  rcases z with ⟨h,x⟩
  rw [real_coords]
  cases b
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg x)).mp
    change ‖pt x.fst.re x.fst.im x.snd 0‖^2 = ‖x‖^2
    rw [euclidean_norm,WithLp.prod_norm_sq_eq_of_L2,Complex.sq_norm]
    simp [Complex.normSq_apply,Real.norm_eq_abs,pow_two]
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg x.fst)).mp
    change ‖pt x.fst.re x.fst.im 0 0‖^2 = ‖x.fst‖^2
    rw [euclidean_norm,Complex.sq_norm]
    simp [Complex.normSq_apply,pow_two]

theorem keep_sub_norm (b : Bool) (z : P) (c : V) :
    ‖keep b (coordinates z - coordinates (0,c))‖ =
      if b then ‖z.2.fst-c.fst‖ else ‖z.2-c‖ := by
  rw [← map_sub,keep_norm]
  rfl

def movingRadii (K : Motion) (i : Fin 4) : Fin 3 → ℝ :=
  if i = 2 then ![K.r/2,K.r,K.r] else ![K.r,K.r/2,K.r]

theorem radii_pos (K : Motion) (i : Fin 4) (j : Fin 3) : 0 < movingRadii K i j := by
  unfold movingRadii; split <;> fin_cases j <;> simp <;> linarith [K.positive]

private theorem centers_two :
    physical 2 = ![coordinates (0,mark),coordinates (0,peg),coordinates (0,0)] := by
  funext j; fin_cases j <;> ext k <;> fin_cases k <;> rfl

private theorem centers_three :
    physical 3 = ![coordinates (0,0),coordinates (0,mark),coordinates (0,peg)] := by
  funext j; fin_cases j <;> ext k <;> fin_cases k <;> rfl

/-- Each suspended point-pushing page carries exactly the tunnel, peg,
and marked-ball inequalities of its own physical chart. -/
theorem moving_body (K : Motion) {i : Fin 4} (hi : i = 2 ∨ i = 3) (z : P) :
    coordinates z ∈ piece i K.R (movingRadii K i) (fun _ ↦ false) ↔ z ∈ K.body := by
  have hz : coordinates z 3 = z.1 := rfl
  have h₀ : (0 : V).fst = 0 := rfl
  rcases hi with rfl | rfl
  all_goals
    simp only [piece,mem_ofPred_eq,hz,keep_norm,ite_false,Bool.false_eq_true,forall_const,
      Motion.body,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,movingRadii,
      centers_two,centers_three,leaf,Matrix.cons_val_zero,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_succ,keep_sub_norm,
      h₀,sub_zero,ite_true]
    norm_num
    tauto

theorem moving_image (K : Motion) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    coordinates '' K.body = piece i K.R (movingRadii K i) (fun _ ↦ false) := by
  ext p
  obtain ⟨z,rfl⟩ := coordinates.surjective p
  rw [moving_body K hi]
  exact ⟨fun ⟨_,h,he⟩ ↦ coordinates.injective he ▸ h,fun h ↦ ⟨z,h,rfl⟩⟩

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalPageCoordinates
