import Mathlib
import ChallengeDeps

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory Matrix
open scoped unitInterval Matrix

noncomputable section

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private abbrev Vec := Fin 3 → ℝ

/-- Gaussian elimination gives an explicit path through invertible matrices from
a diagonal sign matrix to the given change of basis. -/
private theorem path_matrices (M : Mat) (hM : M.det ≠ 0) :
    ∃ (s : Vec) (A : unitInterval → Mat), (∀ i, s i = 1 ∨ s i = -1) ∧ Continuous A ∧
      A 0 = diagonal s ∧ A 1 = M ∧ ∀ τ, (A τ).det ≠ 0 := by
  apply diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro d hd
    have hn : ∀ i, d i ≠ 0 := by simpa [det_diagonal,Finset.prod_ne_zero_iff] using hd
    let s (i : Fin 3) : ℝ := if 0 < d i then 1 else -1
    let v (τ : unitInterval) (i : Fin 3) := (1-τ.val) * s i + τ.val * d i
    have hsign (i : Fin 3) : s i = 1 ∨ s i = -1 := by by_cases h : 0 < d i <;> simp [s,h]
    refine ⟨s,fun τ => diagonal (v τ),hsign,?_,?_,?_,?_⟩
    · exact (continuous_pi fun i => by dsimp [v]; fun_prop).matrix_diagonal
    · simp [v]
    · simp [v]
    · intro τ
      rw [det_diagonal,Finset.prod_ne_zero_iff]
      intro i _
      have h₀ := τ.2.1
      have h₁ := τ.2.2
      by_cases hi : 0 < d i
      · have hsign' : s i = 1 := by simp [s,hi]
        change (1-τ.val)*s i + τ.val * d i ≠ 0
        rw [hsign',mul_one]
        nlinarith only [h₀,h₁,hi,mul_nonneg h₀ hi.le, mul_nonneg (sub_nonneg.mpr h₁) hi.le]
      · have hsign' : s i = -1 := by simp [s,hi]
        have hd' : d i < 0 := lt_of_le_of_ne (le_of_not_gt hi) (hn i)
        change (1-τ.val)*s i + τ.val * d i ≠ 0
        rw [hsign']
        nlinarith only [h₀,h₁,hd',mul_nonpos_of_nonneg_of_nonpos h₀ hd'.le,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) hd'.le]
  · intro T
    refine ⟨fun _ => 1,fun τ => transvection T.i T.j (τ.val * T.c),fun _ => Or.inl rfl,?_,?_,?_,?_⟩
    · apply continuous_matrix
      intro i j
      simp only [transvection,Matrix.add_apply,single_apply]
      split <;> fun_prop
    · simp
    · simp [TransvectionStruct.toMatrix]
    · simp [det_transvection_of_ne _ _ T.hij]
  · rintro A B _ _ ⟨s,P,hs,hP,p₀,p₁,hp⟩ ⟨t,Q,ht,hQ,q₀,q₁,hq⟩
    refine ⟨fun i => s i * t i,fun τ => P τ * Q τ,?_,hP.mul hQ,?_,?_,?_⟩
    · intro i
      rcases hs i with h|h <;> rcases ht i with g|g <;> simp [h,g]
    · change P 0 * Q 0 = _
      rw [p₀,q₀,diagonal_mul_diagonal]
    · change P 1 * Q 1 = _
      rw [p₁,q₁]
    · intro τ
      rw [det_mul]; exact mul_ne_zero (hp τ) (hq τ)

/-- Every time slice of the ambient motion is an affine map. -/
def AffineSlices (Φ : TopAmbientIsotopy) : Prop :=
  ∀ t, ∃ L : R3 →L[ℝ] R3, ∀ x, Φ.H t x = L x + Φ.H t 0

/-- Up to independent signs of the coordinates, an affine identification of
three-space is the endpoint of an ambient isotopy. These signs preserve both a
horizontal round circle and its transverse axis. -/
theorem affine_motion_slices (F : Vec ≃ᵃ[ℝ] R3) :
    ∃ (s : Fin 3 → ℝ) (Φ : TopAmbientIsotopy), AffineSlices Φ ∧ (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ x : R3, Φ.H 1 x = F (fun i => s i * x i) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let L := F.linear.trans e.toLinearEquiv
  let M := LinearMap.toMatrix' L.toLinearMap
  have hM : M.det ≠ 0 := (L.isUnit_det (Pi.basisFun ℝ _) (Pi.basisFun ℝ _)).ne_zero
  obtain ⟨s,A,hs,cA,a₀,a₁,ha⟩ := path_matrices M hM
  let D := diagonal s
  have DD : D * D = 1 := by
    rw [diagonal_mul_diagonal]
    have eq : (fun i => s i * s i) = (fun _ : Fin 3 => (1 : ℝ)) := by
      funext i; rcases hs i with h|h <;> simp [h]
    rw [eq,diagonal_one]
  let τ : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have ct : Continuous τ := continuous_projIcc
  have t0 : τ 0 = 0 := projIcc_of_mem _ ⟨le_rfl,zero_le_one⟩
  have t1 : τ 1 = 1 := projIcc_of_mem _ ⟨zero_le_one,le_rfl⟩
  let v (t : ℝ) := (τ t).val • e (F 0)
  have cv : Continuous v := (continuous_subtype_val.comp ct).smul continuous_const
  let f (t : ℝ) (x : R3) := e.symm ((A (τ t)) *ᵥ (D *ᵥ e x) + v t)
  let g (t : ℝ) (x : R3) := e.symm (D *ᵥ ((A (τ t))⁻¹ *ᵥ (e x - v t)))
  have ci : Continuous (fun t => (A (τ t))⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have h : ContinuousAt Ring.inverse (A (τ t)).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (ha _)
    exact (continuousAt_matrix_inv (A (τ t)) h).comp (f := fun u => A (τ u)) (cA.comp ct).continuousAt
  have ce : Continuous (fun p : ℝ × R3 => e p.2) := e.continuous.comp continuous_snd
  have cf : Continuous (uncurry f) := e.symm.continuous.comp
    (((cA.comp (ct.comp continuous_fst)).matrix_mulVec (continuous_const.matrix_mulVec ce)).add
      (cv.comp continuous_fst))
  have cg : Continuous (uncurry g) := e.symm.continuous.comp
    (continuous_const.matrix_mulVec ((ci.comp continuous_fst).matrix_mulVec (ce.sub (cv.comp continuous_fst))))
  have gf (t : ℝ) (x : R3) : g t (f t x) = x := by
    dsimp only [f,g]
    rw [e.apply_symm_apply,add_sub_cancel_right,mulVec_mulVec _ (A (τ t))⁻¹ (A (τ t)),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ha _)),one_mulVec,mulVec_mulVec,DD,one_mulVec,e.symm_apply_apply]
  have fg (t : ℝ) (x : R3) : f t (g t x) = x := by
    dsimp only [f,g]
    rw [e.apply_symm_apply,mulVec_mulVec _ D D,DD,one_mulVec,mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ha _)),one_mulVec,sub_add_cancel,e.symm_apply_apply]
  have start : f 0 = id := by
    funext x
    simp [f,v,t0,a₀,← show D = diagonal s from rfl,mulVec_mulVec,DD]
  let Φ : TopAmbientIsotopy := ⟨f,g,cf,cg,gf,fg,start⟩
  refine ⟨s,Φ,?_,hs,?_⟩
  · intro t
    let W := e.symm.toLinearMap.comp ((A (τ t)).mulVecLin.comp (D.mulVecLin.comp e.toLinearMap))
    refine ⟨W.toContinuousLinearMap,fun x => ?_⟩
    change e.symm ((A (τ t)) *ᵥ (D *ᵥ e x) + v t) =
      e.symm ((A (τ t)) *ᵥ (D *ᵥ e x)) + e.symm ((A (τ t)) *ᵥ (D *ᵥ e 0) + v t)
    simp
  intro x
  change e.symm (A (τ 1) *ᵥ (D *ᵥ e x) + (τ 1).val • e (F 0)) = _
  rw [t1,a₁,show (1 : unitInterval).val = (1 : ℝ) from rfl,one_smul,LinearMap.toMatrix'_mulVec]
  let w : Vec := fun i => s i * x i
  have eq : D *ᵥ e x = w := funext (mulVec_diagonal s (e x))
  rw [eq]
  change e.symm (e (F.linear w) + e (F 0)) = _
  rw [← map_add,e.symm_apply_apply]
  exact (F.map_vadd 0 w).symm.trans (by simp [w])

theorem affine_motion (F : Vec ≃ᵃ[ℝ] R3) :
    ∃ (s : Fin 3 → ℝ) (Φ : TopAmbientIsotopy), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ x : R3, Φ.H 1 x = F (fun i => s i * x i) := by
  obtain ⟨s,Φ,_,signs,act⟩ := affine_motion_slices F
  exact ⟨s,Φ,signs,act⟩

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
