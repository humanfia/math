import Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces.PlaneMatrix
import Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces.QuadraticLift

/-! # Square roots from local axial frames valued in a fixed three-space -/

namespace Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces

open Set Submission.Lib.TangentCircle
open scoped Manifold ContDiff

private noncomputable abbrev e₃ := Pi.basisFun ℝ (Fin 3)

private noncomputable def planeColumn (L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) (k : Fin 3) : ℂ :=
  ⟨L (e₃ 1) k, L (e₃ 2) k⟩

private theorem planeColumn_independent {L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ}
    (hinj : Function.Injective L) :
    LinearIndependent ℝ ![fun k => (planeColumn L k).re, fun k => (planeColumn L k).im] := by
  let t : Fin 2 → Fin 3 := ![1, 2]
  have h := (e₃.linearIndependent.comp t (by decide : Function.Injective t)).map' L
    (LinearMap.ker_eq_bot.mpr hinj)
  convert h using 1
  ext i k
  fin_cases i <;> rfl

private theorem planeColumn_change {L K : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ} {g : ℂ}
    (hg : ‖g‖ = 1) (ht : ∀ v, K (axialRotation g v) = L v) (k : Fin 3) :
    planeColumn K k = g * planeColumn L k := by
  have rot₁ : axialRotation g (e₃ 1) = g.re • e₃ 1 + g.im • e₃ 2 := by
    ext l; fin_cases l <;> simp [axialRotation, e₃, Pi.basisFun_apply]
  have rot₂ : axialRotation g (e₃ 2) = (-g.im) • e₃ 1 + g.re • e₃ 2 := by
    ext l; fin_cases l <;> simp [axialRotation, e₃, Pi.basisFun_apply]
  have h₁ := ht (e₃ 1)
  have h₂ := ht (e₃ 2)
  rw [rot₁, map_add, map_smul, map_smul] at h₁
  rw [rot₂, map_add, map_smul, map_smul] at h₂
  have hnorm : g.re * g.re + g.im * g.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hg, one_pow]
  apply Complex.ext <;> simp only [planeColumn, Complex.mul_re, Complex.mul_im, ← h₁, ← h₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination -(K (e₃ 1) k) * hnorm
  · linear_combination -(K (e₃ 2) k) * hnorm

variable {F K X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace X] [ChartedSpace K X] {J : ModelWithCorners ℝ F K}
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- If the pulled-back local frames can be compared continuously inside one real three-space,
their axial rotations lift to smooth circle transitions on a finite open refinement. -/
theorem hasSquareRootOver_of_axialFrames [CompactSpace X] (c : CircleCocycle I M)
    {f : X → M} (hf : ContMDiff J I ∞ f)
    (L : Fin c.size → X → (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (hinj : ∀ i, ∀ x ∈ f ⁻¹' c.baseSet i, Function.Injective (L i x))
    (hc : ∀ i k, ContinuousOn (fun x => L i x (Pi.basisFun ℝ (Fin 3) k)) (f ⁻¹' c.baseSet i))
    (ht : ∀ i j, ∀ x ∈ f ⁻¹' (c.baseSet i ∩ c.baseSet j), ∀ v,
      L j x (axialRotation (c.change i j (f x)) v) = L i x v) :
    c.HasSquareRootOver J f := by
  let U (i : Fin c.size) := f ⁻¹' c.baseSet i
  let z (i : Fin c.size) (x : X) := planeColumn (L i x)
  have hz (i : Fin c.size) : ContinuousOn (z i) (U i) := by
    apply continuousOn_pi.mpr
    intro k
    have h₁ := continuousOn_pi.mp (hc i 1) k
    have h₂ := continuousOn_pi.mp (hc i 2) k
    exact (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (h₁.prodMk h₂))
  have hn (i : Fin c.size) (x : X) (hx : x ∈ U i) := planeColumn_independent (hinj i x hx)
  apply hasSquareRootOver_of_rankOne c hf U (fun i => (c.isOpen_baseSet i).preimage hf.continuous)
    (fun x => c.cover (f x)) id (fun _ _ hx => hx)
    (fun i k l x => PlaneMatrix.form (z i x) k l)
    (fun i k l => (PlaneMatrix.continuous_form k l).comp_continuousOn (hz i))
    (fun i x hx => PlaneMatrix.form_pivot _ (hn i x hx))
    (fun i x hx => PlaneMatrix.form_rankOne _ (hn i x hx))
  intro i j x hx k l
  have hg := c.norm_change i j (f x) hx
  have he : z j x = fun m => c.change i j (f x) * z i x m :=
    funext fun m => planeColumn_change hg (ht i j x hx) m
  rw [he, PlaneMatrix.form_unit_mul hg]
  rfl

end Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces
