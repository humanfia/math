-- Adapted from o003/x0008, 311dd38, Submission/Obl/Disk__nontrivialFundamentalGroup/Exterior.lean.
import Submission.Lib.DiskGraphCalculus

/-!
# The exterior region of the tetrahedron integral

Alternating any selected set of edge factors first gives zero for the
full product whenever that smaller exterior product vanishes. This lets
the dimension argument apply when one of the six edges remains interior.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Equiv Function
open Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus
open Submission.Lib.DiskAngular Submission.Lib.TetrahedronIntegral

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Vanishing of an ordered exterior subproduct implies vanishing of the
full exterior product, even with unrestricted additional edge forms. -/
theorem edgeWedge_zero_of_subfamily {k m : ℕ} (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ)
    (inc : Fin m ↪ Fin k) (h : edgeWedge (η ∘ inc) = 0) : edgeWedge η = 0 := by
  classical
  ext v
  let slot := inc.prodMap (Embedding.refl (Fin 3))
  let lift (τ : Perm (Fin m × Fin 3)) := τ.viaFintypeEmbedding slot
  let f (σ : Perm (Fin k × Fin 3)) (i : Fin k) := η i (fun j ↦ v (σ (i,j)))
  let t (σ : Perm (Fin k × Fin 3)) := Perm.sign σ • ∏ i, f σ i
  let rest (σ : Perm (Fin k × Fin 3)) := ∏ i : {i : Fin k // i ∉ Set.range inc}, f σ i
  have hp (σ : Perm (Fin k × Fin 3)) : (∏ i, f σ i) = (∏ i, f σ (inc i)) * rest σ := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range inc)]
    apply congrArg (· * rest σ)
    symm
    apply @Fintype.prod_equiv (Fin m) {j : Fin k // j ∈ Set.range inc} ℝ _
      (Subtype.fintype _) _ (Equiv.ofInjective inc inc.injective)
    exact fun _ ↦ rfl
  have hr (σ : Perm (Fin k × Fin 3)) (τ : Perm (Fin m × Fin 3)) : rest (σ * lift τ) = rest σ := by
    apply Finset.prod_congr rfl
    intro i _
    change η i (fun j ↦ v (σ (lift τ (i.val,j)))) = η i (fun j ↦ v (σ (i.val,j)))
    congr 1
    funext j
    have hn : (i.val,j) ∉ Set.range slot := by
      rintro ⟨u, hu⟩
      exact i.prop ⟨u.1, congrArg Prod.fst hu⟩
    rw [show lift τ (i.val,j) = (i.val,j) from τ.viaFintypeEmbedding_apply_notMem_range slot hn]
  have hrow (σ : Perm (Fin k × Fin 3)) : ∑ τ : Perm (Fin m × Fin 3), t (σ * lift τ) = 0 := by
    let u (s : Fin m × Fin 3) := v (σ (slot s))
    let g (τ : Perm (Fin m × Fin 3)) := Perm.sign τ • ∏ l, η (inc l) (fun j ↦ u (τ (l,j)))
    have hg := congrArg (fun w : P [⋀^(Fin m × Fin 3)]→L[ℝ] ℝ ↦ w u) h
    rw [edgeWedge_apply] at hg
    have hsum : ∑ τ, g τ = 0 := (mul_eq_zero.mp hg).resolve_left (by positivity)
    have ht (τ : Perm (Fin m × Fin 3)) : t (σ * lift τ) = Perm.sign σ • (g τ * rest σ) := by
      have hsign : Perm.sign (lift τ) = Perm.sign τ := Perm.sign_extendDomain τ _
      have he (i : Fin m) : f (σ * lift τ) (inc i) =
          η (inc i) (fun j ↦ u (τ (i,j))) := by
        change η (inc i) (fun j ↦ v (σ (lift τ (slot (i,j))))) = _
        simp only [lift, Perm.viaFintypeEmbedding_apply_image, u]
      simp only [t, hp, hr, he, map_mul, hsign, g, mul_smul, smul_mul_assoc]
    simp_rw [ht]
    rw [← Finset.smul_sum, ← Finset.sum_mul, hsum, zero_mul, smul_zero]
  have hsum (τ : Perm (Fin m × Fin 3)) : ∑ σ, t (σ * lift τ) = ∑ σ, t σ :=
    Equiv.sum_comp (Equiv.mulRight (lift τ)) t
  have hmean : Fintype.card (Perm (Fin m × Fin 3)) • (∑ σ, t σ) = 0 := calc
    _ = ∑ τ : Perm (Fin m × Fin 3), ∑ σ, t (σ * lift τ) := by simp [hsum]
    _ = ∑ σ, ∑ τ : Perm (Fin m × Fin 3), t (σ * lift τ) := Finset.sum_comm
    _ = 0 := by simp [hrow]
  have ht : ∑ σ, t σ = 0 := by
    simpa only [nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, Fintype.card_ne_zero, false_or] using hmean
  rw [edgeWedge_apply]
  change (6 ^ k : ℝ)⁻¹ * (∑ σ, t σ) = 0
  rw [ht, mul_zero]

open scoped ContDiff

private def edgeSource : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def edgeTarget : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

private theorem cover_five_edges {i j : Fin 4} (hij : i ≠ j) : ∃ l : Fin 6, ∀ e : Fin 6, e ≠ l →
    edgeSource e = i ∨ edgeSource e = j ∨ edgeTarget e = i ∨ edgeTarget e = j := by
  decide +revert

private def chartPosition (p : SmoothLoop) (y : Total) (i : Fin 4) : E :=
  vertex y i + (parameter y).1 • (p.motion ((parameter y).2, vertex y i) - vertex y i)

private theorem smooth_chartPosition (p : SmoothLoop) (i : Fin 4) :
    ContDiff ℝ ∞ (fun y ↦ chartPosition p y i) := by
  delta chartPosition vertex parameter
  have hp := p.smooth_motion
  fun_prop

private theorem ext_edge_eq {p : SmoothLoop} (w : Propagator p) {z : Total} (i : Fin 6)
    (h : interior w.form (edgeProjection i z) =
      pull (exteriorDifference p) normalizedAngular (edgeProjection i z)) :
    pull (edgeProjection i) (interior w.form) z = internalEdgeForm edgeSource edgeTarget (chartPosition p) z i := by
  have hd : ContDiff ℝ ∞ (exteriorDifference p) := by
    delta exteriorDifference
    dsimp only
    have hp := p.smooth_motion
    fun_prop
  have he : ContDiff ℝ ∞ (edgeProjection i) := by
    delta edgeProjection vertex parameter
    fun_prop
  have heq : exteriorDifference p ∘ edgeProjection i =
      fun y ↦ chartPosition p y (edgeTarget i) - chartPosition p y (edgeSource i) := rfl
  change (interior w.form (edgeProjection i z)).compContinuousLinearMap _ = _
  rw [h]
  delta internalEdgeForm
  rw [← heq, fderiv_comp z (hd.differentiable (by simp) _) (he.differentiable (by simp) z)]
  rfl

private theorem missing_one_edge {p : SmoothLoop} (w : Propagator p) {z : Total} (l : Fin 6)
    (h : ∀ i ≠ l, interior w.form (edgeProjection i z) =
      pull (exteriorDifference p) normalizedAngular (edgeProjection i z)) : density w.form z = 0 := by
  let η (i : Fin 6) := pull (edgeProjection i) (interior w.form) z
  let a := edgeSource ∘ l.succAboveEmb
  let b := edgeTarget ∘ l.succAboveEmb
  let x := chartPosition p
  have he : η ∘ l.succAboveEmb = internalEdgeForm a b x z := funext fun i ↦
    ext_edge_eq w _ (h _ (Fin.succAbove_ne l i))
  have hsub : edgeWedge (η ∘ l.succAboveEmb) = 0 := by
    rw [he]
    by_cases hsep : ∀ i, x z (a i) ≠ x z (b i)
    · exact internalEdgeWedge_zero a b (fun j ↦ (smooth_chartPosition p j).differentiable (by simp) z)
        hsep (by decide)
    · push Not at hsep
      obtain ⟨i, hi⟩ := hsep
      change edgeWedgeMultilinear (internalEdgeForm a b x z) = 0
      apply edgeWedgeMultilinear.map_coord_zero i
      delta internalEdgeForm
      rw [hi, sub_self]
      ext v
      change (2 * Real.pi ^ 2)⁻¹ • (fourVolume.curryLeft (NormedSpace.normalize (0 : E))) _ = 0
      simp
  have hw := edgeWedge_zero_of_subfamily η l.succAboveEmb hsub
  delta density
  dsimp only [η] at hw
  rw [hw]
  rfl

/-- At least three of the four vertices of a nonzero integrand must be in
one fixed ball. With two vertices outside, at least five exterior edge
forms factor through twelve relative coordinates, and their fifteen-form
already vanishes. -/
theorem density_zero_two_outside {p : SmoothLoop} (w : Propagator p) :
    ∃ R > (1 : ℝ), ∀ z ∈ configurations, ∀ i j : Fin 4, i ≠ j →
      R < ‖vertex z i‖ → R < ‖vertex z j‖ → density w.form z = 0 := by
  obtain ⟨R,hR,hfar⟩ := w.exterior
  refine ⟨R,hR,?_⟩
  intro z hz i j hij hi hj
  obtain ⟨l,hl⟩ := cover_five_edges hij
  apply missing_one_edge w l
  intro e hel
  apply hfar _ hz.1
  · apply hz.2.ne
    fin_cases e <;> decide
  · change R < max ‖vertex z (edgeSource e)‖ ‖vertex z (edgeTarget e)‖
    rcases hl e hel with h|h|h|h
    · exact lt_max_of_lt_left (h ▸ hi)
    · exact lt_max_of_lt_left (h ▸ hj)
    · exact lt_max_of_lt_right (h ▸ hi)
    · exact lt_max_of_lt_right (h ▸ hj)

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
