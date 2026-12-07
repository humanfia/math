import Submission.Lib.DiskAngular
import Submission.Lib.TetrahedronGraphs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Pullbacks of graph forms in dimension four

The ordered exterior product of the edge three-forms acquires the sign of an
edge permutation and vanishes if two factors agree. Internal Gauss directions
of a collapsing configuration depend only on the relative vertex positions.
These facts give the form calculations on finite collision faces.

Adapted from: here:o003
-/

namespace Submission.Lib.DiskGraphForms

open Equiv NormedSpace BigOperators
open Submission.Lib.FixedDisk

noncomputable section

local notation "E" => V 4

variable {P Q T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {k : ℕ}

private def edgeProduct (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k × Fin 3 ↦ P) ℝ := by
  let m := (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compMultilinearMap
    (fun i ↦ (η i).toAlternatingMap.toMultilinearMap)
  refine ⟨m.domDomCongr (Equiv.sigmaEquivProd _ _), ?_⟩
  change Continuous (fun v : Fin k × Fin 3 → P ↦ ∏ i, η i (fun j ↦ v (i, j)))
  exact continuous_finsetProd _ fun i _ ↦ (η i).cont.comp
    (continuous_pi fun j ↦ continuous_apply (i,j))

/-- Exterior product of the three-forms, ordered by their edge labels. -/
def edgeWedge (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) : P [⋀^(Fin k × Fin 3)]→L[ℝ] ℝ :=
  ((6 : ℝ) ^ k)⁻¹ • (edgeProduct η).alternatization

theorem edgeWedge_apply (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin k × Fin 3 → P) :
    edgeWedge η v = ((6 : ℝ) ^ k)⁻¹ * ∑ σ : Perm (Fin k × Fin 3),
      Perm.sign σ • ∏ i, η i (fun j ↦ v (σ (i,j))) := by
  rw [edgeWedge, ContinuousAlternatingMap.smul_apply, ContinuousMultilinearMap.alternatization_apply_apply]
  rfl

theorem edgeWedge_pullback (η : Fin k → Q [⋀^Fin 3]→L[ℝ] ℝ) (L : P →L[ℝ] Q) :
    edgeWedge (fun i ↦ (η i).compContinuousLinearMap L) = (edgeWedge η).compContinuousLinearMap L := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, edgeWedge_apply]
  rfl

private theorem sign_blocks (p : Perm (Fin k)) :
    Perm.sign (Equiv.prodCongrLeft (fun _ : Fin 3 ↦ p)) = Perm.sign p := by
  simp [Perm.sign_prodCongrLeft, pow_succ]

/-- Relabelling the three-forms acts by the signature of the permutation. -/
theorem edgeWedge_relabel (η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ) (p : Perm (Fin k)) :
    edgeWedge (η ∘ p) = Perm.sign p • edgeWedge η := by
  ext v
  let τ : Perm (Fin k × Fin 3) := Equiv.prodCongrLeft (fun _ : Fin 3 ↦ p.symm)
  let t (σ : Perm (Fin k × Fin 3)) := Perm.sign σ • ∏ i, η i (fun j ↦ v (σ (i,j)))
  have hτ : Perm.sign τ = Perm.sign p := (sign_blocks p.symm).trans (Perm.sign_symm p)
  have hs (σ : Perm (Fin k × Fin 3)) :
      Perm.sign σ • ∏ i, η (p i) (fun j ↦ v (σ (i,j))) = Perm.sign p • t (σ * τ) := by
    have hp : (∏ i, η (p i) (fun j ↦ v (σ (i,j)))) =
        ∏ i, η i (fun j ↦ v ((σ * τ) (i,j))) := by
      apply Finset.prod_equiv p (fun _ ↦ by simp)
      intro i _
      simp [τ]
    rw [hp]
    simp only [t, ← mul_smul, map_mul, hτ]
    rw [mul_left_comm, Int.units_mul_self, mul_one]
  simp only [ContinuousAlternatingMap.smul_apply, edgeWedge_apply, Function.comp_apply]
  simp_rw [hs]
  rw [← Finset.smul_sum, show (∑ σ, t (σ * τ)) = ∑ σ, t σ from Equiv.sum_comp (Equiv.mulRight τ) t,
    mul_smul_comm]

/-- A repeated odd-degree edge form makes the whole product zero. -/
theorem edgeWedge_zero_of_repeat {η : Fin k → P [⋀^Fin 3]→L[ℝ] ℝ}
    {i j : Fin k} (hij : i ≠ j) (he : η i = η j) : edgeWedge η = 0 := by
  have hperm : η ∘ Equiv.swap i j = η := by
    funext l
    by_cases hi : l = i
    · subst l; simpa using he.symm
    by_cases hj : l = j
    · subst l; simpa using he
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have h := edgeWedge_relabel η (Equiv.swap i j)
  rw [hperm, Perm.sign_swap hij] at h
  ext v
  have hv := congrArg (fun w : P [⋀^(Fin k × Fin 3)]→L[ℝ] ℝ ↦ w v) h
  simpa using (neg_eq_self.mp (show -edgeWedge η v = edgeWedge η v by simpa using hv.symm))


/-- A form pulled through a space of smaller dimension vanishes pointwise. -/
theorem pullback_through_lower_dimension {ι : Type*} [Fintype ι] [FiniteDimensional ℝ Q]
    {g : P → Q} {f : Q → T} {p : P} (hg : DifferentiableAt ℝ g p)
    (hf : DifferentiableAt ℝ f (g p)) (hd : Module.finrank ℝ Q < Fintype.card ι)
    (ω : T [⋀^ι]→L[ℝ] ℝ) :
    ω.compContinuousLinearMap (fderiv ℝ (f ∘ g) p) = 0 := by
  rw [fderiv_comp p hf hg]
  ext v
  exact (ω.compContinuousLinearMap (fderiv ℝ f (g p))).toAlternatingMap.map_linearDependent
    (fun i ↦ fderiv ℝ g p (v i)) (fun h ↦ hd.not_ge h.fintype_card_le_finrank)

variable {v e : ℕ}

/-- The Gauss map of a labelled graph in four-space. -/
def edgeDirections (a b : Fin e → Fin (v + 1)) (x : Fin (v + 1) → E) : Fin e → E :=
  fun i ↦ NormedSpace.normalize (x (b i) - x (a i))

/-- Coordinates relative to the location of vertex zero. -/
def relativePositions (x : Fin (v + 1) → E) : Fin v → E := fun j ↦ x j.succ - x 0

private theorem anchor_apply (x : Fin (v + 1) → E) (j : Fin (v + 1)) :
    Fin.cons (α := fun _ ↦ E) 0 (relativePositions x) j = x j - x 0 := by
  cases j using Fin.cases with
  | zero => simp
  | succ j => rfl

theorem edgeDirections_anchor (a b : Fin e → Fin (v + 1)) (x : Fin (v + 1) → E) :
    edgeDirections a b (Fin.cons (α := fun _ ↦ E) 0 (relativePositions x)) = edgeDirections a b x := by
  ext1 i
  simp [edgeDirections, anchor_apply]

private theorem differentiableAt_anchorEval {z : Fin v → E} (j : Fin (v + 1)) :
    DifferentiableAt ℝ (fun y : Fin v → E ↦ Fin.cons (α := fun _ ↦ E) 0 y j) z := by
  cases j using Fin.cases with
  | zero => exact differentiableAt_const _
  | succ i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin v ↦ E) i).differentiableAt

private theorem differentiableAt_normalize {z : E} (hz : z ≠ 0) :
    DifferentiableAt ℝ NormedSpace.normalize z :=
  (((contDiffAt_norm (n := ⊤) ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id).differentiableAt (by simp)

/-- For any family of configurations in a framed four-dimensional tangent
space, all internal directions depend on only four real coordinates per
vertex other than the first. This applies with arbitrary parameters. -/
theorem pullback_edgeDirections_zero {ι : Type*} [Fintype ι]
    (a b : Fin e → Fin (v + 1)) {x : P → Fin (v + 1) → E} {p : P}
    (hx : ∀ j, DifferentiableAt ℝ (fun y ↦ x y j) p)
    (hsep : ∀ i, x p (a i) ≠ x p (b i))
    (hd : v * 4 < Fintype.card ι) (ω : (Fin e → E) [⋀^ι]→L[ℝ] ℝ) :
    ω.compContinuousLinearMap (fderiv ℝ (fun y ↦ edgeDirections a b (x y)) p) = 0 := by
  let g (y : P) := relativePositions (x y)
  let f (u : Fin v → E) := edgeDirections a b (Fin.cons (α := fun _ ↦ E) 0 u)
  have hg : DifferentiableAt ℝ g p := differentiableAt_pi.mpr fun j ↦ (hx j.succ).sub (hx 0)
  have hf : DifferentiableAt ℝ f (g p) := by
    apply differentiableAt_pi.mpr
    intro i
    apply DifferentiableAt.comp _ (differentiableAt_normalize ?_)
      ((differentiableAt_anchorEval (b i)).sub (differentiableAt_anchorEval (a i)))
    simp only [g, Pi.sub_apply, anchor_apply, sub_sub_sub_cancel_right, ne_eq, sub_eq_zero]
    exact (hsep i).symm
  have he : (f ∘ g) = fun y ↦ edgeDirections a b (x y) := funext fun y ↦ edgeDirections_anchor a b (x y)
  rw [← he]
  exact pullback_through_lower_dimension hg hf (by simpa [Module.finrank_pi_fintype] using hd) ω


open Submission.Lib.DiskAngular

/-- The normalized three-form at a unit direction in the Euclidean framing. -/
def directionVolume (u : E) : E [⋀^Fin 3]→L[ℝ] ℝ :=
  (2 * Real.pi ^ 2)⁻¹ • fourVolume.curryLeft u

private theorem pullback_normalizedAngular {d : P → E} {p : P}
    (hd : DifferentiableAt ℝ d p) (hn : d p ≠ 0) :
    (normalizedAngular (d p)).compContinuousLinearMap (fderiv ℝ d p) =
    (directionVolume (NormedSpace.normalize (d p))).compContinuousLinearMap
      (fderiv ℝ (NormedSpace.normalize ∘ d) p) := by
  rw [fderiv_comp p (differentiableAt_normalize hn) hd]
  rfl

/-- The edge form for each pair of Euclidean vertices in a parameterized
configuration. -/
def internalEdgeForm (a b : Fin e → Fin (v + 1)) (x : P → Fin (v + 1) → E)
    (p : P) (i : Fin e) : P [⋀^Fin 3]→L[ℝ] ℝ :=
  (normalizedAngular (x p (b i) - x p (a i))).compContinuousLinearMap
    (fderiv ℝ (fun y ↦ x y (b i) - x y (a i)) p)

/-- An internal product of normalized propagators vanishes whenever the
form degree exceeds the number of independent relative coordinates. -/
theorem internalEdgeWedge_zero (a b : Fin e → Fin (v + 1)) {x : P → Fin (v + 1) → E} {p : P}
    (hx : ∀ j, DifferentiableAt ℝ (fun y ↦ x y j) p) (hsep : ∀ i, x p (a i) ≠ x p (b i))
    (hd : v * 4 < e * 3) : edgeWedge (internalEdgeForm a b x p) = 0 := by
  let F (y : P) := edgeDirections a b (x y)
  let L (i : Fin e) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e ↦ E) i
  let ω (i : Fin e) := (directionVolume (F p i)).compContinuousLinearMap (L i)
  have hF : DifferentiableAt ℝ F p := by
    apply differentiableAt_pi.mpr
    exact fun i ↦ (differentiableAt_normalize (sub_ne_zero.mpr (hsep i).symm)).comp p
      ((hx (b i)).sub (hx (a i)))
  have he : internalEdgeForm a b x p = fun i ↦ (ω i).compContinuousLinearMap (fderiv ℝ F p) := by
    funext i
    have heval : NormedSpace.normalize ∘ (fun y ↦ x y (b i) - x y (a i)) = (L i) ∘ F := rfl
    rw [internalEdgeForm, pullback_normalizedAngular ((hx (b i)).fun_sub (hx (a i)))
      (sub_ne_zero.mpr (hsep i).symm), heval, fderiv_comp p (L i).differentiableAt hF, (L i).fderiv]
    rfl
  rw [he, edgeWedge_pullback]
  exact pullback_edgeDirections_zero a b hx hsep (by simpa using hd) (edgeWedge ω)

/-- Three internal triangle edges have degree nine and factor through the
eight coordinates of two relative positions. -/
theorem tripleCollision_internal (a b : Fin 3 → Fin 3) {x : P → Fin 3 → E} {p : P}
    (hx : ∀ j, DifferentiableAt ℝ (fun y ↦ x y j) p) (hsep : ∀ i, x p (a i) ≠ x p (b i)) :
    edgeWedge (internalEdgeForm a b x p) = 0 :=
  internalEdgeWedge_zero a b hx hsep (by decide)

/-- The six internal edges of a total tetrahedron collision have degree
eighteen and factor through twelve relative coordinates. -/
theorem totalCollision_internal (a b : Fin 6 → Fin 4) {x : P → Fin 4 → E} {p : P}
    (hx : ∀ j, DifferentiableAt ℝ (fun y ↦ x y j) p) (hsep : ∀ i, x p (a i) ≠ x p (b i)) :
    edgeWedge (internalEdgeForm a b x p) = 0 :=
  internalEdgeWedge_zero a b hx hsep (by decide)

open Submission.Lib.TetrahedronGraphs

/-- On a proper collision face, cross edges depend only on the two cluster
labels. In a tetrahedron two distinct edges then have the same restricted
form, irrespective of all the internal edge forms. -/
theorem properCollision_tetrahedron {Y : Type*} (cluster : Fin 4 → Y) {a b z : Fin 4}
    (hab : a ≠ b) (hsame : cluster a = cluster b) (hout : cluster a ≠ cluster z)
    (η : Edge 4 → P [⋀^Fin 3]→L[ℝ] ℝ) (external : Sym2 Y → P [⋀^Fin 3]→L[ℝ] ℝ)
    (hcross : ∀ e : Edge 4, ¬ (e.val.map cluster).IsDiag → η e = external (e.val.map cluster)) :
    edgeWedge (η ∘ ordering) = 0 := by
  let e₁ : Edge 4 := ⟨s(a, z), fun h ↦ hout (congrArg cluster (Sym2.mk_isDiag_iff.mp h))⟩
  let e₂ : Edge 4 := ⟨s(b, z), fun h ↦ hout (hsame.trans (congrArg cluster (Sym2.mk_isDiag_iff.mp h)))⟩
  have h₁ : ¬ (e₁.val.map cluster).IsDiag := fun h ↦ hout (Sym2.mk_isDiag_iff.mp h)
  have h₂ : ¬ (e₂.val.map cluster).IsDiag := fun h ↦ hout (hsame.trans (Sym2.mk_isDiag_iff.mp h))
  have he : e₁ ≠ e₂ := fun h ↦ hab (Sym2.congr_left.mp (congrArg Subtype.val h))
  apply edgeWedge_zero_of_repeat (i := ordering.symm e₁) (j := ordering.symm e₂)
    (fun h ↦ he (ordering.symm.injective h))
  simp only [Function.comp_apply, apply_symm_apply]
  rw [hcross e₁ h₁, hcross e₂ h₂]
  change external s(cluster a, cluster z) = external s(cluster b, cluster z)
  rw [hsame]

end

end Submission.Lib.DiskGraphForms
