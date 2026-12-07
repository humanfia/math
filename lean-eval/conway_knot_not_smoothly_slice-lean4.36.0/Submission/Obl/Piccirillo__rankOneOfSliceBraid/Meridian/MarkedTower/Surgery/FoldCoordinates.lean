-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/FoldCoordinates.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/FoldCoordinates.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/FoldCoordinates.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

/-! Straightening a transverse double curve where one triangular sheet folds
along an edge. The coordinate change is affine on finitely many pieces. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Module
open Piccirillo__collarTriangulatedRegion (AffineCharts Formulas)

noncomputable section

abbrev FoldSpace := (ℝ × ℝ) × ℝ

/-- The two positive coordinate rays become the horizontal axis. -/
def straightenElbow : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1 - p.2,p.1 + p.2 - |p.1 - p.2|)
  invFun p := ((p.2 + |p.1| + p.1)/2,(p.2 + |p.1| - p.1)/2)
  left_inv p := by
    apply Prod.ext <;> dsimp <;> ring
  right_inv p := by
    apply Prod.ext
    · dsimp
      ring
    · dsimp
      rw [show (p.2 + |p.1| + p.1)/2 - (p.2 + |p.1| - p.1)/2 = p.1 by ring]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem elbow_formulas : AffineCharts straightenElbow := by
  have delta : Formulas (fun p : ℝ × ℝ => p.1 - p.2) := Formulas.id.fst.sub Formulas.id.snd
  have sum : Formulas (fun p : ℝ × ℝ => p.2 + |p.1|) := Formulas.id.snd.add Formulas.id.fst.abs
  refine ⟨delta.pair ((Formulas.id.fst.add Formulas.id.snd).sub delta.abs),?_⟩
  change Formulas (fun p : ℝ × ℝ => ((p.2 + |p.1| + p.1)/2,(p.2 + |p.1| - p.1)/2))
  simpa only [id_eq, smul_eq_mul, div_eq_inv_mul] using
    ((sum.add Formulas.id.fst).smul (2:ℝ)⁻¹).pair ((sum.sub Formulas.id.fst).smul (2:ℝ)⁻¹)

theorem elbow_axis (p : ℝ × ℝ) : (straightenElbow p).2 = 0 ↔
    (0 ≤ p.1 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ 0 ≤ p.2) := by
  change p.1 + p.2 - |p.1 - p.2| = 0 ↔ _
  rcases le_total p.2 p.1 with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor
    · intro e
      exact Or.inl ⟨by linarith,by linarith⟩
    · rintro (e | e) <;> obtain ⟨_,_⟩ := e <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor
    · intro e
      exact Or.inr ⟨by linarith,by linarith⟩
    · rintro (e | e) <;> obtain ⟨_,_⟩ := e <;> linarith

/-- Shearing parallel to the edge makes the transverse flat sheet horizontal
without changing the two incident half-planes as sets. -/
def heightShear (a b : ℝ) : FoldSpace ≃ₗ[ℝ] FoldSpace where
  toFun p := (p.1,p.2 + a*p.1.1 + b*p.1.2)
  invFun p := (p.1,p.2 - a*p.1.1 - b*p.1.2)
  left_inv p := Prod.ext rfl (by dsimp; ring)
  right_inv p := Prod.ext rfl (by dsimp; ring)
  map_add' x y := Prod.ext rfl (by dsimp; ring)
  map_smul' c x := Prod.ext rfl (by dsimp; ring)

def foldCoordinates (a b : ℝ) : FoldSpace ≃ₜ FoldSpace :=
  ((heightShear a b).toContinuousLinearEquiv.toHomeomorph).trans
    (straightenElbow.prodCongr (Homeomorph.refl ℝ))

theorem fold_formulas (a b : ℝ) : AffineCharts (foldCoordinates a b) :=
  (show AffineCharts (heightShear a b).toContinuousLinearEquiv.toHomeomorph from
    ⟨Formulas.affine (heightShear a b).toAffineEquiv.toAffineMap,
     Formulas.affine (heightShear a b).symm.toAffineEquiv.toAffineMap⟩).trans elbow_formulas.prodId

/-- Coordinates of an ordered three-frame. -/
def finThreeCoordinates : (Fin 3 → ℝ) ≃ₗ[ℝ] FoldSpace where
  toFun x := ((x 0,x 1),x 2)
  invFun p := ![p.1.1,p.1.2,p.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def foldFrame (b : Basis (Fin 3) ℝ E) : E ≃L[ℝ] FoldSpace :=
  (b.equivFun.trans finThreeCoordinates).toContinuousLinearEquiv

theorem foldFrame_zero (b : Basis (Fin 3) ℝ E) : foldFrame b (b 0) = ((1,0),0) := by
  change ((b.equivFun (b 0) 0,b.equivFun (b 0) 1),b.equivFun (b 0) 2) = _
  simp

theorem foldFrame_one (b : Basis (Fin 3) ℝ E) : foldFrame b (b 1) = ((0,1),0) := by
  change ((b.equivFun (b 1) 0,b.equivFun (b 1) 1),b.equivFun (b 1) 2) = _
  simp

theorem foldFrame_two (b : Basis (Fin 3) ℝ E) : foldFrame b (b 2) = ((0,0),1) := by
  change ((b.equivFun (b 2) 0,b.equivFun (b 2) 1),b.equivFun (b 2) 2) = _
  simp

theorem foldFrame_inverse (b : Basis (Fin 3) ℝ E) (p : FoldSpace) :
    (foldFrame b).symm p = p.1.1 • b 0 + p.1.2 • b 1 + p.2 • b 2 := by
  apply (foldFrame b).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,map_add,map_add,map_smul,map_smul,map_smul,
    foldFrame_zero,foldFrame_one,foldFrame_two]
  ext <;> simp

/-- A half-plane in a sheet is the product of its nonnegative ray with its edge. -/
def wing (v edge : E) : Set E := {x | ∃ r z : ℝ, 0 ≤ r ∧ x = r • v + z • edge}

theorem foldFrame_wings (b : Basis (Fin 3) ℝ E) (x : E) :
    x ∈ wing (b 0) (b 2) ∪ wing (b 1) (b 2) ↔
      (0 ≤ (foldFrame b x).1.1 ∧ (foldFrame b x).1.2 = 0) ∨
      ((foldFrame b x).1.1 = 0 ∧ 0 ≤ (foldFrame b x).1.2) := by
  constructor
  · rintro (⟨r,z,hr,rfl⟩ | ⟨r,z,hr,rfl⟩)
    · left
      simp [map_add,map_smul,foldFrame_zero,foldFrame_two,hr]
    · right
      simp [map_add,map_smul,foldFrame_one,foldFrame_two,hr]
  · have eq := foldFrame_inverse b (foldFrame b x)
    rw [ContinuousLinearEquiv.symm_apply_apply] at eq
    rintro (⟨hr,hh⟩ | ⟨hh,hr⟩)
    · left
      exact ⟨_,_,hr,by simpa only [hh,zero_smul,add_zero] using eq⟩
    · right
      exact ⟨_,_,hr,by simpa only [hh,zero_smul,zero_add] using eq⟩

/-- In physical space the chart carries the two folded triangles' half-planes
to one coordinate plane and the cutting plane to the other one. -/
theorem folded_transverse_chart (b : Basis (Fin 3) ℝ E) (level : E →ₗ[ℝ] ℝ) (transverse : level (b 2) ≠ 0) :
    ∃ h : E ≃ₜ FoldSpace, AffineCharts h ∧
      (∀ x, x ∈ wing (b 0) (b 2) ∪ wing (b 1) (b 2) ↔ (h x).1.2 = 0) ∧
      (∀ x, level x = 0 ↔ (h x).2 = 0) := by
  let a := level (b 0) / level (b 2)
  let c := level (b 1) / level (b 2)
  let k := foldFrame b
  let h := k.toHomeomorph.trans (foldCoordinates a c)
  have hk : AffineCharts k.toHomeomorph :=
    ⟨Formulas.affine k.toLinearEquiv.toAffineEquiv.toAffineMap,
     Formulas.affine k.symm.toLinearEquiv.toAffineEquiv.toAffineMap⟩
  refine ⟨h,hk.trans (fold_formulas a c),fun x => (foldFrame_wings b x).trans (elbow_axis _).symm,?_⟩
  intro x
  have decomp := congrArg level (foldFrame_inverse b (k x))
  change level (k.symm (k x)) = _ at decomp
  rw [k.symm_apply_apply,map_add,map_add,map_smul,map_smul,map_smul] at decomp
  change level x = 0 ↔ (k x).2 + a * (k x).1.1 + c * (k x).1.2 = 0
  rw [decomp]
  simp only [smul_eq_mul,a,c]
  field_simp
  ring_nf

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
