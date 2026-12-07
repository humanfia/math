import Mathlib

/-! Finite cyclic covers of periodic families of based cubes.
Adapted from: here:o003
-/

namespace Submission.Lib.CubicalLoopPowers

open Topology
open scoped unitInterval
noncomputable section

variable {X : Type*} [TopologicalSpace X] {x : X}

private theorem atNat (f : C(ℝ, X)) (hf : Function.Periodic f 1) (hx : f 0 = x) (d : ℕ) :
    f d = x :=
  (show f (d : ℝ) = f 0 by simpa using hf.nat_mul_eq d).trans hx

/-- The loop obtained by going around a periodic family d times at constant speed. -/
def coverPath (f : C(ℝ, X)) (hf : Function.Periodic f 1) (hx : f 0 = x) (d : ℕ) : Path x x :=
  ((Path.segment (0 : ℝ) d).map f.continuous).cast hx.symm (atNat f hf hx d).symm

theorem coverPath_apply (f : C(ℝ, X)) (hf : Function.Periodic f 1) (hx : f 0 = x)
    (d : ℕ) (t : I) : coverPath f hf hx d t = f (d * (t : ℝ)) := by
  change f (AffineMap.lineMap 0 (d : ℝ) (t : ℝ)) = _
  simp [AffineMap.lineMap_apply_module, mul_comm]

theorem coverPath_class (f : C(ℝ, X)) (hf : Function.Periodic f 1) (hx : f 0 = x) (d : ℕ) :
    FundamentalGroup.fromPath ⟦coverPath f hf hx d⟧ =
      (FundamentalGroup.fromPath ⟦coverPath f hf hx 1⟧) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero]
    apply CategoryTheory.End.ext
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    simp [coverPath_apply, hx]
  | succ d ih =>
    rw [pow_succ', ← ih]
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk _ = .mk ((coverPath f hf hx d).trans (coverPath f hf hx 1))
    apply Path.Homotopic.Quotient.eq.mpr
    let a := Path.segment (0 : ℝ) (d : ℝ)
    let b := Path.segment (d : ℝ) ((d+1 : ℕ) : ℝ)
    let c := Path.segment (0 : ℝ) ((d+1 : ℕ) : ℝ)
    have H := ((SimplyConnectedSpace.paths_homotopic c (a.trans b)).map f).pathCast
      hx.symm (atNat f hf hx (d+1)).symm
    have hb : (b.map f.continuous).cast (atNat f hf hx d).symm (atNat f hf hx (d+1)).symm =
        coverPath f hf hx 1 := by
      apply Path.ext
      funext t
      rw [coverPath_apply]
      change f (AffineMap.lineMap (d : ℝ) ((d+1 : ℕ) : ℝ) (t : ℝ)) = _
      rw [show AffineMap.lineMap (d : ℝ) ((d+1 : ℕ) : ℝ) (t : ℝ) = (t : ℝ) + d by
        rw [AffineMap.lineMap_apply_module']; push_cast; simp [smul_eq_mul]]
      simpa using hf.nat_mul d (t : ℝ)
    rw [Path.map_trans, Path.cast_trans _ _ hx.symm (atNat f hf hx d).symm, hb] at H
    exact H

/-- The first cube coordinate supplies the loop parameter. Concatenation in
that coordinate agrees with multiplication in the fundamental group. -/
def firstCoordinateEquiv (n : ℕ) (x : X) :
    HomotopyGroup.Pi (n+1) X x ≃*
      FundamentalGroup (GenLoop {i : Fin (n+1) // i ≠ 0} X x) GenLoop.const := by
  refine { homotopyGroupEquivFundamentalGroup (0 : Fin (n+1)) with map_mul' := ?_ }
  intro a b
  induction a, b using Quotient.inductionOn₂ with
  | _ p q =>
    simp only [HomotopyGroup.mul_spec (i := (0 : Fin (n+1))) (p := p) (q := q),
      ← GenLoop.fromLoop_trans_toLoop]
    change FundamentalGroup.fromPath ⟦GenLoop.toLoop 0 _⟧ = _
    rw [GenLoop.to_from]
    rfl

/-- A positive cover contracts any periodic loop of relative n-cubes when
the next homotopy group of the target is torsion. -/
theorem exists_null_cover (n : ℕ) (x : X) (ht : ∀ a : HomotopyGroup.Pi (n+1) X x, IsOfFinOrder a)
    (f : C(ℝ, GenLoop {i : Fin (n+1) // i ≠ 0} X x))
    (hf : Function.Periodic f 1) (h0 : f 0 = GenLoop.const) :
    ∃ d : ℕ, 0 < d ∧ (coverPath f hf h0 d).Homotopic (Path.refl GenLoop.const) := by
  let a := FundamentalGroup.fromPath ⟦coverPath f hf h0 1⟧
  let e := firstCoordinateEquiv n x
  have ha : IsOfFinOrder a := by
    simpa using e.toMonoidHom.isOfFinOrder (ht (e.symm a))
  obtain ⟨d, hd, h⟩ := ha.exists_pow_eq_one
  refine ⟨d, hd, Path.Homotopic.Quotient.exact ?_⟩
  exact congrArg CategoryTheory.End.asHom ((coverPath_class f hf h0 d).trans h)

/-- Cap a finite cover of a periodic family on a ball, keeping the marked
parameter and the spatial boundary fixed. The cap is in coordinates on a
square whose three constant edges can be collapsed. -/
theorem exists_relative_cap {D : Type*} [TopologicalSpace D] (n : ℕ)
    (e : (Fin n → I) ≃ₜ D) (B : Set D)
    (he : ∀ u, u ∈ Cube.boundary (Fin n) ↔ e u ∈ B)
    (x : X) (ht : ∀ a : HomotopyGroup.Pi (n+1) X x, IsOfFinOrder a)
    (F : C(ℝ × D, X)) (hper : ∀ t z, F (t+1,z) = F (t,z))
    (hzero : ∀ z, F (0,z) = x) (hbd : ∀ t z, z ∈ B → F (t,z) = x) :
    ∃ (d : ℕ) (_ : 0 < d) (H : C(I × (I × D), X)),
      (∀ t z, H (0,t,z) = F (d * (t : ℝ),z)) ∧ (∀ t z, H (1,t,z) = x) ∧
      (∀ s z, H (s,0,z) = x ∧ H (s,1,z) = x) ∧ (∀ s t z, z ∈ B → H (s,t,z) = x) := by
  let J := {i : Fin (n+1) // i ≠ 0}
  let k := finSuccAboveEquiv (0 : Fin (n+1))
  let v : (J → I) ≃ₜ D := (Homeomorph.piCongrLeft (Y := fun _ ↦ I) k.symm).trans e
  have hv (u : J → I) : u ∈ Cube.boundary J ↔ v u ∈ B := by
    change (∃ i, u i = 0 ∨ u i = 1) ↔ e (fun j ↦ u (k j)) ∈ B
    rw [← he]
    exact ⟨fun ⟨i,hi⟩ ↦ ⟨k.symm i, by simpa using hi⟩, fun ⟨j,hj⟩ ↦ ⟨k j,hj⟩⟩
  let f : C(ℝ, GenLoop J X x) := {
    toFun t := ⟨⟨fun u ↦ F (t,v u), F.continuous.comp (continuous_const.prodMk v.continuous)⟩,
      fun u hu ↦ hbd _ _ ((hv u).mp hu)⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact F.continuous.comp (continuous_fst.prodMk (v.continuous.comp continuous_snd)) }
  have hf : Function.Periodic f 1 := fun t ↦ GenLoop.ext _ _ fun u ↦ hper t (v u)
  have h0 : f 0 = GenLoop.const := GenLoop.ext _ _ fun u ↦ hzero (v u)
  obtain ⟨d,hd,⟨P⟩⟩ := exists_null_cover n x ht f hf h0
  let H : C(I × (I × D), X) := {
    toFun z := P (z.1,z.2.1) (v.symm z.2.2)
    continuous_toFun := continuous_eval.comp
      (((P.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).subtype_val).prodMk
        (v.symm.continuous.comp continuous_snd.snd)) }
  refine ⟨d,hd,H,?_,?_,?_,?_⟩
  · intro t z
    change P (0,t) (v.symm z) = _
    rw [P.apply_zero]
    change (coverPath f hf h0 d t) (v.symm z) = _
    rw [coverPath_apply]
    exact congrArg (fun w ↦ F (d*(t:ℝ), w)) (v.apply_symm_apply z)
  · intro t z
    change P (1,t) (v.symm z) = _
    rw [P.apply_one]
    rfl
  · intro s z
    change P (s,0) (v.symm z) = _ ∧ P (s,1) (v.symm z) = _
    rw [P.source, P.target]
    exact ⟨rfl,rfl⟩
  · intro s t z hz
    exact (P (s,t)).property _ ((hv _).mpr (by simpa using hz))

end
end Submission.Lib.CubicalLoopPowers
