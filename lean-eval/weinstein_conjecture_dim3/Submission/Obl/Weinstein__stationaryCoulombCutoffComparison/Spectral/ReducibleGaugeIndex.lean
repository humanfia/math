-- Adapted from this LOT tree, o060/x0158 at 0829e7d, ReducibleGaugeIndex.lean.
-- Adapted from this LOT tree, o058/x0147 at ccc446a, ReducibleGaugeIndex.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.CoulombIndex
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.GaugeCutoffSpace

/-! Gauge index at a reducible endpoint, including its constant scalar
stabilizer. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

open Module Set GaugeInertia
open scoped RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

section Forms
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

theorem sigNeg_comp_le (Q : QuadraticForm ℝ Y) (F : X →ₗ[ℝ] Y) :
    sigNeg (Q.comp F) ≤ sigNeg Q := by
  obtain ⟨N,rankN,neg⟩ := exists_finrank_eq_sigNeg_and_negDef (Q.comp F)
  let G := F.comp N.subtype
  have ne (x : N) (hx : x ≠ 0) : Q (G x) < 0 := neg_pos.mp (neg x hx)
  have kernel (x : N) (hx : G x = 0) : x = 0 := by
    by_contra nz
    have hn := ne x nz
    rw [hx,map_zero] at hn
    exact lt_irrefl _ hn
  have inj : Function.Injective G := fun x y h =>
    sub_eq_zero.mp (kernel (x-y) ((G.map_sub ..).trans (sub_eq_zero.mpr h)))
  have negative : ((-Q).restrict G.range).PosDef := by
    intro y hy
    obtain ⟨x,hx⟩ := y.property
    have hn : x ≠ 0 := fun hz => hy (Subtype.ext (hx.symm.trans (hz ▸ G.map_zero)))
    exact neg_pos.mpr (hx ▸ ne x hn)
  have bound := le_sigNeg_of_negDef Q negative
  rwa [LinearMap.finrank_range_of_inj inj,rankN] at bound

/-- Quotienting a redundant parameter of a quadratic form does not affect
its negative signature. -/
theorem sigNeg_comp_of_surjective (Q : QuadraticForm ℝ Y) (F : X →ₗ[ℝ] Y) (hF : Function.Surjective F) :
    sigNeg (Q.comp F) = sigNeg Q := by
  apply le_antisymm (sigNeg_comp_le Q F)
  obtain ⟨G,hG⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
  have eqn : (Q.comp F).comp G = Q := by
    ext x
    change Q ((F.comp G) x) = Q x
    rw [hG]
    rfl
  simpa only [eqn] using sigNeg_comp_le (Q.comp F) G

end Forms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (D : Reference V) (S : End ℝ V)

/-- With the scalar gauge column equal to its reference column, the
negative gauge contribution is the dimension of the derivatives of the
scalar tests. This holds at every cutoff, with no spectral gap assumption. -/
theorem reducible_index_range (A : End ℝ V) (hA : A.IsSymmetric) (hS : S.IsSymmetric)
    (idS : ∀ v, S (S v) = S v) (refGauge : ∀ v, S (D.op (S v)) = 0)
    (n : ℕ) (inv : ∀ v ∈ space D n, S v ∈ space D n) (same : ∀ f, S f = f → A f = D.op f)
    (sq : ∀ f, A (A (S f)) = S (A (A (S f)))) :
    below (compress D n A) 0 = below (compression A (spatialSpace D S n)) 0 +
      (finrank ℝ (D.op.comp (scalarSpace D S n).subtype).range : ℤ) := by
  let C := spatialSpace D S n
  let Z := scalarSpace D S n
  let W := space D n
  let G := D.op.comp Z.subtype
  let U := G.range
  let L := adaptedLift A C Z
  have scalar (f : Z) := ((mem_scalarSpace D S n f.val).mp f.property).2
  have spatial (c : C) := (mem_spatialSpace D S n c.val).mp c.property
  have wm (w : C × Z × Z) : L w ∈ W := by
    obtain ⟨c,f,z⟩ := w
    change (c:V)+A f+z ∈ W
    rw [same _ (scalar f)]
    exact W.add_mem (W.add_mem (spatial c).1 (preserves_band _ _
      (((mem_scalarSpace D S n _).mp f.property).1))) (((mem_scalarSpace D S n _).mp z.property).1)
  let F := L.codRestrict W wm
  have onto : Function.Surjective F := by
    intro x
    obtain ⟨c,hc,f,hf,z,hz,eqn⟩ := reference_decompose D S hS idS refGauge n inv x
    refine ⟨(⟨c,hc⟩,⟨f,hf⟩,⟨z,hz⟩),Subtype.ext ?_⟩
    change c+A f+z = _
    rw [same _ (((mem_scalarSpace D S n _).mp hf).2)]
    exact eqn.symm
  let B : C × Z × Z →ₗ[ℝ] C × U × U :=
    (LinearMap.fst ℝ C (Z × Z)).prod
      (((G.rangeRestrict.comp (LinearMap.fst ℝ Z Z)).prod
        (G.rangeRestrict.comp (LinearMap.snd ℝ Z Z))).comp (LinearMap.snd ℝ C (Z × Z)))
  have ontoB : Function.Surjective B := by
    rintro ⟨c,f,z⟩
    obtain ⟨f',hf⟩ := f.property
    obtain ⟨z',hz⟩ := z.property
    exact ⟨(c,f',z'),Prod.ext rfl (Prod.ext (Subtype.ext hf) (Subtype.ext hz))⟩
  let E := coordinates (0 : C →ₗ[ℝ] U) (LinearEquiv.refl ℝ U)
  let J := E.toLinearMap.comp B
  have compare : ((energy A).restrict W).comp F = (diagonal U ((energy A).restrict C)).comp J := by
    ext w
    obtain ⟨c,f,z⟩ := w
    have perp : ⟪(c:V),A z⟫ = 0 := by
      calc
        _ = ⟪(c:V),D.op z⟫ := congrArg (fun t => ⟪(c:V),t⟫) (same _ (scalar z))
        _ = ⟪D.op c,(z:V)⟫ := (D.symmetric _ _).symm
        _ = ⟪D.op c,S z⟫ := congrArg (fun t => ⟪D.op c,t⟫) (scalar z).symm
        _ = 0 := by rw [← hS,(spatial c).2.2,inner_zero_left]
    have ao (v : V) : S (A (S v)) = 0 := by rw [same _ (idS v),refGauge]
    change ⟪A ((c:V)+A f+z),(c:V)+A f+z⟫ = diagonal U ((energy A).restrict C) (J (c,f,z))
    rw [adapted_energy A S hA hS ao sq (spatial c).2.1 (scalar f) (scalar z),diagonal_apply,
      inner_add_left,perp,zero_add,same _ (scalar f),same _ (scalar z)]
    change _ = ⟪A c,(c:V)⟫ +
      (‖(0+G.rangeRestrict f)+(1/2:ℝ) • G.rangeRestrict z‖^2 -
       ‖(0+G.rangeRestrict f)-(1/2:ℝ) • G.rangeRestrict z‖^2)
    rw [zero_add,norm_difference]
    rfl
  have eqn : sigNeg ((energy A).restrict W) = sigNeg ((energy A).restrict C) + finrank ℝ U := by
    rw [← sigNeg_comp_of_surjective _ F onto,compare,
      sigNeg_comp_of_surjective _ J (E.surjective.comp ontoB),diagonal_index]
  have cmp : compression A W = compress D n A := by ext1 v; rfl
  rw [← cmp,compression_count,compression_count]
  · exact_mod_cast eqn
  · exact hA
  · exact hA

/-- A one-dimensional scalar kernel contributes one fewer negative
direction than the number of scalar modes. -/
theorem scalar_range_rank (n : ℕ) (p : V) (hp : p ∈ scalarSpace D S n) (nonzero : p ≠ 0)
    (dp : D.op p = 0) (constant : ∀ f, S f = f → D.op f = 0 → ∃ t : ℝ, f = t • p) :
    finrank ℝ (D.op.comp (scalarSpace D S n).subtype).range + 1 = finrank ℝ (scalarSpace D S n) := by
  let Z := scalarSpace D S n
  let z : Z := ⟨p,hp⟩
  let G := D.op.comp Z.subtype
  have kernel : G.ker = ℝ ∙ z := by
    ext f
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hf
      obtain ⟨t,h⟩ := constant (f:V) (((mem_scalarSpace D S n _).mp f.property).2) hf
      exact ⟨t,Subtype.ext h.symm⟩
    · rintro ⟨t,rfl⟩
      change G (t • z) = 0
      rw [map_smul,show G z = 0 from dp,smul_zero]
  have hz : z ≠ 0 := fun h => nonzero (congrArg (fun v : Z => (v:V)) h)
  have rank := G.finrank_range_add_finrank_ker
  rwa [kernel,finrank_span_singleton hz] at rank

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex
