import Mathlib
import Submission.Lib.SphereRealization

/-! Powers of based cubes with values in a topological group.
Adapted from: here:o003
-/

namespace Submission.Lib.CubicalLoopPowers

open Set Metric Topology
open SphereRealization
open scoped unitInterval OnePoint

open private collapseComplement continuous_collapseComplement from Submission.Lib.SphereRealization

noncomputable section

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
variable {N : Type*} [DecidableEq N] [Nonempty N]

abbrev cubeClass (a : GenLoop N G 1) : HomotopyGroup N G 1 := ⟦a⟧

def pointwiseMul (a b : GenLoop N G 1) : GenLoop N G 1 :=
  ⟨a.val * b.val, fun u hu ↦ by simp [a.property u hu, b.property u hu]⟩

/-- Delaying the first factor and advancing the second turns pointwise
multiplication into cubical concatenation, up to homotopy relative to the faces. -/
theorem pointwise_mul_class (a b : GenLoop N G 1) :
    cubeClass (pointwiseMul a b) = cubeClass a * cubeClass b := by
  let i := Classical.arbitrary N
  let c : GenLoop N G 1 := GenLoop.const
  let L := GenLoop.transAt i c a
  let R := GenLoop.transAt i b c
  have hL : cubeClass L = cubeClass a :=
    (HomotopyGroup.mul_spec (i := i) (p := a) (q := c)).symm.trans (mul_one _)
  have hR : cubeClass R = cubeClass b :=
    (HomotopyGroup.mul_spec (i := i) (p := c) (q := b)).symm.trans (one_mul _)
  obtain ⟨H⟩ := Quotient.exact hL.symm
  obtain ⟨K⟩ := Quotient.exact hR.symm
  have hmul : cubeClass (pointwiseMul a b) = cubeClass (pointwiseMul L R) := by
    apply Quotient.sound
    exact ⟨{
      toFun := fun z ↦ H z * K z
      continuous_toFun := H.continuous.mul K.continuous
      map_zero_left := fun z ↦ congrArg₂ (· * ·) (H.apply_zero z) (K.apply_zero z)
      map_one_left := fun z ↦ congrArg₂ (· * ·) (H.apply_one z) (K.apply_one z)
      prop' := fun t z hz ↦ congrArg₂ (· * ·) (H.eq_fst t hz) (K.eq_fst t hz) }⟩
  refine hmul.trans (Eq.trans ?_ (HomotopyGroup.mul_spec (i := i) (p := a) (q := b)).symm)
  apply congrArg Quotient.mk''
  apply GenLoop.ext
  intro z
  change GenLoop.transAt i c a z * GenLoop.transAt i b c z = GenLoop.transAt i b a z
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs
  · exact one_mul _
  · exact mul_one _

def pointwisePow (a : GenLoop N G 1) (d : ℕ) : GenLoop N G 1 :=
  ⟨a.val ^ d, fun u hu ↦ by simp [a.property u hu]⟩

theorem pointwise_pow_class (a : GenLoop N G 1) (d : ℕ) :
    cubeClass (pointwisePow a d) = cubeClass a ^ d := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact congrArg Quotient.mk'' (GenLoop.ext _ _ fun u ↦ pow_zero (a u))
  | succ d ih =>
    rw [pow_succ, ← ih, ← pointwise_mul_class]
    apply congrArg Quotient.mk''
    apply GenLoop.ext
    exact fun u ↦ pow_succ (a u) d

private def openCube (n : ℕ) : Set (Fin n → I) :=
  {u | ∀ i, 0 < (u i : ℝ) ∧ (u i : ℝ) < 1}

private theorem isOpen_openCube (n : ℕ) : IsOpen (openCube n) := by
  change IsOpen {u : Fin n → I | ∀ i, (u i : ℝ) ∈ Ioo 0 1}
  simp_rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (continuous_subtype_val.comp (continuous_apply i))

private theorem outside_iff {n : ℕ} {u : Fin n → I} :
    u ∉ openCube n ↔ u ∈ Cube.boundary (Fin n) := by
  change (¬ ∀ i, 0 < (u i : ℝ) ∧ (u i : ℝ) < 1) ↔ ∃ i, u i = 0 ∨ u i = 1
  push Not
  constructor
  · rintro ⟨i, h⟩
    by_cases hz : (u i : ℝ) = 0
    · exact ⟨i, Or.inl (Subtype.ext hz)⟩
    · exact ⟨i, Or.inr (Subtype.ext (le_antisymm (u i).2.2 (h (lt_of_le_of_ne (u i).2.1 (Ne.symm hz)))))⟩
  · rintro ⟨i, hi | hi⟩ <;> exact ⟨i, by simp [hi]⟩

private def openCubeUnitBall (n : ℕ) : openCube n ≃ₜ ball (0 : Fin n → ℝ) 1 where
  toFun u := ⟨fun i ↦ 2 * (u.val i : ℝ) - 1, by
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
    intro i
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [(u.prop i).1, (u.prop i).2]⟩
  invFun v := by
    have h (i) := abs_lt.mp ((pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp v.prop) i)
    exact ⟨fun i ↦ ⟨(v.val i + 1) / 2, by constructor <;> linarith [(h i).1, (h i).2]⟩,
      fun i ↦ by change 0 < (v.val i + 1) / 2 ∧ (v.val i + 1) / 2 < 1
                 constructor <;> linarith [(h i).1, (h i).2]⟩
  left_inv u := by apply Subtype.ext; funext i; apply Subtype.ext; dsimp; ring
  right_inv v := by apply Subtype.ext; funext i; dsimp; ring
  continuous_toFun := (continuous_pi fun i ↦ (continuous_const.mul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))).sub continuous_const).subtype_mk _
  continuous_invFun := (continuous_pi fun i ↦
    ((((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const _).subtype_mk _).subtype_mk _

/-- Collapsing the boundary of the positive-dimensional cube gives the
sphere. Fibres over all other points are singletons. -/
theorem exists_cube_sphere (n : ℕ) :
    ∃ (q : C(Fin (n+1) → I, UnitSphere (n+1))) (b : UnitSphere (n+1)),
      IsQuotientMap q ∧ (∀ u ∈ Cube.boundary _, q u = b) ∧
      ∀ u v, q u = q v → u = v ∨ u ∈ Cube.boundary _ ∧ v ∈ Cube.boundary _ := by
  classical
  let e := ((openCubeUnitBall (n+1)).trans Homeomorph.unitBall.symm).onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (ι := Fin (n+1+1)) (by simp))
  let q : C(Fin (n+1) → I, UnitSphere (n+1)) :=
    ⟨e ∘ collapseComplement (openCube _), e.continuous.comp (continuous_collapseComplement (isOpen_openCube _))⟩
  have out (u) (hu : u ∉ openCube (n+1)) : q u = e ∞ := by simp [q, collapseComplement, hu]
  have ins (u) (hu : u ∈ openCube (n+1)) : q u = e (OnePoint.some ⟨u,hu⟩) := by
    simp [q, collapseComplement, hu]
  refine ⟨q, e ∞, q.continuous.isClosedMap.isQuotientMap q.continuous ?_,
    fun u hu ↦ out u (outside_iff.mpr hu), ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    induction z using OnePoint.rec with
    | infty => exact ⟨0, out _ (outside_iff.mpr ⟨0, Or.inl rfl⟩)⟩
    | coe x => exact ⟨x.val, ins _ x.prop⟩
  · intro u v huv
    by_cases hu : u ∈ openCube (n+1) <;> by_cases hv : v ∈ openCube (n+1)
    · rw [ins _ hu, ins _ hv] at huv
      exact Or.inl (congrArg Subtype.val (OnePoint.coe_injective (e.injective huv)))
    · rw [ins _ hu, out _ hv] at huv
      exact (OnePoint.coe_ne_infty _ (e.injective huv)).elim
    · rw [out _ hu, ins _ hv] at huv
      exact (OnePoint.infty_ne_coe _ (e.injective huv)).elim
    · exact Or.inr ⟨outside_iff.mp hu, outside_iff.mp hv⟩

/-- A positive pointwise power nullhomotopic on the sphere gives finite order
in the cubical homotopy group. Division by the moving value at the collapsed
boundary makes the homotopy based. -/
theorem torsion_of_sphere_power (n : ℕ)
    (h : ∀ f : C(UnitSphere (n+1), G), ∃ d : ℕ, 0 < d ∧ (f ^ d).Homotopic 1)
    (a : HomotopyGroup.Pi (n+1) G 1) : IsOfFinOrder a := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, b, hq, hb, hs⟩ := exists_cube_sphere n
  have hf : Function.FactorsThrough p.val q := by
    intro u v huv
    rcases hs _ _ huv with rfl | ⟨hu, hv⟩
    · rfl
    · exact (p.property _ hu).trans (p.property _ hv).symm
  let f := hq.lift p.val hf
  have he (u) : f (q u) = p u := DFunLike.congr_fun (hq.lift_comp p.val hf) u
  have h0 : (0 : Fin (n+1) → I) ∈ Cube.boundary _ := ⟨0, Or.inl rfl⟩
  have hfb : f b = 1 := by rw [← hb 0 h0, he]; exact p.property 0 h0
  obtain ⟨d, hd, ⟨H⟩⟩ := h f
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, ?_⟩
  change cubeClass p ^ d = 1
  rw [← pointwise_pow_class]
  apply Quotient.sound
  refine ⟨{
    toFun := fun z ↦ H (z.1, q z.2) / H (z.1, b)
    continuous_toFun := (H.continuous.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))).div'
      (H.continuous.comp (continuous_fst.prodMk continuous_const))
    map_zero_left := fun u ↦ by simp [pointwisePow, he, hfb]
    map_one_left := fun u ↦ by simp
    prop' := fun t u hu ↦ by simp [hb u hu, pointwisePow, p.property u hu] }⟩

end
end Submission.Lib.CubicalLoopPowers
