import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.Basis
import Mathlib.Algebra.Lie.Weights.Chain
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Nilpotent.Exp

namespace Submission.Sl2Weyl

open LieModule

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

local instance complexRatModule : Module ℚ ℂ :=
  Module.compHom ℂ (Rat.castHom ℂ)

local instance endRatModule : Module ℚ (Module.End ℂ M) :=
  Module.compHom (Module.End ℂ M) (Rat.castHom ℂ)

local instance endRatTower : IsScalarTower ℚ ℂ (Module.End ℂ M) :=
  IsScalarTower.rat

private theorem pow_mul_of_mul_eq_add_smul (A B : Module.End ℂ M) (c : ℂ)
    (hAB : A * B = B * A + c • A) (n : ℕ) :
    A ^ n * B = B * A ^ n + ((n : ℂ) * c) • A ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, mul_smul_comm, ← mul_assoc, hAB,
      add_mul, smul_mul_assoc, mul_assoc]
    module

private theorem exp_eq_complex_sum (A : Module.End ℂ M) {k : ℕ} (hk : A ^ k = 0) :
    IsNilpotent.exp A =
      ∑ i ∈ Finset.range k, ((i.factorial : ℂ)⁻¹) • A ^ i := by
  rw [IsNilpotent.exp_eq_sum hk]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Rat.cast_smul_eq_qsmul ℂ]
  norm_num

private theorem factorial_derivative_sum (A : Module.End ℂ M) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1),
        ((i : ℂ) * (i.factorial : ℂ)⁻¹) • A ^ i =
      A * ∑ i ∈ Finset.range k, ((i.factorial : ℂ)⁻¹) • A ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ, mul_add, mul_smul_comm, ← pow_succ']
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

private theorem exp_mul_of_mul_eq_add_smul (A B : Module.End ℂ M) (c : ℂ)
    (hA : IsNilpotent A) (hAB : A * B = B * A + c • A) :
    IsNilpotent.exp A * B = (B + c • A) * IsNilpotent.exp A := by
  obtain ⟨k, hk⟩ := hA
  rw [exp_eq_complex_sum A hk, Finset.sum_mul]
  simp_rw [smul_mul_assoc, pow_mul_of_mul_eq_add_smul A B c hAB]
  simp_rw [smul_add]
  rw [Finset.sum_add_distrib]
  simp_rw [smul_smul]
  have hfirst :
      (∑ x ∈ Finset.range k, (x.factorial : ℂ)⁻¹ • (B * A ^ x)) =
        B * ∑ x ∈ Finset.range k, (x.factorial : ℂ)⁻¹ • A ^ x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm]
  rw [hfirst]
  rw [← exp_eq_complex_sum A hk, add_mul]
  congr 1
  rw [smul_mul_assoc]
  rw [exp_eq_complex_sum A hk]
  rw [← factorial_derivative_sum A k]
  rw [Finset.sum_range_succ, hk, smul_zero, add_zero]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  ring

private theorem pow_succ_mul_of_two_step (A B C : Module.End ℂ M)
    (hAB : A * B = B * A + C) (hAC : A * C = C * A + (2 : ℂ) • A) (n : ℕ) :
    A ^ (n + 1) * B =
      B * A ^ (n + 1) + ((n + 1 : ℕ) : ℂ) • (C * A ^ n) +
        (((n + 1 : ℕ) * n : ℕ) : ℂ) • A ^ n := by
  induction n with
  | zero => simp [hAB]
  | succ n ih =>
    calc
      A ^ (n + 1 + 1) * B = A * (A ^ (n + 1) * B) := by
        rw [show n + 1 + 1 = (n + 1) + 1 by omega, pow_succ', mul_assoc]
      _ = A * (B * A ^ (n + 1) + ((n + 1 : ℕ) : ℂ) • (C * A ^ n) +
          (((n + 1 : ℕ) * n : ℕ) : ℂ) • A ^ n) := by rw [ih]
      _ = B * A ^ (n + 1 + 1) + ((n + 1 + 1 : ℕ) : ℂ) • (C * A ^ (n + 1)) +
          (((n + 1 + 1 : ℕ) * (n + 1) : ℕ) : ℂ) • A ^ (n + 1) := by
        rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm,
          ← mul_assoc A B (A ^ (n + 1)), hAB, add_mul,
          ← mul_assoc A C (A ^ n), hAC, add_mul, smul_mul_assoc,
          mul_assoc B A (A ^ (n + 1)), mul_assoc C A (A ^ n),
          ← pow_succ', ← pow_succ']
        module

private theorem pow_mul_of_two_step (A B C : Module.End ℂ M)
    (hAB : A * B = B * A + C) (hAC : A * C = C * A + (2 : ℂ) • A) (n : ℕ) :
    A ^ n * B = B * A ^ n + (n : ℂ) • (C * A ^ (n - 1)) +
      ((n * (n - 1) : ℕ) : ℂ) • A ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ n => simpa using pow_succ_mul_of_two_step A B C hAB hAC n

private theorem first_factorial_shift (A C : Module.End ℂ M) (k : ℕ)
    (hk : A ^ k = 0) :
    ∑ i ∈ Finset.range (k + 2),
        ((i.factorial : ℂ)⁻¹ * (i : ℂ)) • (C * A ^ (i - 1)) =
      C * ∑ i ∈ Finset.range (k + 2), ((i.factorial : ℂ)⁻¹) • A ^ i := by
  have hk1 : A ^ (k + 1) = 0 := by rw [pow_succ', hk, mul_zero]
  rw [Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, Nat.cast_zero, mul_zero,
    zero_smul, Nat.add_sub_cancel]
  conv_rhs =>
    rw [Finset.sum_range_succ, hk1, smul_zero, add_zero, Finset.mul_sum]
  simp only [add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  congr 1
  field_simp

private theorem second_factorial_shift (A : Module.End ℂ M) (k : ℕ)
    (hk : A ^ k = 0) :
    ∑ i ∈ Finset.range (k + 2),
        ((i.factorial : ℂ)⁻¹ * ((i * (i - 1) : ℕ) : ℂ)) • A ^ (i - 1) =
      A * ∑ i ∈ Finset.range (k + 2), ((i.factorial : ℂ)⁻¹) • A ^ i := by
  have hk1 : A ^ (k + 1) = 0 := by rw [pow_succ', hk, mul_zero]
  rw [Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, Nat.cast_zero, Nat.zero_sub,
    zero_mul, Nat.add_sub_cancel]
  conv_rhs =>
    rw [Finset.sum_range_succ, hk1, smul_zero, add_zero, Finset.sum_range_succ,
      hk, smul_zero, add_zero]
  rw [← factorial_derivative_sum A k]
  simp only [mul_zero, zero_smul, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  congr 1
  field_simp
  push_cast
  ring

private theorem exp_mul_of_two_step (A B C : Module.End ℂ M)
    (hA : IsNilpotent A) (hAB : A * B = B * A + C)
    (hAC : A * C = C * A + (2 : ℂ) • A) :
    IsNilpotent.exp A * B = (B + C + A) * IsNilpotent.exp A := by
  obtain ⟨k, hk⟩ := hA
  have hk2 : A ^ (k + 2) = 0 := by rw [pow_add, hk, zero_mul]
  rw [exp_eq_complex_sum A hk2, Finset.sum_mul]
  simp_rw [smul_mul_assoc, pow_mul_of_two_step A B C hAB hAC, smul_add, smul_smul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hfirst :
      (∑ i ∈ Finset.range (k + 2), (i.factorial : ℂ)⁻¹ • (B * A ^ i)) =
        B * ∑ i ∈ Finset.range (k + 2), (i.factorial : ℂ)⁻¹ • A ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm]
  rw [hfirst, first_factorial_shift A C k hk, second_factorial_shift A k hk,
    add_mul, add_mul]

section Sl2

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieRingModule L M] [LieModule ℂ L M] [FiniteDimensional ℂ M]

attribute [local instance 100] LieRing.ofAssociativeRing

private def cartanLine (h : L) : LieSubalgebra ℂ L :=
  LieSubalgebra.lieSpan ℂ L {h}

private instance cartanLineIsAbelian (h : L) : IsLieAbelian (cartanLine h) := by
  rw [cartanLine, LieSubalgebra.isLieAbelian_lieSpan_iff]
  simp

private noncomputable def coordinate {h : L} (hh : h ≠ 0) : Module.Dual ℂ L :=
  Classical.choose (Module.Projective.exists_dual_eq_one ℂ hh)

@[simp]
private theorem coordinate_apply {h : L} (hh : h ≠ 0) : coordinate hh h = 1 :=
  Classical.choose_spec (Module.Projective.exists_dual_eq_one ℂ hh)

private noncomputable def rootWeight {h : L} (hh : h ≠ 0) : cartanLine h → ℂ :=
  fun x ↦ 2 * coordinate hh x

private theorem rootWeight_ne_zero {h : L} (hh : h ≠ 0) : rootWeight hh ≠ 0 := by
  intro hz
  have hm : h ∈ cartanLine h := LieSubalgebra.subset_lieSpan (Set.mem_singleton h)
  have := congrFun hz ⟨h, hm⟩
  simp [rootWeight] at this

private theorem lie_eq_rootWeight_smul_e {h e f : L} (t : IsSl2Triple h e f)
    (x : cartanLine h) : ⁅(x : L), e⁆ = rootWeight t.h_ne_zero x • e := by
  have hx : (x : L) ∈ Submodule.span ℂ {h} := by
    rw [← LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero (by simp)]
    exact x.property
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  have hxc : (x : L) = c • h := hc.symm
  rw [hxc, smul_lie, t.lie_h_e_smul ℂ]
  simp [rootWeight, hxc]
  module

private theorem e_mem_rootSpace {h e f : L} (t : IsSl2Triple h e f) :
    e ∈ LieAlgebra.rootSpace (cartanLine h) (rootWeight t.h_ne_zero) := by
  rw [LieModule.mem_genWeightSpace]
  intro x
  refine ⟨1, ?_⟩
  simp [LieModule.toEnd_apply_apply, lie_eq_rootWeight_smul_e t]

theorem isNilpotent_toEnd_e {h e f : L} (t : IsSl2Triple h e f) :
    IsNilpotent (LieModule.toEnd ℂ L M e) := by
  exact LieModule.isNilpotent_toEnd_of_mem_rootSpace M (cartanLine h)
    (rootWeight_ne_zero t.h_ne_zero) (e_mem_rootSpace t)

theorem isNilpotent_toEnd_f {h e f : L} (t : IsSl2Triple h e f) :
    IsNilpotent (LieModule.toEnd ℂ L M f) :=
  isNilpotent_toEnd_e (M := M) t.symm

omit [FiniteDimensional ℂ M] in
private theorem end_e_mul_f {h e f : L} (t : IsSl2Triple h e f) :
    LieModule.toEnd ℂ L M e * LieModule.toEnd ℂ L M f =
      LieModule.toEnd ℂ L M f * LieModule.toEnd ℂ L M e +
        LieModule.toEnd ℂ L M h := by
  have hm := (LieModule.toEnd ℂ L M).map_lie e f
  rw [t.lie_e_f] at hm
  simp only [LieRing.of_associative_ring_bracket] at hm
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp hm.symm

omit [FiniteDimensional ℂ M] in
private theorem end_e_mul_h {h e f : L} (t : IsSl2Triple h e f) :
    LieModule.toEnd ℂ L M e * LieModule.toEnd ℂ L M h =
      LieModule.toEnd ℂ L M h * LieModule.toEnd ℂ L M e -
        (2 : ℂ) • LieModule.toEnd ℂ L M e := by
  have hm := (LieModule.toEnd ℂ L M).map_lie h e
  rw [t.lie_h_e_smul ℂ] at hm
  simp only [LieRing.of_associative_ring_bracket, map_smul] at hm
  rw [eq_sub_iff_add_eq, add_comm]
  exact (sub_eq_iff_eq_add.mp hm.symm).symm

omit [FiniteDimensional ℂ M] in
private theorem end_neg_f_mul_h {h e f : L} (t : IsSl2Triple h e f) :
    (-LieModule.toEnd ℂ L M f) * LieModule.toEnd ℂ L M h =
      LieModule.toEnd ℂ L M h * (-LieModule.toEnd ℂ L M f) +
        (2 : ℂ) • (-LieModule.toEnd ℂ L M f) := by
  have hm := (LieModule.toEnd ℂ L M).map_lie h f
  rw [t.lie_lie_smul_f ℂ] at hm
  simp only [LieRing.of_associative_ring_bracket, map_neg, map_smul] at hm
  have hfh : LieModule.toEnd ℂ L M f * LieModule.toEnd ℂ L M h =
      LieModule.toEnd ℂ L M h * LieModule.toEnd ℂ L M f +
        (2 : ℂ) • LieModule.toEnd ℂ L M f := by
    calc
      LieModule.toEnd ℂ L M f * LieModule.toEnd ℂ L M h =
          LieModule.toEnd ℂ L M h * LieModule.toEnd ℂ L M f -
            (LieModule.toEnd ℂ L M h * LieModule.toEnd ℂ L M f -
              LieModule.toEnd ℂ L M f * LieModule.toEnd ℂ L M h) := by abel
      _ = LieModule.toEnd ℂ L M h * LieModule.toEnd ℂ L M f -
          (-((2 : ℂ) • LieModule.toEnd ℂ L M f)) := by
        rw [← hm]
      _ = _ := by module
  rw [neg_mul, mul_neg, smul_neg, hfh]
  module

omit [FiniteDimensional ℂ M] in
private theorem end_neg_f_mul_e {h e f : L} (t : IsSl2Triple h e f) :
    (-LieModule.toEnd ℂ L M f) * LieModule.toEnd ℂ L M e =
      LieModule.toEnd ℂ L M e * (-LieModule.toEnd ℂ L M f) +
        LieModule.toEnd ℂ L M h := by
  rw [neg_mul, mul_neg, end_e_mul_f t]
  module

/-- The standard Weyl operator attached to a rank-one `sl₂` triple. -/
noncomputable def weylEnd (e f : L) : Module.End ℂ M :=
  IsNilpotent.exp (LieModule.toEnd ℂ L M e) *
    IsNilpotent.exp (-LieModule.toEnd ℂ L M f) *
      IsNilpotent.exp (LieModule.toEnd ℂ L M e)

private theorem isUnit_weylEnd {h e f : L} (t : IsSl2Triple h e f) :
    IsUnit (weylEnd (M := M) e f) :=
  ((isNilpotent_toEnd_e (M := M) t).isUnit_exp.mul
    ((isNilpotent_toEnd_f (M := M) t).neg.isUnit_exp)).mul
      (isNilpotent_toEnd_e (M := M) t).isUnit_exp

/-- The Weyl operator is an invertible linear map on every finite-dimensional module. -/
noncomputable def weylEquiv {h e f : L} (t : IsSl2Triple h e f) : M ≃ₗ[ℂ] M :=
  LinearEquiv.ofBijective (weylEnd (M := M) e f)
    ((Module.End.isUnit_iff _).mp (isUnit_weylEnd (M := M) t))

theorem weylEnd_mul_h {h e f : L} (t : IsSl2Triple h e f) :
    weylEnd (M := M) e f * LieModule.toEnd ℂ L M h =
      (-LieModule.toEnd ℂ L M h) * weylEnd (M := M) e f := by
  let E := LieModule.toEnd ℂ L M e
  let F := LieModule.toEnd ℂ L M f
  let H := LieModule.toEnd ℂ L M h
  let A := -F
  have hE : IsNilpotent E := isNilpotent_toEnd_e (M := M) t
  have hF : IsNilpotent F := isNilpotent_toEnd_f (M := M) t
  have hA : IsNilpotent A := hF.neg
  have hEH : E * H = H * E + (-2 : ℂ) • E := by
    simpa only [E, H, sub_eq_add_neg, neg_smul] using end_e_mul_h (M := M) t
  have hAH : A * H = H * A + (2 : ℂ) • A := by
    simpa only [A, F, H] using end_neg_f_mul_h (M := M) t
  have hAE : A * E = E * A + H := by
    simpa only [A, E, F, H] using end_neg_f_mul_e (M := M) t
  have hexpEH : IsNilpotent.exp E * H =
      (H + (-2 : ℂ) • E) * IsNilpotent.exp E :=
    exp_mul_of_mul_eq_add_smul E H (-2) hE hEH
  have hexpEE : IsNilpotent.exp E * E = E * IsNilpotent.exp E := by
    simpa using exp_mul_of_mul_eq_add_smul E E 0 hE (by simp)
  have hexpAH : IsNilpotent.exp A * H =
      (H + (2 : ℂ) • A) * IsNilpotent.exp A :=
    exp_mul_of_mul_eq_add_smul A H 2 hA hAH
  have hexpAE : IsNilpotent.exp A * E =
      (E + H + A) * IsNilpotent.exp A :=
    exp_mul_of_two_step A E H hA hAE hAH
  have hmid : IsNilpotent.exp A * (H - (2 : ℂ) • E) =
      (-H - (2 : ℂ) • E) * IsNilpotent.exp A := by
    rw [mul_sub, mul_smul_comm, hexpAH, hexpAE]
    simp only [add_mul, sub_mul, neg_mul, smul_mul_assoc]
    dsimp only [A]
    module
  have hleft : IsNilpotent.exp E * (-H - (2 : ℂ) • E) =
      (-H) * IsNilpotent.exp E := by
    rw [mul_sub, mul_neg, mul_smul_comm, hexpEH, hexpEE]
    simp only [add_mul, neg_mul, smul_mul_assoc]
    module
  change (IsNilpotent.exp E * IsNilpotent.exp A * IsNilpotent.exp E) * H =
    (-H) * (IsNilpotent.exp E * IsNilpotent.exp A * IsNilpotent.exp E)
  calc
    (IsNilpotent.exp E * IsNilpotent.exp A * IsNilpotent.exp E) * H =
        IsNilpotent.exp E * IsNilpotent.exp A *
          ((H - (2 : ℂ) • E) * IsNilpotent.exp E) := by
      rw [mul_assoc, hexpEH]
      simp only [sub_eq_add_neg, neg_smul]
    _ = IsNilpotent.exp E *
        ((-H - (2 : ℂ) • E) * IsNilpotent.exp A) * IsNilpotent.exp E := by
      calc
        _ = IsNilpotent.exp E *
            (IsNilpotent.exp A * (H - (2 : ℂ) • E)) * IsNilpotent.exp E := by
          noncomm_ring
        _ = _ := by rw [hmid]
    _ = (IsNilpotent.exp E * (-H - (2 : ℂ) • E)) *
        IsNilpotent.exp A * IsNilpotent.exp E := by
      noncomm_ring
    _ = ((-H) * IsNilpotent.exp E) * IsNilpotent.exp A * IsNilpotent.exp E := by
      rw [hleft]
    _ = (-H) * (IsNilpotent.exp E * IsNilpotent.exp A * IsNilpotent.exp E) := by
      noncomm_ring

theorem weylEnd_mul_of_root_relations {h e f : L} (t : IsSl2Triple h e f)
    (x : L) (a : ℂ) (hxe : ⁅x, e⁆ = a • e) (hxf : ⁅x, f⁆ = (-a) • f) :
    weylEnd (M := M) e f * LieModule.toEnd ℂ L M x =
      (LieModule.toEnd ℂ L M x - a • LieModule.toEnd ℂ L M h) *
        weylEnd (M := M) e f := by
  let E := LieModule.toEnd ℂ L M e
  let F := LieModule.toEnd ℂ L M f
  let H := LieModule.toEnd ℂ L M h
  let X := LieModule.toEnd ℂ L M x
  let A := -F
  have hE : IsNilpotent E := isNilpotent_toEnd_e (M := M) t
  have hF : IsNilpotent F := isNilpotent_toEnd_f (M := M) t
  have hA : IsNilpotent A := hF.neg
  have hEX : E * X = X * E + (-a) • E := by
    have hm := (LieModule.toEnd ℂ L M).map_lie x e
    rw [hxe] at hm
    simp only [LieRing.of_associative_ring_bracket, map_smul] at hm
    calc
      E * X = X * E - a • E := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact (sub_eq_iff_eq_add.mp hm.symm).symm
      _ = X * E + (-a) • E := by rw [sub_eq_add_neg, neg_smul]
  have hFX : F * X = X * F + a • F := by
    have hm := (LieModule.toEnd ℂ L M).map_lie x f
    rw [hxf] at hm
    simp only [LieRing.of_associative_ring_bracket, map_smul] at hm
    calc
      F * X = X * F - (X * F - F * X) := by abel
      _ = X * F - ((-a) • F) := by rw [← hm]
      _ = X * F + a • F := by module
  have hAX : A * X = X * A + a • A := by
    dsimp only [A]
    rw [neg_mul, mul_neg, smul_neg, hFX]
    module
  have hEH : E * H = H * E + (-2 : ℂ) • E := by
    simpa only [E, H, sub_eq_add_neg, neg_smul] using end_e_mul_h (M := M) t
  have hAH : A * H = H * A + (2 : ℂ) • A := by
    simpa only [A, F, H] using end_neg_f_mul_h (M := M) t
  have hAE : A * E = E * A + H := by
    simpa only [A, E, F, H] using end_neg_f_mul_e (M := M) t
  have hexpEX : IsNilpotent.exp E * X =
      (X + (-a) • E) * IsNilpotent.exp E :=
    exp_mul_of_mul_eq_add_smul E X (-a) hE hEX
  have hexpEE : IsNilpotent.exp E * E = E * IsNilpotent.exp E := by
    simpa using exp_mul_of_mul_eq_add_smul E E 0 hE (by simp)
  have hexpEH : IsNilpotent.exp E * H =
      (H + (-2 : ℂ) • E) * IsNilpotent.exp E :=
    exp_mul_of_mul_eq_add_smul E H (-2) hE hEH
  have hexpAX : IsNilpotent.exp A * X =
      (X + a • A) * IsNilpotent.exp A :=
    exp_mul_of_mul_eq_add_smul A X a hA hAX
  have hexpAE : IsNilpotent.exp A * E =
      (E + H + A) * IsNilpotent.exp A :=
    exp_mul_of_two_step A E H hA hAE hAH
  have hmid : IsNilpotent.exp A * (X - a • E) =
      (X - a • E - a • H) * IsNilpotent.exp A := by
    rw [mul_sub, mul_smul_comm, hexpAX, hexpAE]
    simp only [add_mul, sub_mul, smul_mul_assoc]
    dsimp only [A]
    module
  have hleft : IsNilpotent.exp E * (X - a • E - a • H) =
      (X - a • H) * IsNilpotent.exp E := by
    rw [mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, hexpEX, hexpEE, hexpEH]
    simp only [add_mul, sub_mul, smul_mul_assoc]
    module
  change (IsNilpotent.exp E * IsNilpotent.exp A * IsNilpotent.exp E) * X =
    (X - a • H) * (IsNilpotent.exp E * IsNilpotent.exp A * IsNilpotent.exp E)
  calc
    (IsNilpotent.exp E * IsNilpotent.exp A * IsNilpotent.exp E) * X =
        IsNilpotent.exp E * IsNilpotent.exp A *
          ((X - a • E) * IsNilpotent.exp E) := by
      rw [mul_assoc, hexpEX]
      simp only [sub_eq_add_neg, neg_smul]
    _ = IsNilpotent.exp E *
        ((X - a • E - a • H) * IsNilpotent.exp A) * IsNilpotent.exp E := by
      calc
        _ = IsNilpotent.exp E * (IsNilpotent.exp A * (X - a • E)) *
            IsNilpotent.exp E := by noncomm_ring
        _ = _ := by rw [hmid]
    _ = (IsNilpotent.exp E * (X - a • E - a • H)) *
        IsNilpotent.exp A * IsNilpotent.exp E := by noncomm_ring
    _ = ((X - a • H) * IsNilpotent.exp E) *
        IsNilpotent.exp A * IsNilpotent.exp E := by rw [hleft]
    _ = (X - a • H) *
        (IsNilpotent.exp E * IsNilpotent.exp A * IsNilpotent.exp E) := by
      noncomm_ring

theorem mul_weylEnd_of_root_relations {h e f : L} (t : IsSl2Triple h e f)
    (x : L) (a : ℂ) (hxe : ⁅x, e⁆ = a • e) (hxf : ⁅x, f⁆ = (-a) • f) :
    LieModule.toEnd ℂ L M x * weylEnd (M := M) e f =
      weylEnd (M := M) e f *
        (LieModule.toEnd ℂ L M x - a • LieModule.toEnd ℂ L M h) := by
  let W := weylEnd (M := M) e f
  let H := LieModule.toEnd ℂ L M h
  let X := LieModule.toEnd ℂ L M x
  have hWX : W * X = (X - a • H) * W :=
    weylEnd_mul_of_root_relations (M := M) t x a hxe hxf
  have hWH : W * H = (-H) * W := weylEnd_mul_h (M := M) t
  have hHW : H * W = -(W * H) := by
    simpa only [neg_mul, neg_neg] using (congrArg Neg.neg hWH).symm
  calc
    X * W = (X - a • H) * W + a • (H * W) := by
      rw [sub_mul, smul_mul_assoc]
      module
    _ = W * X + a • (H * W) := by rw [← hWX]
    _ = W * X - a • (W * H) := by rw [hHW]; module
    _ = W * (X - a • H) := by rw [mul_sub, mul_smul_comm]

omit [FiniteDimensional ℂ M] in
private theorem pow_mul_of_mul_eq_mul (P Q W : Module.End ℂ M)
    (h : P * W = W * Q) (n : ℕ) : P ^ n * W = W * Q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, ih, ← mul_assoc, h, mul_assoc]

section WeightSpaces

variable (H₀ : LieSubalgebra ℂ L) [IsLieAbelian H₀]

/-- Reflection of a weight in the root `α`, normalized by the chosen coroot `h₀`. -/
def reflectWeight (α χ : Module.Dual ℂ H₀) (h₀ : H₀) : Module.Dual ℂ H₀ :=
  χ - (χ h₀) • α

omit [IsLieAbelian H₀] in
@[simp]
theorem reflectWeight_apply (α χ : Module.Dual ℂ H₀) (h₀ x : H₀) :
    reflectWeight H₀ α χ h₀ x = χ x - χ h₀ * α x := by
  simp [reflectWeight, smul_eq_mul]

theorem weylEnd_mem_genWeightSpace_reflect {e f : L} (h₀ : H₀)
    (t : IsSl2Triple (h₀ : L) e f) (α χ : Module.Dual ℂ H₀)
    (he : ∀ x : H₀, ⁅(x : L), e⁆ = α x • e)
    (hf : ∀ x : H₀, ⁅(x : L), f⁆ = (-α x) • f)
    {m : M} (hm : m ∈ LieModule.genWeightSpace M χ) :
    weylEnd (M := M) e f m ∈
      LieModule.genWeightSpace M (reflectWeight H₀ α χ h₀) := by
  rw [LieModule.mem_genWeightSpace] at hm ⊢
  intro x
  let y : H₀ := x - (α x) • h₀
  obtain ⟨k, hk⟩ := hm y
  let W := weylEnd (M := M) e f
  let P := LieModule.toEnd ℂ H₀ M x -
    reflectWeight H₀ α χ h₀ x • (1 : Module.End ℂ M)
  let Q := LieModule.toEnd ℂ H₀ M y - χ y • (1 : Module.End ℂ M)
  have hXW : LieModule.toEnd ℂ H₀ M x * W =
      W * (LieModule.toEnd ℂ H₀ M x -
        α x • LieModule.toEnd ℂ H₀ M h₀) := by
    simpa only [W, LieSubalgebra.toEnd_eq] using
      mul_weylEnd_of_root_relations (M := M) t (x : L) (α x) (he x) (hf x)
  have hyEnd : LieModule.toEnd ℂ H₀ M y =
      LieModule.toEnd ℂ H₀ M x - α x • LieModule.toEnd ℂ H₀ M h₀ := by
    simp [y]
  have hyWeight : χ y = reflectWeight H₀ α χ h₀ x := by
    simp [y, reflectWeight, smul_eq_mul]
    ring
  have hPQ : P * W = W * Q := by
    dsimp only [P, Q]
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hXW,
      ← hyEnd, hyWeight]
  refine ⟨k, ?_⟩
  change (P ^ k * W) m = 0
  rw [pow_mul_of_mul_eq_mul P Q W hPQ k, Module.End.mul_apply]
  change W ((Q ^ k) m) = 0
  change (Q ^ k) m = 0 at hk
  rw [hk, map_zero]

/-- The Weyl operator restricted to a generalized weight space. -/
noncomputable def weightReflectionMap {e f : L} (h₀ : H₀)
    (t : IsSl2Triple (h₀ : L) e f) (α χ : Module.Dual ℂ H₀)
    (he : ∀ x : H₀, ⁅(x : L), e⁆ = α x • e)
    (hf : ∀ x : H₀, ⁅(x : L), f⁆ = (-α x) • f) :
    LieModule.genWeightSpace M χ →ₗ[ℂ]
      LieModule.genWeightSpace M (reflectWeight H₀ α χ h₀) where
  toFun m := ⟨weylEnd (M := M) e f m,
    weylEnd_mem_genWeightSpace_reflect (M := M) H₀ h₀ t α χ he hf m.property⟩
  map_add' u v := by ext; simp
  map_smul' c u := by ext; simp

theorem weightReflectionMap_injective {e f : L} (h₀ : H₀)
    (t : IsSl2Triple (h₀ : L) e f) (α χ : Module.Dual ℂ H₀)
    (he : ∀ x : H₀, ⁅(x : L), e⁆ = α x • e)
    (hf : ∀ x : H₀, ⁅(x : L), f⁆ = (-α x) • f) :
    Function.Injective (weightReflectionMap (M := M) H₀ h₀ t α χ he hf) := by
  intro u v huv
  apply Subtype.ext
  apply ((Module.End.isUnit_iff _).mp (isUnit_weylEnd (M := M) t)).1
  exact congrArg Subtype.val huv

omit [IsLieAbelian H₀] in
theorem reflectWeight_symm (α χ : Module.Dual ℂ H₀) (h₀ : H₀) (ha : α h₀ = 2) :
    reflectWeight H₀ (-α) (reflectWeight H₀ α χ h₀) (-h₀) = χ := by
  ext x
  simp [reflectWeight, ha, smul_eq_mul]
  ring

theorem finrank_genWeightSpace_reflect {e f : L} (h₀ : H₀)
    (t : IsSl2Triple (h₀ : L) e f) (α χ : Module.Dual ℂ H₀)
    (he : ∀ x : H₀, ⁅(x : L), e⁆ = α x • e)
    (hf : ∀ x : H₀, ⁅(x : L), f⁆ = (-α x) • f) (ha : α h₀ = 2) :
    Module.finrank ℂ (LieModule.genWeightSpace M (reflectWeight H₀ α χ h₀)) =
      Module.finrank ℂ (LieModule.genWeightSpace M χ) := by
  have hforward : Module.finrank ℂ (LieModule.genWeightSpace M χ) ≤
      Module.finrank ℂ (LieModule.genWeightSpace M (reflectWeight H₀ α χ h₀)) :=
    LinearMap.finrank_le_finrank_of_injective
      (weightReflectionMap_injective (M := M) H₀ h₀ t α χ he hf)
  have he' : ∀ x : H₀, ⁅(x : L), f⁆ = (-α) x • f := by
    intro x
    simpa using hf x
  have hf' : ∀ x : H₀, ⁅(x : L), e⁆ = (-(-α) x) • e := by
    intro x
    simpa using he x
  have hbackward :
      Module.finrank ℂ (LieModule.genWeightSpace M (reflectWeight H₀ α χ h₀)) ≤
        Module.finrank ℂ (LieModule.genWeightSpace M
          (reflectWeight H₀ (-α) (reflectWeight H₀ α χ h₀) (-h₀))) :=
    LinearMap.finrank_le_finrank_of_injective
      (weightReflectionMap_injective (M := M) H₀ (-h₀) t.symm (-α)
        (reflectWeight H₀ α χ h₀) he' hf')
  rw [reflectWeight_symm H₀ α χ h₀ ha] at hbackward
  exact Nat.le_antisymm hbackward hforward

end WeightSpaces

section Basis

variable {I : Type*} [Fintype I] (b : LieAlgebra.Basis I ℂ L)

theorem finrank_genWeightSpace_simple_reflect (i : I) (χ : Module.Dual ℂ b.cartan) :
    Module.finrank ℂ
        (LieModule.genWeightSpace M (reflectWeight b.cartan (b.baseSupp i) χ (b.h' i))) =
      Module.finrank ℂ (LieModule.genWeightSpace M χ) := by
  apply finrank_genWeightSpace_reflect (M := M) b.cartan (b.h' i) (b.sl2 i)
    (b.baseSupp i) χ
  · intro x
    exact (b.baseSupp_apply_smul_e i x).symm
  · intro x
    simp [neg_smul]
  ·
    haveI : IsAddTorsionFree L := .of_isTorsionFree ℂ L
    rw [b.baseSupp_apply_h']
    exact_mod_cast b.A_diag_eq_two i

end Basis

end Sl2

end

end Submission.Sl2Weyl
