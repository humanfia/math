import Mathlib
import Submission.Seed.HSPort.HilbertSmith.Padic

/-!
Adapted from: here:o028

# Finite character support on compact p-adic orbits

The compactness step in the character-coproduct construction of §6.1 of the
supplied paper. Locally constant functions are fixed by one common open
subgroup, and functions on the p-adic integers factor through a finite cyclic
quotient. These assertions concern actual locally constant functions and do
not assume a sheaf decomposition or a Witt-group construction.
-/

namespace Submission.Lib.HS304Characters

open Set Filter Topology

/-- A locally constant function on a compact p-adic space is fixed by a common
open subgroup of the acting p-adic group. -/
theorem exists_pow_forall_vadd_eq {p : ℕ} [Fact p.Prime]
    {X A : Type*} [TopologicalSpace X] [CompactSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]
    {f : X → A} (hf : IsLocallyConstant f) :
    ∃ k : ℕ, ∀ (a : PadicInt p) (x : X),
      f (((p : PadicInt p) ^ k * a) +ᵥ x) = f x := by
  have hpair : IsLocallyConstant
      (fun z : PadicInt p × X => (f (z.1 +ᵥ z.2), f z.2)) :=
    (hf.comp_continuous continuous_vadd).prodMk
      (hf.comp_continuous continuous_snd)
  have hopen : IsOpen {z : PadicInt p × X | f (z.1 +ᵥ z.2) = f z.2} :=
    hpair {z : A × A | z.1 = z.2}
  have hnear : ∀ᶠ a in 𝓝 (0 : PadicInt p), ∀ x : X, f (a +ᵥ x) = f x := by
    have h : ∀ᶠ a in 𝓝 (0 : PadicInt p),
        ∀ x ∈ (univ : Set X), f (a +ᵥ x) = f x :=
      isCompact_univ.eventually_forall_of_forall_eventually
        (fun x (_ : x ∈ (univ : Set X)) =>
          hopen.mem_nhds (show ((0 : PadicInt p), x) ∈
            {z : PadicInt p × X | f (z.1 +ᵥ z.2) = f z.2} by simp))
    simpa only [mem_univ, forall_const] using h
  exact Submission.Seed.HSPort.HilbertSmith.exists_pow_forall_of_eventually hnear

/-- Every locally constant function on the p-adic integers factors through
reduction modulo a single power of `p`. -/
theorem locallyConstant_factors_toZModPow {p : ℕ} [Fact p.Prime]
    {A : Type*} {f : PadicInt p → A} (hf : IsLocallyConstant f) :
    ∃ (k : ℕ) (g : ZMod (p ^ k) → A), f = g ∘ PadicInt.toZModPow k := by
  obtain ⟨k, hk⟩ := exists_pow_forall_vadd_eq (p := p) hf
  refine ⟨k, fun z => f (z.val : PadicInt p), funext fun x => ?_⟩
  have hmem : x - ((PadicInt.toZModPow k x).val : PadicInt p) ∈
      (Ideal.span {(p : PadicInt p) ^ k} : Ideal (PadicInt p)) := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_self]
  obtain ⟨a, ha⟩ :=
    (Submission.Seed.HSPort.HilbertSmith.mem_span_pow_iff k _).mp hmem
  simpa only [Function.comp_apply, vadd_eq_add, ha, sub_add_cancel] using
    hk a ((PadicInt.toZModPow k x).val : PadicInt p)

/-- An open subgroup fixing `f` makes its translates depend only on the
finite cyclic quotient, even when the whole action does not factor through it. -/
theorem vadd_eq_of_toZModPow_eq {p : ℕ} [Fact p.Prime]
    {X A : Type*} [AddAction (PadicInt p) X] (f : X → A) (k : ℕ)
    (hk : ∀ (a : PadicInt p) (x : X),
      f (((p : PadicInt p) ^ k * a) +ᵥ x) = f x)
    {a b : PadicInt p} (hab : PadicInt.toZModPow k a = PadicInt.toZModPow k b)
    (x : X) : f (a +ᵥ x) = f (b +ᵥ x) := by
  have hmem : a - b ∈ (Ideal.span {(p : PadicInt p) ^ k} : Ideal (PadicInt p)) := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hab, sub_self]
  obtain ⟨c, hc⟩ :=
    (Submission.Seed.HSPort.HilbertSmith.mem_span_pow_iff k _).mp hmem
  simpa only [hc, vadd_vadd, sub_add_cancel] using hk c (b +ᵥ x)

/-- Translation of a finite cyclic function multiplies each Fourier
coefficient by the corresponding character. -/
theorem dft_add_translate {m : ℕ} [NeZero m] (f : ZMod m → ℂ)
    (a i : ZMod m) :
    ZMod.dft (fun j => f (j + a)) i = ZMod.stdAddChar (i * a) * ZMod.dft f i := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun j => ?_
  change ZMod.stdAddChar (-(j * i)) * f (j + a) =
    ZMod.stdAddChar (i * a) * (ZMod.stdAddChar (-((j + a) * i)) * f (j + a))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- The finite-order character of the p-adic integers indexed by `i`. -/
noncomputable def padicCharacter {p : ℕ} [Fact p.Prime] (k : ℕ)
    (i : ZMod (p ^ k)) : AddChar (PadicInt p) ℂ where
  toFun a := ZMod.stdAddChar (i * PadicInt.toZModPow k a)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [map_add, mul_add, AddChar.map_add_eq_mul]

/-- The Fourier component of a function whose translates factor through the
specified cyclic quotient. -/
noncomputable def cyclicCoefficient {p : ℕ} [Fact p.Prime]
    {X : Type*} [AddAction (PadicInt p) X] (k : ℕ) (f : X → ℂ)
    (i : ZMod (p ^ k)) (x : X) : ℂ :=
  (p ^ k : ℂ)⁻¹ * ZMod.dft
    (fun j : ZMod (p ^ k) => f ((j.val : PadicInt p) +ᵥ x)) i

/-- Every finite cyclic family of Fourier components sums to the original
function. The zeroth translate recovers the original value. -/
theorem sum_cyclicCoefficient {p : ℕ} [Fact p.Prime]
    {X : Type*} [AddAction (PadicInt p) X] (k : ℕ) (f : X → ℂ) (x : X) :
    (∑ i : ZMod (p ^ k), cyclicCoefficient k f i x) = f x := by
  have h := congrFun (ZMod.dft.symm_apply_apply
    (fun j : ZMod (p ^ k) => f ((j.val : PadicInt p) +ᵥ x))) 0
  simpa only [ZMod.invDFT_apply, mul_zero, AddChar.map_zero_eq_one, one_smul,
    smul_eq_mul, one_mul, Finset.mul_sum, ZMod.val_zero, Nat.cast_zero, zero_vadd,
    cyclicCoefficient, Nat.cast_pow] using h

/-- Fourier components transform by their characters under every p-adic
translate, provided the chosen subgroup fixes the original function. -/
theorem cyclicCoefficient_vadd {p : ℕ} [Fact p.Prime]
    {X : Type*} [AddAction (PadicInt p) X] (k : ℕ) (f : X → ℂ)
    (hk : ∀ (a : PadicInt p) (x : X),
      f (((p : PadicInt p) ^ k * a) +ᵥ x) = f x)
    (i : ZMod (p ^ k)) (a : PadicInt p) (x : X) :
    cyclicCoefficient k f i (a +ᵥ x) =
      padicCharacter k i a * cyclicCoefficient k f i x := by
  have htranslate :
      (fun j : ZMod (p ^ k) => f ((j.val : PadicInt p) +ᵥ (a +ᵥ x))) =
      (fun j : ZMod (p ^ k) =>
        f (((j + PadicInt.toZModPow k a).val : PadicInt p) +ᵥ x)) := by
    funext j
    rw [vadd_vadd]
    apply vadd_eq_of_toZModPow_eq f k hk
    simp
  unfold cyclicCoefficient
  rw [htranslate, dft_add_translate
    (fun j : ZMod (p ^ k) => f ((j.val : PadicInt p) +ᵥ x))
    (PadicInt.toZModPow k a) i]
  change _ = ZMod.stdAddChar (i * PadicInt.toZModPow k a) * _
  ring

/-- Forming a Fourier component preserves local constancy. -/
theorem isLocallyConstant_cyclicCoefficient {p : ℕ} [Fact p.Prime]
    {X : Type*} [TopologicalSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]
    (k : ℕ) {f : X → ℂ} (hf : IsLocallyConstant f) (i : ZMod (p ^ k)) :
    IsLocallyConstant (cyclicCoefficient k f i) := by
  let F : ZMod (p ^ k) → LocallyConstant X ℂ := fun j =>
    ⟨fun x => f ((j.val : PadicInt p) +ᵥ x),
      hf.comp_continuous (continuous_const.vadd continuous_id)⟩
  exact (LocallyConstant.unflip F).isLocallyConstant.comp
    (fun g => (p ^ k : ℂ)⁻¹ * ZMod.dft g i)

/-- Locally constant functions on a compact p-adic space are finite sums of
locally constant eigenfunctions for finite-order characters. -/
theorem exists_finite_character_decomposition {p : ℕ} [Fact p.Prime]
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]
    (f : LocallyConstant X ℂ) :
    ∃ (k : ℕ) (F : ZMod (p ^ k) → LocallyConstant X ℂ),
      (∀ x : X, (∑ i, F i x) = f x) ∧
      ∀ (i : ZMod (p ^ k)) (a : PadicInt p) (x : X),
        F i (a +ᵥ x) = padicCharacter k i a * F i x := by
  obtain ⟨k, hk⟩ := exists_pow_forall_vadd_eq (p := p) f.isLocallyConstant
  refine ⟨k, fun i => ⟨cyclicCoefficient k f i,
    isLocallyConstant_cyclicCoefficient k f.isLocallyConstant i⟩, ?_, ?_⟩
  · exact sum_cyclicCoefficient k f
  · exact fun i a x => cyclicCoefficient_vadd k f hk i a x

end Submission.Lib.HS304Characters
