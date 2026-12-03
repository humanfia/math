-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.AcyclicExtensionClass
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Tactic.Linarith

/-!
# Bounded below acyclic complexes in an extension class

Cycles of an exact bounded below complex stay in a class closed under
short exact quotients. Preserving the resulting cycle sequences suffices
to preserve exactness of the whole complex.
-/

namespace Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- A consecutive cycle sequence for a general complex shape. -/
def complexCycleSequence {ι : Type*} {c : ComplexShape ι}
    (L : HomologicalComplex C c) (i j : ι) : ShortComplex C :=
  ShortComplex.mk (L.iCycles i) (L.toCycles i j) (by
    rw [← cancel_mono (L.iCycles j), Category.assoc,
      HomologicalComplex.toCycles_i, HomologicalComplex.iCycles_d, zero_comp])

/-- Exactness at the following degree makes a cycle sequence short exact. -/
theorem complexCycleSequence_shortExact {ι : Type*} {c : ComplexShape ι}
    (L : HomologicalComplex C c) (i j k : ι)
    (hi : c.next i = j) (hj : c.prev j = i) (hk : c.next j = k)
    (hex : L.ExactAt j) : (complexCycleSequence L i j).ShortExact := by
  have hsc : (L.sc' i j k).Exact :=
    (HomologicalComplex.exactAt_iff' L i j k hj hk).mp hex
  let e := L.cyclesIsoSc' i j k hj hk
  have he : L.toCycles i j = (L.sc' i j k).toCycles ≫ e.inv := by
    rw [← L.toCycles_cyclesIsoSc'_hom i j k hj hk]
    change L.toCycles i j = (L.toCycles i j ≫ e.hom) ≫ e.inv
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have : Epi (L.sc' i j k).toCycles := hsc.epi_toCycles
  have : Epi (L.toCycles i j) := by rw [he]; infer_instance
  let A := ShortComplex.mk (L.iCycles i) (L.d i j) (L.iCycles_d i j)
  let φ : complexCycleSequence L i j ⟶ A :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := L.iCycles j
      comm₁₂ := by simp [complexCycleSequence, A]
      comm₂₃ := by simp [complexCycleSequence, A] }
  have hA : A.Exact := ShortComplex.exact_of_f_is_kernel A (L.cyclesIsKernel i j hi)
  exact
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hA
      mono_f := by dsimp [complexCycleSequence]; infer_instance
      epi_g := by dsimp [complexCycleSequence]; infer_instance }

/-- Preservation of two consecutive cycle sequences preserves exactness
at their common degree. -/
theorem mapped_complex_exactAt_of_cycleSequences
    (F : C ⥤ D) [F.Additive] {ι : Type*} {c : ComplexShape ι}
    (L : HomologicalComplex C c) (i j k : ι)
    (hj : c.prev j = i) (hk : c.next j = k)
    (h₁ : ((complexCycleSequence L i j).map F).ShortExact)
    (h₂ : ((complexCycleSequence L j k).map F).ShortExact)
    (hmono : Mono (F.map (L.iCycles k))) :
    ((F.mapHomologicalComplex c).obj L).ExactAt j := by
  have : Epi (F.map (L.toCycles i j)) := h₁.epi_g
  let S := ShortComplex.mk (F.map (L.d i j)) (F.map (L.toCycles j k)) (by
    have hz : L.d i j ≫ L.toCycles j k = 0 := by
      rw [← cancel_mono (L.iCycles k), Category.assoc,
        HomologicalComplex.toCycles_i, HomologicalComplex.d_comp_d, zero_comp]
    simpa only [Functor.map_comp, Functor.map_zero] using congrArg F.map hz)
  let φ : S ⟶ (complexCycleSequence L j k).map F :=
    { τ₁ := F.map (L.toCycles i j)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [S, complexCycleSequence, ← F.map_comp]
      comm₂₃ := by simp [S, complexCycleSequence] }
  have hS : S.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h₂.exact
  let T := (L.sc' i j k).map F
  let ψ : S ⟶ T :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := F.map (L.iCycles k)
      comm₁₂ := by simp [S, T]
      comm₂₃ := by simp [S, T, ← F.map_comp] }
  apply (HomologicalComplex.exactAt_iff' _ i j k hj hk).mpr
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mp hS

/-- Every cycle of an acyclic bounded below complex lies in an
isomorphism-stable class closed under short exact quotients. -/
theorem bounded_acyclic_cycles_property (P : C → Prop)
    (hzero : ∀ A : C, IsZero A → P A)
    (hquot : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (L : CochainComplex C ℤ) (b : ℤ) [L.IsStrictlyGE b]
    (hex : L.Acyclic) (hL : ∀ n : ℤ, P (L.X n)) : ∀ n : ℤ, P (L.cycles n) := by
  have hbelow (n : ℤ) (hn : n < b) : P (L.cycles n) :=
    hzero _ (IsZero.of_mono (L.iCycles n) (L.isZero_of_isStrictlyGE b n hn))
  have hstep (n : ℤ) (hn : P (L.cycles n)) : P (L.cycles (n + 1)) :=
    hquot (complexCycleSequence L n (n + 1))
      (complexCycleSequence_shortExact L n (n + 1) (n + 2) (by simp) (by simp)
        (by simp [add_assoc]) (hex (n + 1))) hn (hL n)
  have hnat : ∀ n : ℕ, P (L.cycles (b - 1 + n)) := by
    intro n
    induction n with
    | zero => simpa using hbelow (b - 1) (by omega)
    | succ n ih => simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using hstep _ ih
  intro n
  by_cases hn : n < b
  · exact hbelow n hn
  · have hnb : 0 ≤ n - (b - 1) := by omega
    have heq : b - 1 + (n - (b - 1)).toNat = n := by omega
    simpa only [heq] using hnat (n - (b - 1)).toNat

/-- An additive functor preserving short exact sequences from an
extension class preserves acyclicity of its bounded below complexes. -/
theorem map_bounded_acyclic_of_extensionClass (F : C ⥤ D) [F.Additive]
    (P : C → Prop) (hzero : ∀ A : C, IsZero A → P A)
    (hquot : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (hmap : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → (S.map F).ShortExact)
    (L : CochainComplex C ℤ) (b : ℤ) [L.IsStrictlyGE b]
    (hex : L.Acyclic) (hL : ∀ n : ℤ, P (L.X n)) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).Acyclic := by
  have hcycles := bounded_acyclic_cycles_property P hzero hquot L b hex hL
  have hseq (n : ℤ) : ((complexCycleSequence L n (n + 1)).map F).ShortExact :=
    hmap _ (complexCycleSequence_shortExact L n (n + 1) (n + 2) (by simp) (by simp)
      (by simp [add_assoc]) (hex (n + 1))) (hcycles n)
  intro n
  apply mapped_complex_exactAt_of_cycleSequences F L (n - 1) n (n + 1)
    (by simp) (by simp)
  · simpa only [sub_add_cancel] using hseq (n - 1)
  · exact hseq n
  · exact (hseq (n + 1)).mono_f

end

end Submission.Lib.HS304SheafCharacters
