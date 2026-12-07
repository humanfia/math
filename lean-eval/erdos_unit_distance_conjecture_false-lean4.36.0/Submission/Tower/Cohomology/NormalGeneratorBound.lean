/-
Adapted from `logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/Cohomology/BrumerKoch.lean`.

This pinned-Mathlib port uses the concrete description of the invariant
continuous `H¹` term directly.  It therefore does not depend on the obsolete
pre-4.33 continuous-cohomology functor API used by the source file.
-/

import Submission.Tower.ProPGroupsExtras
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Instances.ZMod

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace Submission.Tower
namespace NormalGeneratorBound

variable (p : ℕ) [Fact p.Prime]
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A continuous homomorphism `N → 𝔽_p` fixed by conjugation by `G`. -/
structure GInvariantHom (N : Subgroup G) [N.Normal] where
  hom : ↥N →* Multiplicative (ZMod p)
  continuous : Continuous hom
  ginv : ∀ (g : G) (x : ↥N),
    hom ⟨g * (x : G) * g⁻¹, ‹N.Normal›.conj_mem (x : G) x.2 g⟩ = hom x

namespace GInvariantHom

variable {p G}

theorem vanish_conj
    {N : Subgroup G} [N.Normal] (chi : GInvariantHom p G N)
    (g : G) (x : ↥N) (hx : chi.hom x = 1) :
    chi.hom ⟨g * (x : G) * g⁻¹, ‹N.Normal›.conj_mem (x : G) x.2 g⟩ = 1 := by
  rw [chi.ginv g x, hx]

end GInvariantHom

theorem evaluation_vanishes_everywhere
    {k : ℕ} (g : Fin k → G)
    (N : Subgroup G) [N.Normal]
    (hN : N = (Subgroup.normalClosure (Set.range g)).topologicalClosure)
    (chi : GInvariantHom p G N)
    (hchi : ∀ i : Fin k,
      ∃ (hmem : (g i : G) ∈ N), chi.hom ⟨g i, hmem⟩ = 1) :
    ∀ x : ↥N, chi.hom x = 1 := by
  set K : Subgroup ↥N := chi.hom.ker with hK
  set K' : Subgroup G := K.map N.subtype with hK'
  have hK'_iff : ∀ x : G, x ∈ K' ↔
      ∃ (hmem : x ∈ N), chi.hom ⟨x, hmem⟩ = 1 := by
    intro x
    simp only [hK', hK, Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hmem, hchi'⟩
      exact ⟨⟨x, hmem⟩, hchi', rfl⟩
  have hK'_normal : K'.Normal := by
    refine ⟨fun n hn h ↦ ?_⟩
    rcases (hK'_iff n).mp hn with ⟨hn_mem, hchin⟩
    refine (hK'_iff _).mpr ⟨‹N.Normal›.conj_mem n hn_mem h, ?_⟩
    exact chi.vanish_conj h ⟨n, hn_mem⟩ hchin
  have hgen : Set.range g ⊆ (K' : Set G) := by
    rintro _ ⟨i, rfl⟩
    rcases hchi i with ⟨hmem, hchi'⟩
    exact (hK'_iff (g i)).mpr ⟨hmem, hchi'⟩
  have hnormal : Subgroup.normalClosure (Set.range g) ≤ K' :=
    Subgroup.normalClosure_le_normal hgen
  have hNclosed : IsClosed (N : Set G) := by
    rw [hN]
    exact Subgroup.isClosed_topologicalClosure _
  have hKclosed : IsClosed (K : Set ↥N) := by
    have hpreimage : (K : Set ↥N) = chi.hom ⁻¹' {1} := rfl
    rw [hpreimage]
    exact isClosed_singleton.preimage chi.continuous
  have hK'closed : IsClosed (K' : Set G) := by
    have himage : (K' : Set G) = ((↑) : ↥N → G) '' (K : Set ↥N) := by
      simp [hK', Subgroup.coe_map]
    rw [himage]
    exact hNclosed.isClosedMap_subtype_val _ hKclosed
  have hclosure :
      (Subgroup.normalClosure (Set.range g)).topologicalClosure ≤ K' :=
    Subgroup.topologicalClosure_minimal _ hnormal hK'closed
  have hNK : N ≤ K' := by
    rw [hN]
    exact hclosure
  intro x
  rcases (hK'_iff (x : G)).mp (hNK x.2) with ⟨_, hx⟩
  exact hx

/-- The concrete invariant continuous `H¹` term for trivial coefficients. -/
noncomputable def invariantContinuousHom (N : Subgroup G) [N.Normal] :
    Submodule (ZMod p) (↥N → ZMod p) where
  carrier :=
    { f |
      (∀ x y : ↥N, f (x * y) = f x + f y) ∧
        f 1 = 0 ∧
        Continuous f ∧
        ∀ (h : G) (x : ↥N),
          f ⟨h * (x : G) * h⁻¹, ‹N.Normal›.conj_mem (x : G) x.2 h⟩ = f x }
  zero_mem' := ⟨by intros; simp, rfl, continuous_const, by intros; simp⟩
  add_mem' := by
    rintro f g ⟨hf_mul, hf_one, hf_cont, hf_inv⟩
      ⟨hg_mul, hg_one, hg_cont, hg_inv⟩
    refine ⟨?_, ?_, hf_cont.add hg_cont, ?_⟩
    · intro x y
      simp [hf_mul, hg_mul, Pi.add_apply]
      ring
    · simp [hf_one, hg_one, Pi.add_apply]
    · intro h x
      simp [Pi.add_apply, hf_inv h x, hg_inv h x]
  smul_mem' := by
    rintro c f ⟨hf_mul, hf_one, hf_cont, hf_inv⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      simp [Pi.smul_apply, hf_mul, mul_add]
    · simp [Pi.smul_apply, hf_one]
    · change Continuous (fun x ↦ c • f x)
      exact hf_cont.const_smul c
    · intro h x
      simp [Pi.smul_apply, hf_inv h x]

noncomputable def invariantContinuousHomRank (N : Subgroup G) [N.Normal] : ℕ :=
  Module.finrank (ZMod p) (invariantContinuousHom p G N)

def InvariantContinuousHomFinite (N : Subgroup G) [N.Normal] : Prop :=
  FiniteDimensional (ZMod p) (invariantContinuousHom p G N)

private theorem generator_mem
    {k : ℕ} (g : Fin k → G)
    (N : Subgroup G)
    (hN : N = (Subgroup.normalClosure (Set.range g)).topologicalClosure) :
    ∀ i : Fin k, (g i : G) ∈ N := by
  intro i
  rw [hN]
  exact Subgroup.le_topologicalClosure _
    (Subgroup.subset_normalClosure ⟨i, rfl⟩)

noncomputable def evaluation
    {k : ℕ} (g : Fin k → G)
    (N : Subgroup G) [N.Normal]
    (hN : N = (Subgroup.normalClosure (Set.range g)).topologicalClosure) :
    invariantContinuousHom p G N →ₗ[ZMod p] (Fin k → ZMod p) where
  toFun f i := (f : ↥N → ZMod p) ⟨g i, generator_mem G g N hN i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem evaluation_apply
    {k : ℕ} (g : Fin k → G)
    (N : Subgroup G) [N.Normal]
    (hN : N = (Subgroup.normalClosure (Set.range g)).topologicalClosure)
    (f : invariantContinuousHom p G N) (i : Fin k) :
    evaluation p G g N hN f i =
      (f : ↥N → ZMod p) ⟨g i, generator_mem G g N hN i⟩ := rfl

theorem evaluation_injective
    {k : ℕ} (g : Fin k → G)
    (N : Subgroup G) [N.Normal]
    (hN : N = (Subgroup.normalClosure (Set.range g)).topologicalClosure) :
    Function.Injective (evaluation p G g N hN) := by
  intro f f' hff'
  obtain ⟨f, hf_mul, hf_one, hf_cont, hf_inv⟩ := f
  obtain ⟨f', hf'_mul, hf'_one, hf'_cont, hf'_inv⟩ := f'
  set d : ↥N → ZMod p := f - f' with hd
  have hd_mul : ∀ x y : ↥N, d (x * y) = d x + d y := by
    intro x y
    simp [hd, hf_mul, hf'_mul]
    ring
  have hd_one : d 1 = 0 := by simp [hd, hf_one, hf'_one]
  have hd_cont : Continuous d := hf_cont.sub hf'_cont
  have hd_inv : ∀ (h : G) (x : ↥N),
      d ⟨h * (x : G) * h⁻¹, ‹N.Normal›.conj_mem (x : G) x.2 h⟩ = d x := by
    intro h x
    simp [hd, hf_inv h x, hf'_inv h x]
  let dhom : ↥N →* Multiplicative (ZMod p) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (d x)
      map_one' := by simp [hd_one]
      map_mul' := by intro x y; simp [hd_mul] }
  let chi : GInvariantHom p G N :=
    { hom := dhom
      continuous := by
        change Continuous (fun x ↦ Multiplicative.ofAdd (d x))
        exact hd_cont
      ginv := by
        intro h x
        exact congrArg Multiplicative.ofAdd (hd_inv h x) }
  have hchi : ∀ i : Fin k,
      ∃ (hmem : (g i : G) ∈ N), chi.hom ⟨g i, hmem⟩ = 1 := by
    intro i
    refine ⟨generator_mem G g N hN i, ?_⟩
    change Multiplicative.ofAdd (d ⟨g i, generator_mem G g N hN i⟩) =
      Multiplicative.ofAdd 0
    apply congrArg
    have hi := congrFun hff' i
    change d ⟨g i, generator_mem G g N hN i⟩ = 0
    simpa only [evaluation_apply, hd, Pi.sub_apply, sub_eq_zero] using hi
  have hd_zero : ∀ x : ↥N, d x = 0 := by
    intro x
    have hx := evaluation_vanishes_everywhere p G g N hN chi hchi x
    change d x = 0 at hx
    exact hx
  apply Subtype.ext
  funext x
  have hx : (f - f') x = 0 := by simpa [hd] using hd_zero x
  simpa [Pi.sub_apply, sub_eq_zero] using hx

theorem finite_and_rank_le_normal_generators
    {k : ℕ} (g : Fin k → G)
    (N : Subgroup G) [N.Normal]
    (hN : N = (Subgroup.normalClosure (Set.range g)).topologicalClosure) :
    InvariantContinuousHomFinite p G N ∧
      invariantContinuousHomRank p G N ≤ k := by
  let eval := evaluation p G g N hN
  have heval : Function.Injective eval := evaluation_injective p G g N hN
  letI : FiniteDimensional (ZMod p) (invariantContinuousHom p G N) :=
    FiniteDimensional.of_injective eval heval
  constructor
  · unfold InvariantContinuousHomFinite
    infer_instance
  · change Module.finrank (ZMod p) (invariantContinuousHom p G N) ≤ k
    have hrank := LinearMap.finrank_le_finrank_of_injective heval
    simpa [Module.finrank_fin_fun] using hrank

end NormalGeneratorBound
end Submission.Tower
