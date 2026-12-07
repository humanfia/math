import Submission.Lib.ModTwoSingularChains

-- Adapted from: here:o035

/-! # Relative singular chains with compact supports -/

namespace Submission.Lib.RelativeModTwoChains

open Set Filter Function Topology CategoryTheory
open Submission.Lib.ModTwoSingularChains Submission.Lib.ModTwoCech

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- Chains whose singular simplices have image in the specified set. -/
def carried (S : Set X) (n : ℕ) : Submodule F (Chains X n) :=
  Finsupp.supported F F {σ | ∀ t, σ t ∈ S}

/-- Boundaries in the relative complex of the pair (X, X minus K), lifted to X. -/
def relBoundaries (K : Set X) (n : ℕ) : Submodule F (Chains X n) :=
  (bd X n).range ⊔ carried Kᶜ n

theorem mem_relBoundaries {K : Set X} {n : ℕ} {z : Chains X n} :
    z ∈ relBoundaries K n ↔ ∃ c : Chains X (n+1), z - bd X n c ∈ carried Kᶜ n := by
  rw [relBoundaries, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, d, hd, rfl⟩
    exact ⟨c, by simpa using hd⟩
  · rintro ⟨c, hc⟩
    exact ⟨_, ⟨c,rfl⟩, _, hc, by abel⟩

theorem mem_carried {S : Set X} {n : ℕ} {c : Chains X n} :
    c ∈ carried S n ↔ ∀ σ ∈ c.support, ∀ t, σ t ∈ S := Iff.rfl

theorem carried_mono {S T : Set X} (hST : S ⊆ T) (n : ℕ) : carried S n ≤ carried T n :=
  fun _ hc _ hσ t => hST (hc hσ t)

theorem carried_inter (S T : Set X) (n : ℕ) :
    carried (S ∩ T) n = carried S n ⊓ carried T n := by
  ext c
  exact ⟨fun h => ⟨carried_mono inter_subset_left n h, carried_mono inter_subset_right n h⟩,
    fun h σ hσ t => ⟨h.1 hσ t, h.2 hσ t⟩⟩

theorem relBoundaries_anti {K L : Set X} (h : K ⊆ L) (n : ℕ) :
    relBoundaries L n ≤ relBoundaries K n := sup_le_sup_left (carried_mono (compl_subset_compl.mpr h) n) _

theorem bd_bd (n : ℕ) (c : Chains X (n+2)) : bd X n (bd X (n+1) c) = 0 := by
  apply (chainEquiv X n).injective
  rw [chainEquiv_bd, chainEquiv_bd, map_zero]
  exact congrArg (fun f : (singularComplex X).X (n+2) ⟶ (singularComplex X).X n => f (chainEquiv X (n+2) c)) ((singularComplex X).d_comp_d (n+2) (n+1) n)

def subtypeMap (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩

theorem induced_subtype_injective (S : Set X) (n : ℕ) : Injective (inducedChain (subtypeMap S) n) := by
  apply Finsupp.mapDomain_injective
  intro σ τ h
  ext t
  exact congrArg (fun p : SingularSimplex X n => p t) h

theorem range_induced_subtype (S : Set X) (n : ℕ) :
    (inducedChain (subtypeMap S) n).range = carried S n := by
  classical
  rw [carried, Finsupp.supported_eq_span_single]
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    rw [← Finsupp.supported_eq_span_single]
    intro σ hσ
    obtain ⟨τ, _, he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
    rw [← he]
    exact fun t => (τ t).2
  · apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    let τ : SingularSimplex S n := ⟨fun t => ⟨σ t, hσ t⟩, σ.continuous.subtype_mk _⟩
    exact ⟨simplexChain S n τ, (inducedChain_simplex ..).trans rfl⟩

theorem bd_carried {S : Set X} {n : ℕ} {c : Chains X (n+1)} (hc : c ∈ carried S (n+1)) :
    bd X n c ∈ carried S n := by
  rw [← range_induced_subtype] at hc ⊢
  obtain ⟨b, rfl⟩ := hc
  exact ⟨_, inducedChain_boundary _ _ _⟩

theorem range_of_relBoundary (c : Cycles X) {K : Set X}
    (hc : c.val ∈ relBoundaries K 2) : cycleClass X c ∈ (inclusion Kᶜ).range := by
  obtain ⟨b, hb⟩ := mem_relBoundaries.mp hc
  rw [← range_induced_subtype] at hb
  obtain ⟨d, hd⟩ := hb
  have hz : bd (Kᶜ : Set X) 1 d = 0 := by
    apply induced_subtype_injective Kᶜ 1
    rw [inducedChain_boundary, hd, map_sub, bd_bd, sub_zero, map_zero]
    exact c.2
  let u : Cycles (Kᶜ : Set X) := ⟨d, hz⟩
  refine ⟨cycleClass (Kᶜ : Set X) u, ?_⟩
  change (homologyFunctor.map (TopCat.ofHom (subtypeMap Kᶜ))) _ = _
  rw [cycleClass_map, ← sub_eq_zero, ← map_sub, cycleClass_zero]
  exact ⟨-b, by change bd X 2 (-b) = inducedChain _ 2 d - c.val; rw [hd, map_neg]; abel⟩

end

end Submission.Lib.RelativeModTwoChains
