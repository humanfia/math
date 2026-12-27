/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.D_lattice_geom

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

theorem card_translate_inter_rect_2d
    (L : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (x₀ : Fin 2 → ℝ) (a₁ a₂ Y₁ Y₂ : ℝ) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) :
    Nat.card
        ↥(((fun v : Fin 2 → ℝ => x₀ + v) '' (L : Set (Fin 2 → ℝ))) ∩
          { x : Fin 2 → ℝ | x 0 ∈ Set.Icc a₁ (a₁ + Y₁) ∧ x 1 ∈ Set.Icc a₂ (a₂ + Y₂) } :
          Set (Fin 2 → ℝ)) ≤
      Nat.card
        ↥((L : Set (Fin 2 → ℝ)) ∩
          { x : Fin 2 → ℝ | x 0 ∈ Set.Icc (-Y₁) Y₁ ∧ x 1 ∈ Set.Icc (-Y₂) Y₂ } :
          Set (Fin 2 → ℝ)) := by
  let S : Set (Fin 2 → ℝ) :=
    ((fun v : Fin 2 → ℝ => x₀ + v) '' (L : Set (Fin 2 → ℝ))) ∩
      { x : Fin 2 → ℝ | x 0 ∈ Set.Icc a₁ (a₁ + Y₁) ∧ x 1 ∈ Set.Icc a₂ (a₂ + Y₂) }
  let R : Set (Fin 2 → ℝ) :=
    { x : Fin 2 → ℝ | x 0 ∈ Set.Icc (-Y₁) Y₁ ∧ x 1 ∈ Set.Icc (-Y₂) Y₂ }
  let T : Set (Fin 2 → ℝ) := (L : Set (Fin 2 → ℝ)) ∩ R
  change Nat.card ↥S ≤ Nat.card ↥T
  have hL_sep : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ L, dist v 0 < ε → v = 0 := by
    have h0 : IsOpen ({(0 : L)} : Set L) := isOpen_discrete _
    rw [isOpen_induced_iff] at h0
    obtain ⟨U, hU_open, hU_eq⟩ := h0
    have h0U : (0 : Fin 2 → ℝ) ∈ U := by
      have hmem : (0 : L) ∈ Subtype.val ⁻¹' U := by
        rw [hU_eq]
        exact Set.mem_singleton (0 : L)
      exact hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
    refine ⟨ε, hε, fun v hv hdist => ?_⟩
    have hmem : (⟨v, hv⟩ : L) ∈ Subtype.val ⁻¹' U := hball (Metric.mem_ball.mpr hdist)
    rw [hU_eq, Set.mem_singleton_iff] at hmem
    exact congrArg Subtype.val hmem
  have hR_eq :
      R = Set.pi Set.univ (fun i : Fin 2 => if i = 0 then Set.Icc (-Y₁) Y₁ else Set.Icc (-Y₂) Y₂) := by
    ext x
    simp [R, Fin.forall_fin_two]
  have hR_compact : IsCompact R := by
    rw [hR_eq]
    refine isCompact_univ_pi fun i => ?_
    split_ifs <;> exact isCompact_Icc
  have hT_fin : Finite ↥T := by
    obtain ⟨ε, hε, hsep⟩ := hL_sep
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.mp hR_compact.totallyBounded (ε / 2) (half_pos hε)
    have hcov : ∀ x : ↥T, ∃ c : ↥t, dist x.1 c.1 < ε / 2 := by
      intro x
      have hx : x.1 ∈ ⋃ c ∈ t, Metric.ball c (ε / 2) := ht_cov x.2.2
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨c, hc, hdist⟩ := hx
      exact ⟨⟨c, hc⟩, Metric.mem_ball.mp hdist⟩
    choose g hg using hcov
    have hg_inj : Function.Injective g := by
      intro x y hxy
      have hdist : dist (x.1 - y.1) 0 < ε := by
        have h1 : dist (x.1 - y.1) 0 = dist x.1 y.1 := by
          simp [dist_eq_norm]
        have h2 : dist x.1 y.1 ≤ dist x.1 (g x).1 + dist (g x).1 y.1 := dist_triangle _ _ _
        have h3 : dist x.1 (g x).1 < ε / 2 := hg x
        have h4 : dist (g x).1 y.1 < ε / 2 := by
          rw [dist_comm, hxy]
          exact hg y
        linarith
      have hsub_mem : x.1 - y.1 ∈ L := L.sub_mem x.2.1 y.2.1
      have hsub_zero : x.1 - y.1 = 0 := hsep (x.1 - y.1) hsub_mem hdist
      exact Subtype.ext (sub_eq_zero.mp hsub_zero)
    have : Finite ↥t := ht_fin.to_subtype
    exact Finite.of_injective g hg_inj
  have hinj : ∃ f : ↥S → ↥T, Function.Injective f := by
    by_cases hS : S.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hS
      obtain ⟨⟨v₀, hv₀, hv₀_eq⟩, hp₀0, hp₀1⟩ := hp₀
      refine ⟨fun p => ⟨p.1 - p₀, ?_⟩, ?_⟩
      · obtain ⟨⟨v, hv, hv_eq⟩, hp0, hp1⟩ := p.2
        refine ⟨?_, ?_, ?_⟩
        · have hsub : p.1 - p₀ = v - v₀ := by
            funext i
            have h1 : p.1 i = x₀ i + v i := (congrFun hv_eq i).symm
            have h2 : p₀ i = x₀ i + v₀ i := (congrFun hv₀_eq i).symm
            simp only [Pi.sub_apply, h1, h2]
            ring
          rw [hsub]
          exact L.sub_mem hv hv₀
        · simp only [Pi.sub_apply, Set.mem_Icc] at hp0 hp₀0 ⊢
          constructor <;> linarith
        · simp only [Pi.sub_apply, Set.mem_Icc] at hp1 hp₀1 ⊢
          constructor <;> linarith
      · intro p q hpq
        have hval : p.1 - p₀ = q.1 - p₀ := congrArg Subtype.val hpq
        exact Subtype.ext (by have := congrArg (· + p₀) hval; simpa using this)
    · refine ⟨fun p => False.elim (hS ⟨p.1, p.2⟩), fun p => False.elim (hS ⟨p.1, p.2⟩)⟩
  obtain ⟨f, hf⟩ := hinj
  exact Nat.card_le_card_of_injective f hf

end Cl3SecondMoment
end
