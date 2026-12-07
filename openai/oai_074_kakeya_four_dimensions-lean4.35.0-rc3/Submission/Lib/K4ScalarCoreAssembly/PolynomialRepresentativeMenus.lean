/-
Adapted from: here:o062
Original proof: o062/x0212, 01e16678, Submission/Obl/k4_scalar_mesh_projection/PolynomialRepresentativeMenus.lean.
Finite representative menus replace arbitrary measurable-choice assumptions;
original long-row and whole-block conclusions keep the original finite prior mass.
-/

import Submission.Lib.K4ScalarCoreTools.Finalization.PolynomialBinLists

namespace Submission.Lib.K4ScalarCoreAssembly

open Submission.Lib.K4ScalarCoreTools.Finalization



open Set MeasureTheory

/-- The complete coefficient-bin count supplies actual polynomial
representatives, including an original witness row for each one. -/
theorem exists_original_polynomial_representative_menu_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K ε : ℝ), 1 ≤ K → 0 < ε →
      ∀ values : ℝ → Finset ℤ,
      (∀ t ∈ Icc (0 : ℝ) 1, ((values t).card : ℝ) ≤ K) →
      ∃ L : Finset (Polynomial ℝ),
        (L.card : ℝ) ≤ C*K^(3*(D+1)+(D+1)^2*D) ∧
        (∀ p ∈ L, p.natDegree ≤ D ∧
          ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Icc (0 : ℝ) 1 ∧
            ENNReal.ofReal K⁻¹ ≤ volume T ∧
            ∀ t ∈ T, ∃ z ∈ values t, |p.eval t-ε*(z : ℝ)| ≤ K*ε) ∧
        ∀ p : Polynomial ℝ, p.natDegree ≤ D →
          (∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Icc (0 : ℝ) 1 ∧
            ENNReal.ofReal K⁻¹ ≤ volume T ∧
            ∀ t ∈ T, ∃ z ∈ values t, |p.eval t-ε*(z : ℝ)| ≤ K*ε) →
          ∃ q ∈ L, ∀ k : Fin (D+1), ⌊p.coeff k/ε⌋=⌊q.coeff k/ε⌋ := by
  classical
  obtain ⟨C,hC,hlist⟩ := exists_represented_polynomial_bin_list_constant D
  refine ⟨C,hC,?_⟩
  intro K ε hK hε values hvalues
  obtain ⟨F,hFeq,hFcard⟩ := hlist K ε hK hε values hvalues
  have hrepr (c : F) : ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧
      (∀ k : Fin (D+1), ⌊p.coeff k/ε⌋=c.val k) ∧
      ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Icc (0 : ℝ) 1 ∧
        ENNReal.ofReal K⁻¹ ≤ volume T ∧
        ∀ t ∈ T, ∃ z ∈ values t, |p.eval t-ε*(z : ℝ)| ≤ K*ε := by
    have hc : c.val ∈ (↑F : Set (Fin (D+1) → ℤ)) := c.property
    rw [hFeq] at hc
    exact hc
  choose p hp hcode hwitness using hrepr
  let L := F.attach.image p
  have hcardNat : L.card ≤ F.card := Finset.card_image_le.trans_eq Finset.card_attach
  have hcardReal : (L.card : ℝ) ≤ F.card := by exact_mod_cast hcardNat
  refine ⟨L,hcardReal.trans hFcard,?_,?_⟩
  · intro q hq
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨hp c,hwitness c⟩
  · intro q hq hqWitness
    let code : Fin (D+1) → ℤ := fun k => ⌊q.coeff k/ε⌋
    have hrepresented : code ∈ representedPolynomialBins D K ε values :=
      ⟨q,hq,(fun _ => rfl),hqWitness⟩
    have hcodeF : code ∈ F := by
      rw [← hFeq] at hrepresented
      exact hrepresented
    refine ⟨p ⟨code,hcodeF⟩,Finset.mem_image.mpr ⟨⟨code,hcodeF⟩,Finset.mem_attach _ _,rfl⟩,?_⟩
    intro k
    exact (hcode ⟨code,hcodeF⟩ k).symm

/-- Cartesian products of the scalar representative lists retain all
components of an actual witness and keep the fixed-power list bound. -/
theorem exists_joint_polynomial_representative_menus_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I ι : Type*) [Fintype ι]
      (K ε : ℝ), 1 ≤ K → 0 < ε →
      ∀ values : ι → I → ℝ → Finset ℤ,
      (∀ c i t, t ∈ Icc (0 : ℝ) 1 → ((values c i t).card : ℝ) ≤ K) →
      ∃ L : I → Finset (ι → Polynomial ℝ),
        (∀ i, ((L i).card : ℝ) ≤ (C*K^(3*(D+1)+(D+1)^2*D))^(Fintype.card ι)) ∧
        (∀ i, ∀ p ∈ L i, ∀ c, (p c).natDegree ≤ D ∧
          ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Icc (0 : ℝ) 1 ∧
            ENNReal.ofReal K⁻¹ ≤ volume T ∧
            ∀ t ∈ T, ∃ z ∈ values c i t, |(p c).eval t-ε*(z : ℝ)| ≤ K*ε) ∧
        ∀ (i : I) (p : ι → Polynomial ℝ), (∀ c, (p c).natDegree ≤ D) →
          (∀ c, ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Icc (0 : ℝ) 1 ∧
            ENNReal.ofReal K⁻¹ ≤ volume T ∧
            ∀ t ∈ T, ∃ z ∈ values c i t, |(p c).eval t-ε*(z : ℝ)| ≤ K*ε) →
          ∃ q ∈ L i, ∀ c (k : Fin (D+1)), ⌊(p c).coeff k/ε⌋=⌊(q c).coeff k/ε⌋ := by
  classical
  obtain ⟨C,hC,hmenu⟩ := exists_original_polynomial_representative_menu_constant D
  refine ⟨C,hC,?_⟩
  intro I ι _ K ε hK hε values hvalues
  have hm (c : ι) (i : I) := hmenu K ε hK hε (values c i) (hvalues c i)
  choose Lc hLcCard hLcWitness hLcCover using hm
  let L : I → Finset (ι → Polynomial ℝ) := fun i => Fintype.piFinset (fun c => Lc c i)
  refine ⟨L,?_,?_,?_⟩
  · intro i
    rw [Fintype.card_piFinset,Nat.cast_prod]
    calc
      _ ≤ ∏ _c : ι, C*K^(3*(D+1)+(D+1)^2*D) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun c _ => hLcCard c i)
      _ = _ := by simp
  · intro i p hp c
    exact hLcWitness c i (p c) (Fintype.mem_piFinset.mp hp c)
  · intro i p hp hwitness
    have hc (c : ι) := hLcCover c i (p c) (hp c) (hwitness c)
    choose q hq hcode using hc
    exact ⟨q,Fintype.mem_piFinset.mpr hq,hcode⟩

end Submission.Lib.K4ScalarCoreAssembly
