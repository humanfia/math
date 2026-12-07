import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.Escaping

open Set Filter Topology Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

lemma frontier_pathComponentIn_disjoint {E : Set ℂ} (hE : IsOpen E) (a : ℂ) :
    Disjoint (frontier (pathComponentIn E a)) E := by
  rw [disjoint_left]
  intro x hx hxE
  have hV := hE.pathComponentIn x
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hx)
    _ (hV.mem_nhds (mem_pathComponentIn_self hxE))
  have he : pathComponentIn E a = pathComponentIn E x :=
    (pathComponentIn_congr hyU).symm.trans (pathComponentIn_congr hyV)
  have hxU : x ∈ pathComponentIn E a := he ▸ mem_pathComponentIn_self hxE
  exact ((hE.pathComponentIn a).frontier_eq ▸ hx).2 hxU

lemma mem_filledSet_of_return_norm_le {c w : ℂ}
    (h : ∀ n : ℕ, ‖(Tantibar c)^[10 * n] w‖ ≤ ‖c‖ + 2) : w ∈ filledSet c := by
  rw [mem_filledSet_iff]
  intro n
  by_contra hn
  have hn' : ‖c‖ + 2 ≤ ‖(Tantibar c)^[n] w‖ := (lt_of_not_ge hn).le
  have he := parabolic_characteristic_component_properties.linear_escape hn' (9 * n)
  rw [← Function.iterate_add_apply, show 9 * n + n = 10 * n by omega] at he
  have := h n
  linarith [Nat.cast_nonneg (9 * n : ℕ) (α := ℝ)]

/-- A bounded component of the escaping inverse image would contradict the maximum
modulus principle applied to every forward return iterate. -/
lemma RepellingData.escaping_component_unbounded {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {a : ℂ} (ha : a ∈ escapingCoordinates c ψ R) :
    ¬ Bornology.IsBounded (pathComponentIn (escapingCoordinates c ψ R) a) := by
  intro hb
  have hfront : ∀ w ∈ frontier (pathComponentIn (escapingCoordinates c ψ R) a),
      repellingExtension c ψ R w ∈ filledSet c := by
    intro w hw
    by_contra he
    have hwE : w ∈ escapingCoordinates c ψ R := h.escapingCoordinates_eq_preimage.symm ▸ he
    exact Set.disjoint_left.mp (frontier_pathComponentIn_disjoint h.escapingCoordinates_open a)
      hw hwE
  have hret : ∀ n : ℕ, ‖(Tantibar c)^[10 * n] (repellingExtension c ψ R a)‖ ≤ ‖c‖ + 2 := by
    intro n
    have hd : Differentiable ℂ
        (fun w => (Tantibar c)^[10 * n] (repellingExtension c ψ R w)) := by
      have hg := ((gate_critical_phase_sweep.differentiable_F c).iterate n).comp
        h.extension_differentiable
      simpa only [Function.comp_def, gate_critical_phase_sweep.F_iterate] using hg
    apply Complex.norm_le_of_forall_mem_frontier_norm_le hb hd.diffContOnCl
      (fun w hw => (mem_filledSet_iff c _).mp (hfront w hw) (10 * n))
    exact subset_closure (mem_pathComponentIn_self ha)
  have hne : repellingExtension c ψ R a ∉ filledSet c :=
    by simpa only [h.escapingCoordinates_eq_preimage, mem_preimage, mem_compl_iff] using ha
  exact hne (mem_filledSet_of_return_norm_le hret)

lemma map_pathComponentIn_subset {E : Set ℂ} {f : ℂ → ℂ}
    (hf : Continuous f) (hm : MapsTo f E E) (a : ℂ) :
    f '' pathComponentIn E a ⊆ pathComponentIn E (f a) := by
  rintro _ ⟨w, hw, rfl⟩
  exact (hw.map hf.continuousOn).mono hm.image_subset

/-- Translation by an integer acts on the components of the escaping set. -/
lemma RepellingData.translate_component {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (a : ℂ) (k : ℤ) :
    (fun w : ℂ => w + (k : ℂ)) '' pathComponentIn (escapingCoordinates c ψ R) a =
      pathComponentIn (escapingCoordinates c ψ R) (a + (k : ℂ)) := by
  apply Set.Subset.antisymm
  · apply map_pathComponentIn_subset (continuous_id.add continuous_const)
    intro w hw
    exact (h.mem_escapingCoordinates_add_int_iff w k).mpr hw
  · intro w hw
    have hh := map_pathComponentIn_subset (E := escapingCoordinates c ψ R)
      (f := fun w => w + ((-k : ℤ) : ℂ))
      (continuous_id.add continuous_const)
      (fun v hv => (h.mem_escapingCoordinates_add_int_iff v (-k)).mpr hv)
      (a + (k : ℂ)) (mem_image_of_mem _ hw)
    simp only [Int.cast_neg, add_neg_cancel_right] at hh
    exact ⟨w + -(k : ℂ), hh, by simp⟩

/-- The antiholomorphic half-return acts on the components of the escaping set. -/
lemma RepellingData.half_component {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (a : ℂ) :
    (fun w : ℂ => conj w + 1 / 2) '' pathComponentIn (escapingCoordinates c ψ R) a =
      pathComponentIn (escapingCoordinates c ψ R) (conj a + 1 / 2) := by
  apply Set.Subset.antisymm
  · apply map_pathComponentIn_subset (Complex.continuous_conj.add continuous_const)
    intro w hw
    exact (h.mem_escapingCoordinates_half_iff w).mpr hw
  · intro w hw
    have hinv : MapsTo (fun w : ℂ => conj w - 1 / 2)
        (escapingCoordinates c ψ R) (escapingCoordinates c ψ R) := by
      intro v hv
      have hh := (h.mem_escapingCoordinates_half_iff v).mpr hv
      have ht := (h.mem_escapingCoordinates_sub_nat_iff (conj v + 1 / 2) 1).mpr hh
      convert ht using 1 <;> norm_num <;> ring
    have hh := map_pathComponentIn_subset
      (Complex.continuous_conj.sub continuous_const) hinv (conj a + 1 / 2)
      (mem_image_of_mem _ hw)
    have he : conj (conj a + 1 / 2) - 1 / 2 = a := by
      simp only [map_add, map_div₀, map_one, map_ofNat, Complex.conj_conj]
      ring
    simp only [Pi.sub_apply] at hh
    rw [he] at hh
    refine ⟨conj w - 1 / 2, hh, ?_⟩
    simp only [map_sub, map_div₀, map_one, map_ofNat, Complex.conj_conj]
    ring

end Submission.Obl.root_characteristic_loop_common_access
