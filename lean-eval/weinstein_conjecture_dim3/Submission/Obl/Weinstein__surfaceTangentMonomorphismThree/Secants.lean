import Submission.Obl.Weinstein__surfaceTangentMonomorphismThree.Projection
import Submission.Obl.Weinstein__surfaceTangentMonomorphismThree.RegularValues

/-! # Generic projections of embedded surfaces -/

open Set Function Module MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

namespace Submission.Obl.Weinstein__surfaceTangentMonomorphismThree

variable {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All scalar multiples of secants, including zero when the base has a point. -/
def secant (f : X → F) (q : ℝ × (X × X)) : F := q.1 • (f q.2.1 - f q.2.2)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] in
theorem contMDiff_secant {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, F) ∞ (secant f) :=
  contMDiff_fst.smul ((hf.comp (contMDiff_fst.comp contMDiff_snd)).sub
    (hf.comp (contMDiff_snd.comp contMDiff_snd)))

/-- Countable centers of preferred charts on a σ-compact manifold. -/
theorem exists_countable_chart_centers (H X : Type*) [TopologicalSpace H] [TopologicalSpace X]
    [ChartedSpace H X] [SigmaCompactSpace X] :
    ∃ s : Set X, s.Countable ∧ ∀ x, ∃ i : s, x ∈ (chartAt H i.1).source := by
  obtain ⟨s, hsc, hs⟩ := countable_cover_nhds_of_sigmaCompact (chart_source_mem_nhds H (M := X))
  refine ⟨s, hsc, fun x => ?_⟩
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hs.ge (mem_univ x))
  exact ⟨⟨i, hi⟩, hx⟩

theorem dimH_secants [SigmaCompactSpace X] {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    dimH (range (secant f)) ≤ ↑(1 + (finrank ℝ E + finrank ℝ E)) := by
  obtain ⟨s, hsc, hs⟩ := exists_countable_chart_centers (ModelProd ℝ (ModelProd H H)) (ℝ × (X × X))
  let := hsc.to_subtype
  simpa only [finrank_prod, finrank_self] using
    dimH_range_of_chart_cover (contMDiff_secant hf) (fun i : s => i.1) hs

omit [TopologicalSpace X] in
theorem injective_projection_of_misses_secants {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X → F} (hi : Injective f) (L : F →L[ℝ] G) {v : F}
    (hL : ∀ w, L w = 0 ↔ w ∈ Submodule.span ℝ {v}) (hmiss : v ∉ range (secant f)) :
    Injective (L ∘ f) := by
  intro x y hxy
  have hz : L (f x - f y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ((hL _).mp hz)
  by_cases hr0 : r = 0
  · apply hi
    exact sub_eq_zero.mp (by simpa [hr0] using hr.symm)
  · exfalso
    apply hmiss
    exact ⟨(r⁻¹, x, y), by simp [secant, ← hr, hr0]⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] in
private theorem surjective_of_regular_smul_zero {g : X → F} (hg : ContMDiff I 𝓘(ℝ, F) ∞ g)
    (x : X) (r : ℝ) (hz : g x = 0)
    (hs : Surjective (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) (fun q : ℝ × X => q.1 • g q.2) (r,x))) :
    Surjective (mfderiv I 𝓘(ℝ, F) g x) := by
  let J := 𝓘(ℝ, ℝ).prod I
  change Surjective (mvfderiv J (fun q : ℝ × X => q.1 • g q.2) (r,x)) at hs
  change Surjective (mvfderiv I g x)
  have ha : MDifferentiableAt J 𝓘(ℝ, ℝ) (Prod.fst : ℝ × X → ℝ) (r,x) := mdifferentiable_fst _
  have hb : MDifferentiableAt J I (Prod.snd : ℝ × X → X) (r,x) := mdifferentiable_snd _
  have hc : MDifferentiableAt J 𝓘(ℝ, F) (g ∘ Prod.snd) (r,x) := ((hg x).mdifferentiableAt (by simp)).comp (r,x) hb
  change Surjective (mvfderiv J (fun q : ℝ × X => q.1 • (g ∘ Prod.snd) q) (r,x)) at hs
  rw [mvfderiv_fun_smul ha hc, mvfderiv_comp (r,x) ((hg x).mdifferentiableAt (by simp)) hb] at hs
  intro v
  obtain ⟨u, hu⟩ := hs v
  refine ⟨r • (mfderiv J I Prod.snd (r,x) u), ?_⟩
  simpa only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, comp_apply, hz,
    smul_zero, add_zero, map_smul] using hu

section Surface

local notation "R2" => (Fin 2 → ℝ)
local notation "I2" => 𝓘(ℝ, R2)

variable (M : Type*) [TopologicalSpace M] [ChartedSpace R2 M] [IsManifold I2 ∞ M]
  [CompactSpace M] [T2Space M]

/-- The weak Whitney embedding bound in the surface case. -/
theorem exists_injective_immersion_five :
    ∃ f : M → (Fin 5 → ℝ), ContMDiff I2 𝓘(ℝ, Fin 5 → ℝ) ∞ f ∧
      Injective f ∧ ∀ x, Injective (mfderiv I2 𝓘(ℝ, Fin 5 → ℝ) f x) := by
  classical
  let P (n : ℕ) := ∃ f : M → (Fin n → ℝ), ContMDiff I2 𝓘(ℝ, Fin n → ℝ) ∞ f ∧
      Injective f ∧ ∀ x, Injective (mfderiv I2 𝓘(ℝ, Fin n → ℝ) f x)
  have hP : ∃ n, P n := by
    obtain ⟨n, e, he, hem, hi⟩ := exists_embedding_euclidean_of_compact (I := I2) (M := M)
    let A := EuclideanSpace.equiv (Fin n) ℝ
    refine ⟨n, A ∘ e, A.toDiffeomorph.contMDiff.comp he, A.injective.comp hem.injective, fun x => ?_⟩
    rw [mfderiv_comp x A.differentiableAt.mdifferentiableAt ((he x).mdifferentiableAt (by simp)),
      A.mfderiv_eq]
    exact A.injective.comp (hi x)
  have reduce {n : ℕ} (hn : 5 < n + 1) (h : P (n+1)) : P n := by
    obtain ⟨e, he, hei, hi⟩ := h
    let T := range (fun p : TangentBundle I2 M => mfderiv I2 𝓘(ℝ, Fin (n+1) → ℝ) e p.1 p.2)
    let S := range (secant e)
    have hT : dimH T ≤ (4 : ℝ≥0∞) := by simpa using dimH_range_velocity he
    have hS : dimH S ≤ (5 : ℝ≥0∞) := by simpa using dimH_secants he
    have hdim : dimH (T ∪ S) < finrank ℝ (Fin (n+1) → ℝ) := by
      rw [dimH_union, finrank_fin_fun]
      exact (max_le (hT.trans (by norm_num : (4 : ℝ≥0∞) ≤ 5)) hS).trans_lt (by exact_mod_cast hn)
    have ho : IsOpen (({0} : Set (Fin (n+1) → ℝ))ᶜ) := isClosed_singleton.isOpen_compl
    obtain ⟨v, hv, hm⟩ := (dense_compl_of_dimH_lt_finrank hdim).inter_open_nonempty _ ho
      ⟨1, one_ne_zero⟩
    obtain ⟨L, _, hL⟩ := exists_projection_along (finrank_fin_fun ℝ) (v := v) hv
    exact ⟨L ∘ e, L.contMDiff.comp he,
      injective_projection_of_misses_secants hei L hL (fun h => hm (Or.inr h)),
      injective_mfderiv_projection L hL he hi (fun h => hm (Or.inl h))⟩
  have hle : Nat.find hP ≤ 5 := by
    by_contra! h
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find hP ≠ 0)
    have hprev : P (n+1) := by simpa only [hn] using Nat.find_spec hP
    have := Nat.find_min' hP (reduce (by omega) hprev)
    omega
  obtain ⟨e, he, hei, hi⟩ := Nat.find_spec hP
  obtain ⟨B, hB⟩ := (finrank_le_iff_exists_linearMap (R := ℝ)
    (M := Fin (Nat.find hP) → ℝ) (M' := Fin 5 → ℝ)).mp (by simpa using hle)
  let L := LinearMap.toContinuousLinearMap B
  refine ⟨L ∘ e, L.contMDiff.comp he, hB.comp hei, fun x => ?_⟩
  rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt ((he x).mdifferentiableAt (by simp)),
    L.mfderiv_eq]
  exact hB.comp (hi x)


local notation "R4" => (Fin 4 → ℝ)
local notation "R5" => (Fin 5 → ℝ)

/-- The coordinates of an immersion into four-space can be chosen so that the two tangent
planes at every double point span the target. Equivalently, the difference map has a regular
zero at each ordered pair of distinct coincident points. -/
theorem exists_self_transverse_immersion_four :
    ∃ g : M → R4, ContMDiff I2 𝓘(ℝ, R4) ∞ g ∧
      (∀ x, Injective (mfderiv I2 𝓘(ℝ, R4) g x)) ∧
      ∀ x y, x ≠ y → g x = g y → Surjective
        (mfderiv ((I2).prod I2) 𝓘(ℝ, R4) (fun z : M × M => g z.1 - g z.2) (x, y)) := by
  classical
  obtain ⟨e, he, hei, hi⟩ := exists_injective_immersion_five M
  let J := (I2).prod I2
  let K := 𝓘(ℝ, ℝ).prod J
  let T := range (fun p : TangentBundle I2 M => mfderiv I2 𝓘(ℝ, R5) e p.1 p.2)
  let μ : Measure R5 := μH[finrank ℝ R5]
  obtain ⟨s, hs, hc⟩ := exists_countable_chart_centers (ModelProd ℝ (ModelProd R2 R2)) (ℝ × (M × M))
  let := hs.to_subtype
  have hdim : finrank ℝ (ℝ × (R2 × R2)) = finrank ℝ R5 := by simp
  have hreg := ae_regular_value_of_chart_cover μ hdim (contMDiff_secant he) (fun i : s => i.1) hc
  have hnull : μ (({0} : Set R5) ∪ T) = 0 := by
    have hT : dimH T ≤ (4 : ℝ≥0∞) := by simpa using dimH_range_velocity he
    have hD : dimH (({0} : Set R5) ∪ T) < ((5 : NNReal) : ℝ≥0∞) := by
      rw [dimH_union, dimH_singleton, zero_max]
      exact hT.trans_lt (by norm_num)
    simpa [μ] using hausdorffMeasure_of_dimH_lt hD
  have hgood : ∀ᵐ v ∂μ, v ∉ ({0} : Set R5) ∪ T := by
    simpa only [ae_iff, Classical.not_not, ofPred_mem_eq] using hnull
  obtain ⟨v, hm, hvreg⟩ := (hgood.and hreg).exists
  have hv : v ≠ 0 := fun h => hm (Or.inl h)
  obtain ⟨L, hsurj, hL⟩ := exists_projection_along (n := 4) (finrank_fin_fun ℝ) hv
  let g := L ∘ e
  let D (z : M × M) := g z.1 - g z.2
  have hg : ContMDiff I2 𝓘(ℝ, R4) ∞ g := L.contMDiff.comp he
  have hD : ContMDiff J 𝓘(ℝ, R4) ∞ D := (hg.comp contMDiff_fst).sub (hg.comp contMDiff_snd)
  refine ⟨g, hg, injective_mfderiv_projection L hL he hi (fun h => hm (Or.inr h)),
    fun x y hxy hgxy => ?_⟩
  have hz : L (e x - e y) = 0 := by rw [map_sub, sub_eq_zero]; exact hgxy
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((hL _).mp hz)
  have ha0 : a ≠ 0 := fun h => hxy (hei (sub_eq_zero.mp (by simpa [h] using ha.symm)))
  let q : ℝ × (M × M) := (a⁻¹, x, y)
  have hq : secant e q = v := by simp [q, secant, ← ha, ha0]
  have hproj : Surjective (mfderiv K 𝓘(ℝ, R4) (L ∘ secant e) q) := by
    rw [mfderiv_comp q L.differentiableAt.mdifferentiableAt
      (((contMDiff_secant he) q).mdifferentiableAt (by simp)), L.mfderiv_eq]
    exact hsurj.comp (hvreg q hq)
  have hLD : L ∘ secant e = fun z : ℝ × (M × M) => z.1 • D z.2 := by
    ext z i
    simp [secant, D, g]
  rw [hLD] at hproj
  exact surjective_of_regular_smul_zero hD (x, y) a⁻¹ (sub_eq_zero.mpr hgxy) hproj


omit [T2Space M] in
/-- Every smooth map of a compact surface into four-space has a nonzero regular velocity
value. -/
theorem exists_regular_velocity_four {f : M → R4} (hf : ContMDiff I2 𝓘(ℝ, R4) ∞ f) :
    let V (p : TangentBundle I2 M) : R4 := mfderiv I2 𝓘(ℝ, R4) f p.1 p.2
    ∃ v : R4, v ≠ 0 ∧ ∀ p, V p = v → Surjective (mfderiv (I2).tangent 𝓘(ℝ, R4) V p) := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt R2 x).source) (fun x => (chartAt R2 x).open_source)
    ((iUnion_source_chartAt R2 M).ge)
  let p (i : s) : TangentBundle I2 M := ⟨i.1, 0⟩
  have hp (q : TangentBundle I2 M) : ∃ i, q ∈ (chartAt (ModelProd R2 R2) (p i)).source := by
    obtain ⟨i, hi, hq⟩ := mem_iUnion₂.mp (hs (mem_univ q.1))
    exact ⟨⟨i, hi⟩, (TangentBundle.mem_chart_source_iff q (p ⟨i, hi⟩)).mpr hq⟩
  have hd : finrank ℝ (R2 × R2) = finrank ℝ R4 := by simp
  have hr := ae_regular_value_of_chart_cover volume hd (contMDiff_velocity hf) p hp
  exact (volume.dense_of_ae hr).inter_open_nonempty _ isClosed_singleton.isOpen_compl ⟨1, one_ne_zero⟩

end Surface

end Submission.Obl.Weinstein__surfaceTangentMonomorphismThree
