import Submission.Obl.hs304_exponential_chart.OneParameter

namespace Submission.Obl.hs304_exponential_chart

open Set Filter Topology
open scoped UniformConvergence

namespace OneParameter

variable {G : Type*} [Group G] [TopologicalSpace G] (g : Gauge G)

/-- Curves whose values on a fixed symmetric time interval have a common bound. -/
def boundedCurves (a R : ℝ) : Set (OneParameter G) :=
  {p | ∀ t : ℝ, |t| ≤ a → g.length (p.value t) ≤ R}

lemma isClosed_boundedCurves (a R : ℝ) : IsClosed (boundedCurves g a R) := by
  simp only [boundedCurves, ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le (g.continuous_length.comp (continuous_eval_const (Multiplicative.ofAdd t)))
      continuous_const

variable [IsTopologicalGroup G]

lemma equicontinuous_boundedCurves {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hRr : R < g.radius) :
    letI := g.metricSpace
    Equicontinuous (fun p : boundedCurves g a R => p.val.value) := by
  letI := g.metricSpace
  exact (LipschitzWith.uniformEquicontinuous (fun p : boundedCurves g a R => p.val.value)
    ⟨2 * g.constant * R / a, by have := g.constant_pos; positivity⟩
    (fun p => lipschitzWith_of_bounded g p.val ha hR hRr p.property)).equicontinuous

lemma boundedCurves_pointwiseCompact {a R : ℝ} (ha : 0 < a)
    (hK : IsCompact {x : G | g.length x ≤ R}) (t : ℝ) :
    ∃ Q : Set G, IsCompact Q ∧ ∀ p ∈ boundedCurves g a R, p.value t ∈ Q := by
  let n : ℕ := ⌈|t| / a⌉₊ + 1
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have hdiv : |t / (n : ℝ)| ≤ a := by
    rw [abs_div, abs_of_pos hn]
    apply (div_le_iff₀ hn).2
    have hceil := Nat.le_ceil (|t| / a)
    have hle : |t| ≤ (⌈|t| / a⌉₊ : ℝ) * a := (div_le_iff₀ ha).mp hceil
    dsimp [n]
    push_cast
    nlinarith
  refine ⟨(fun x : G => x ^ n) '' {x : G | g.length x ≤ R},
    hK.image (continuous_id.pow n), ?_⟩
  intro p hp
  refine ⟨p.value (t / (n : ℝ)), hp _ hdiv, ?_⟩
  change p.value (t / (n : ℝ)) ^ n = p.value t
  rw [← value_nat_mul]
  congr 1
  field_simp

lemma isCompact_boundedCurves [T2Space G] {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hRr : R < g.radius)
    (hK : IsCompact {x : G | g.length x ≤ R}) :
    IsCompact (boundedCurves g a R) := by
  letI := g.metricSpace
  have hclosed : IsClosedEmbedding
      (ContinuousMap.toUniformOnFunIsCompact : C(Multiplicative ℝ, G) →
        UniformOnFun (Multiplicative ℝ) G {K | IsCompact K}) :=
    { ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding with
      isClosed_range := by
        rw [ContinuousMap.range_toUniformOnFunIsCompact]
        exact UniformOnFun.isClosed_setOfPred_continuous
          CompactlyCoherentSpace.isCoherentWith }
  have h := ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (𝔖 := {K : Set (Multiplicative ℝ) | IsCompact K})
    (F := fun p : OneParameter G => (p : Multiplicative ℝ → G))
    (fun _ hK => hK)
    (hclosed.comp (ContinuousMonoidHom.isClosedEmbedding_toContinuousMap _ _))
    (s := boundedCurves g a R) ?_ ?_
  · simpa only [(isClosed_boundedCurves g a R).closure_eq] using h
  · intro K hK
    have he := equicontinuous_boundedCurves g ha hR hRr
    change Equicontinuous (fun p : boundedCurves g a R => (p.val : Multiplicative ℝ → G)) at he
    exact he.equicontinuousOn K
  · intro K hKDomain t ht
    simpa [value] using boundedCurves_pointwiseCompact g ha hK t.toAdd

lemma boundedCurves_mem_nhds {a R : ℝ} {p : OneParameter G}
    (hp : ∀ t : ℝ, |t| ≤ a → g.length (p.value t) < R) :
    boundedCurves g a R ∈ 𝓝 p := by
  let K : Set (Multiplicative ℝ) := {t | |t.toAdd| ≤ a}
  have hK : IsCompact K := by
    change IsCompact {t : ℝ | |t| ≤ a}
    simpa only [abs_le, Set.Icc_def] using (isCompact_Icc : IsCompact (Icc (-a) a))
  have hopen : IsOpen {q : OneParameter G |
      Set.MapsTo q K {x : G | g.length x < R}} :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK
      (isOpen_lt g.continuous_length continuous_const))
  have hp' : p ∈ {q : OneParameter G | Set.MapsTo q K {x : G | g.length x < R}} := by
    intro t ht
    simpa [value] using hp t.toAdd ht
  apply mem_of_superset (hopen.mem_nhds hp')
  intro q hq t ht
  exact (hq (show Multiplicative.ofAdd t ∈ K from ht)).le

include g in
/-- A compact neighborhood of the trivial one-parameter subgroup. No vector
space structure on the space of curves is needed for this result. -/
lemma exists_compact_mem_nhds_one [LocallyCompactSpace G] [T2Space G] :
    ∃ S : Set (OneParameter G), IsCompact S ∧ S ∈ 𝓝 (1 : OneParameter G) := by
  obtain ⟨R, hR, hRr, hK⟩ := g.exists_compact_sublevel g.radius_pos
  refine ⟨boundedCurves g 1 R,
    isCompact_boundedCurves g zero_lt_one hR.le hRr hK, ?_⟩
  apply boundedCurves_mem_nhds
  intro t ht
  simpa [value] using hR

end OneParameter

end Submission.Obl.hs304_exponential_chart
