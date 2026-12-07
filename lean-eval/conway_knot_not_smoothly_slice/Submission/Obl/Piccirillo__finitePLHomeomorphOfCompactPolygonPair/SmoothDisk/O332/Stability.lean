import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Topology Filter
variable {P A Y : Type*} [TopologicalSpace P] [TopologicalSpace A] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.eventually_ne_on_compact, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Stability.lean:11-31, lib 73afa41051ce.
/-- A continuous family cannot acquire coincidences on a compact set where its
reference member has none. -/
theorem eventually_ne_on_compact [T2Space Y] {f g : P → A → Y}
    (hf : Continuous (fun p : P × A => f p.1 p.2))
    (hg : Continuous (fun p : P × A => g p.1 p.2))
    {K : Set A} (hK : IsCompact K) {a₀ : P}
    (hne : ∀ z ∈ K, f a₀ z ≠ g a₀ z) :
    ∀ᶠ a in 𝓝 a₀, ∀ z ∈ K, f a z ≠ g a z := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set (P × K) := {p | f p.1 p.2 = g p.1 p.2}
  have hF : Continuous (fun p : P × K => f p.1 p.2) :=
    hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hG : Continuous (fun p : P × K => g p.1 p.2) :=
    hg.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hS : IsClosed S := isClosed_eq hF hG
  have hbad : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace _ hS
  have hbase : a₀ ∉ Prod.fst '' S := by
    rintro ⟨⟨a, z⟩, heq, rfl⟩
    exact hne z z.property heq
  filter_upwards [hbad.isOpen_compl.mem_nhds hbase] with a ha z hz heq
  exact ha ⟨(a, ⟨z, hz⟩), heq, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_uniform_injective_relation, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Stability.lean:33-53, lib 73afa41051ce.
/-- Compactness upgrades local injectivity in a family to a fixed open relation
around the diagonal on which all nearby members are injective. -/
theorem exists_uniform_injective_relation [CompactSpace A] {f : P → A → Y} {a₀ : P}
    (hlocal : ∀ z : A, ∃ U : Set A, IsOpen U ∧ z ∈ U ∧
      ∀ᶠ a in 𝓝 a₀, InjOn (f a) U) :
    ∃ R : Set (A × A), IsOpen R ∧ (∀ z, (z, z) ∈ R) ∧
      ∀ᶠ a in 𝓝 a₀, ∀ z w, (z, w) ∈ R → f a z = f a w → z = w := by
  classical
  choose U hU hzU hi using hlocal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun z _ => mem_iUnion.mpr ⟨z, hzU z⟩)
  let R : Set (A × A) := ⋃ z ∈ t, U z ×ˢ U z
  have hd (z : A) : (z, z) ∈ R := by
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (ht (mem_univ z))
    exact mem_iUnion₂.mpr ⟨w, hw, hzw, hzw⟩
  refine ⟨R, isOpen_biUnion (fun z _ => (hU z).prod (hU z)), hd, ?_⟩
  have hiall : ∀ᶠ a in 𝓝 a₀, ∀ z ∈ t, InjOn (f a) (U z) :=
    (Filter.eventually_all_finset t).mpr (fun z _ => hi z)
  filter_upwards [hiall] with a ha z w hzw heq
  obtain ⟨v, hv, hzv, hwv⟩ := mem_iUnion₂.mp hzw
  exact ha v hv hzv hwv heq

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.eventually_collisions_subset, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Stability.lean:55-85, lib 73afa41051ce.
/-- Every new collision stays in any prescribed open neighborhood of the old
collision pairs, for all sufficiently small parameters. -/
theorem eventually_collisions_subset [CompactSpace A] [T2Space Y] {f : P → A → Y}
    (hf : Continuous (fun p : P × A => f p.1 p.2)) {a₀ : P}
    (hlocal : ∀ z : A, ∃ U : Set A, IsOpen U ∧ z ∈ U ∧
      ∀ᶠ a in 𝓝 a₀, InjOn (f a) U)
    {N : Set (A × A)} (hN : IsOpen N)
    (hcover : ∀ z w, z ≠ w → f a₀ z = f a₀ w → (z, w) ∈ N) :
    ∀ᶠ a in 𝓝 a₀, ∀ z w, z ≠ w → f a z = f a w → (z, w) ∈ N := by
  obtain ⟨R, hR, hdiag, hi⟩ := exists_uniform_injective_relation hlocal
  let K : Set (A × A) := (R ∪ N)ᶜ
  have hK : IsCompact K := (hR.union hN).isClosed_compl.isCompact
  have hF : Continuous (fun p : P × (A × A) => f p.1 p.2.1) :=
    hf.comp (continuous_fst.prodMk continuous_snd.fst)
  have hG : Continuous (fun p : P × (A × A) => f p.1 p.2.2) :=
    hf.comp (continuous_fst.prodMk continuous_snd.snd)
  have hnone : ∀ p ∈ K, f a₀ p.1 ≠ f a₀ p.2 := by
    intro p hp heq
    have hne : p.1 ≠ p.2 := by
      intro h
      apply hp
      left
      change (p.1, p.2) ∈ R
      rw [← h]
      exact hdiag p.1
    exact hp (Or.inr (hcover p.1 p.2 hne heq))
  filter_upwards [hi, eventually_ne_on_compact
    (f := fun a p => f a p.1) (g := fun a p => f a p.2) hF hG hK hnone] with a hia hna
  intro z w hne heq
  by_contra hn
  exact hna (z, w) (fun h => h.elim (fun hr => hne (hia z w hr heq)) hn) heq

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.eventually_atMostDouble, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/Stability.lean:87-132, lib 73afa41051ce.
/-- The at-most-two-fibers condition is stable in a jointly continuous family
whose local injectivity neighborhoods can be chosen uniformly near the parameter. -/
theorem eventually_atMostDouble [CompactSpace A] [T2Space Y] {f : P → A → Y}
    (hf : Continuous (fun p : P × A => f p.1 p.2)) {a₀ : P}
    (hbase : AtMostDouble (f a₀))
    (hlocal : ∀ z : A, ∃ U : Set A, IsOpen U ∧ z ∈ U ∧
      ∀ᶠ a in 𝓝 a₀, InjOn (f a) U) :
    ∀ᶠ a in 𝓝 a₀, AtMostDouble (f a) := by
  obtain ⟨R, hR, hdiag, hi⟩ := exists_uniform_injective_relation hlocal
  let K : Set (A × A × A) := {p | (p.1, p.2.1) ∉ R ∧
    (p.1, p.2.2) ∉ R ∧ (p.2.1, p.2.2) ∉ R}
  have hK : IsCompact K := by
    have h12 : IsClosed {p : A × A × A | (p.1, p.2.1) ∉ R} :=
      hR.isClosed_compl.preimage (continuous_fst.prodMk continuous_snd.fst)
    have h13 : IsClosed {p : A × A × A | (p.1, p.2.2) ∉ R} :=
      hR.isClosed_compl.preimage (continuous_fst.prodMk continuous_snd.snd)
    have h23 : IsClosed {p : A × A × A | (p.2.1, p.2.2) ∉ R} :=
      hR.isClosed_compl.preimage (continuous_snd.fst.prodMk continuous_snd.snd)
    exact (h12.inter (h13.inter h23)).isCompact
  let F : P → (A × A × A) → Y × Y := fun a p => (f a p.1, f a p.1)
  let G : P → (A × A × A) → Y × Y := fun a p => (f a p.2.1, f a p.2.2)
  have hF : Continuous (fun p : P × (A × A × A) => F p.1 p.2) :=
    (hf.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (hf.comp (continuous_fst.prodMk continuous_snd.fst))
  have hG : Continuous (fun p : P × (A × A × A) => G p.1 p.2) :=
    (hf.comp (continuous_fst.prodMk continuous_snd.snd.fst)).prodMk
      (hf.comp (continuous_fst.prodMk continuous_snd.snd.snd))
  have hnone : ∀ p ∈ K, F a₀ p ≠ G a₀ p := by
    intro p hp heq
    rcases hbase p.1 p.2.1 p.2.2 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
      with h | h | h
    · exact hp.1 (h ▸ hdiag p.1)
    · exact hp.2.1 (h ▸ hdiag p.1)
    · exact hp.2.2 (h ▸ hdiag p.2.1)
  filter_upwards [hi, eventually_ne_on_compact hF hG hK hnone] with a hia hna
  intro z w u hzw hzu
  by_cases h1 : z = w
  · exact Or.inl h1
  by_cases h2 : z = u
  · exact Or.inr (Or.inl h2)
  by_cases h3 : w = u
  · exact Or.inr (Or.inr h3)
  have hKp : (z, w, u) ∈ K :=
    ⟨fun h => h1 (hia z w h hzw), fun h => h2 (hia z u h hzu),
      fun h => h3 (hia w u h (hzw.symm.trans hzu))⟩
  exact (hna (z, w, u) hKp (Prod.ext hzw hzu)).elim

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end

end
