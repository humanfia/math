import Submission.Lib.FloerMinmax
import Submission.Lib.FramedMonopole

/-! Passage from auxiliary Floer perturbations to the exact critical actions. -/

noncomputable section

namespace Submission.Obl.Weinstein__rationalFloerSpectralLevels

open Submission.Lib.FloerMinmax Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Set Filter
open scoped Topology Manifold ContDiff

abbrev RatTail (T : ℝ) := {q : ℚ // T < (q : ℝ)}

def CriticalValues {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
    {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
    (h : OneForm I (M := M)) (d : ℤ) (q : ℚ) : Set ℝ :=
  {v | ∃ w : Configuration I M, Solves g h q w ∧ w.spinor ≠ 0 ∧
    (∀ j, HasGrading g q w j → j = d) ∧ v = (charge g h w - (q : ℝ) * energy g 0 w) / 2}

/-- One ultrafilter fixes the limits at all endpoints simultaneously. The eventual
comparison may depend on the two endpoints and the tolerance. -/
theorem select_limit_levels {ι : Type*} (L : Filter ι) [NeBot L] {T : ℝ}
    (A : ι → RatTail T → ℝ) (K : RatTail T → Set ℝ) (hK : ∀ q, IsCompact (K q))
    (hnear : ∀ q, Tendsto (fun i => A i q) L (𝓝ˢ (K q)))
    (hcomp : ∀ r > T, ∀ δ > (0 : ℝ), ∃ U ∈ 𝓝 r, ∀ p q : RatTail T,
      (p.val : ℝ) ∈ U → (q.val : ℝ) ∈ U → ∀ᶠ i in L, A i p ≤ A i q + δ) :
    ∃ m : ℚ → ℝ, (∀ q : RatTail T, m q.val ∈ K q) ∧
      ∀ r > T, ∀ η > (0 : ℝ), ∃ U ∈ 𝓝 r, ∀ p q : ℚ,
        (p : ℝ) ∈ U → (q : ℝ) ∈ U → |m p - m q| < η := by
  classical
  let F := Ultrafilter.of L
  have hF : (F : Filter ι) ≤ L := Ultrafilter.of_le L
  have hlim (q : RatTail T) : ∃ x ∈ K q, Tendsto (fun i => A i q) (F : Filter ι) (𝓝 x) := by
    let u := F.map (fun i => A i q)
    have hu : (u : Filter ℝ) ≤ 𝓝ˢ (K q) := (hnear q).mono_left hF
    by_contra! hn
    have hd : Disjoint (𝓝ˢ (K q)) (u : Filter ℝ) := (hK q).disjoint_nhdsSet_left.mpr (by
      intro x hx
      rw [disjoint_iff]
      by_contra hne
      have hc : ClusterPt x (u : Filter ℝ) := ⟨hne⟩
      exact hn x hx (Ultrafilter.clusterPt_iff.mp hc))
    exact u.neBot.ne (disjoint_self.mp (hd.mono_left hu))
  choose m hm hlim using hlim
  let m' (q : ℚ) := if h : T < (q : ℝ) then m ⟨q,h⟩ else 0
  have he (q : RatTail T) : m' q.val = m q := dite_eq_left q.property
  refine ⟨m', fun q => (he q).symm ▸ hm q, ?_⟩
  intro r hr η hη
  obtain ⟨U, hU, hcomp⟩ := hcomp r hr (η/2) (half_pos hη)
  refine ⟨U ∩ Ioi T, inter_mem hU (Ioi_mem_nhds hr), ?_⟩
  have hle (p q : RatTail T) (hp : (p.val : ℝ) ∈ U) (hq : (q.val : ℝ) ∈ U) :
      m p ≤ m q + η/2 :=
    le_of_tendsto_of_tendsto (hlim p) ((hlim q).add_const _) (hF (hcomp p q hp hq))
  intro p q hp hq
  let p' : RatTail T := ⟨p,hp.2⟩
  let q' : RatTail T := ⟨q,hq.2⟩
  change |m' p'.val - m' q'.val| < η
  rw [he, he, abs_lt]
  constructor <;> linarith [hle p' q' hp.1 hq.1, hle q' p' hq.1 hp.1]

/-- Approximate complexes need only place the actions of supported generators
near a compact set of exact critical values. A single common refinement yields
the full rational level function. -/
theorem rational_levels_of_approximation {ι : Type*} (L : Filter ι) [NeBot L]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
    {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
    (h : OneForm I (M := M)) (d : ℤ) {T : ℝ} {G : ι → RatTail T → Type*}
    (C : (i : ι) → (q : RatTail T) → FilteredClass (G i q))
    (K : RatTail T → Set ℝ) (hK : ∀ q, IsCompact (K q))
    (hcrit : ∀ q, K q ⊆ CriticalValues g h d q.val)
    (hspec : ∀ q, ∀ U ∈ 𝓝ˢ (K q), ∀ᶠ i in L, ∀ z : (C i q).supports,
      ∀ e ∈ z.val, (C i q).action e ∈ U)
    (hcont : ∀ r > T, ∀ δ > (0 : ℝ), ∃ U ∈ 𝓝 r, ∀ p q : RatTail T,
      (p.val : ℝ) ∈ U → (q.val : ℝ) ∈ U → ∀ᶠ i in L, (C i p).ContinuesTo (C i q) δ) :
    ∃ m : ℚ → ℝ, (∀ q : ℚ, T < (q : ℝ) → m q ∈ CriticalValues g h d q) ∧
      ∀ r > T, ∀ η > (0 : ℝ), ∃ U ∈ 𝓝 r, ∀ p q : ℚ,
        (p : ℝ) ∈ U → (q : ℝ) ∈ U → |m p - m q| < η := by
  obtain ⟨m, hm, hosc⟩ := select_limit_levels L (fun i q => (C i q).minmax) K hK (by
    intro q U hU
    change ∀ᶠ i in L, (C i q).minmax ∈ U
    filter_upwards [hspec q U hU] with i hi
    obtain ⟨z, e, he, _, hval⟩ := (C i q).exists_active_generator
    exact hval ▸ hi z e he) (by
    intro r hr δ hδ
    obtain ⟨U, hU, hc⟩ := hcont r hr δ hδ
    exact ⟨U, hU, fun p q hp hq => (hc q p hq hp).mono fun _ he =>
      FilteredClass.minmax_le_of_continuation he⟩)
  exact ⟨m, fun q hq => hcrit ⟨q,hq⟩ (hm ⟨q,hq⟩), hosc⟩

end Submission.Obl.Weinstein__rationalFloerSpectralLevels
