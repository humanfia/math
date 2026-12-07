import Submission.Obl.Weinstein__genericGradedActionBranches.SmallPerturbation

/-! # Finite action lists under translation of the coupling -/

noncomputable section

namespace Submission.Obl.Weinstein__genericGradedActionBranches

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def action (h : OneForm I (M := M)) (r : ℝ) (u : Configuration I M) : ℝ :=
  (charge g h u - r * energy g 0 u) / 2

/-- A real-scale list records nearby values at every irreducible of certified degree d. -/
def LocalList (h : OneForm I (M := M)) (d : ℤ) (r : ℝ) : Prop :=
  ∃ (k : ℕ) (v : Fin k → C(ℝ,ℝ)) (p : Fin k → Configuration I M),
    Function.Injective (fun i => v i r) ∧
    (∀ i, Solves g h r (p i) ∧ (∀ j, HasGrading g r (p i) j → j = d) ∧
      v i r = action g h r (p i) ∧ HasDerivAt (⇑(v i)) (-(energy g 0 (p i))/2) r) ∧
    ∀ᶠ s in 𝓝 r, ∀ w, Solves g h s w → w.spinor ≠ 0 → HasGrading g s w d →
      ∃ i, action g h s w = v i s

def GradedTail (h : OneForm I (M := M)) : Prop :=
  ∀ d : ℤ, ∃ (S : Set ℝ) (T : ℝ), (∀ x y, (S ∩ Icc x y).Finite) ∧
    ∀ r, T < r → r ∉ S → LocalList g h d r

variable [FiniteDimensional ℝ E] [BorelSpace M] [CompactSpace M]

theorem localList_translate (h : OneForm I (M := M)) (d : ℤ) {r t : ℝ}
    (hr : 0 < r) (hrt : 0 < r+t) (hl : LocalList g h d (r+t)) :
    LocalList g (h + (-(t/2)) • a) d r := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨k, v, p, hv, hp, hcover⟩ := hl
  let shift : C(ℝ,ℝ) := ⟨fun s => s+t, continuous_id.add_const t⟩
  let v' (i : Fin k) := (v i).comp shift
  let p' (i : Fin k) := rescale (r+t) r (p i)
  have hf (s : ℝ) : (s - (s+t))/2 = -(t/2) := by ring
  have hb (s : ℝ) : h + (-(t/2)) • a + (((s+t)-s)/2) • a = h := by
    have e : ((s+t)-s)/2 = t/2 := by ring
    rw [e]
    ext x w
    change h x w + (-(t/2)) * a x w + (t/2) * a x w = h x w
    ring
  refine ⟨k, v', p', hv, fun i => ?_, ?_⟩
  · obtain ⟨hsol, hgr, hval, hder⟩ := hp i
    have hsol' := solves_rescale g hrt hr hsol
    rw [hf] at hsol'
    have hval' := action_rescale g h (r+t) r (p i)
    rw [hf] at hval'
    exact ⟨hsol', fun j hj => hgr j ((hasGrading_rescale g hrt hr _ _).mp hj),
      hval.trans hval'.symm, by
        change HasDerivAt ((v i) ∘ fun s => s+t) (-(energy g 0 (p i))/2) r
        simpa only [id_eq, mul_one] using
          hder.comp r ((hasDerivAt_id r).add_const t)⟩
  · have htend : Tendsto (fun s : ℝ => s+t) (𝓝 r) (𝓝 (r+t)) := (continuous_id.add_const t).continuousAt
    filter_upwards [htend.eventually hcover, lt_mem_nhds hr,
      htend.eventually (lt_mem_nhds hrt)] with s hc hs hst
    intro w hw hne hd
    have hw' := solves_rescale g hs hst hw
    rw [hb] at hw'
    obtain ⟨i, hi⟩ := hc _ hw' (spinor_rescale_ne hs hst hne)
      ((hasGrading_rescale g hs hst _ _).mpr hd)
    have hval := action_rescale g (h + (-(t/2)) • a) s (s+t) w
    rw [hb] at hval
    exact ⟨i, hval.symm.trans hi⟩

theorem gradedTail_translate {h : OneForm I (M := M)} (hg : GradedTail g h) {t : ℝ} (ht : 0 < t) :
    GradedTail g (h + (-(t/2)) • a) := by
  intro d
  obtain ⟨S, T, hfin, hlist⟩ := hg d
  let S' := (fun s : ℝ => s+t) ⁻¹' S
  refine ⟨S', max 1 (T-t), fun x y => ?_, fun r hr hout => ?_⟩
  · have hsub : S' ∩ Icc x y ⊆ (fun s : ℝ => s+t) ⁻¹' (S ∩ Icc (x+t) (y+t)) :=
      fun z hz => ⟨hz.1, add_le_add_left hz.2.1 _, add_le_add_left hz.2.2 _⟩
    exact ((hfin (x+t) (y+t)).preimage (add_left_injective t).injOn).subset hsub
  · have hr₀ := (le_max_left 1 (T-t)).trans_lt hr
    have hrT := (le_max_right 1 (T-t)).trans_lt hr
    exact localList_translate g h d (by linarith) (by linarith) (hlist (r+t) (by linarith) hout)

/-- Choose one perturbation satisfying both rational regularity and the local lists. -/
theorem rational_and_branches_of_ae {ε : ℝ} (hε : 0 < ε)
    {h : OneForm I (M := M)} (hsmall : g.frame.Small h (ε/2))
    (hreg : ∀ᵐ r : ℝ, 1 < r → RegularIrreducibles g h r) (hg : GradedTail g h) :
    ∃ k : OneForm I (M := M), g.frame.Small k ε ∧
      (∀ q : ℚ, 1 < (q : ℝ) → RegularIrreducibles g k q) ∧ GradedTail g k := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨t, ht, hsmall', hreg'⟩ := rational_regular_of_ae g hε zero_lt_one hsmall hreg
  exact ⟨_, hsmall', hreg', gradedTail_translate g hg ht.1⟩

end Submission.Obl.Weinstein__genericGradedActionBranches
