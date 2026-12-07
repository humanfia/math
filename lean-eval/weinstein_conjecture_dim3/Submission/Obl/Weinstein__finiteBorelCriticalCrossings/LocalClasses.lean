import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.FiltrationAlgebra
import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.FiberLayers

/-! Reference persistence and sample detection in the same positive degree. -/

noncomputable section

namespace Submission.Obl.Weinstein__finiteBorelCriticalCrossings

open Set FamilyIndex CappedSystem MorseFiltration FiberLayers
open Submission.Lib.FiniteBorelFiltration Submission.Lib.FiniteMorseApproximation
open Submission.Lib.ModTwoRectangleHomology.BoxShell

variable {Q : Type*} (P : Family Q) {L C H V : ℝ} (iso : P.Isolated L C) (D : Collars P L C)
  {N k : ℕ} {e i : ℤ} (deg : SignedDegrees.Tests P.referenceIndex (Module.finrank ℝ P.Space) e i N k)
  (test : P.IndexTests L V H e i)

include deg test

theorem reference_of_layers (hH : 0 ≤ H) (hV : H+1 < V)
    (t : unitInterval) (ht : t ∈ P.good) :
    Nonempty ((system P iso D N).Reference (t,0) (H+1) V (k+1)) := by
  let p : Parameter := (t,0)
  let f := P.action L p
  let W := H+1
  let A := (system P iso D N).filtration p
  obtain ⟨x,hx,hfix,hab,hunique,hpar,hdeg⟩ := test.reference t ht
  have reg (y) (hy : P.LowCritical L V p y) : regularOrbit f y :=
    test.regular t ht 0 (Or.inl rfl) y hy
  have filt (lo : Option ℝ) (v : ℝ) (hv : v ≤ V) (hl : ∀ u, lo = some u → u < v) :
      Nonempty (Layers P iso D N p lo v) :=
    layers P iso D N deg.pos p hl (fun y hy => reg y ⟨hy.1,hy.2.1,hy.2.2.trans hv⟩)
  have hxabs : |f x| ≤ H := hab
  obtain ⟨hxl,hxu⟩ := abs_le.mp hxabs
  have free_exact (y : P.Space) (hy : P.LowCritical L V p y) (hne : y ≠ x)
      (n : ℕ) (hlo : k+1 ≤ n) (hhi : n ≤ k+3) : (model P N).localExact f y n := by
    have hfree : y.2 ≠ 0 := fun h => hne (hunique y hy h)
    by_contra hn
    exact deg.unit _ (SignedDegrees.index_bound f y) (test.unit_free t ht y hy hfree) n hlo hhi
      (free P iso N deg.pos p (by omega) hy.2.1 (reg y hy) hfree hn)
  have group := fixed P iso N deg.pos p (x := x) (n := k+2) (by omega)
    hx.2.1 (reg x hx) hfix
  have hfdeg := deg.fixed _ (SignedDegrees.index_bound f x) hpar hdeg
  have hnon := group.1.mpr (by exact_mod_cast hfdeg)
  obtain ⟨middle⟩ := filt none W hV.le (by simp)
  have hexRank := Band.distinguished middle hx.1 hx.2.1 (x := x) (k := k)
    ⟨by simp,by dsimp [W]; linarith⟩ hfix hnon group.2
    (fun y hK hc hi hne n hlo hhi => free_exact y ⟨hK,hc,hi.2.trans hV.le⟩ hne n hlo hhi)
  change (¬ ExactPair (A.sublevel W) A.exit (k+2)) ∧ RankPair (A.sublevel W) A.exit (k+2) at hexRank
  obtain ⟨z,hcycle,hnW⟩ := IsConcreteLE.not_le_iff_exists.mp hexRank.1
  have negW : -W ≤ V := by dsimp [W]; linarith
  obtain ⟨lower⟩ := filt none (-W) negW (by simp)
  have low_exact : ExactPair (A.sublevel (-W)) A.exit (k+2) := by
    apply Band.exact_band lower (by omega)
    intro y hK hc hi
    apply free_exact y ⟨hK,hc,hi.2.trans negW⟩ _ _ (by omega) (by omega)
    intro he
    have hh : f x ≤ -W := he ▸ hi.2
    dsimp [W] at hh
    linarith
  obtain ⟨upper⟩ := filt (some W) V le_rfl (by simpa using hV)
  have high_exact : ExactPair (A.sublevel V) (A.sublevel W) (k+3) := by
    apply Band.exact_band upper (by omega)
    intro y hK hc hi
    apply free_exact y ⟨hK,hc,hi.2⟩ _ _ (by omega) (by omega)
    intro he
    have hh : W < f x := he ▸ hi.1 W rfl
    dsimp [W] at hh
    linarith
  refine ⟨⟨z,hcycle,?_,?_,hexRank.2⟩⟩
  · exact fun hb => hnW (reflects (A.exit_subset W) high_exact hcycle.1 hb)
  · exact fun _ hz => A.bounds_mono negW _ (low_exact hz)

theorem sample_of_layers (hV : H+C+2 ≤ V) (t : unitInterval) (ht : t ∈ P.good) (q : Q)
    (c : ℝ) (hc : |c| ≤ H+C+1)
    (det : Detected ((system P iso D N).filtration (t,P.sample q)) (k+1) c) :
    ∃ x, P.FreePoint L (grading e i) t q x ∧ c = P.action L (t,P.sample q) x := by
  let p : Parameter := (t,P.sample q)
  let f := P.action L p
  let S : Set ℝ := f '' {x | P.FreePoint L (grading e i) t q x ∧ f x ≤ V}
  have reg (x) (hx : P.LowCritical L V p x) : regularOrbit f x :=
    test.regular t ht (P.sample q) (Or.inr ⟨q,rfl⟩) x hx
  have filt (lo : Option ℝ) (v : ℝ) (hv : v ≤ V) (hl : ∀ u, lo = some u → u < v) :
      Nonempty (Layers P iso D N p lo v) :=
    layers P iso D N deg.pos p hl (fun y hy => reg y ⟨hy.1,hy.2.1,hy.2.2.trans hv⟩)
  obtain ⟨whole⟩ := filt none V le_rfl (by simp)
  have finite : S.Finite := (Band.finite_values whole (SelectorSlope.action_invariant P iso p)).subset
    (Set.image_mono (fun _ hx => ⟨hx.1.1,hx.1.2.2.1,hx.2⟩))
  have belongs : c ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min (ε/2) 1
    have hδ : 0 < δ := lt_min (by linarith) one_pos
    have hδ₁ : δ ≤ 1 := min_le_right _ _
    have hv : c+δ ≤ V := by linarith [(abs_le.mp hc).2]
    obtain ⟨band⟩ := filt (some (c-δ)) (c+δ) hv (by simp; linarith)
    have hband := det δ ⟨hδ,hδ₁⟩
    have exists_active : ∃ x, x ∈ P.block ∧ critical f x ∧ inBand (some (c-δ)) (c+δ) (f x) ∧
        ¬ (model P N).localExact f x (k+2) := by
      by_contra! none
      exact hband (Band.exact_band band (by omega) none)
    obtain ⟨x,hK,hcrit,hi,hn⟩ := exists_active
    have hlow : P.LowCritical L V p x := ⟨hK,hcrit,hi.2.trans hv⟩
    have hfree : x.2 ≠ 0 := by
      intro hfix
      have hf := (fixed P iso N deg.pos p (by omega) hcrit (reg x hlow) hfix).1.mp hn
      apply deg.sampleFixed _ (test.sample_fixed t ht q x hlow hfix)
      exact_mod_cast hf
    have hfd := free P iso N deg.pos p (by omega) hcrit (reg x hlow) hfree hn
    have he := deg.sampleFree _ (SignedDegrees.index_bound f x) (by exact_mod_cast hfd)
    refine ⟨f x,⟨x,⟨⟨hK,hfree,hcrit,he⟩,hlow.2.2⟩,rfl⟩,?_⟩
    have hl := hi.1 (c-δ) rfl
    rw [Real.dist_eq,abs_lt]
    have hd : δ ≤ ε/2 := min_le_left _ _
    have hu := hi.2
    constructor <;> linarith
  rw [finite.isClosed.closure_eq] at belongs
  obtain ⟨x,hx,hval⟩ := belongs
  exact ⟨x,hx.1,hval.symm⟩

end Submission.Obl.Weinstein__finiteBorelCriticalCrossings
