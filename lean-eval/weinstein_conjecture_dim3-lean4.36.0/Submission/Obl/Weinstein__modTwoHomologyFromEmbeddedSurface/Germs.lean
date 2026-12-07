import Submission.Lib.SmoothGoodCover
import Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface.Realize

/-! # The edge cocycle of the two local fillings of a cycle -/

namespace Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface

open Set Filter Topology Function
open scoped Manifold ContDiff
open Submission.Lib.ModTwoCech

variable {M : Type*} [TopologicalSpace M] {A : Type*}

/-- A local representative of a sheet on a compact set. The numerical label of a sheet
can be chosen independently at each point. -/
def LocallyRepresented (valid : M → A → Prop) (label : M → A → ZMod 2)
    (K : Set M) (s : M → ZMod 2) : Prop :=
  ∀ x ∈ K, ∃ c : A, ∀ᶠ y in 𝓝[K] x, valid y c ∧ label y c = s y

private lemma two_add_cancel (a b : ZMod 2) : a + b + b = a := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem cocycle_of_two_local_sheets (z : H2 M) (V : Cover M) (hg : V.IsGood)
    (valid : M → A → Prop) (label : M → A → ZMod 2)
    (equal_near : ∀ x c d, valid x c → valid x d → label x c = label x d →
      ∀ᶠ y in 𝓝 x, label y c = label y d)
    (c : Fin V.size → ZMod 2 → A)
    (hc : ∀ i, ∀ y ∈ V.patch i, ∀ k, valid y (c i k) ∧ label y (c i k) = k + label y (c i 0))
    (desc : ∀ K, IsCompact K → ∀ s, LocallyRepresented valid label K s →
      z ∈ (inclusion Kᶜ).range) :
    ∃ a : Fin V.size → Fin V.size → ZMod 2,
      (∀ i j k, (V.patch i ∩ V.patch j ∩ V.patch k).Nonempty → a j k + a i j = a i k) ∧
      ControlsSupport z V.patch a := by
  classical
  let v i x := label x (c i 0)
  let diff i j x := v i x + v j x
  have hcst i j : ∃ a : ZMod 2, ∀ x ∈ V.patch i ∩ V.patch j, diff i j x = a := by
    let T := V.patch i ∩ V.patch j
    by_cases hn : T.Nonempty
    · have hset : (⋂ l ∈ ({i,j} : Finset (Fin V.size)), V.patch l) = T := by simp [T]
      have hgood := hg _ (Finset.insert_nonempty i {j}) (hset ▸ hn)
      rw [hset] at hgood
      let := hgood
      have hconn : IsPreconnected T := isPreconnected_iff_preconnectedSpace.mpr inferInstance
      have hcont : ContinuousOn (diff i j) T := by
        intro x hx
        let b := diff i j x
        have hEq : label x (c i b) = label x (c j 0) := by
          rw [(hc i x hx.1 b).2]
          change (v i x + v j x) + v i x = v j x
          rw [add_comm (v i x), two_add_cancel]
        have he := equal_near x _ _ (hc i x hx.1 b).1 (hc j x hx.2 0).1 hEq
        apply (continuousWithinAt_const (b := b)).congr_of_eventuallyEq
        · filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyt
          have he' : b + v i y = v j y := ((hc i y hyt.1 b).2).symm.trans hy
          change v i y + v j y = b
          rw [add_comm, ← he', two_add_cancel]
        · rfl
      obtain ⟨x, hx⟩ := hn
      exact ⟨_, fun y hy => hconn.constant hcont hy hx⟩
    · exact ⟨0, fun x hx => (hn ⟨x, hx⟩).elim⟩
  choose a ha using hcst
  refine ⟨a, ?_, ?_⟩
  · rintro i j k ⟨x, hij, hk⟩
    rw [← ha j k x ⟨hij.2,hk⟩, ← ha i j x hij, ← ha i k x ⟨hij.1,hk⟩]
    dsimp [diff]
    rw [show v j x + v k x + (v i x + v j x) = (v k x + v i x) + v j x + v j x by abel,
      two_add_cancel, add_comm]
  · intro K hK b hb hab
    choose idx hidx using V.cover
    let s x := b (idx x) x + v (idx x) x
    have hs i y (hy : y ∈ V.patch i ∩ K) : b i y + v i y = s y := by
      have h := (hab i (idx y) y ⟨⟨hy.1, hidx y⟩, hy.2⟩).trans
        (ha i (idx y) y ⟨hy.1, hidx y⟩).symm
      change b (idx y) y + b i y = v i y + v (idx y) y at h
      change b i y + v i y = b (idx y) y + v (idx y) y
      calc
        _ = b i y + ((b (idx y) y + b i y) + v (idx y) y) := by rw [h, two_add_cancel]
        _ = b (idx y) y + v (idx y) y + b i y + b i y := by abel
        _ = _ := two_add_cancel _ _
    apply desc K hK s
    intro x hx
    let i := idx x
    refine ⟨c i (b i x), ?_⟩
    have hxi : x ∈ V.patch i := hidx x
    filter_upwards [((V.isOpen_patch i).eventually_mem hxi).filter_mono nhdsWithin_le_nhds,
      hb i x ⟨hxi, hx⟩, self_mem_nhdsWithin] with y hy hby hyK
    rw [← hby]
    exact ⟨(hc i y hy _).1, ((hc i y hy _).2).trans (hs i y ⟨hy, hyK⟩)⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [ChartedSpace H M] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

include I in
/-- Local choices of the two fillings give constant sign transitions on a good refinement.
A section over a compact set then gives a representative cycle on its complement. -/
theorem exists_support_cocycle_of_local_fillings (z : H2 M)
    (valid : M → A → Prop) (label : M → A → ZMod 2)
    (equal_near : ∀ x c d, valid x c → valid x d → label x c = label x d →
      ∀ᶠ y in 𝓝 x, label y c = label y d)
    (local_pair : ∀ x, ∃ c : ZMod 2 → A, ∀ᶠ y in 𝓝 x, ∀ k,
      valid y (c k) ∧ label y (c k) = k + label y (c 0))
    (desc : ∀ K, IsCompact K → ∀ s, LocallyRepresented valid label K s →
      z ∈ (inclusion Kᶜ).range) :
    ∃ (V : Cover M) (a : Fin V.size → Fin V.size → ZMod 2),
      (∀ i j k, (V.patch i ∩ V.patch j ∩ V.patch k).Nonempty → a j k + a i j = a i k) ∧
      ControlsSupport z V.patch a := by
  classical
  choose c hv using local_pair
  choose O hO ho hxO using fun x => mem_nhds_iff.mp (hv x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O ho
    (fun x _ => mem_iUnion.mpr ⟨x, hxO x⟩)
  let e := (Fintype.equivFin t).symm
  let U : Cover M := ⟨_, fun i => O (e i), fun i => ho _, fun x => by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨e.symm ⟨p,hp⟩, by simpa using hxp⟩⟩
  obtain ⟨V, r, hsub, hg⟩ := Submission.Lib.SmoothGoodCover.exists_good_refinement I U
  exact ⟨V, cocycle_of_two_local_sheets z V hg valid label equal_near (fun i => c (e (r i)))
    (fun i y hy => hO _ (hsub i hy)) desc⟩

end Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface
