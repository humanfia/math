import Submission.P2M.Context_c61ac82846ca43e79611e4147b8e000a
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_initialPhase_locally_injective
import Mathlib.Topology.Constructions
                                                                                                   
                                     

open Geometry.Equichordal Set Filter Topology

private theorem drop_continuous {B : Type*} [TopologicalSpace B]
    (b : ℂ) (φ : B → CP2) (n : ℕ) :
    Continuous (anchoredHistoryDrop (b := b) (φ := φ) n) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_apply i.succ).comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))

theorem _root_.P2M_Sol_779c7c86b2334435ac8279d34f63ac8c.solution {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
    (b : ℂ) (φ : B → CP2) (hφ : Function.Injective φ)
    (s : Set (CartesianProjectiveArrow b))
    (hs : IsLocalHomeomorphOn (fun a : CartesianProjectiveArrow b => a.val.1) s)
    (n : ℕ) (H : X → AnchoredProjectiveHistory b φ n) (hH : Continuous H)
    (hnon : ∀ x, ¬ ∀ᶠ y in 𝓝 x,
      anchoredHistoryParameter (H y) = anchoredHistoryParameter (H x))
    (hdense : Dense {x : X | ∀ i : Fin n,
      (⟨(anchoredHistoryPhase (H x) i.castSucc, anchoredHistoryPhase (H x) i.succ),
        (H x).val.2.property i⟩ : CartesianProjectiveArrow b) ∈ s}) :
    ∀ i : Fin (n + 1), ∀ x : X, ¬ ∀ᶠ y in 𝓝 x,
      anchoredHistoryPhase (H y) i = anchoredHistoryPhase (H x) i := by
  have hzero (n : ℕ) (H : X → AnchoredProjectiveHistory b φ n)
      (hH : Continuous H)
      (hnon : ∀ x, ¬ ∀ᶠ y in 𝓝 x,
        anchoredHistoryParameter (H y) = anchoredHistoryParameter (H x))
      (hdense : Dense {x : X | ∀ i : Fin n,
        (⟨(anchoredHistoryPhase (H x) i.castSucc, anchoredHistoryPhase (H x) i.succ),
          (H x).val.2.property i⟩ : CartesianProjectiveArrow b) ∈ s}) :
      ∀ x : X, ¬ ∀ᶠ y in 𝓝 x,
        anchoredHistoryPhase (H y) 0 = anchoredHistoryPhase (H x) 0 := by
    intro x hconst
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hconst
    obtain ⟨y, hygood, hyU⟩ := hdense.exists_mem_open hUopen ⟨x, hxU⟩
    obtain ⟨V, hVopen, hyV, hVinj⟩ :=
      anchored_projective_history_initialPhase_locally_injective b φ hφ s hs n (H y) hygood
    apply hnon y
    filter_upwards [hUopen.mem_nhds hyU, hH.continuousAt (hVopen.mem_nhds hyV)] with z hzU hzV
    exact congrArg anchoredHistoryParameter
      (hVinj hzV hyV ((hUsub hzU).trans (hUsub hyU).symm))
  induction n with
  | zero =>
    intro i
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    exact hzero 0 H hH hnon hdense
  | succ n ih =>
    intro i
    induction i using Fin.cases with
    | zero => exact hzero (n + 1) H hH hnon hdense
    | succ i =>
      let G : X → AnchoredProjectiveHistory b φ n := anchoredHistoryDrop n ∘ H
      have hG : Continuous G := (drop_continuous b φ n).comp hH
      have hGnon : ∀ x, ¬ ∀ᶠ y in 𝓝 x,
          anchoredHistoryParameter (G y) = anchoredHistoryParameter (G x) := hnon
      have hGdense : Dense {x : X | ∀ j : Fin n,
          (⟨(anchoredHistoryPhase (G x) j.castSucc, anchoredHistoryPhase (G x) j.succ),
            (G x).val.2.property j⟩ : CartesianProjectiveArrow b) ∈ s} := by
        apply hdense.mono
        intro x hx j
        exact hx j.succ
      exact ih G hG hGnon hGdense i

