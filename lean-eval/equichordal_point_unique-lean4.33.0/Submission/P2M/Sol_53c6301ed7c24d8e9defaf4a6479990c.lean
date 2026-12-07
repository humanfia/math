import Submission.P2M.Context_0c358bd4f45a405397745d1c265791b9
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_nonexceptional_fiber_cardinality
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Mathlib.Topology.DiscreteSubset
                                                                       
                                                                                              
                                                                          
                                                                            
                                      

open Geometry.Equichordal Set Metric Filter Topology

private lemma eventually_eq_of_finite_range {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {f : X → Y} {a : X} (hf : ContinuousAt f a) {S : Set Y}
    (hS : S.Finite) (hmem : ∀ᶠ x in 𝓝 a, f x ∈ S) :
    ∀ᶠ x in 𝓝 a, f x = f a := by
  have hnot : (S \ {f a})ᶜ ∈ 𝓝 (f a) :=
    (hS.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hf.preimage_mem_nhds hnot, hmem] with x hx hm
  by_contra hn
  exact hx ⟨hm, hn⟩

theorem _root_.P2M_Sol_53c6301ed7c24d8e9defaf4a6479990c.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    {X : Type*} [TopologicalSpace X]
    (H : X → BoundaryAnchoredHistory D n) (hH : Continuous H)
    (hordinary : Dense {x : X | (H x).IsOrdinary})
    (hparameter : ∀ x : X, ¬ ∀ᶠ y in 𝓝 x,
      anchoredHistoryParameter (H y) = anchoredHistoryParameter (H x)) :
    ∀ (i : Fin (n + 1)) (x : X), ¬ ∀ᶠ y in 𝓝 x,
      anchoredHistoryPhase (H y) i = anchoredHistoryPhase (H x) i := by
  let : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  have hphase (i : Fin (n + 1)) : Continuous (fun x => anchoredHistoryPhase (H x) i) := by
    have hval : Continuous (fun x => (H x).val) := continuous_subtype_val.comp hH
    exact (continuous_apply i).comp (continuous_subtype_val.comp hval.snd)
  have hanchor : Function.Injective (boundaryHistoryAnchor D) := by
    intro z w heq
    apply Subtype.ext
    apply D.B.Φs_injective (ball_subset_ball D.r_lt_pair.le z.property)
      (ball_subset_ball D.r_lt_pair.le w.property)
    exact (cartesian_projective_affine_chart (cfg.b : ℂ)).1.injective heq
  intro i x hi
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hi
  obtain ⟨y, hyord, hyU⟩ := hordinary.exists_mem_open hU ⟨x, hxU⟩
  have hforward : ∀ j : Fin (n + 1),
      (∀ᶠ z in 𝓝 y, anchoredHistoryPhase (H z) j = anchoredHistoryPhase (H y) j) →
      ∀ᶠ z in 𝓝 y, anchoredHistoryParameter (H z) = anchoredHistoryParameter (H y) := by
    intro j
    induction j using Fin.reverseInduction with
    | last =>
      intro hj
      filter_upwards [hj] with z hz
      apply hanchor
      exact (H z).property.symm.trans (hz.trans (H y).property)
    | cast j ih =>
      intro hj
      apply ih
      obtain ⟨p, hp, hpr, _⟩ := hyord j.castSucc
      have hpne : (![p.1, p.2, (1 : ℂ)] : Fin 3 → ℂ) ≠ 0 := by
        intro h
        simpa using congrFun h 2
      have hfinite : {q : CP2 | CartesianProjectiveRelation (cfg.b : ℂ)
          (anchoredHistoryPhase (H y) j.castSucc) q}.Finite := by
        rw [hp]
        apply (cartesian_projective_nonexceptional_fiber_cardinality
          (cfg.b : ℂ) ![p.1, p.2, 1] hpne ?_ ?_).1
        · change ¬ (p.1 = (cfg.b : ℂ) * 1 ∧ p.2 = 0)
          rintro ⟨h1, h2⟩
          apply hpr
          rw [mul_one] at h1
          rw [h1, h2]
          ring
        · simp
      apply eventually_eq_of_finite_range (hphase j.succ).continuousAt hfinite
      filter_upwards [hj] with z hz
      have harrow := (H z).val.2.property j
      change CartesianProjectiveRelation (cfg.b : ℂ)
        (anchoredHistoryPhase (H z) j.castSucc) (anchoredHistoryPhase (H z) j.succ) at harrow
      change CartesianProjectiveRelation (cfg.b : ℂ)
        (anchoredHistoryPhase (H y) j.castSucc) (anchoredHistoryPhase (H z) j.succ)
      rw [hz] at harrow
      exact harrow
  apply hparameter y
  apply hforward i
  apply eventually_of_mem (hU.mem_nhds hyU)
  intro z hz
  exact (hUsub hz).trans (hUsub hyU).symm

