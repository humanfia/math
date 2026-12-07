import Submission.P2M.Context_a64e44c4f26b40f688f9a4fc38619cbd
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
                                                  
                                         
                                          

open Set Topology Filter

theorem _root_.P2M_Sol_0cd938d706d4495ea90a2b066d9107d3.solution {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    (f : X → X) (hf : Continuous f) (a : X) (ha : f a = a)
    (hattract : ∀ K : Set X, IsCompact K → ∀ U ∈ 𝓝 a,
      ∀ᶠ n : ℕ in atTop, MapsTo (f^[n]) K U)
    (U : Set X) (hU : IsOpen U) (haU : a ∈ U) :
    let V := {x : X | ∀ n : ℕ, f^[n] x ∈ U}
    IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ MapsTo f V V ∧
      ∀ K : Set X, IsCompact K → ∀ᶠ n : ℕ in atTop, MapsTo (f^[n]) K V := by
  let V := {x : X | ∀ n : ℕ, f^[n] x ∈ U}
  have htail (K : Set X) (hK : IsCompact K) :
      ∀ᶠ n : ℕ in atTop, MapsTo (f^[n]) K V := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hattract K hK U (hU.mem_nhds haU))
    apply eventually_atTop.mpr
    refine ⟨N, fun n hn x hx k => ?_⟩
    simpa only [Function.iterate_add_apply] using
      hN (k + n) (by omega) hx
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hattract K hK U (hU.mem_nhds haU))
    have hfinite : ∀ᶠ y in 𝓝 x, ∀ i : Fin N, f^[i.val] y ∈ U := by
      apply eventually_all.mpr
      intro i
      exact (hf.iterate i.val).continuousAt.eventually (hU.mem_nhds (hx i.val))
    filter_upwards [hxK, hfinite] with y hyK hy n
    by_cases hn : n < N
    · exact hy ⟨n, hn⟩
    · exact hN n (Nat.le_of_not_gt hn) hyK
  refine ⟨hV, ?_, fun x hx => hx 0, ?_, htail⟩
  · intro n
    have hn : f^[n] a = a := Function.IsFixedPt.iterate ha n
    rwa [hn]
  · intro x hx n
    simpa only [Function.iterate_succ_apply] using hx (n + 1)

