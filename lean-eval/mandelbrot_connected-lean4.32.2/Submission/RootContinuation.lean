import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Topology.Separation.Regular

open Polynomial Set Topology
open scoped unitInterval

namespace Submission.RootContinuation

/-- The total zero locus of a family of complex polynomials parametrized by
the unit interval. -/
abbrev RootSpace (q : I → ℂ[X]) :=
  {x : I × ℂ // (q x.1).eval x.2 = 0}

def rootTime {q : I → ℂ[X]} : RootSpace q → I :=
  fun x ↦ x.1.1

def rootValue {q : I → ℂ[X]} : RootSpace q → ℂ :=
  fun x ↦ x.1.2

theorem continuous_rootTime {q : I → ℂ[X]} :
    Continuous (rootTime (q := q)) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_rootValue {q : I → ℂ[X]} :
    Continuous (rootValue (q := q)) :=
  continuous_snd.comp continuous_subtype_val

/-- If roots of nearby members can always be found near a given root, then
the time projection of the total zero locus is an open map. -/
theorem isOpenMap_rootTime_of_eventually_exists_root_near
    {q : I → ℂ[X]}
    (hnear : ∀ x : RootSpace q, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝 (rootTime x),
        ∃ z : ℂ, (q t).eval z = 0 ∧ dist z (rootValue x) < ε) :
    IsOpenMap (rootTime (q := q)) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro t ht
  rcases ht with ⟨x, hxU, rfl⟩
  obtain ⟨ε, hε, hball⟩ :=
    (Metric.isOpen_iff.mp hU) x hxU
  have hhalf : 0 < ε / 2 := half_pos hε
  filter_upwards
      [hnear x (ε / 2) hhalf,
        Metric.ball_mem_nhds (rootTime x) hhalf] with
      s hsroot hstime
  rcases hsroot with ⟨z, hzroot, hzdist⟩
  have hstime' : dist s (rootTime x) < ε / 2 := by
    simpa only [Metric.mem_ball] using hstime
  refine ⟨⟨(s, z), hzroot⟩, ?_, rfl⟩
  apply hball
  change dist (s, z) ((x : I × ℂ)) < ε
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · exact hstime'.trans (half_lt_self hε)
  · exact hzdist.trans (half_lt_self hε)

/-- In a compact total zero locus with open time projection, the connected
component of every root reaches the initial fiber. -/
theorem connectedComponent_meets_zero {q : I → ℂ[X]}
    [CompactSpace (RootSpace q)]
    (hopen : IsOpenMap (rootTime (q := q))) (x : RootSpace q) :
    ∃ y ∈ connectedComponent x, rootTime y = 0 := by
  let F : Set (RootSpace q) := {y | rootTime y = 0}
  have hFcompact : IsCompact F := by
    apply IsClosed.isCompact
    exact isClosed_singleton.preimage continuous_rootTime
  have hfinite :
      ∀ u : Finset
          {A : Set (RootSpace q) // IsClopen A ∧ x ∈ A},
        (F ∩ ⋂ A ∈ u, (A : Set (RootSpace q))).Nonempty := by
    intro u
    let U : Set (RootSpace q) :=
      ⋂ A ∈ u, (A : Set (RootSpace q))
    have hUclopen : IsClopen U :=
      isClopen_biInter_finset fun A _ ↦ A.2.1
    have hxU : x ∈ U := by
      exact mem_iInter₂.mpr fun A _ ↦ A.2.2
    have hUcompact : IsCompact U :=
      hUclopen.isClosed.isCompact
    have himage_clopen :
        IsClopen (rootTime '' U) := by
      constructor
      · exact (hUcompact.image continuous_rootTime).isClosed
      · exact hopen U hUclopen.isOpen
    have himage_univ : rootTime '' U = Set.univ :=
      himage_clopen.eq_univ ⟨rootTime x, x, hxU, rfl⟩
    have hzero : (0 : I) ∈ rootTime '' U := by
      rw [himage_univ]
      exact mem_univ _
    rcases hzero with ⟨y, hyU, hyzero⟩
    exact ⟨y, hyzero, hyU⟩
  have hinter :=
    hFcompact.inter_iInter_nonempty
      (fun A :
        {A : Set (RootSpace q) // IsClopen A ∧ x ∈ A} ↦
          (A : Set (RootSpace q)))
      (fun A ↦ A.2.1.isClosed) hfinite
  rw [← connectedComponent_eq_iInter_isClopen x] at hinter
  rcases hinter with ⟨y, hyF, hycomponent⟩
  exact ⟨y, hycomponent, hyF⟩

end Submission.RootContinuation
