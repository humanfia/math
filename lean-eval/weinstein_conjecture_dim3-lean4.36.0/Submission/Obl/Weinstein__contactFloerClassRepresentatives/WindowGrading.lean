import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedEnergy

/-! Existence of a window grading along the straight Hessian path of a solution. -/

namespace Submission.Obl.Weinstein__contactFloerClassRepresentatives

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Set Filter
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} {g : Background a c}
  {h : OneForm I (M := M)} {r : ℝ} {u : Configuration I M}

/-- Local paired gaps from o018 supply all intervals in a certificate for HasGrading. -/
theorem exists_solution_grading (hu : Solves g h r u) : ∃ j : ℤ, HasGrading g r u j := by
  have hpot : Continuous (g.frame.components u.potential) :=
    continuous_pi fun j =>
      Submission.Obl.Weinstein__framedPrimitivePairing.continuous_frame_component g u.potential j
  obtain ⟨hcut, _⟩ := Weinstein.hessianSpectralWindows E H I M a c g r
    (fun _ => u) Prod.fst (fun _ => hu.1) (hpot.comp continuous_snd)
    (hu.1.continuous.comp continuous_snd) continuous_fst
  -- Use the subdivision argument of o008/s005, SpectralWindows.exists_cover.
  let U (w : ℝ) := interior {y : Icc (0 : ℝ) 1 |
    0 < w ∧ inGap g r u y w ∧ inGap g r u y (-w)}
  have hcover : univ ⊆ ⋃ w, U w := by
    intro t _
    obtain ⟨w, hw, hnear⟩ := hcut ((t : ℝ), 0)
    refine mem_iUnion.mpr ⟨w, mem_interior_iff_mem_nhds.mpr ?_⟩
    have he : Continuous (fun y : Icc (0 : ℝ) 1 => ((y : ℝ), (0 : ℝ))) :=
      continuous_subtype_val.prodMk continuous_const
    filter_upwards [(he.tendsto t).eventually hnear] with y hy using ⟨hw, hy⟩
  obtain ⟨s, hzero, hmono, ⟨n, hone⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc zero_le_one (c := U) (fun _ => isOpen_interior) hcover
  choose w hw using hsub
  refine ⟨_, n, fun i => s i.val, fun i => w i.val, hzero, hone n le_rfl,
    fun _ _ hij => hmono hij, ?_, rfl⟩
  intro i
  have hleft : s i.val ∈ Icc (s i.val) (s (i.val + 1)) :=
    left_mem_Icc.mpr (hmono (Nat.le_succ _))
  refine ⟨(interior_subset (hw i.val hleft)).1, ?_⟩
  intro t ht
  let y : Icc (0 : ℝ) 1 := ⟨t, (s i.val).2.1.trans ht.1, ht.2.trans (s (i.val+1)).2.2⟩
  exact (interior_subset (hw i.val (show y ∈ _ from ht))).2

/-- Identifying the integer of every valid cover now yields a graded solution. -/
theorem solution_grading_of_identification (hu : Solves g h r u) {d : ℤ}
    (hid : ∀ j : ℤ, HasGrading g r u j → j = d) : HasGrading g r u d := by
  obtain ⟨j, hj⟩ := exists_solution_grading hu
  exact hid j hj ▸ hj

end Submission.Obl.Weinstein__contactFloerClassRepresentatives
