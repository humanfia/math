import Submission.Obl.Piccirillo__traceOfKirbyReductions.RationalMotion
import Submission.Obl.Piccirillo__traceOfKirbyReductions.TriangleContraction

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Filter Metric LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.KirbyMeridians Submission.Lib.MarkedHandles
open Submission.Lib.ProjectedCurveSmoothing Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology unitInterval

noncomputable section

private theorem disjoint_three {S T U : Set R3} (st : Disjoint S T) (su : Disjoint S U)
    (tu : Disjoint T U) : Pairwise (fun i j : Fin 3 => Disjoint (![S,T,U] i) (![S,T,U] j)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | exact (h rfl).elim | exact st | exact su | exact tu | exact st.symm | exact su.symm | exact tu.symm

private theorem const_projected {A : Type*} [TopologicalSpace A] {f : ℝ → R3} (h : RegularParameter f) :
    LocallyProjected (fun _ : A => f) := by
  intro _ a
  obtain ⟨L,r,m,_,hr,hm,_,b⟩ := h.bounds a
  exact ⟨univ,univ_mem,r,hr,m,hm,L,fun _ _ u hu v hv le => (b u hu v hv le).1⟩

/-- Shrink the red component of the actual rounded three-component diagram.
Every sufficiently small common mollifier gives one compact smooth map on the
three labelled images. The final red clock is the convolved harmonic circle. -/
theorem rounded_meridian_motion {r b g : Loop} (valid : Diagram.Valid ⟨r,b,g⟩)
    (m : MeridianDisk r b g) (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s+t < 1) (center : F 0 = m.center)
    (rim : F '' triangleRim s t = loopImage r) :
    ∃ B > 0, ∀ k ∈ Ioc 0 B, ∃ δ > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ δ →
      ∃ Z : Fin 3 → Knot, (∀ i, (Z i).curve =
        mollify φ (![framedRadial F (fun _ => k), loopClock b, loopClock g] i)) ∧
        (Pairwise fun i j => Disjoint (range (Z i).curve) (range (Z j).curve)) ∧
        CarriesIn univ (fun i => range (mollify φ (loopClock (![r,b,g] i)))) (fun i => range (Z i).curve) := by
  obtain ⟨B,hB,motion⟩ := projected_triangle_contraction F hs ht hst
  refine ⟨B,hB,?_⟩
  intro k hk
  obtain ⟨H,cont,proj,reg,start,fin,radial⟩ := motion k hk
  have start' := start.trans rim
  let q (z : I) : Fin 3 → ℝ → R3 := ![H z,loopClock b,loopClock g]
  let f (i : Fin 3) := loopClock (![r,b,g] i)
  obtain ⟨rb,_,imB⟩ := loop_clock_data valid.2.1
  obtain ⟨rg,_,imG⟩ := loop_clock_data valid.2.2.1
  have rf (i : Fin 3) : RegularParameter (f i) := (loop_clock_data (p := ![r,b,g] i)
    (by fin_cases i <;> first | exact valid.1 | exact valid.2.1 | exact valid.2.2.1)).1
  have rq (z i) : RegularParameter (q z i) := by fin_cases i <;> first | exact reg z | exact rb | exact rg
  have qc (i) : Continuous (fun p : I × ℝ => q p.1 i p.2) := by
    fin_cases i
    · exact cont
    · exact rb.cont.comp continuous_snd
    · exact rg.cont.comp continuous_snd
  have qp (i) : LocallyProjected (fun z => q z i) := by
    fin_cases i <;> first | exact proj | exact const_projected rb | exact const_projected rg
  have bg := disjoint_loopImage valid.2.2.2.2.2
  let D := convexHull ℝ ({m.a,m.b,m.c} : Set R3)
  have cD : m.center ∈ D := ((m.disk_inter_killed ▸ mem_singleton m.center) :
    m.center ∈ D ∩ loopImage b).1
  have rD : loopImage r ⊆ D := m.red ▸ meridianRim_subset_hull m.a m.b m.c
  have inD (z a) : H z a ∈ D ∧ H z a ≠ m.center := by
    have ra : H 0 a ∈ loopImage r := start' ▸ mem_range_self a
    exact ⟨(convex_convexHull ℝ _).segment_subset cD (rD ra) (center ▸ (radial z a).1),
      center ▸ (radial z a).2⟩
  have apart (z : I) : Pairwise fun i j => Disjoint (range (q z i)) (range (q z j)) := by
    have hb' : Disjoint (range (H z)) (range (loopClock b)) := by
      rw [imB]
      apply Set.disjoint_left.mpr
      rintro _ ⟨a,rfl⟩ mem
      exact (inD z a).2 ((m.disk_inter_killed ▸ (show H z a ∈ D ∩ loopImage b from ⟨(inD z a).1,mem⟩)) :
        H z a ∈ ({m.center} : Set R3))
    have hg' : Disjoint (range (H z)) (range (loopClock g)) := by
      rw [imG]; apply Set.disjoint_left.mpr
      rintro _ ⟨a,rfl⟩ mem; exact Set.disjoint_left.mp m.clearance (inD z a).1 (Or.inr mem)
    have h3 := disjoint_three hb' hg' (by rwa [imB,imG])
    intro i j ne
    have eq (i : Fin 3) : range (q z i) = ![range (H z),range (loopClock b),range (loopClock g)] i := by
      fin_cases i <;> rfl
    change Disjoint (range (q z i)) (range (q z j))
    rw [eq,eq]; exact h3 ne
  have same (i) : range (f i) = range (q 0 i) := by
    fin_cases i
    · exact (loop_clock_data valid.1).2.2.trans start'.symm
    · rfl
    · rfl
  obtain ⟨a,ha,reclock⟩ := retime_link f (q 0) rf (rq 0) same (fun i j ne => by
    change Disjoint (range (f i)) (range (f j)); rw [same,same]; exact apart 0 ne)
    isOpen_univ (fun _ => subset_univ _)
  obtain ⟨d,hd,smooth⟩ := smooth_link_roundings_of_projected q qc (fun z i => (rq z i).per)
    (fun z i => (rq z i).inj) qp (fun z _ _ ne => apart z ne)
  refine ⟨min a d,lt_min ha hd,?_⟩
  intro φ small
  obtain ⟨Z,values,c,e,dis⟩ := smooth φ (small.trans (min_le_right ..))
  have move := compact_link_move_of_family Z isOpen_univ (fun _ _ => subset_univ _) (fun z _ _ h => dis z _ _ h) c e 0 1
  refine ⟨Z 1,?_,fun _ _ ne => dis 1 _ _ ne,?_⟩
  · intro i
    rw [values]
    exact congrArg (mollify φ) (by fin_cases i <;> first | exact fin | rfl)
  · apply (reclock φ (small.trans (min_le_left ..))).trans
    have h := CarriesIn.of_compact_move move
    change CarriesIn univ (fun i => range (Z 0 i).curve) (fun i => range (Z 1 i).curve) at h
    simpa only [values 0] using h

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
