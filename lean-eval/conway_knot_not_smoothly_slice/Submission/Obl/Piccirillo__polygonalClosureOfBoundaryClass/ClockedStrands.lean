import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.StrandUniqueness
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RimStrands
import Submission.Obl.Piccirillo__matchSplitRims.BraidLoops

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Set Function LeanEval.KnotTheory
open Lib.DiskMeridians Lib.ClosedBraidTrace Lib.RibbonBoundary
open Lib.OrientedBraidClosure (Carries)
open scoped unitInterval
noncomputable section

/-- A simple loop that winds positively and meets the prescribed pages is a
primitive spatial strand. Rescale its angular clock to one turn of its component. -/
theorem strand_of_angular_clock {n : ℕ} {K : Conf n} {p : Path K K} (γ : C(ℝ,R3))
    (period : Periodic γ 1) (simple : InjOn γ (Ico (0:ℝ) 1))
    (k : ℕ) (hk : 0 < k) (a : ℝ ≃o ℝ) (start : a 0 = 0) (drift : ∀ t, a (t+1) = a t+k)
    (mem : ∀ (t : I) (j : ℤ), γ (a.symm ((t:ℝ)+j)) ∈ page p t) :
    ∃ s : Strand p, s.track 0 = γ 0 ∧ Carries id γ (Lib.ClosedBraidTrace.component p s) := by
  have kpos : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have start' : a.symm 0 = 0 := a.injective (by rw [a.apply_symm_apply,start])
  have end' : a 1 = k := by simpa [start] using drift 0
  let s : Strand p := {
    track := γ.comp ⟨a.symm,a.symm.continuous⟩
    onPage := mem
    turns := k
    positive := hk
    periodic := fun t => by
      change γ (a.symm (t+k)) = γ (a.symm t)
      rw [show a.symm (t+k) = a.symm t + 1 by apply a.injective; rw [drift,a.apply_symm_apply,a.apply_symm_apply],period]
    firstReturn := fun j hj hjk e => by
      have l : 0 < a.symm (j:ℝ) := by
        apply a.lt_iff_lt.mp; rw [start,a.apply_symm_apply]; exact_mod_cast hj
      have r : a.symm (j:ℝ) < 1 := by
        apply a.lt_iff_lt.mp; rw [end',a.apply_symm_apply]; exact_mod_cast hjk
      change γ (a.symm (j:ℝ)) = γ (a.symm 0) at e
      rw [start'] at e
      exact l.ne' (simple ⟨l.le,r⟩ ⟨le_rfl,zero_lt_one⟩ e) }
  refine ⟨s,congrArg γ start',a.trans (OrderIso.mulRight₀ (k:ℝ)⁻¹ (inv_pos.mpr kpos)),?_,?_⟩
  · intro t
    change a (t+1)*(k:ℝ)⁻¹ = a t*(k:ℝ)⁻¹ + 1
    rw [drift,add_mul,mul_inv_cancel₀ kpos.ne']
  · intro t
    change γ t = γ (a.symm ((k:ℝ)*(a t*(k:ℝ)⁻¹)))
    rw [mul_left_comm,mul_inv_cancel₀ kpos.ne',mul_one,a.symm_apply_apply]

/-- An angular clock and page membership for an actual polygon give its
primitive strand, with the same starting point. -/
theorem polygon_strand_of_clock {d : Lib.RibbonPresentation.Diagram} (hd : d.Valid) (i : Fin d.strands)
    (H : TopAmbientIsotopy) {n : ℕ} {K : Conf n} {p : Path K K}
    (k : ℕ) (hk : 0 < k) (a : ℝ ≃o ℝ) (start : a 0 = 0) (drift : ∀ t, a (t+1) = a t+k)
    (mem : ∀ (t : I) (j : ℤ), H.H 1 (Lib.OrientedBraidClosure.component d i (a.symm ((t:ℝ)+j))) ∈ page p t) :
    ∃ s : Strand p, s.track 0 = H.H 1 (Lib.OrientedBraidClosure.component d i 0) ∧
      Carries (H.H 1) (Lib.OrientedBraidClosure.component d i) (Lib.ClosedBraidTrace.component p s) := by
  let v := Lib.OrientedBraidClosure.component d i
  obtain ⟨L,hL,hrep⟩ := Submission.Piccirillo.orientedPolygonsOfValidBraid d hd
  obtain ⟨P,hP,carry⟩ := hrep.2 i
  have hbase : Piccirillo__matchSplitRims.SimpleLoop v :=
    (Piccirillo__matchSplitRims.polygon_simpleLoop P (hL.2.1 P hP)).of_carries Lib.PolygonRounding.identityIsotopy carry
  let γ : C(ℝ,R3) := ⟨H.H 1 ∘ v,(H.continuous.uncurry_left 1).comp hbase.cont⟩
  have hi : InjOn γ (Ico 0 1) := (LeftInverse.injective (H.inv_left 1)).comp_injOn hbase.inj
  exact strand_of_angular_clock γ (hbase.per.comp _) hi k hk a start drift mem

/-- The initial page detects every primitive component when each curve is
already carried to a strand. -/
theorem link_of_starting_page {ι : Type*} {n : ℕ} {K : Conf n} {p : Path K K}
    (u : ι → ℝ → R3) (H : TopAmbientIsotopy)
    (realize : ∀ i, ∃ v : Strand p, v.track 0 = H.H 1 (u i 0) ∧
      Carries (H.H 1) (u i) (Lib.ClosedBraidTrace.component p v))
    (cover : ∀ x ∈ page p 0, ∃ i, H.H 1 (u i 0) = x) :
    LinkIsotopic (Lib.ClosedBraidTrace.component p) u := by
  apply LinkIsotopic.symm
  refine ⟨H,fun i => let ⟨v,_,e⟩ := realize i; ⟨v,e⟩,fun s => ?_⟩
  have h := s.onPage 0 0
  change s.track ((0:ℝ)+(0:ℤ)) ∈ page p 0 at h
  rw [Int.cast_zero,zero_add] at h
  obtain ⟨i,hi⟩ := cover _ h
  obtain ⟨v,hv,hm⟩ := realize i
  have tr := strand_track_eq_at v s 0 (hv.trans hi)
  have tk := turns_eq_of_track_eq v s tr
  have eq : Lib.ClosedBraidTrace.component p v = Lib.ClosedBraidTrace.component p s := by
    funext t
    simp only [Lib.ClosedBraidTrace.component,tr,tk]
  exact ⟨i,eq ▸ hm⟩

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
