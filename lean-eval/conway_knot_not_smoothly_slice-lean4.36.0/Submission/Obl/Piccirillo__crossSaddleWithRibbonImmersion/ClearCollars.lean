-- Adapted from o046/x0235, commit a35448b, Submission/Obl/Piccirillo__braidRibbonSurface/ClearCollars.lean.
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.DoubleLocus
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.RibbonImmersion
open scoped ContDiff Topology

/-- On a compact clean part of the core, collisions remain diagonal on an
entire open collar, for every sufficiently small ambient displacement fixing
the marked feet. The old and new parametrizations also have identical germs
on the overlap of the old sheet with this collar. -/
theorem clear_attaching_collars {K C : Set Plane} (hK : IsCompact K) (hC : IsCompact C)
    {f Y : Plane → R3} (rib : IsRibbon K f) (sY : Continuous Y)
    {W : Set R3} (oW : IsOpen W)
    (germs : ∀ y ∈ C, y ∈ K → f =ᶠ[𝓝 y] Y)
    (room : ∀ y ∈ C, y ∈ K → f y ∈ W)
    (clean : ∀ x ∈ K, ∀ y ∈ C, f x = Y y → x = y) :
    ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧ Disjoint (doubleLocus K f) U ∧
      ∃ τ > (0:ℝ), ∀ H : R3 → R3, (∀ z, dist (H z) z < τ) → EqOn H id W →
        (∀ y ∈ K ∩ U, H ∘ f =ᶠ[𝓝 y] Y) ∧ ∀ x ∈ K, ∀ y ∈ U, H (f x) = Y y → x = y := by
  let P (t : ℝ) (x y : Plane) : Prop :=
    ∀ w : R3, dist w (f x) < t → (f x ∈ W → w = f x) → w = Y y → x = y
  let V : Set (ℝ × Plane) := {q | ∀ x ∈ K, P q.1 x q.2}
  have near {p : Plane} (hp : p ∈ C) (x : Plane) (hx : x ∈ K) :
      ∀ᶠ z : (ℝ × Plane) × Plane in 𝓝 ((0,p),x), P z.1.1 z.2 z.1.2 := by
    by_cases he : f x = Y p
    · obtain rfl := clean x hx p hp he
      obtain ⟨L,_,left⟩ := Submission.Lib.TraceGluing.local_left_inverse rib.1.contDiffAt (rib.2.1 x hx)
      have c₁ : Continuous (fun z : (ℝ × Plane) × Plane => z.1.2) := continuous_snd.comp continuous_fst
      have c₂ : Continuous (fun z : (ℝ × Plane) × Plane => z.2) := continuous_snd
      filter_upwards [c₁.continuousAt (x := ((0,x),x)) |>.eventually left,
        c₂.continuousAt (x := ((0,x),x)) |>.eventually left,
        c₁.continuousAt (x := ((0,x),x)) |>.eventually (germs x hp hx),
        (oW.preimage (rib.1.continuous.comp c₂)).mem_nhds (room x hp hx)] with z hy hx' hxy hw
      intro w _ fixed eq
      exact hx'.symm.trans ((congrArg L ((fixed hw).symm.trans (eq.trans hxy.symm))).trans hy)
    · have hdist : 0 < dist (Y p) (f x) := dist_pos.mpr (Ne.symm he)
      have c₀ : Continuous (fun z : (ℝ × Plane) × Plane => z.1.1) := continuous_fst.comp continuous_fst
      have c₁ : Continuous (fun z : (ℝ × Plane) × Plane => dist (Y z.1.2) (f z.2)) :=
        ((sY.comp continuous_snd).comp continuous_fst).dist (rib.1.continuous.comp continuous_snd)
      filter_upwards [(isOpen_lt c₀ c₁).mem_nhds hdist] with z hz
      rintro _ hw _ rfl
      exact (lt_asymm hw hz).elim
  have cover : {(0:ℝ)} ×ˢ C ⊆ interior V := by
    rintro ⟨t,p⟩ ⟨rfl,hp⟩
    apply mem_interior_iff_mem_nhds.mpr
    exact hK.eventually_forall_of_forall_eventually (near hp)
  obtain ⟨T,U,oT,oU,at0,inU,sub⟩ := generalized_tube_lemma isCompact_singleton hC isOpen_interior cover
  obtain ⟨τ,hτ,ht⟩ := Metric.mem_nhds_iff.mp (oT.mem_nhds (at0 (mem_singleton _)))
  let A := interior {x | f x = Y x} ∩ f ⁻¹' W
  have oA : IsOpen A := isOpen_interior.inter (oW.preimage rib.1.continuous)
  have safe (p : Plane) (hp : p ∈ C) : p ∉ doubleLocus K f := by
    rintro ⟨hk,x,hx,ne,eq⟩
    exact ne (clean x hx p hp (eq.symm.trans (germs p hp hk).self_of_nhds)).symm
  let B := U ∩ (Kᶜ ∪ A) ∩ (doubleLocus K f)ᶜ
  refine ⟨B,(oU.inter (hK.isClosed.isOpen_compl.union oA)).inter
    (ribbon_double_curves rib).1.isClosed.isOpen_compl,?_,Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx),
    τ/2,half_pos hτ,?_⟩
  · intro p hp
    refine ⟨⟨inU hp,?_⟩,safe p hp⟩
    by_cases hk : p ∈ K
    · exact Or.inr ⟨mem_interior_iff_mem_nhds.mpr (germs p hp hk),room p hp hk⟩
    · exact Or.inl hk
  · intro H small fixed
    have time : τ/2 ∈ T := by
      apply ht
      simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hτ] using (half_lt_self hτ)
    refine ⟨?_,?_⟩
    · intro y hy
      have ha := hy.2.1.2.resolve_left (not_not.mpr hy.1)
      filter_upwards [oA.mem_nhds ha] with p hp
      exact (fixed hp.2).trans (interior_subset hp.1)
    · intro x hx y hy eq
      exact (interior_subset (sub (show (τ/2,y) ∈ T ×ˢ U from ⟨time,hy.1.1⟩)) x hx)
        _ (small _) (fun h => fixed h) eq

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
