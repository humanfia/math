-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/IntervalGraphs.lean.
import Mathlib
import Submission.Lib.TorusChartGluing

/-! Straightening a graph in a compact interval collar, relative to both
ends and preserving every interval fiber. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Topology

private def halfway : unitInterval := ⟨1/2,by constructor <;> norm_num⟩

/-- A zero in every strictly increasing interval fiber depends continuously
on the base point. -/
theorem continuous_interval_zero {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (h : C(T × unitInterval,ℝ)) (low : ∀ z, h (z,0) < 0) (high : ∀ z, 0 < h (z,1))
    (inc : ∀ z, StrictMono (fun t => h (z,t))) :
    ∃ a : C(T,unitInterval), (∀ z, h (z,a z) = 0) ∧ ∀ z, 0 < a z ∧ a z < 1 := by
  let G := {p : T × unitInterval | h p = 0}
  have closed : IsClosed G := isClosed_eq h.continuous continuous_const
  let := isCompact_iff_compactSpace.mp closed.isCompact
  let p : C(G,T) := ⟨fun b => b.val.1,continuous_fst.comp continuous_subtype_val⟩
  have inject : Injective p := by
    intro u v same
    obtain ⟨⟨x,s⟩,us⟩ := u
    obtain ⟨⟨y,t⟩,vt⟩ := v
    change x = y at same
    subst y
    exact Subtype.ext (Prod.ext rfl ((inc x).injective (us.trans vt.symm)))
  have onto : Surjective p := by
    intro z
    obtain ⟨t,root⟩ := intermediate_value_univ (0:unitInterval) 1
      (h.continuous.comp (continuous_const.prodMk continuous_id) : Continuous (fun t => h (z,t)))
      (show 0 ∈ Icc _ _ from ⟨(low z).le,(high z).le⟩)
    exact ⟨⟨(z,t),root⟩,rfl⟩
  let e : G ≃ₜ T := p.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective p ⟨inject,onto⟩)
  let a : C(T,unitInterval) := ⟨fun z => (e.symm z).val.2,
    continuous_snd.comp (continuous_subtype_val.comp e.symm.continuous)⟩
  have root (z : T) : h (z,a z) = 0 := by
    have fst : (e.symm z).val.1 = z := e.apply_symm_apply z
    exact (congrArg (fun y : T => h (y,a z)) fst.symm).trans (e.symm z).property
  refine ⟨a,root,fun z => ⟨?_,?_⟩⟩
  · exact (inc z).lt_iff_lt.mp ((low z).trans_eq (root z).symm)
  · exact (inc z).lt_iff_lt.mp ((root z).trans_lt (high z))

/-- Reparametrize every interval by a fractional linear map with its
midpoint prescribed. The inverse is continuous by compactness. -/
theorem move_interval_midpoints {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (a : C(T,unitInterval)) (inner : ∀ z, 0 < a z ∧ a z < 1) :
    ∃ e : (T × unitInterval) ≃ₜ (T × unitInterval),
      (∀ p, (e p).1 = p.1) ∧ (∀ z, e (z,0) = (z,0)) ∧ (∀ z, e (z,1) = (z,1)) ∧
      (∀ z, (e (z,halfway)).2 = a z) ∧ ∀ z, StrictMono (fun t => (e (z,t)).2) := by
  let s (z : T) := (a z : ℝ)
  let D (p : T × unitInterval) := (1-s p.1)*(1-(p.2:ℝ)) + s p.1*(p.2:ℝ)
  have s0 (z : T) : 0 < s z := (inner z).1
  have s1 (z : T) : s z < 1 := (inner z).2
  have pos (p : T × unitInterval) : 0 < D p := by
    by_cases zero : (p.2:ℝ) = 0
    · simp [D,zero,sub_pos.mpr (s1 p.1)]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (s1 p.1).le) (sub_nonneg.mpr p.2.property.2))
        (mul_pos (s0 p.1) (lt_of_le_of_ne p.2.property.1 (Ne.symm zero)))
  let k (p : T × unitInterval) : unitInterval :=
    ⟨s p.1*p.2/D p,div_nonneg (mul_nonneg (s0 _).le p.2.property.1) (pos p).le,
      (div_le_one (pos p)).mpr (le_add_of_nonneg_left
        (mul_nonneg (sub_nonneg.mpr (s1 _).le) (sub_nonneg.mpr p.2.property.2)))⟩
  have cs : Continuous s := continuous_subtype_val.comp a.continuous
  have ck : Continuous k := by
    apply Continuous.subtype_mk
    apply Continuous.div _ _ (fun p => (pos p).ne')
    · exact (cs.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
    · dsimp [D]
      fun_prop
  have zero (z : T) : k (z,0) = 0 := Subtype.ext (by simp [k])
  have one (z : T) : k (z,1) = 1 := Subtype.ext (by simp [k,D,(s0 z).ne'])
  have mono (z : T) : StrictMono (fun t => k (z,t)) := by
    intro t u less
    change s z*(t:ℝ)/D (z,t) < s z*(u:ℝ)/D (z,u)
    rw [div_lt_div_iff₀ (pos _) (pos _)]
    have gap := mul_pos (mul_pos (s0 z) (sub_pos.mpr (s1 z))) (sub_pos.mpr (show (t:ℝ) < (u:ℝ) from less))
    dsimp [D]
    nlinarith
  let g : C(T × unitInterval,T × unitInterval) := ⟨fun p => (p.1,k p),continuous_fst.prodMk ck⟩
  have bij : Bijective g := by
    constructor
    · rintro ⟨x,t⟩ ⟨y,u⟩ eq
      have same : x = y := congrArg Prod.fst eq
      subst y
      exact Prod.ext rfl ((mono x).injective (congrArg Prod.snd eq))
    · rintro ⟨z,t⟩
      obtain ⟨u,hu⟩ := intermediate_value_univ (0:unitInterval) 1
        (ck.comp (continuous_const.prodMk continuous_id) : Continuous (fun t => k (z,t)))
        (show t ∈ Icc (k (z,0)) (k (z,1)) by rw [zero,one]; exact ⟨t.property.1,t.property.2⟩)
      exact ⟨(z,u),Prod.ext rfl hu⟩
  let e := g.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij)
  refine ⟨e,fun _ => rfl,fun z => Prod.ext rfl (zero z),fun z => Prod.ext rfl (one z),?_,mono⟩
  intro z
  apply Subtype.ext
  change s z*(1/2)/D (z,halfway) = s z
  apply (div_eq_iff (pos _).ne').mpr
  change s z*(1/2) = s z*((1-s z)*(1-1/2)+s z*(1/2))
  ring

/-- The middle slice of a closed collar can be carried to the graph of any
strictly increasing sign change by an ambient homeomorphism fixing the
exterior and carrying each fiber to itself. -/
theorem straighten_interval_collar {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [CompactSpace T] [T2Space T] {C : Set X} (closed : IsClosed C) (p : T × unitInterval ≃ₜ C)
    (ends : ∀ x : C, x.val ∈ frontier C → (p.symm x).2 = 0 ∨ (p.symm x).2 = 1)
    (h : C(T × unitInterval,ℝ)) (low : ∀ z, h (z,0) < 0) (high : ∀ z, 0 < h (z,1))
    (inc : ∀ z, StrictMono (fun t => h (z,t))) :
    ∃ g : X ≃ₜ X, EqOn g id Cᶜ ∧ ∀ (z : T) (s : unitInterval), ∃ t : unitInterval,
      g (p (z,s)).val = (p (z,t)).val ∧ ((1:ℝ)/2 ≤ s ↔ 0 ≤ h (z,t)) ∧
      ((s:ℝ) = 1/2 ↔ h (z,t) = 0) := by
  obtain ⟨a,root,inner⟩ := continuous_interval_zero h low high inc
  obtain ⟨e,fst,zero,one,mid,mono⟩ := move_interval_midpoints a inner
  let u := (p.symm.trans e).trans p
  have fixed (x : C) (hx : x.val ∈ frontier C) : u x = x := by
    obtain ⟨⟨z,s⟩,rfl⟩ := p.surjective x
    have hs := ends _ hx
    rw [p.symm_apply_apply] at hs
    rcases hs with rfl | rfl
    · simp [u,zero]
    · simp [u,one]
  obtain ⟨g,within,off⟩ := Submission.Lib.TorusChartGluing.extend_fixed_region closed u fixed
  refine ⟨g,off,fun z s => ⟨(e (z,s)).2,?_,?_,?_⟩⟩
  · have shape : e (z,s) = (z,(e (z,s)).2) := Prod.ext (fst _) rfl
    rw [within]
    change (p (e (p.symm (p (z,s))))).val = _
    rw [p.symm_apply_apply]
    exact congrArg (fun w : T × unitInterval => (p w).val) shape
  · change halfway ≤ s ↔ _
    rw [← root z,← mid z,(inc z).le_iff_le,(mono z).le_iff_le]
  · change (s:ℝ) = (halfway:ℝ) ↔ _
    rw [← root z,← mid z,(inc z).injective.eq_iff,(mono z).injective.eq_iff,Subtype.coe_inj]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
