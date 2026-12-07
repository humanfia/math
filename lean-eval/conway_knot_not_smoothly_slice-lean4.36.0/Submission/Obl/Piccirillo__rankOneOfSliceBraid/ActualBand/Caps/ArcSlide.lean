-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Caps/ArcSlide.lean.
-- Adapted from o108/x0322, ArcSlide.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Caps.GraphSlide
import Submission.Lib.ChartMotion.ChartSupport
import Submission.Lib.RibbonSurface

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps

open Function Set Filter Topology LeanEval.KnotTheory
open Submission.Lib.RibbonSurface
open scoped unitInterval

noncomputable section
namespace ArcSlide

/-- Three simple arcs with the same ordered endpoints, and otherwise disjoint. -/
structure Theta where
  edge : Fin 3 → C(I,Plane)
  time_eq : ∀ {i j t u}, edge i t = edge j u → t = u
  end_eq : ∀ {i j t}, i ≠ j → edge i t = edge j t → t = 0 ∨ t = 1
  start : ∀ i, edge i 0 = edge 0 0
  finish : ∀ i, edge i 1 = edge 0 1

private def returnHeight (t : I) : ℝ := min (2-t) (max (-t:ℝ) (3*t-1))

private theorem returnHeight_interior {t : I} (hi : returnHeight t ∈ Ioo (0:ℝ) 1) :
    (t : ℝ) ∈ Icc (1/4:ℝ) (3/4) := by
  have lo := t.2.1
  have up := t.2.2
  simp only [returnHeight, mem_Ioo, lt_min_iff, min_lt_iff, lt_max_iff, max_lt_iff] at hi
  rcases hi with ⟨⟨_,h⟩,h'⟩
  rcases h with h | h <;> rcases h' with h' | h' <;> constructor <;> linarith

/-- Extend the heights prescribed on all three arcs simultaneously. The
return arc overshoots at each end of the height interval. -/
private theorem theta_height (T : Theta) :
    ∃ H : C(Plane, ℝ), (∀ t : I, H (T.edge 0 t) = t) ∧
      (∀ t : I, H (T.edge 1 t) = t) ∧ ∀ t, H (T.edge 2 t) = returnHeight t := by
  classical
  let f (q : Fin 3 × I) := T.edge q.1 q.2
  let h (q : Fin 3 × I) := if q.1 = 2 then returnHeight q.2 else (q.2 : ℝ)
  have cf : Continuous f := continuous_prod_of_discrete_left.mpr (fun i => (T.edge i).continuous)
  have ch : Continuous h := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    by_cases e : i = 2 <;> simp only [h,e,ite_eq_left,ite_eq_right,not_false_eq_true,returnHeight] <;> fun_prop
  have factor (p q) (eq : f p = f q) : h p = h q := by
    rcases p with ⟨i,t⟩
    rcases q with ⟨j,u⟩
    obtain rfl := T.time_eq eq
    by_cases hij : i = j
    · subst j; rfl
    rcases T.end_eq hij eq with et | et <;> subst_vars <;> norm_num [h,returnHeight]
  let b := rangeFactorization f
  have cb : Continuous b := cf.subtype_mk _
  have sb : Surjective b := rangeFactorization_surjective
  let c (x : range f) := h (invFun b x)
  have he (q) : c (b q) = h q := factor _ _ (congrArg Subtype.val (invFun_eq (sb (b q))))
  have cc : Continuous c := (IsQuotientMap.of_surjective_continuous sb cb).continuous_iff.mpr
    (ch.congr fun p => (he p).symm)
  obtain ⟨H,hH⟩ := (⟨c,cc⟩ : C(range f,ℝ)).exists_extension'
    (isCompact_range cf).isClosed.isClosedEmbedding_subtypeVal
  have value (i) (t) : H (T.edge i t) = h (i,t) := (congrFun hH (b (i,t))).trans (he (i,t))
  exact ⟨H,fun t => by simpa [h] using value 0 t,fun t => by simpa [h] using value 1 t,
    fun t => by simpa [h] using value 2 t⟩

/-- Scale and shear normal coordinates so that the two moving arcs and the
unchanged return arc can be read at their assigned heights. -/
private def shear (H : C(Plane,ℝ)) (r : ℝ) (hr : r ≠ 0) : (ℝ × ℂ) ≃ₜ (Plane × ℝ) where
  toFun p := let x := Complex.equivRealProdCLM p.2; (x,r * (p.1-H x))
  invFun p := (p.2/r + H p.1, Complex.equivRealProdCLM.symm p.1)
  left_inv := by
    rintro ⟨t,z⟩
    exact Prod.ext (by dsimp; field_simp; ring) (Complex.equivRealProdCLM.symm_apply_apply z)
  right_inv := by rintro ⟨p,v⟩; simp; field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Replace one arc in a sheet by another while retaining their common
return. A continuous homotopy suffices: height separates distinct parameters
even where their projections intersect. -/
theorem replace (e : OpenPartialHomeomorph (Plane × ℝ) R3) (T : Theta)
    (A : I → I → Plane) (ca : Continuous (uncurry A))
    (first : ∀ t, A 0 t = T.edge 0 t) (last : ∀ t, A 1 t = T.edge 1 t)
    (left : ∀ s, A s 0 = A 0 0) (right : ∀ s, A s 1 = A 0 1)
    (miss : ∀ (s t u : I), (u : ℝ) ∈ Icc (1/4:ℝ) (3/4) → A s t ≠ T.edge 2 u)
    {V : Set R3} (oV : IsOpen V)
    (inside : ∀ s t, (A s t, (0:ℝ)) ∈ e.source ∧ e (A s t,0) ∈ V)
    (ret : ∀ t, (T.edge 2 t,(0:ℝ)) ∈ e.source) :
    ∃ f : R3 ≃ₜ R3, GraphSlide.Supported f V ∧
      (∀ t, f (e (T.edge 0 t,0)) = e (T.edge 1 t,0)) ∧
      ∀ t, f (e (T.edge 2 t,0)) = e (T.edge 2 t,0) := by
  obtain ⟨H,h₀,h₁,h₂⟩ := theta_height T
  let O := e.source ∩ e ⁻¹' V
  have oO : IsOpen O := by
    exact e.continuousOn.isOpen_inter_preimage e.open_source oV
  let tr (r : ℝ) (q : I × I) : Plane × ℝ := (A q.1 q.2, r * (q.2 - H (A q.1 q.2)))
  have ct : Continuous (uncurry tr) := (ca.comp continuous_snd).prodMk
    (continuous_fst.mul ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).sub
      (H.continuous.comp (ca.comp continuous_snd))))
  have near : ∀ᶠ r in 𝓝 (0:ℝ), ∀ q ∈ (univ : Set (I × I)), tr r q ∈ O := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro q _
    exact (oO.preimage ct).mem_nhds (by simpa [tr,uncurry,O] using inside q.1 q.2)
  obtain ⟨r,all,hr⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi 0 ∈ 𝓝[>] (0:ℝ))).exists
  let k := shear H r (ne_of_gt hr)
  let E := k.toOpenPartialHomeomorph.trans e
  let P := T.edge 2 '' (Subtype.val ⁻¹' Icc (1/4:ℝ) (3/4))
  have cp : IsCompact P := ((isClosed_Icc.preimage continuous_subtype_val).isCompact).image (T.edge 2).continuous
  let U := (k ⁻¹' O) ∩ (fun p : ℝ × ℂ => Complex.equivRealProdCLM p.2) ⁻¹' Pᶜ
  have oU : IsOpen U := (oO.preimage k.continuous).inter (cp.isClosed.isOpen_compl.preimage
    (Complex.equivRealProdCLM.continuous.comp continuous_snd))
  let z := Complex.equivRealProdCLM.symm
  have kz (t : ℝ) (x : Plane) : k (t,z x) = (x,r*(t-H x)) := by simp [k,shear,z]
  obtain ⟨g,⟨K,cK,KU,fix⟩,move,flat⟩ := GraphSlide.move
    (A := fun s t => z (A s t)) (z.continuous.comp ca) (fun s => congrArg z (left s))
    (fun s => congrArg z (right s)) oU (by
      intro s t
      constructor
      · change k ((t : ℝ),z (A s t)) ∈ O
        rw [kz]; exact all (s,t) trivial
      · change Complex.equivRealProdCLM (z (A s t)) ∉ P
        rw [ContinuousLinearEquiv.apply_symm_apply]
        rintro ⟨u,hu,eq⟩; exact miss s t u hu eq.symm)
  have src (p : ℝ × ℂ) (hp : k p ∈ e.source) : p ∈ E.source := ⟨trivial,hp⟩
  have ks : K ⊆ E.source := fun p hp => src p (KU hp).1.1
  obtain ⟨f,act,fx⟩ := Lib.ChartMotion.transport_compact_support E g K cK ks fix
  have rep (x : Plane) : k (H x,z x) = (x,0) := by simp [kz]
  have ee (x : Plane) : E (H x,z x) = e (x,0) := congrArg e (rep x)
  refine ⟨f,⟨E '' K,cK.image_of_continuousOn (E.continuousOn.mono ks),?_,fx⟩,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (KU hp).1.2
  · intro t
    let a := T.edge 0 t
    let b := T.edge 1 t
    have hsrc := src (H a,z a) (by rw [rep]; simpa [a,first] using (inside 0 t).1)
    have eq : g (H a,z a) = (H b,z b) := by
      simpa [a,b,h₀,h₁,first,last] using move t
    rw [← ee, act _ hsrc, eq, ee]
  · intro t
    let x := T.edge 2 t
    let q : ℝ × ℂ := (H x,z x)
    have qs : q ∈ E.source := src _ (rep x ▸ ret t)
    have fixed : g q = q := by
      by_cases hz : H x ∈ Ioo (0:ℝ) 1
      · apply fix
        intro hk
        have miss := (KU hk).2
        apply miss
        change Complex.equivRealProdCLM (z x) ∈ P
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨t,returnHeight_interior (h₂ t ▸ hz),rfl⟩
      · exact flat q hz
    exact (congrArg f (ee x).symm).trans ((act q qs).trans ((congrArg E fixed).trans (ee x)))

end ArcSlide
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps
