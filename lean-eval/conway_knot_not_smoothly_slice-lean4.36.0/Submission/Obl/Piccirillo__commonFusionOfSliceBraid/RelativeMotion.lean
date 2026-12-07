-- Adapted from o030/x0078, RelativeMotion.lean at 21b395e.
import Submission.Obl.Piccirillo__matchSplitRims.RelativeMotion
import Submission.Lib.RelativeGraphBraiding.IndexedDisplacement

/-! Extend a C¹-continuous family of knot embeddings in the complement of a closed
set to an ambient identification of the end knots that fixes the set pointwise. -/

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid

open LeanEval.KnotTheory Set Function Filter Metric
open Submission.Lib.PolygonRounding
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Topology NNReal unitInterval

/-- A parametrized ambient identification relative to a fixed obstacle. -/
abbrev RelativeMotion := Piccirillo__matchSplitRims.RelativeMotion

theorem RelativeMotion.refl (S : Set R3) (u : ℝ → R3) : RelativeMotion S u u :=
  Piccirillo__matchSplitRims.RelativeMotion.refl S u

theorem RelativeMotion.trans {S : Set R3} {u v w : ℝ → R3} (h : RelativeMotion S u v)
    (k : RelativeMotion S v w) : RelativeMotion S u w :=
  Piccirillo__matchSplitRims.RelativeMotion.trans h k

theorem RelativeMotion.symm {S : Set R3} {u v : ℝ → R3} (h : RelativeMotion S u v) :
    RelativeMotion S v u :=
  Piccirillo__matchSplitRims.RelativeMotion.symm h

private theorem small_relative_motion (S : Set R3) (hS : IsClosed S) (J : Knot)
    (hdis : Disjoint (range J.curve) S) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (v : ℝ → R3), Periodic v period → LipschitzWith ε v →
      (∀ t, ‖v t‖ ≤ ε) → RelativeMotion S J.curve (fun t => J.curve t + v t) := by
  classical
  obtain ⟨b,hb,_,hchord⟩ := chord_bound J
  have hc : IsCompact (range J.curve) := by
    rw [← Periodic.image_Icc J.periodic period_pos 0]
    exact isCompact_Icc.image J.smooth.continuous
  obtain ⟨r, hr, hsep⟩ := exists_pos_forall_lt_edist hc hS hdis
  have hsep' (t : ℝ) {z : R3} (hz : z ∈ S) : (r:ℝ) ≤ dist (J.curve t) z := by
    have h := hsep (J.curve t) (mem_range_self _) z hz
    rw [edist_nndist] at h
    exact_mod_cast h.le
  let L := lipschitzExtensionConstant R3
  let c : ℝ≥0 := (2*(L+1))⁻¹
  have hsmall : L*c ≤ (1/2 : ℝ≥0) := by
    rw [show L*c = L/(2*(L+1)) from (div_eq_mul_inv ..).symm, div_le_iff₀ (by positivity)]
    ring_nf
    simp
  let ε : ℝ≥0 := c * min ⟨b,hb.le⟩ r
  have hε : 0 < ε := mul_pos (inv_pos.mpr (by positivity)) (lt_min hb hr)
  have hεb : (ε:ℝ) ≤ c*b := mul_le_mul_of_nonneg_left (min_le_left b (r:ℝ)) c.2
  have hεr : (ε:ℝ) ≤ c*r := mul_le_mul_of_nonneg_left (min_le_right b (r:ℝ)) c.2
  refine ⟨ε, hε, ?_⟩
  intro v hp hl hnorm
  let f : ℝ ⊕ S → R3 := Sum.elim J.curve Subtype.val
  let e : ℝ ⊕ S → R3 := Sum.elim v (fun _ => 0)
  have cross (t : ℝ) (z : S) : ‖v t‖ ≤ c * dist (J.curve t) z :=
    (hnorm t).trans (hεr.trans (mul_le_mul_of_nonneg_left (hsep' t z.2) c.2))
  have bound (a b : ℝ ⊕ S) : dist (e a) (e b) ≤ (c:ℝ) * dist (f a) (f b) := by
    rcases a with s|x <;> rcases b with t|y
    · exact (hchord v ε hp hl s t).trans
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mpr hεb) dist_nonneg)
    · simpa [f,e] using cross s y
    · simpa [f,e,dist_comm] using cross t x
    · simpa [f,e] using mul_nonneg c.2 (dist_nonneg (x := (x:R3)) (y := (y:R3)))
  obtain ⟨H,hH⟩ := Lib.RelativeGraphBraiding.motion_of_displacement_bound f e c hsmall bound
  refine ⟨H,fun t x hx => ?_,fun s => ?_⟩
  · simpa [f,e] using hH t (Sum.inr ⟨x,hx⟩)
  · simpa [f,e] using hH 1 (Sum.inl s)

theorem uniform_periodic_family {A : Type*} [TopologicalSpace A] (a : A)
    (F : A → ℝ → R3) (hp : ∀ t, Periodic (F t) period) (hc : Continuous (uncurry F))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝 a, ∀ x, dist (F t x) (F a x) < ε := by
  have pairCont : Continuous (fun z : A × ℝ => (a, z.2)) :=
    continuous_const.prodMk continuous_snd
  have fixedCont : Continuous (fun z : A × ℝ => F a z.2) := hc.comp pairCont
  have contDiffVal : Continuous (fun z : A × ℝ => dist (F z.1 z.2) (F a z.2)) := hc.dist fixedCont
  have hopen : IsOpen {z : A × ℝ | dist (F z.1 z.2) (F a z.2) < ε} :=
    isOpen_lt contDiffVal continuous_const
  obtain ⟨U,V,hU,_,ha,hV,hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := a))
    (isCompact_Icc (a := (0:ℝ)) (b := period)) hopen (by
      rintro ⟨_,x⟩ ⟨rfl, _⟩
      simpa using hε)
  filter_upwards [hU.mem_nhds (ha rfl)] with t ht x
  have pair : Periodic (fun y => (F t y, F a y)) period := fun s => Prod.ext (hp t s) (hp a s)
  obtain ⟨y,hy,he⟩ := pair.exists_mem_Ico₀ period_pos x
  rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]
  exact @hUV (t,y) ⟨ht,hV (Ico_subset_Icc_self hy)⟩

/-- A sufficiently small change in a C¹-continuous family extends to an ambient
identification fixing any closed set missed by the initial knot. -/
theorem relative_motion_near_family {A : Type*} [TopologicalSpace A] (J : A → Knot)
    (S : Set R3) (hS : IsClosed S)
    (hc : Continuous (fun p : A × ℝ => (J p.1).curve p.2))
    (hd : Continuous (fun p : A × ℝ => deriv (J p.1).curve p.2)) (t : A)
    (hdis : Disjoint (range (J t).curve) S) :
    ∀ᶠ s in 𝓝 t, RelativeMotion S (J t).curve (J s).curve := by
  obtain ⟨ε,hε,hext⟩ := small_relative_motion S hS (J t) hdis
  have valClose := uniform_periodic_family t _ (fun z => (J z).periodic) hc (ε := ε) hε
  have derClose := uniform_periodic_family t _ (fun z => deriv_periodic (J z).periodic) hd (ε := ε) hε
  filter_upwards [valClose, derClose] with s hval hder
  let v := (J s).curve - (J t).curve
  have diff (z : A) := (J z).smooth.differentiable (by simp)
  have hl : LipschitzWith ε v := by
    apply lipschitzWith_of_nnNorm_deriv_le ((diff s).sub (diff t))
    intro x
    change ‖deriv ((J s).curve - (J t).curve) x‖ ≤ (ε:ℝ)
    rw [deriv_sub (diff s x) (diff t x)]
    exact (hder x).le
  have h := hext v (Periodic.sub (J s).periodic (J t).periodic) hl (fun x => (hval x).le)
  simpa [v] using h

/-- Parametrized knots in a connected family that varies continuously in C¹ are
ambient isotopic relative to any closed set missed by the entire family. -/
theorem relative_motion_of_family {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (J : A → Knot) (S : Set R3) (hS : IsClosed S)
    (hdis : ∀ a, Disjoint (range (J a).curve) S)
    (hc : Continuous (fun p : A × ℝ => (J p.1).curve p.2))
    (hd : Continuous (fun p : A × ℝ => deriv (J p.1).curve p.2)) (a b : A) :
    RelativeMotion S (J a).curve (J b).curve := by
  exact Piccirillo__matchSplitRims.relative_motion_of_family J S hS hdis hc hd a b

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid
