-- From o045, branch x0112 at 1ed384f, Submission/Obl/Piccirillo__matchSplitRims/RelativeMotion.lean.
-- Adapted from o030, branch x0056 at 5d6ffe0, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/RelativeMotion.lean.
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Ambient
import Submission.Lib.PolygonRounding.RoundFamily

/-! Extend a C¹-continuous family of knot embeddings in the complement of a closed
set to an ambient identification of the end knots that fixes the set pointwise. -/

namespace Submission.Obl.Piccirillo__roundUnusedRectangles

open LeanEval.KnotTheory Set Function Filter Metric
open Submission.Lib.PolygonRounding
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Topology NNReal unitInterval

/-- A parametrized ambient identification relative to a fixed obstacle. -/
def RelativeMotion (S : Set R3) (u v : ℝ → R3) : Prop :=
  ∃ H : TopAmbientIsotopy, (∀ t : unitInterval, EqOn (H.H t) id S) ∧ ∀ x, H.H 1 (u x) = v x

theorem RelativeMotion.refl (S : Set R3) (u : ℝ → R3) : RelativeMotion S u u :=
  ⟨identityIsotopy, fun _ _ _ => rfl, fun _ => rfl⟩

theorem RelativeMotion.trans {S : Set R3} {u v w : ℝ → R3} (h : RelativeMotion S u v)
    (k : RelativeMotion S v w) : RelativeMotion S u w := by
  obtain ⟨H,hH,hu⟩ := h
  obtain ⟨G,hG,hv⟩ := k
  refine ⟨composeIsotopies H G, fun t x hx => ?_, fun z => (congrArg (G.H 1) (hu z)).trans (hv z)⟩
  change G.H t (H.H t x) = x
  rw [hH t hx]
  exact hG t hx

theorem RelativeMotion.symm {S : Set R3} {u v : ℝ → R3} (h : RelativeMotion S u v) :
    RelativeMotion S v u := by
  obtain ⟨H, hH, hu⟩ := h
  refine ⟨inverseIsotopy H, fun t x hx => ?_, fun z => ?_⟩
  · change H.Hinv t x = x
    simpa only [hH t hx, id_eq] using H.inv_left t x
  · rw [← hu]
    exact H.inv_left _ _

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
  let u (x : R3) := if x ∈ S then 0 else v (invFun J.curve x)
  have hu (s : ℝ) : u (J.curve s) = v s := by
    have hne : J.curve s ∉ S := disjoint_left.mp hdis (mem_range_self _)
    rw [show u (J.curve s) = v (invFun J.curve (J.curve s)) from ite_eq_right hne]
    apply dist_le_zero.mp
    have h := hchord v ε hp hl (invFun J.curve (J.curve s)) s
    simpa only [invFun_eq (mem_range_self s : J.curve s ∈ range J.curve), dist_self, mul_zero] using h
  have hzero {x : R3} (hx : x ∈ S) : u x = 0 := ite_eq_left hx
  have cross (t : ℝ) (z : R3) (hz : z ∈ S) : dist (u (J.curve t)) (u z) ≤ c * dist (J.curve t) z := by
    rw [hu, hzero hz, dist_zero_right]
    exact (hnorm t).trans (hεr.trans (mul_le_mul_of_nonneg_left (hsep' t hz) c.2))
  have lip : LipschitzOnWith c u (range J.curve ∪ S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro x (⟨s,rfl⟩ | hx) y (⟨t,rfl⟩ | hy)
    · rw [hu, hu]
      exact (hchord v ε hp hl s t).trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mpr hεb) dist_nonneg)
    · exact cross s _ hy
    · simpa only [dist_comm] using cross t _ hx
    · rw [hzero hx, hzero hy, dist_self]
      exact mul_nonneg c.2 dist_nonneg
  obtain ⟨e, he, heq⟩ := lip.extend_finite_dimension
  obtain ⟨H, hH⟩ := ambient_displacement e (he.weaken hsmall)
  refine ⟨H, fun t x hx => ?_, fun s => ?_⟩
  · rw [hH t x, ← heq (Or.inr hx), hzero hx, smul_zero, add_zero, id_eq]
  · simpa only [(show ((1:unitInterval):ℝ) = 1 from rfl), one_smul, ← heq (Or.inl (mem_range_self s)), hu]
      using hH (1 : unitInterval) (J.curve s)

private theorem uniform_periodic_family {A : Type*} [TopologicalSpace A] (a : A)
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

/-- Parametrized knots in a connected family that varies continuously in C¹ are
ambient isotopic relative to any closed set missed by the entire family. -/
theorem relative_motion_of_family {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (J : A → Knot) (S : Set R3) (hS : IsClosed S)
    (hdis : ∀ a, Disjoint (range (J a).curve) S)
    (hc : Continuous (fun p : A × ℝ => (J p.1).curve p.2))
    (hd : Continuous (fun p : A × ℝ => deriv (J p.1).curve p.2)) (a b : A) :
    RelativeMotion S (J a).curve (J b).curve := by
  have near (t : A) : ∀ᶠ s in 𝓝 t, RelativeMotion S (J t).curve (J s).curve := by
    obtain ⟨ε,hε,hext⟩ := small_relative_motion S hS (J t) (hdis t)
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
  let T := {s | RelativeMotion S (J a).curve (J s).curve}
  have hT : IsOpen T := isOpen_iff_mem_nhds.mpr fun t ht => (near t).mono fun s hs => ht.trans hs
  have hC : IsOpen Tᶜ := isOpen_iff_mem_nhds.mpr fun t ht => (near t).mono fun s hs h =>
    ht (h.trans hs.symm)
  have hall : T = univ := (show IsClopen T from ⟨isOpen_compl_iff.mp hC,hT⟩).eq_univ
    ⟨a, RelativeMotion.refl _ _⟩
  exact show b ∈ T from hall ▸ mem_univ b

end Submission.Obl.Piccirillo__roundUnusedRectangles
