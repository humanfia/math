import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.symmetric_basin_petal_gluing

-- v4.36 port: noncomputable section
noncomputable section


namespace Submission.Obl.antiquadratic_fatou_petal_enlargement

open Set Filter Topology Complex
open scoped ComplexConjugate

noncomputable section

def HalfPlane (R : ℝ) : Set ℂ := {z | R < z.re}

lemma halfPlane_open (R : ℝ) : IsOpen (HalfPlane R) :=
  isOpen_lt continuous_const Complex.continuous_re

lemma halfPlane_nonempty (R : ℝ) : (HalfPlane R).Nonempty :=
  ⟨(R + 1 : ℝ), by simp [HalfPlane]⟩

lemma halfPlane_convex (R : ℝ) : Convex ℝ (HalfPlane R) :=
  convex_halfSpace_re_gt R

lemma halfPlane_simplyConnected (R : ℝ) : IsSimplyConnected (HalfPlane R) := by
  let := (halfPlane_convex R).contractibleSpace (halfPlane_nonempty R)
  change SimplyConnectedSpace (HalfPlane R)
  infer_instance

lemma halfPlane_mono {R S : ℝ} (h : S ≤ R) : HalfPlane R ⊆ HalfPlane S :=
  fun _ hz => lt_of_le_of_lt h hz

lemma analytic_reflected {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (conj z)) :
    AnalyticAt ℂ (fun w => conj (f (conj w))) z :=
  Submission.Obl.symmetric_basin_petal_gluing.analyticAt_conj_comp_conj' hf

structure DiscCover (U : Set ℂ) (T : ℂ → ℂ) (v : ℂ)
    (a b : OpenPartialHomeomorph ℂ ℂ) : Prop where
  mem : v ∈ U
  a_source : a.source = U
  a_target : a.target = Metric.ball 0 1
  a_analytic : AnalyticOnNhd ℂ (fun w => a w) a.source
  a_analytic_symm : AnalyticOnNhd ℂ (fun w => a.symm w) a.target
  b_source : b.source = U
  b_target : b.target = Metric.ball 0 1
  b_analytic : AnalyticOnNhd ℂ (fun w => b w) b.source
  b_analytic_symm : AnalyticOnNhd ℂ (fun w => b.symm w) b.target
  value : b v = 0
  maps : MapsTo T U U
  coord : ∀ w ∈ U, b (T w) = conj (a w) ^ 2

structure Petal (U : Set ℂ) (T : ℂ → ℂ) (R : ℝ)
    (p : OpenPartialHomeomorph ℂ ℂ) : Prop where
  sub : p.source ⊆ U
  target : p.target = HalfPlane R
  analytic : AnalyticOnNhd ℂ (fun w => p w) p.source
  analytic_symm : AnalyticOnNhd ℂ (fun w => p.symm w) p.target
  maps : MapsTo T p.source p.source
  coord : ∀ w ∈ p.source, p (T w) = conj (p w) + (1 / 2 : ℂ)

structure Extends (p q : OpenPartialHomeomorph ℂ ℂ) : Prop where
  sub : p.source ⊆ q.source
  eqOn : EqOn (fun w => q w) (fun w => p w) p.source

lemma Extends.refl (p : OpenPartialHomeomorph ℂ ℂ) : Extends p p :=
  ⟨Subset.rfl, fun _ _ => rfl⟩

lemma Extends.trans {p q r : OpenPartialHomeomorph ℂ ℂ}
    (hpq : Extends p q) (hqr : Extends q r) : Extends p r :=
  ⟨hpq.sub.trans hqr.sub, fun _w hw => (hqr.eqOn (hpq.sub hw)).trans (hpq.eqOn hw)⟩

lemma Extends.symm_eqOn {p q : OpenPartialHomeomorph ℂ ℂ} (h : Extends p q) :
    EqOn (fun t => q.symm t) (fun t => p.symm t) p.target := by
  intro t ht
  have hw := p.map_target ht
  have he : q (p.symm t) = t := (h.eqOn hw).trans (p.right_inv ht)
  change q.symm t = p.symm t
  calc
    q.symm t = q.symm (q (p.symm t)) := congrArg q.symm he.symm
    _ = p.symm t := q.left_inv (h.sub hw)

lemma chart_deriv_ne_zero (p : OpenPartialHomeomorph ℂ ℂ)
    (hp : AnalyticOnNhd ℂ (fun w => p w) p.source)
    (hpi : AnalyticOnNhd ℂ (fun w => p.symm w) p.target) {w : ℂ} (hw : w ∈ p.source) :
    deriv (fun z => p z) w ≠ 0 := by
  have hc := ((hpi (p w) (p.map_source hw)).differentiableAt.hasDerivAt).comp w
    ((hp w hw).differentiableAt.hasDerivAt)
  have hid : HasDerivAt (fun z => p.symm (p z)) 1 w :=
    (hasDerivAt_id w).congr_of_eventuallyEq (p.eventually_left_inverse hw)
  have he := hc.unique hid
  intro hzero
  simp [hzero] at he

lemma analytic_sqrt {V : Set ℂ} (hVo : IsOpen V) (hVc : IsSimplyConnected V)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f V) (hf0 : ∀ z ∈ V, f z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g V ∧ (∀ z, g z ^ 2 = f z) ∧
      (∀ z ∈ V, deriv f z ≠ 0 → deriv g z ≠ 0) := by
  obtain ⟨g, hgc, hg⟩ := Complex.exists_continuousOn_pow_eq hVc hVo hf.continuousOn
    (by rintro ⟨z, hz, he⟩; exact hf0 z hz he) two_ne_zero
  have hg0 (z : ℂ) (hz : z ∈ V) : g z ≠ 0 := by
    intro h
    have := hg z
    simp [h, eq_comm, hf0 z hz] at this
  have hgd (z : ℂ) (hz : z ∈ V) :
      HasDerivAt g (deriv f z / (2 * g z)) z := by
    apply HasDerivAt.of_comp_left (hgc.continuousAt (hVo.mem_nhds hz))
      (by simpa using hasDerivAt_pow 2 (g z)) (hf z hz).differentiableAt.hasDerivAt
      (mul_ne_zero two_ne_zero (hg0 z hz))
    exact Filter.Eventually.of_forall hg
  refine ⟨g, (show DifferentiableOn ℂ g V from fun z hz =>
    (hgd z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hVo, hg, ?_⟩
  intro z hz hd
  rw [(hgd z hz).deriv]
  exact div_ne_zero hd (mul_ne_zero two_ne_zero (hg0 z hz))

lemma analytic_sqrt_extending {V W : Set ℂ} (hVo : IsOpen V)
    (hVc : IsSimplyConnected V) (hWV : W ⊆ V) (hWc : IsPreconnected W)
    {f l : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f V) (hf0 : ∀ z ∈ V, f z ≠ 0)
    (hl : AnalyticOnNhd ℂ l W) (hl2 : ∀ z ∈ W, l z ^ 2 = f z) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g V ∧ (∀ z, g z ^ 2 = f z) ∧
      EqOn g l W ∧ (∀ z ∈ V, deriv f z ≠ 0 → deriv g z ≠ 0) := by
  obtain ⟨g, hg, hg2, hgd⟩ := analytic_sqrt hVo hVc hf hf0
  have hprod : ∀ z ∈ W, (g z - l z) * (g z + l z) = 0 := by
    intro z hz
    calc
      _ = g z ^ 2 - l z ^ 2 := by ring
      _ = 0 := by rw [hg2 z, hl2 z hz, sub_self]
  rcases ((hg.mono hWV).sub hl).eq_zero_or_eq_zero_of_mul_eq_zero
      ((hg.mono hWV).add hl) hprod hWc with he | he
  · exact ⟨g, hg, hg2, fun z hz => sub_eq_zero.mp (he z hz), hgd⟩
  · refine ⟨fun z => -g z, hg.neg, fun z => by simpa using hg2 z, ?_, ?_⟩
    · intro z hz
      exact neg_eq_iff_add_eq_zero.mpr (he z hz)
    · intro z hz hd
      change deriv (-g) z ≠ 0
      rw [deriv.neg]
      exact neg_ne_zero.mpr (hgd z hz hd)

lemma exists_chart_of_analytic_injective {V : Set ℂ} (hVo : IsOpen V) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f V) (hi : InjOn f V) (hd : ∀ z ∈ V, deriv f z ≠ 0) :
    ∃ p : OpenPartialHomeomorph ℂ ℂ, p.source = V ∧ p.target = f '' V ∧
      (∀ z, p z = f z) ∧ AnalyticOnNhd ℂ (fun z => p z) p.source ∧
      AnalyticOnNhd ℂ (fun z => p.symm z) p.target := by
  have hopen : IsOpenMap (V.domRestrict f) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro z
    have he := (hf z z.property).hasStrictDerivAt.map_nhds_eq (hd z z.property)
    have hv := hVo.isOpenEmbedding_subtypeVal.map_nhds_eq z
    change 𝓝 (f z) ≤ Filter.map (f ∘ Subtype.val) (𝓝 z)
    rw [← Filter.map_map, hv, he]
  let p := OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f V)
    hf.continuousOn hopen hVo
  refine ⟨p, rfl, rfl, fun _ => rfl, hf, ?_⟩
  have hdiff : DifferentiableOn ℂ (fun z => p.symm z) p.target := by
    intro z hz
    exact (p.hasStrictDerivAt_symm hz (hd _ (p.map_target hz))
      (hf _ (p.map_target hz)).hasStrictDerivAt).hasDerivAt.differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd p.open_target

end
end Submission.Obl.antiquadratic_fatou_petal_enlargement
