import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkPerturbation
import Submission.Lib.BandedUnlink
import Submission.Lib.RibbonBoundary

open LeanEval.KnotTheory Function Set Filter Metric
open scoped Topology ContDiff NNReal unitInterval

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid

open Lib.PolygonRounding

private theorem separated_loops (f g : ℝ → R3) (cf : Continuous f) (cg : Continuous g)
    (pf : Periodic f 1) (pg : Periodic g 1) (disj : Disjoint (range f) (range g)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r s, δ ≤ dist (f r) (g s) := by
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h₀ : ((0,0) : ℝ × ℝ) ∈ K := by simp [K]
  obtain ⟨p, _, hmin⟩ := hK.exists_isMinOn ⟨_,h₀⟩
    ((cf.comp continuous_fst).dist (cg.comp continuous_snd)).continuousOn
  have hne : f p.1 ≠ g p.2 := by
    intro h
    exact disj.le_bot ⟨mem_range_self p.1,h ▸ mem_range_self p.2⟩
  refine ⟨_,dist_pos.mpr hne,fun r s => ?_⟩
  obtain ⟨a,ha,he⟩ := pf.exists_mem_Ico₀ zero_lt_one r
  obtain ⟨b,hb,he'⟩ := pg.exists_mem_Ico₀ zero_lt_one s
  rw [he,he']
  exact hmin (a := (a,b)) ⟨Ico_subset_Icc_self ha,Ico_subset_Icc_self hb⟩

private theorem continuous_velocity (F : ℝ → ℝ → R3)
    (hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => deriv (F p.1) p.2) := by
  let G (p : ℝ × ℝ) := F p.1 p.2
  have eq (p : ℝ × ℝ) : deriv (F p.1) p.2 = fderiv ℝ G p (0,1) := by
    have d := (hf.differentiable (by simp) p).hasFDerivAt
    exact (d.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  simp_rw [eq]
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem velocity_periodic {f : ℝ → R3} (hp : Periodic f 1) :
    Periodic (deriv f) 1 := by
  intro x
  rw [← deriv_comp_add_const]
  exact congrArg (fun g => deriv g x) (funext hp)

private theorem displacements_locally {ι : Type*} [Finite ι] (H : ℝ → ι → ℝ → R3)
    (hc : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => H p.1 i p.2))
    (hs : ∀ s : unitInterval,
      (∀ i, Periodic (H s i) 1 ∧ InjOn (H s i) (Ico 0 1) ∧ ∀ r, deriv (H s i) r ≠ 0) ∧
      Pairwise fun i j => Disjoint (range (H s i)) (range (H s j)))
    (s : unitInterval) (c : ℝ≥0) (hc₀ : 0 < c) :
    ∀ᶠ t : unitInterval in 𝓝 s, ∀ i j r q,
      dist (H t i r - H s i r) (H t j q - H s j q) ≤ (c : ℝ) * dist (H s i r) (H s j q) := by
  have clock : Continuous (fun p : unitInterval × ℝ => ((p.1:ℝ),p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have smooth (t : unitInterval) (i : ι) : ContDiff ℝ ∞ (H t i) :=
    (hc i).comp (contDiff_const.prodMk contDiff_id)
  have pc (i : ι) {ε : ℝ} (hε : 0 < ε) := eventually_uniform_periodic (fun t : unitInterval => H t i)
    ((hc i).continuous.comp clock) (fun t => ((hs t).1 i).1) s hε
  have vc (i : ι) {ε : ℝ} (hε : 0 < ε) := eventually_uniform_periodic (fun t : unitInterval => deriv (H t i))
    ((continuous_velocity (fun u => H u i) (hc i)).comp clock)
    (fun t => velocity_periodic ((hs t).1 i).1) s hε
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · subst j
    obtain ⟨hp,hi,hr⟩ := (hs s).1 i
    obtain ⟨b,hb,bound⟩ := unit_chord_bound (H s i) (smooth s i) hp hi hr
    let k : ℝ≥0 := ⟨(c:ℝ)*b, mul_nonneg c.2 hb.le⟩
    filter_upwards [vc i (mul_pos hc₀ hb)] with t ht r q
    let e (x : ℝ) := H t i x - H s i x
    have per : Periodic e 1 := ((hs t).1 i).1.sub hp
    have de (x : ℝ) : deriv e x = deriv (H t i) x - deriv (H s i) x :=
      (((smooth t i).differentiable (by simp) x).hasDerivAt.sub
        ((smooth s i).differentiable (by simp) x).hasDerivAt).deriv
    have lip : LipschitzWith k e := by
      apply lipschitzWith_of_nnNorm_deriv_le
        (((smooth t i).sub (smooth s i)).differentiable (by simp))
      intro x
      change ‖deriv e x‖ ≤ (c:ℝ) * b
      rw [de, ← dist_eq_norm]
      exact (ht x).le
    have hk : (k:ℝ) / b = c := mul_div_cancel_right₀ _ hb.ne'
    simpa only [hk] using bound e k per lip r q
  · obtain ⟨δ,hδ,hd⟩ := separated_loops _ _ (smooth s i).continuous (smooth s j).continuous
      ((hs s).1 i).1 ((hs s).1 j).1 ((hs s).2 hij)
    have hpos : 0 < (c:ℝ) * δ / 2 := half_pos (mul_pos hc₀ hδ)
    filter_upwards [pc i hpos, pc j hpos] with t hi hj r q
    calc
      _ ≤ dist (H t i r - H s i r) 0 + dist 0 (H t j q - H s j q) := dist_triangle _ _ _
      _ = dist (H t i r) (H s i r) + dist (H t j q) (H s j q) := by rw [dist_zero_right, dist_zero_left, dist_eq_norm, dist_eq_norm]
      _ ≤ (c:ℝ) * δ := by linarith [hi r, hj q]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hd r q) c.2

/-- A smooth motion of finitely many disjoint regular closed curves has an
ambient endpoint respecting every component and every curve parameter. -/
theorem ambient_of_linkMotion {ι : Type*} [Finite ι] {u v : ι → ℝ → R3}
    (h : Lib.BandedUnlink.LinkMotion u v) :
    ∃ Φ : TopAmbientIsotopy, ∀ i r, Φ.H 1 (u i r) = v i r := by
  obtain ⟨H,hu,hv,hc,hs⟩ := h
  let P (s t : unitInterval) := ∃ Φ : TopAmbientIsotopy, ∀ i r, Φ.H 1 (H s i r) = H t i r
  let L := lipschitzExtensionConstant R3
  let c : ℝ≥0 := ⟨1 / (2*((L:ℝ)+1)), by positivity⟩
  have hc₀ : 0 < c := by
    change 0 < (1:ℝ) / (2*((L:ℝ)+1))
    positivity
  have hsmall : L * c ≤ (1/2 : ℝ≥0) := by
    change (L:ℝ)*(1 / (2*((L:ℝ)+1))) ≤ ((1/2 : ℝ≥0) : ℝ)
    push_cast
    field_simp
    linarith [L.2]
  have loc (s : unitInterval) : ∀ᶠ t in 𝓝 s, P s t := by
    filter_upwards [displacements_locally H hc (fun s => hs s s.2) s c hc₀] with t ht
    obtain ⟨Φ,hΦ⟩ := ambient_of_displacement_bound
      (fun a : ι × ℝ => H s a.1 a.2) (fun a : ι × ℝ => H t a.1 a.2) c hsmall
      (fun a b => ht a.1 b.1 a.2 b.2)
    exact ⟨Φ,fun i r => hΦ (i,r)⟩
  have endpoints : P 0 1 := by
    apply (isPreconnected_univ : IsPreconnected (univ : Set unitInterval)).induction₂ P
      _ _ _ (mem_univ 0) (mem_univ 1)
    · intro s _
      simpa using loc s
    · rintro s t w _ _ _ ⟨Φ,f⟩ ⟨Ψ,g⟩
      exact ⟨composeIsotopies Φ Ψ,fun i r => (congrArg (Ψ.H 1) (f i r)).trans (g i r)⟩
    · rintro s t _ _ ⟨Φ,f⟩
      exact ⟨inverseIsotopy Φ,fun i r => by
        change Φ.Hinv 1 (H t i r) = H s i r
        rw [← f,Φ.inv_left]⟩
  obtain ⟨Φ,hΦ⟩ := endpoints
  change ∀ i r, Φ.H 1 (H 0 i r) = H 1 i r at hΦ
  rw [hu,hv] at hΦ
  exact ⟨Φ,hΦ⟩

theorem linkIsotopic_of_linkMotion {ι : Type*} [Finite ι] {u v : ι → ℝ → R3}
    (h : Lib.BandedUnlink.LinkMotion u v) : Lib.RibbonBoundary.LinkIsotopic u v := by
  obtain ⟨Φ,hΦ⟩ := ambient_of_linkMotion h
  have carries i : Lib.OrientedBraidClosure.Carries (Φ.H 1) (u i) (v i) :=
    ⟨OrderIso.refl ℝ,fun _ => rfl,hΦ i⟩
  exact ⟨Φ,fun i => ⟨i,carries i⟩,fun i => ⟨i,carries i⟩⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid
