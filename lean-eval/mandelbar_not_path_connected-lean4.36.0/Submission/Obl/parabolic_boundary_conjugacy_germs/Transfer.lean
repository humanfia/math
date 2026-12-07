import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_boundary_conjugacy_germs.Charts

namespace Submission.Obl.parabolic_boundary_conjugacy_germs

open Set Function Filter Topology Metric

lemma local_inverse_mapsTo_of_approach {U : Set ℂ} (hU : IsOpen U)
    (p : OpenPartialHomeomorph ℂ ℂ) {y : ℂ} (hy : y ∈ p.source)
    (hyU : y ∈ frontier U) (hpU : MapsTo (fun w => p w) U U)
    (hpB : MapsTo (fun w => p w) (frontier U) (frontier U))
    (hA : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C ⊆ U ∩ ball (p y) ε,
      IsPreconnected C ∧ U ∩ ball (p y) δ ⊆ C) :
    ∃ S : Set ℂ, IsOpen S ∧ p y ∈ S ∧ S ⊆ p.target ∧
      MapsTo (fun w => p.symm w) (U ∩ S) U := by
  obtain ⟨ε, hε, hεp⟩ := Metric.mem_nhds_iff.mp (p.open_target.mem_nhds (p.map_source hy))
  obtain ⟨δ, hδ, C, hC, hCc, hδC⟩ := hA ε hε
  have hCp : C ⊆ p.target := fun w hw => hεp (hC hw).2
  have hqC : IsPreconnected (p.symm '' C) :=
    hCc.image p.symm (p.continuousOn_symm.mono hCp)
  have havoid : Disjoint (p.symm '' C) (frontier U) := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hqw
    have hwB := hpB hqw
    dsimp only at hwB
    rw [p.right_inv (hCp hw)] at hwB
    exact hwB.2 (by rw [hU.interior_eq]; exact (hC hw).1)
  have hN : p.source ∩ p ⁻¹' ball (p y) δ ∈ 𝓝 y :=
    inter_mem (p.open_source.mem_nhds hy)
      ((p.continuousAt hy).preimage_mem_nhds (ball_mem_nhds _ hδ))
  obtain ⟨t, ⟨htp, htδ⟩, htU⟩ := mem_closure_iff_nhds.mp hyU.1 _ hN
  have hptC : p t ∈ C := hδC ⟨hpU htU, htδ⟩
  have hmeet : (p.symm '' C ∩ U).Nonempty :=
    ⟨t, ⟨p t, hptC, p.left_inv htp⟩, htU⟩
  have hqCU : p.symm '' C ⊆ U := by
    apply IsPreconnected.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) _ hmeet hqC
    intro w hw
    by_cases hwU : w ∈ U
    · exact Or.inl hwU
    · right
      intro hwcl
      exact disjoint_left.mp havoid hw ⟨hwcl, fun hi => hwU (interior_subset hi)⟩
  refine ⟨ball (p y) δ ∩ p.target, isOpen_ball.inter p.open_target,
    ⟨mem_ball_self hδ, p.map_source hy⟩, inter_subset_right, ?_⟩
  intro w hw
  exact hqCU ⟨w, hδC ⟨hw.1, hw.2.1⟩, rfl⟩

lemma transport_chart {U : Set ℂ} {b : ℂ → ℂ} {y : ℂ}
    (p e r : OpenPartialHomeomorph ℂ ℂ)
    (hp : AnalyticOnNhd ℂ (fun w => p.symm w) p.target)
    (hp' : AnalyticOnNhd ℂ (fun w => p w) p.source)
    (he : AnalyticOnNhd ℂ (fun w => e w) e.source)
    (he' : AnalyticOnNhd ℂ (fun w => e.symm w) e.target)
    (hr : AnalyticOnNhd ℂ (fun w => r w) r.source)
    (hr' : AnalyticOnNhd ℂ (fun w => r.symm w) r.target)
    (hy : y ∈ p.source) (hye : y ∈ e.source) (hyr : e y ∈ r.source)
    (hb : ContinuousOn b (closure U))
    (hbe : EqOn b (fun w => e w) U)
    (hconj : ∀ w ∈ U, e (p w) = r (e w))
    (hside : ∃ S : Set ℂ, IsOpen S ∧ p y ∈ S ∧ S ⊆ p.target ∧
      MapsTo (fun w => p.symm w) (U ∩ S) U) :
    ∃ v : OpenPartialHomeomorph ℂ ℂ, p y ∈ v.source ∧
      AnalyticOnNhd ℂ (fun w => v w) v.source ∧
      AnalyticOnNhd ℂ (fun w => v.symm w) v.target ∧
      EqOn (fun w => v w) b (closure U ∩ v.source) := by
  obtain ⟨S, hSo, hSy, hSp, hqU⟩ := hside
  let v₀ := (p.symm.trans e).trans r
  let v := v₀.restr S
  have hx₀ : p y ∈ v₀.source := by
    change (p y ∈ p.target ∧ p.symm (p y) ∈ e.source) ∧ e (p.symm (p y)) ∈ r.source
    rw [p.left_inv hy]
    exact ⟨⟨p.map_source hy, hye⟩, hyr⟩
  have hx : p y ∈ v.source := by
    change p y ∈ v₀.source ∩ interior S
    rw [hSo.interior_eq]
    exact ⟨hx₀, hSy⟩
  have hv : AnalyticOnNhd ℂ (fun w => v w) v.source :=
    analytic_chart_restr (analytic_chart_trans (analytic_chart_trans hp he) hr)
  have hv' : AnalyticOnNhd ℂ (fun w => v.symm w) v.target :=
    analytic_chart_restr_symm
      (analytic_chart_trans_symm (analytic_chart_trans_symm hp' he') hr')
  refine ⟨v, hx, hv, hv', ?_⟩
  apply (eqOn_closure_inter_open v.open_source hb v.continuousOn _).symm
  intro w hw
  have hwS : w ∈ S := interior_subset hw.2.2
  have hwpt : w ∈ p.target := hSp hwS
  have hqwU : p.symm w ∈ U := hqU ⟨hw.1, hwS⟩
  calc
    b w = e w := hbe hw.1
    _ = e (p (p.symm w)) := by rw [p.right_inv hwpt]
    _ = r (e (p.symm w)) := hconj _ hqwU
    _ = v w := rfl

end Submission.Obl.parabolic_boundary_conjugacy_germs
