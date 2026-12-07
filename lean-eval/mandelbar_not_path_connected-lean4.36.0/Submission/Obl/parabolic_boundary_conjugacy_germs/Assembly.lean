import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_boundary_conjugacy_germs.Transfer

namespace Submission.Obl.parabolic_boundary_conjugacy_germs

open Set Function Filter Topology Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

lemma germs_of_approach (c z : ℂ) (U : Set ℂ) (e : OpenPartialHomeomorph ℂ ℂ)
    (b : ℂ → ℂ) (hU : IsOpen U)
    (hFU : MapsTo (Tantibar c)^[10] U U)
    (hFB : MapsTo (Tantibar c)^[10] (frontier U) (frontier U))
    (hder : ∀ n : ℕ, ∀ w ∈ frontier U, deriv (Tantibar c)^[10 * n] w ≠ 0)
    (hcover : ∀ V : Set ℂ, IsOpen V → z ∈ V → ∀ x ∈ frontier U,
      ∃ n : ℕ, ∃ y ∈ V ∩ frontier U, (Tantibar c)^[10 * n] y = x)
    (hze : z ∈ e.source)
    (he : AnalyticOnNhd ℂ (fun w => e w) e.source)
    (he' : AnalyticOnNhd ℂ (fun w => e.symm w) e.target)
    (heU : (fun w => e w) '' U = conj '' U)
    (hconj : ∀ w ∈ U, e ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (e w))
    (hb : ContinuousOn b (closure U)) (hbb : BijOn b (closure U) (closure (conj '' U)))
    (hbe : EqOn b (fun w => e w) U)
    (hA : ∀ x ∈ frontier U, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∃ C ⊆ U ∩ ball x ε, IsPreconnected C ∧ U ∩ ball x δ ⊆ C) :
    ∀ x ∈ frontier U, ∃ v : OpenPartialHomeomorph ℂ ℂ, x ∈ v.source ∧
      AnalyticOnNhd ℂ (fun w => v w) v.source ∧
      AnalyticOnNhd ℂ (fun w => v.symm w) v.target ∧
      EqOn (fun w => v w) b (closure U ∩ v.source) := by
  intro x hx
  obtain ⟨n, y, ⟨hye, hyB⟩, hyx⟩ := hcover e.source e.open_source hze x hx
  have hbye : b y = e y := eqOn_closure_inter_open e.open_source hb e.continuousOn
    (hbe.mono inter_subset_left) ⟨hyB.1, hye⟩
  have hconjo : IsOpen (conj '' U) := Complex.conjCLE.toHomeomorph.isOpenMap _ hU
  have hby : b y ∈ frontier (conj '' U) :=
    map_frontier_of_bijOn_closure hU hconjo hbb heU hbe hyB
  have hfront : conj '' frontier U = frontier (conj '' U) :=
    Complex.conjCLE.toHomeomorph.image_frontier U
  rw [← hfront] at hby
  obtain ⟨w, hw, hwb⟩ := hby
  have hwb' : conj w = e y := hwb.trans hbye
  have hder' : deriv (Tantibar (conj c))^[10 * n] (e y) ≠ 0 := by
    rw [← hwb', deriv_conj_tantibar_iterate]
    exact fun h => hder n w hw (by simpa using congrArg conj h)
  obtain ⟨p, hyp, hp, hp', hpf⟩ :=
    exists_analytic_chart (analytic_tantibar_ten_mul c n y (mem_univ _)) (hder n y hyB)
  obtain ⟨r, hyr, hr, hr', hrg⟩ :=
    exists_analytic_chart (analytic_tantibar_ten_mul (conj c) n (e y) (mem_univ _)) hder'
  have hpyx : p y = x := by rw [hpf]; exact hyx
  have hpU : MapsTo (fun w => p w) U U := by
    rw [show (fun w => p w) = (Tantibar c)^[10 * n] from hpf]
    exact mapsTo_tantibar_ten_mul hFU n
  have hpB : MapsTo (fun w => p w) (frontier U) (frontier U) := by
    rw [show (fun w => p w) = (Tantibar c)^[10 * n] from hpf]
    exact mapsTo_tantibar_ten_mul hFB n
  have hside := local_inverse_mapsTo_of_approach hU p hyp hyB hpU hpB (hpyx.symm ▸ hA x hx)
  have hconj' : ∀ w ∈ U, e (p w) = r (e w) := by
    rw [hpf, hrg]
    exact conjugacy_tantibar_ten_mul hFU hconj n
  simpa only [hpyx] using
    transport_chart p e r hp' hp he he' hr hr' hyp hye hyr hb hbe hconj' hside

end Submission.Obl.parabolic_boundary_conjugacy_germs
