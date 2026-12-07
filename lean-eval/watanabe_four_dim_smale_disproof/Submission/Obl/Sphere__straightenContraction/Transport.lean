import Submission.Obl.Sphere__straightenContraction.Chart

open Set Function Metric Filter
open scoped ContDiff Manifold Topology Classical
open Submission.Lib.DiffeomorphismLoops

namespace Submission.Obl.Sphere__straightenContraction

noncomputable section

def chartEquiv (a : Sphere) : V ≃ (poleChart a).source where
  toFun y := ⟨(poleChart a).symm y, fromChart_mem a y⟩
  invFun p := poleChart a p.1
  left_inv := toChart_fromChart a
  right_inv p := Subtype.ext ((poleChart a).left_inv p.2)

/-- Conjugate a permutation through the chart and extend by the identity. -/
def extendChartPerm (a : Sphere) (e : Equiv.Perm V) : Equiv.Perm Sphere :=
  e.extendDomain (chartEquiv a)

theorem extendChartPerm_apply {a x : Sphere} (hx : x ∈ (poleChart a).source)
    (e : Equiv.Perm V) : extendChartPerm a e x =
      (poleChart a).symm (e (poleChart a x)) :=
  Equiv.Perm.extendDomain_apply_subtype _ _ hx

theorem extendChartPerm_apply_off {a x : Sphere} (hx : x ∉ (poleChart a).source)
    (e : Equiv.Perm V) : extendChartPerm a e x = x :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ hx

theorem extendChartPerm_refl (a : Sphere) : extendChartPerm a (Equiv.refl V) = Equiv.refl Sphere :=
  Equiv.Perm.extendDomain_refl _

theorem extendChartPerm_symm (a : Sphere) (e : Equiv.Perm V) :
    (extendChartPerm a e).symm = extendChartPerm a e.symm := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A common compact support makes the extended family jointly smooth across
the omitted point of the stereographic chart. -/
theorem extendChartPerm_smooth (a : Sphere) (e : M → Equiv.Perm V)
    (he : ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞ (fun z : M × V ↦ e z.1 z.2))
    {K : Set V} (hK : IsCompact K) (hoff : ∀ b y, y ∉ K → e b y = y) :
    ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞
      (fun z : M × Sphere ↦ extendChartPerm a (e z.1) z.2) := by
  intro z
  by_cases hz : z.2 ∈ (poleChart a).source
  · have hq := (contMDiffOn_chart (I := 𝓡 4) (n := ∞) (x := a)).contMDiffAt
      ((poleChart a).open_source.mem_nhds hz)
    have h := (fromChart_smooth a).contMDiffAt.comp z <|
      he.contMDiffAt.comp z (contMDiffAt_fst.prodMk (hq.comp z contMDiffAt_snd))
    apply h.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.preimage_mem_nhds ((poleChart a).open_source.mem_nhds hz)]
      with z' hz'
    exact extendChartPerm_apply hz' _
  · let L := (poleChart a).symm '' K
    have hL : IsClosed L := (hK.image (fromChart_smooth a).continuous).isClosed
    have hzc : z.2 ∈ Lᶜ := by
      rintro ⟨v, _, hv⟩
      exact hz (hv ▸ fromChart_mem a v)
    apply contMDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hL.isOpen_compl.mem_nhds hzc)]
      with z' hz'
    by_cases h'z : z'.2 ∈ (poleChart a).source
    · have hnot : poleChart a z'.2 ∉ K := fun hK' ↦ hz'
        ⟨poleChart a z'.2, hK', (poleChart a).left_inv h'z⟩
      rw [extendChartPerm_apply h'z, hoff _ _ hnot, (poleChart a).left_inv h'z]
    · exact extendChartPerm_apply_off h'z _

theorem pullback_square_smooth (f : (ℝ × ℝ) × V → V)
    (hf : ContDiffOn ℝ ∞ f (square ×ˢ univ)) :
    ContMDiff (parameterModel.prod (𝓡 4)) (𝓡 4) ∞
      (fun z : B × V ↦ f (coordinates z.1, z.2)) :=
  hf.contMDiffOn.comp_contMDiff
    ((coordinates_smooth.comp contMDiff_fst).prodMk_space contMDiff_snd)
    (fun z ↦ ⟨coordinates_mem z.1, trivial⟩)

end

end Submission.Obl.Sphere__straightenContraction
