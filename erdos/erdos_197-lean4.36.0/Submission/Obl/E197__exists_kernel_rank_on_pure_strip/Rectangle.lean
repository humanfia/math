import Submission.Obl.E197__exists_kernel_rank_on_pure_strip.Chart
import Submission.Obl.E197__exists_kernel_rank_on_pure_strip.LineRigidity

namespace Submission.Obl.E197__exists_kernel_rank_on_pure_strip

open MeasureTheory Filter Set

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K]
  [BorelSpace K] {ν : Measure K} [ν.IsAddHaarMeasure]
  {U : Set Plane} {A : Set K} {f : Plane × K → ℝ}

omit [T2Space K] [BorelSpace K] in
/-- A conull test independent of the base coordinates descends by choosing
one typical base point in the nonempty open region. -/
theorem ae_from_box {P : K → Prop} (ho : IsOpen U) (hn : U.Nonempty)
    (h : ∀ᵐ z ∂plane.prod ν, z ∈ U ×ˢ A → P z.2) : ∀ᵐ k ∂ν, k ∈ A → P k := by
  obtain ⟨b,hb,hk⟩ := ((frequently_ae_mem_iff.mpr (ho.measure_pos plane hn).ne').and_eventually
    (Measure.ae_ae_of_ae_prod h)).exists
  exact hk.mono fun k hk ha ↦ hk ⟨hb,ha⟩

/-- Every horizontal displacement along a line in the base preserves the
rank when both endpoints lie in the convex region. -/
theorem base_translation (H : RankTests (plane.prod ν) (U ×ˢ A) f) (ho : IsOpen U)
    (hc : Convex ℝ U) (d : Plane) :
    ∀ᵐ z ∂plane.prod ν, z ∈ U ×ˢ A → z.1+d ∈ U → f (z.1+d,z.2) = f z := by
  let l := LinearMap.toSpanSingleton ℝ Plane d
  let v : ℝ →+ Plane × K := l.toAddMonoidHom.prod 0
  have hv : Continuous v :=
    (show Continuous (fun t : ℝ ↦ t • d) from continuous_id.smul continuous_const).prodMk
      continuous_const
  have h := H.flow_eq v hv (fun z ↦ by
    let g : ℝ →ᵃ[ℝ] Plane := AffineMap.const ℝ ℝ z.1 + l.toAffineMap
    by_cases hk : z.2 ∈ A
    · have he : {t | z + v t ∈ U ×ˢ A} = g ⁻¹' U := by
        ext t
        change (z.1 + t • d ∈ U ∧ z.2 + 0 ∈ A) ↔ z.1 + t • d ∈ U
        simp [hk]
      rw [he]
      exact ⟨ho.preimage (continuous_const.add (continuous_id.smul continuous_const)),
        (hc.affine_preimage g).isPreconnected⟩
    · have he : {t | z + v t ∈ U ×ˢ A} = ∅ := by
        ext t
        change (z.1 + t • d ∈ U ∧ z.2+0 ∈ A) ↔ False
        simp [hk]
      rw [he]
      exact ⟨isOpen_empty, isPreconnected_empty⟩) 1
  filter_upwards [h] with z hz hs hu
  have he : z + v 1 = (z.1+d,z.2) := by
    change (z.1 + (1:ℝ) • d,z.2+0) = _
    simp
  rw [he] at hz
  exact hz hs ⟨hu,hs.2⟩

/-- Fubini turns the fixed-displacement comparisons into equality to one
measurable slice of the rank field. -/
theorem exists_kernel_slice (H : RankTests (plane.prod ν) (U ×ˢ A) f)
    (ho : IsOpen U) (hn : U.Nonempty) (hc : Convex ℝ U) :
    ∃ R : K → ℝ, Measurable R ∧ ∀ᵐ z ∂plane.prod ν, z ∈ U ×ˢ A → f z = R z.2 := by
  let test (d : Plane) (z : Plane × K) :=
    z ∈ U ×ˢ A → z.1+d ∈ U → f (z.1+d,z.2) = f z
  have ht : ∀ᵐ z ∂plane.prod ν, ∀ᵐ d ∂plane, test d z := by
    have hsum : Measurable (fun w : Plane × (Plane × K) ↦ w.2.1+w.1) := measurable_snd.fst.add measurable_fst
    apply (Measure.ae_ae_comm (p := test) ((measurable_snd H.measurable_sites).imp
      ((hsum ho.measurableSet).imp (measurableSet_eq_fun
        (H.measurable_rank.comp (hsum.prodMk measurable_snd.snd))
        (H.measurable_rank.comp measurable_snd))))).mp
    exact .of_forall fun d ↦ base_translation H ho hc d
  let compare (z : Plane × K) (b : Plane) := z ∈ U ×ˢ A → b ∈ U → f z = f (b,z.2)
  have hpair : ∀ᵐ z ∂plane.prod ν, ∀ᵐ b ∂plane, compare z b := by
    filter_upwards [ht] with z hz
    filter_upwards [(measurePreserving_add_left plane (-z.1)).quasiMeasurePreserving.ae hz] with b hb
    change z ∈ U ×ˢ A → z.1+(-z.1+b) ∈ U → f (z.1+(-z.1+b),z.2) = f z at hb
    rw [add_neg_cancel_left] at hb
    exact fun hs hmem ↦ (hb hs hmem).symm
  have hswap := (Measure.ae_ae_comm (p := compare) ((measurable_fst H.measurable_sites).imp
    ((measurable_snd ho.measurableSet).imp (measurableSet_eq_fun
      (H.measurable_rank.comp measurable_fst)
      (H.measurable_rank.comp (measurable_snd.prodMk measurable_fst.snd)))))).mp hpair
  obtain ⟨b,hb,hz⟩ := ((frequently_ae_mem_iff.mpr (ho.measure_pos plane hn).ne').and_eventually hswap).exists
  exact ⟨fun k ↦ f (b,k), H.measurable_rank.comp measurable_prodMk_left, hz.mono fun _ h hs ↦ h hs hb⟩

omit [T2Space K] [BorelSpace K] in
/-- Regroup two independent base points and two independent kernel points.
The associativity and swap maps all preserve their product measures. -/
private theorem pair_chart :
    MeasurePreserving (fun p : (Plane × Plane) × (K × K) ↦ ((p.1.1,p.2.1), (p.1.2,p.2.2)))
      ((plane.prod plane).prod (ν.prod ν)) ((plane.prod ν).prod (plane.prod ν)) := by
  have first := measurePreserving_prodAssoc plane plane (ν.prod ν)
  have second := (MeasurePreserving.id plane).prod
    ((measurePreserving_prodAssoc plane ν ν).symm MeasurableEquiv.prodAssoc)
  have swap := (MeasurePreserving.id plane).prod
    ((Measure.measurePreserving_swap (μ := plane) (ν := ν)).prod (MeasurePreserving.id ν))
  have fourth := (MeasurePreserving.id plane).prod (measurePreserving_prodAssoc ν plane ν)
  have last := (measurePreserving_prodAssoc plane ν (plane.prod ν)).symm MeasurableEquiv.prodAssoc
  exact last.comp (fourth.comp (swap.comp (second.comp first)))

/-- Descend the tests to the common slice. The configurations whose three
base points stay inside the region have positive measure, since they form
an open set containing the diagonal of the region. -/
theorem kernel_slice_tests (H : RankTests (plane.prod ν) (U ×ˢ A) f)
    (ho : IsOpen U) (hn : U.Nonempty) (hA : MeasurableSet A) {R : K → ℝ}
    (hR : Measurable R) (hrep : ∀ᵐ z ∂plane.prod ν, z ∈ U ×ˢ A → f z = R z.2) :
    RankTests ν A R := by
  refine ⟨hA, hR, ?_, ?_⟩
  · intro r
    apply ae_from_box ho hn
    filter_upwards [H.diffuse r, hrep] with z hz he hs
    rw [← he hs]
    exact hz hs
  · let μ := plane.prod ν
    have href := reflection_qmp (plane.prod ν)
    have h : ∀ᵐ p ∂μ.prod μ, p.1 ∈ U ×ˢ A → p.2 ∈ U ×ˢ A → p.2+p.2-p.1 ∈ U ×ˢ A →
        R p.2.2 ∉ uIoo (R p.1.2) (R (p.2.2+p.2.2-p.1.2)) := by
      filter_upwards [H.independent, Measure.quasiMeasurePreserving_fst.ae hrep,
        Measure.quasiMeasurePreserving_snd.ae hrep, href.ae hrep] with p hp h₁ h₂ h₃ ha hb hd
      simpa only [h₁ ha, h₂ hb, h₃ hd, Prod.snd_sub, Prod.snd_add] using hp ha hb hd
    have hpair := Measure.ae_ae_of_ae_prod (pair_chart.quasiMeasurePreserving.ae h)
    let V := {p : Plane × Plane | p.1 ∈ U ∧ p.2 ∈ U ∧ p.2+p.2-p.1 ∈ U}
    have hv : IsOpen V := (ho.preimage continuous_fst).inter ((ho.preimage continuous_snd).inter
      (ho.preimage ((continuous_snd.add continuous_snd).sub continuous_fst)))
    obtain ⟨b,hb⟩ := hn
    have hV : V.Nonempty := ⟨(b,b), hb, hb, by simpa using hb⟩
    obtain ⟨q,hq,hk⟩ := ((frequently_ae_mem_iff.mpr (hv.measure_pos (plane.prod plane) hV).ne').and_eventually hpair).exists
    filter_upwards [hk] with k hk ha hb hd
    exact hk ⟨hq.1,ha⟩ ⟨hq.2.1,hb⟩ ⟨hq.2.2,hd⟩

end Submission.Obl.E197__exists_kernel_rank_on_pure_strip
