import Mathlib
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.SectionReflection
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.IntervalRank

namespace Submission.Obl.E197__exists_kernel_rank_on_pure_strip

open MeasureTheory Filter Set
open Submission.Obl.E197__half_arc_at_two_varying_ranks

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
  {S : Set G} {f : G → ℝ}

/-- The two full-phase rank tests, restricted to a measurable set of sites. -/
structure RankTests {X : Type*} [AddCommGroup X] [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (f : X → ℝ) : Prop where
  measurable_sites : MeasurableSet S
  measurable_rank : Measurable f
  diffuse : ∀ r, ∀ᵐ x ∂μ, x ∈ S → f x ≠ r
  independent : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S → p.2 ∈ S → p.2+p.2-p.1 ∈ S →
    f p.2 ∉ uIoo (f p.1) (f (p.2+p.2-p.1))

theorem reflection_qmp (μ : Measure G) [μ.IsAddHaarMeasure] :
    QuasiMeasurePreserving (fun p : G × G ↦ p.2+p.2-p.1) (μ.prod μ) μ :=
  (measurePreserving_prod_progressionReflection μ).quasiMeasurePreserving.snd

/-- Translate each of the three tests by its prescribed offset, then apply
the same-origin comparison with the atomless first and middle rank laws. -/
theorem RankTests.translated (H : RankTests μ S f) (a b : G) :
    let d := b+b-a
    ∀ᵐ x ∂μ, x+a ∈ S → x+b ∈ S → x+d ∈ S →
      IsExtremalOrConstant (f (x+a)) (f (x+b)) (f (x+d)) := by
  let d := b+b-a
  let site (v : G) := (fun x : G ↦ x+v)
  have hp (v : G) := measurePreserving_add_right μ v
  have htie (v w : G) (r : ℝ) :
      μ {x ∈ (site v ⁻¹' S) ∩ (site w ⁻¹' S) | f (site v x) = r ∧ f (site w x) = r} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [(hp v).quasiMeasurePreserving.ae (H.diffuse r)] with x hx hmem
    exact hx hmem.1.1 hmem.2.1
  apply ae_isExtremalOrConstant_of_ae_independent_reflection μ
    ((hp a).measurable H.measurable_sites) ((hp b).measurable H.measurable_sites)
    ((hp d).measurable H.measurable_sites) (H.measurable_rank.comp (hp a).measurable)
    (H.measurable_rank.comp (hp b).measurable) (H.measurable_rank.comp (hp d).measurable)
    (htie a b) (htie b d)
  filter_upwards [((hp a).prod (hp b)).quasiMeasurePreserving.ae H.independent] with p hp'
  change p.1+a ∈ S → p.2+b ∈ S → p.2+p.2-p.1+d ∈ S →
    f (p.2+b) ∉ uIoo (f (p.1+a)) (f (p.2+p.2-p.1+d))
  change p.1+a ∈ S → p.2+b ∈ S → (p.2+b)+(p.2+b)-(p.1+a) ∈ S → _ at hp'
  have he : (p.2+b)+(p.2+b)-(p.1+a) = p.2+p.2-p.1+d := by dsimp [d]; abel
  simpa only [Prod.map_fst, Prod.map_snd, he] using hp'

/-- Constancy on open connected time intervals implies equality under any
fixed flow displacement whose two sites belong to the interval. -/
theorem RankTests.flow_eq (H : RankTests μ S f) (v : ℝ →+ G) (hv : Continuous v)
    (hline : ∀ x : G, let U := {t | x+v t ∈ S}; IsOpen U ∧ IsPreconnected U) (s : ℝ) :
    ∀ᵐ x ∂μ, x ∈ S → x+v s ∈ S → f (x+v s) = f x := by
  let test (x : G) (a b d : ℝ) :=
    x+v a ∈ S → x+v b ∈ S → x+v d ∈ S →
      IsExtremalOrConstant (f (x+v a)) (f (x+v b)) (f (x+v d))
  have hlineTest : ∀ᵐ x ∂μ, ∀ᵐ p ∂(volume : Measure ℝ).prod volume,
      test x p.1 p.2 (2*p.2-p.1) := by
    have hsite {g : ((ℝ × ℝ) × G) → ℝ} (hg : Measurable g) :
        Measurable (fun z ↦ z.2 + v (g z)) := measurable_snd.add (hv.measurable.comp hg)
    have ha := hsite measurable_fst.fst
    have hb := hsite measurable_fst.snd
    have hd := hsite ((measurable_fst.snd.const_mul 2).sub measurable_fst.fst)
    apply (Measure.ae_ae_comm (p := fun (p : ℝ × ℝ) (x : G) ↦ test x p.1 p.2 (2*p.2-p.1))
      ((ha H.measurable_sites).imp ((hb H.measurable_sites).imp ((hd H.measurable_sites).imp
        (measurableSet_isExtremalOrConstant (H.measurable_rank.comp ha)
          (H.measurable_rank.comp hb) (H.measurable_rank.comp hd)))))).mp
    refine .of_forall fun p ↦ ?_
    simpa only [test, two_mul, map_sub, map_add] using H.translated (v p.1) (v p.2)
  let good (x : G) := x ∈ S → x+v s ∈ S → f (x+v s) = f x
  have hgood : MeasurableSet {x | good x} := H.measurable_sites.imp
    (((measurable_add_const _) H.measurable_sites).imp
      (measurableSet_eq_fun (H.measurable_rank.comp (measurable_add_const _)) H.measurable_rank))
  have horbit : ∀ᵐ x ∂μ, ∀ᵐ t ∂(volume : Measure ℝ), good (x+v t) := by
    filter_upwards [hlineTest] with x hx
    let U := {t | x+v t ∈ S}
    obtain ⟨ho, hc⟩ := hline x
    rcases U.eq_empty_or_nonempty with h | hn
    · exact .of_forall fun t ht ↦ (show t ∉ U by simp [h]) ht |>.elim
    obtain ⟨r,hr⟩ := exists_ae_restrict_eq_const_of_locally_ae_restrict_eq_const
      (μ := volume) (function := fun t ↦ f (x+v t)) hc hn (by
        intro u hu
        obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hu)
        refine ⟨Ioo a b, isOpen_Ioo, hab, hsub, ae_eq_const_of_ae_reflection_rank
          (hab.1.trans hab.2) (H.measurable_rank.comp (hv.measurable.const_add x)) ?_⟩
        filter_upwards [hx] with p hp ha hb hd
        exact hp (hsub ha) (hsub hb) (hsub hd))
    have h := (ae_restrict_iff' ho.measurableSet).mp hr
    filter_upwards [h, (measurePreserving_add_right volume s).quasiMeasurePreserving.ae h]
      with t ht hts ha hb
    simp only [map_add, ← add_assoc] at hts
    exact (hts hb).trans (ht ha).symm
  obtain ⟨t,ht⟩ := ((Measure.ae_ae_comm (p := fun x t ↦ good (x+v t))
    ((measurable_fst.add (hv.measurable.comp measurable_snd)) hgood)).mp horbit).exists
  filter_upwards [(measurePreserving_add_right μ (-v t)).quasiMeasurePreserving.ae ht] with x hx
  simpa only [add_assoc, neg_add_cancel, add_zero] using hx

end Submission.Obl.E197__exists_kernel_rank_on_pure_strip
