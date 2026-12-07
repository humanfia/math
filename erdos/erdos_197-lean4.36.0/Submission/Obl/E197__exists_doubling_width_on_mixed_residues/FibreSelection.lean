import Submission.Lib.ResidueArcs
import Submission.Obl.E197__exists_doubling_width_on_mixed_residues.Translations

namespace Submission.Obl.E197__exists_doubling_width_on_mixed_residues

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs
open scoped ENNReal Topology symmDiff

private theorem ae_on_dyadic_band {p : ℝ → Prop} (h : ∀ᵐ x ∂expMeasure 1, p x) :
    ∀ᵐ x ∂volume.restrict (Ioo (1 : ℝ) 2), p x := by
  change ∀ᵐ x ∂volume.withDensity (exponentialPDF 1), p x at h
  have hd : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have h' := (ae_withDensity_iff hd).mp h
  filter_upwards [ae_restrict_of_ae h', ae_restrict_mem measurableSet_Ioo] with x hx hband
  exact hx (ENNReal.ofReal_pos.mpr (exponentialPDFReal_pos one_pos (one_pos.trans hband.1))).ne'

private def GoodTests {Y : Type*} (d : ℤ → Y → ℝ) (T : Y → Y) (v : Y) : Prop :=
  BddAbove (range (fun k ↦ d k v)) ∧ Tendsto (fun k ↦ d k v) atBot (𝓝 0) ∧
    (∃ k, 0 < d k v) ∧ ∀ k, d (k + 1) (T v) = d k v

private theorem measurableSet_goodTests {Y : Type*} [MeasurableSpace Y]
    {d : ℤ → Y → ℝ} (hd : ∀ k, Measurable (d k)) {T : Y → Y} (hT : Measurable T) :
    MeasurableSet {v | GoodTests d T v} := by
  have hpos : MeasurableSet {v | ∃ k, 0 < d k v} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun k ↦ measurableSet_lt measurable_const (hd k)
  have hshift : MeasurableSet {v | ∀ k, d (k + 1) (T v) = d k v} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun k ↦ measurableSet_eq_fun ((hd (k + 1)).comp hT) (hd k)
  exact (measurableSet_bddAbove_range hd).inter
    ((measurableSet_tendsto (𝓝 0) hd).inter (hpos.inter hshift))

/-- Choose the ordinary residue and real layer using only the numerical translation
tests. The offsets and half-arc representations need no joint measurable choices. -/
theorem width_on_fixed_fibre (m : Model) (X : System) (c : Bool) (A : Set Phase)
    [IsFiniteMeasure m.ordinaryHaar] (hA : 0 < m.ordinaryHaar A) (hstep : Measurable X.step)
    (u : ℝ →+ Phase) (hu : Continuous u)
    (hgeom : ∀ᵐ P ∂(X.invariant : Measure X.states), ∀ᵐ s ∂m.ordinaryHaar.restrict A,
      ∀ᵐ x ∂expMeasure 1,
        (∀ t : ℝ, MeasurePreserving (fun z ↦ z + u t) (fibre m s) (fibre m s)) ∧
        (∃ t : ℝ, ¬ (fun z ↦ z + u t) ⁻¹' region m P.1 c x =ᵐ[fibre m s] region m P.1 c x) ∧
        ∃ b : Phase, MeasurePreserving (fun z ↦ z + z + b) (fibre m s) (fibre m s) ∧
          (fun z ↦ z + z + b) ⁻¹' region m (X.step P).1 c x =ᵐ[fibre m s] (region m P.1 c x)ᶜ) :
    ∃ w : X.states → ℝ, Measurable w ∧ (∀ᵐ P ∂(X.invariant : Measure X.states), 0 < w P) ∧
      (∀ᵐ P ∂(X.invariant : Measure X.states), w (X.step P) = 2 * w P) := by
  let Sample := X.states × Phase × ℝ
  let E (v : Sample) := region m v.1.1 c v.2.2
  let event := {p : Sample × Phase | p.2 ∈ E p.1}
  have hparams : Measurable (fun p : Sample × Phase ↦ (p.1.1.1, p.1.2.2, p.2)) := by
    exact (measurable_subtype_coe.comp measurable_fst.fst).prodMk
      (measurable_fst.snd.snd.prodMk measurable_snd)
  have hweight := (measurable_sectionWeight m c).comp hparams
  simp only [Function.comp_def] at hweight
  have hevent : MeasurableSet event := by
    change MeasurableSet {p : Sample × Phase | (1/2 : ℝ) < sectionWeight m p.1.1.1 c (p.1.2.2,p.2)}
    exact measurableSet_lt measurable_const hweight
  let : IsMarkovKernel (fibre m) := fibre_markov m
  let κ : Kernel Sample Phase := (fibre m).comap (fun v : Sample ↦ v.2.1) measurable_snd.fst
  let d (k : ℤ) (v : Sample) := dyadicChange (κ v) u (E v) k
  have hd (k : ℤ) : Measurable (d k) := by
    let shift (p : Sample × Phase) := (p.1, p.2 + u ((2:ℝ)^k))
    have hs : Measurable shift := measurable_fst.prodMk (measurable_snd.add_const _)
    exact (Kernel.measurable_kernel_prodMk_left (κ := κ) ((hs hevent).symmDiff hevent)).ennreal_toReal
  let T (v : Sample) : Sample := (X.step v.1, v.2)
  have hT : Measurable T := (hstep.comp measurable_fst).prodMk measurable_snd
  have hgood := measurableSet_goodTests hd hT
  let μ := (X.invariant : Measure X.states)
  let σ := m.ordinaryHaar.restrict A
  let τ := volume.restrict (Ioo (1:ℝ) 2)
  have h : ∀ᵐ P ∂μ, ∀ᵐ v ∂σ.prod τ, GoodTests d T (P,v) := by
    filter_upwards [hgeom] with P hP
    apply (ae_prod_iff_ae_ae (measurable_prodMk_left hgood)).mpr
    filter_upwards [hP] with s hs
    apply ae_on_dyadic_band
    filter_upwards [hs] with x hx
    have hE (Q : X.states) : MeasurableSet (region m Q.1 c x) :=
      measurable_prodMk_left (x := (Q,s,x)) hevent
    exact dyadicChange_tests u hu hx.1 (hE P) (hE (X.step P)) hx.2.1 hx.2.2
  have hfibres := ae_ae_of_ae_prod ((ae_ae_comm hgood).mp h)
  let : NeZero (m.ordinaryHaar A) := ⟨hA.ne'⟩
  let : NeZero (volume (Ioo (1:ℝ) 2)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨s, hs⟩ := hfibres.exists
  obtain ⟨x, hx⟩ := hs.exists
  let v := (s,x)
  exact exists_width_of_shifted_oscillations μ X.step (fun k P ↦ d k (P,v))
    (fun k ↦ (hd k).comp measurable_prodMk_right)
    (hx.mono fun _ hg ↦ hg.1) (hx.mono fun _ hg ↦ hg.2.1)
    (hx.mono fun _ hg ↦ hg.2.2.1) (hx.mono fun _ hg ↦ hg.2.2.2)

end Submission.Obl.E197__exists_doubling_width_on_mixed_residues
