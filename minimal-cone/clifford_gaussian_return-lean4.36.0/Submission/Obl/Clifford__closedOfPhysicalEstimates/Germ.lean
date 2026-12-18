import Submission.Obl.Clifford__closedOfPhysicalEstimates.AllOrders

/-! # Reading values and derivatives from a coherent limit -/
open Set Filter Metric
open scoped ContDiff Topology NNReal
open Submission.Lib.CliffordGraph
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
open Peak (triangle triangle_compact)
open Cap (arc radius)

variable {G : ℕ → Scalar} {C : ℕ → Endpoints} {L : ℝ≥0} {M : ℕ → ℝ}
    {g : Scalar} {c : Endpoints} {P : Series} {K : Set Base}

def reading : DSpace 0 ≃ₗᵢ[ℝ] ℝ := continuousMultilinearCurryFin0 ℝ Base ℝ
def first : DSpace 1 →L[ℝ] Base →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ Base (DSpace 0) ℝ
    reading.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (curry 0).toContinuousLinearEquiv.toContinuousLinearMap

def val (P : Series) : Scalar := reading ∘ P 0
def grad (P : Series) : Base → Base →L[ℝ] ℝ := first ∘ P 1

theorem reading_eq (g : Scalar) (z : Base) : reading (iteratedFDeriv ℝ 0 g z) = g z := by
  rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply,reading,
    LinearIsometryEquiv.apply_symm_apply]

theorem first_eq (hg : ContDiff ℝ ∞ g) (z : Base) :
    first (iteratedFDeriv ℝ 1 g z) = fderiv ℝ g z := by
  let a := reading.toContinuousLinearEquiv.toContinuousLinearMap
  change a.comp (curry 0 (iteratedFDeriv ℝ (0+1) g z)) = _
  rw [curry_apply]
  have he : a ∘ iteratedFDeriv ℝ 0 g = g := funext <| reading_eq g
  have hd := hg.differentiable_iteratedFDeriv (m := 0) (by simp) z
  exact ((a.hasFDerivAt.comp z hd.hasFDerivAt).fderiv.symm.trans
    (congrArg (fun f : Scalar => fderiv ℝ f z) he))

theorem Coherent.value_smooth (h : Coherent P K) : ContDiffOn ℝ ∞ (val P) K :=
  (LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := DSpace 0) (F := ℝ) reading).comp_contDiffOn
    (h.smooth 0)

theorem Coherent.grad_smooth (h : Coherent P K) : ContDiffOn ℝ ∞ (grad P) K :=
  first.contDiff.comp_contDiffOn (h.smooth 1)

theorem Coherent.derivative (h : Coherent P K) (z : Base) (hz : z ∈ K) :
    HasFDerivWithinAt (val P) (grad P z) K z :=
  reading.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt z
    (h 0 z hz)

theorem Coherent.agree (h : Coherent P K) (hu : UniqueDiffOn ℝ K)
    (hg : ContDiff ℝ ∞ g) (he : EqOn g (val P) K) (j : ℕ) :
    EqOn (iteratedFDeriv ℝ j g) (P j) K := by
  induction j with
  | zero =>
    intro z hz
    apply reading.injective
    rw [reading_eq]
    exact he hz
  | succ j ih =>
    intro z hz
    apply (curry j).injective
    rw [curry_apply]
    have hd := (hg.iteratedFDeriv_right (i := j) (m := ∞) (by simp)).differentiable (by simp) z
    exact (hu z hz).eq hd.hasFDerivAt.hasFDerivWithinAt ((h j z hz).congr ih (ih hz))

theorem Converging.range (h : Converging C c) (hf : ∀ n, Frame (G n) (C n) L)
    (r : ℝ) (hr : r ∈ unit) : c r ∈ unit :=
  isClosed_Icc.mem_of_tendsto (h.point hr) (Eventually.of_forall fun n => (hf n).range _ hr)

theorem Converging.lip (h : Converging C c) (hf : ∀ n, Frame (G n) (C n) L) :
    LipschitzOnWith L c unit := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  exact le_of_tendsto ((h.point hx).dist (h.point hy)) <| Eventually.of_forall fun n =>
    lipschitzOnWith_iff_dist_le_mul.mp (hf n).lip _ hx _ hy

theorem Converging.subset (h : Converging C c) (hf : ∀ n, Frame (G n) (C n) L) :
    region c ⊆ triangle := by
  rw [← coord_range (fun r hr => (h.range hf r hr).1)]
  rintro _ ⟨w,hw,rfl⟩
  apply triangle_compact.isClosed.mem_of_tendsto
    (h.coord_limit strictMono_id hw (fun _ => hw) tendsto_const_nhds)
  filter_upwards with n
  apply domain_sub (G n)
  rw [← (hf n).exact_region,← coord_range (fun r hr => ((hf n).range r hr).1)]
  exact mem_image_of_mem _ hw

variable {Z : ℕ → Base} {z : Base}

theorem Converging.mem (h : Converging C c) (hf : ∀ n, Frame (G n) (C n) L)
    (hm : ∀ n, Z n ∈ domain (G n)) (ht : Tendsto Z atTop (𝓝 z)) :
    z ∈ region c := by
  have ha (n : ℕ) : Z n ∈ region (C n) := (hf n).exact_region.symm ▸ hm n
  have hr : Tendsto (fun n => radius (Z n)) atTop (𝓝 (radius z)) :=
    ht.fst_nhds.add (ht.snd_nhds.pow 2)
  have hy := isClosed_Icc.mem_of_tendsto hr (Eventually.of_forall fun n => (ha n).1)
  refine ⟨hy,le_of_tendsto_of_tendsto ht.snd_nhds.abs
    (h.along strictMono_id hy (fun n => (ha n).1) hr) ?_⟩
  exact Eventually.of_forall fun n => (ha n).2

theorem Uniform.moving (hu : Uniform G C P) (hf : ∀ n, Frame (G n) (C n) L)
    (hm : ∀ n, Z n ∈ domain (G n)) (ht : Tendsto Z atTop (𝓝 z)) (j : ℕ) :
    Tendsto (fun n => iteratedFDeriv ℝ j (G n) (Z n)) atTop (𝓝 (P j z)) := by
  have hw : ∀ᶠ n in atTop, Z n ∈ triangle := Eventually.of_forall fun n => domain_sub _ (hm n)
  have hz := triangle_compact.isClosed.mem_of_tendsto ht hw
  apply ((hu j).tendsto_comp (hu.cont hf j _ hz)
    (tendsto_nhdsWithin_iff.mpr ⟨ht,hw⟩)).congr'
  filter_upwards with n
  have hn : Z n ∈ region (C n) := (hf n).exact_region.symm ▸ hm n
  simp only [samples,Function.comp_apply,retract_id hn]

theorem Uniform.read (hu : Uniform G C P) (hf : ∀ n, Frame (G n) (C n) L)
    (hm : ∀ n, Z n ∈ domain (G n)) (ht : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => G n (Z n)) atTop (𝓝 (val P z)) := by
  apply ((reading.continuous.tendsto _).comp (hu.moving hf hm ht 0)).congr'
  exact Eventually.of_forall fun _ => reading_eq _ _

theorem Uniform.diff (hu : Uniform G C P) (hf : ∀ n, Frame (G n) (C n) L)
    (hm : ∀ n, Z n ∈ domain (G n)) (ht : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => fderiv ℝ (G n) (Z n)) atTop (𝓝 (grad P z)) := by
  apply ((first.continuous.tendsto _).comp (hu.moving hf hm ht 1)).congr'
  exact Eventually.of_forall fun n => first_eq (hf n).smooth _

theorem Uniform.reindex (hu : Uniform G C P) {k : ℕ → ℕ} (hk : StrictMono k) :
    Uniform (G ∘ k) (C ∘ k) P := fun j V hV => hk.tendsto_atTop.eventually (hu j V hV)

theorem Uniform.tracks (hu : Uniform G C P) (hf : ∀ n, Frame (G n) (C n) L)
    (hc : Converging C c) (hg : ContDiff ℝ ∞ g)
    (he : ∀ j : ℕ, EqOn (iteratedFDeriv ℝ j g) (P j) (region c)) : Tracks G g := by
  intro j _ ε hε
  by_contra hbad
  rw [not_eventually] at hbad
  obtain ⟨k,hk,hb⟩ := extraction_of_frequently_atTop hbad
  push Not at hb
  choose Z hZ hE using hb
  obtain ⟨z,_,m,hm,ht⟩ := triangle_compact.tendsto_subseq
    (x := Z) (fun n => domain_sub _ (hZ n))
  have hF (n : ℕ) := hf (k (m n))
  have hM (n : ℕ) := hZ (m n)
  have hh := (hu.reindex (hk.comp hm)).moving hF hM ht j
  have hd := ((hg.continuous_iteratedFDeriv (m := j) (by simp)).tendsto _).comp ht
  have hz := (hc.reindex (hk.comp hm)).mem hF hM ht
  rw [he j hz] at hd
  have hb' := ge_of_tendsto (hh.sub hd).norm (Eventually.of_forall fun n => hE (m n))
  simp only [sub_self,norm_zero] at hb'
  exact hε.not_ge hb'

theorem region_turn (hz : z ∈ region c) : turn z ∈ region c := by
  simp only [region,mem_ofPred_eq,radius_turn]
  exact ⟨hz.1,by simpa only [turn,abs_neg] using hz.2⟩

theorem Uniform.odd {s : ℝ} (hu : Uniform G C P) (hf : ∀ n, Frame (G n) (C n) L)
    (hc : Converging C c) (hh : ∀ n, Data (G n) s (C n))
    (hz : z ∈ region c) : val P (turn z) = -val P z := by
  have hm (n : ℕ) := (hf n).retract_mem (hc.subset hf hz)
  have ht := retract_limit hc hz
  have hm' (n : ℕ) : turn (retract (C n) z) ∈ domain (G n) := by
    rw [← (hf n).exact_region]
    exact region_turn ((hf n).exact_region.symm ▸ hm n)
  have ht' : Tendsto (fun n => turn (retract (C n) z)) atTop (𝓝 (turn z)) :=
    ht.fst_nhds.prodMk_nhds ht.snd_nhds.neg
  exact tendsto_nhds_unique (hu.read hf hm' ht')
    ((hu.read hf hm ht).neg.congr' (Eventually.of_forall fun n => ((hh n).odd.2 _).symm))

theorem RegularCap.extendOdd (hr : RegularCap c) (hs : Coherent P (region c))
    (ho : ∀ z ∈ region c, val P (turn z) = - val P z) :
    ∃ g : Scalar, SmoothOdd g ∧ ∀ j : ℕ, EqOn (iteratedFDeriv ℝ j g) (P j) (region c) := by
  obtain ⟨b,hb,he⟩ := hr.extend hs.value_smooth
  let a : Scalar := fun z => (b z - b (turn z))/2
  have ht : ContDiff ℝ ∞ turn := contDiff_fst.prodMk contDiff_snd.neg
  have ha : ContDiff ℝ ∞ a := (hb.sub (hb.comp ht)).div_const _
  refine ⟨a,⟨ha,fun z => ?_⟩,hs.agree hr.unique ha ?_⟩
  · simp only [a,show turn (turn z) = z by simp [turn]]
    ring
  · intro z hz
    dsimp only [a]
    rw [he hz,he (region_turn hz),ho z hz]
    ring

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
