import Submission.Lib.TransverseDisks
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar

namespace Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk

open LeanEval.KnotTheory Submission.Lib.KnotTrace
open Set Function Filter Metric
open scoped Topology ContDiff

def openDisk : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

theorem openDisk_open : IsOpen openDisk :=
  isOpen_lt (by fun_prop) continuous_const

theorem openDisk_sub : openDisk ⊆ disk2 := fun p hp => show p.1^2 + p.2^2 ≤ 1 from (show p.1^2 + p.2^2 < 1 from hp).le

theorem circle_out {p : Plane} (hp : p ∈ circle1) : p ∉ openDisk := (show p.1^2 + p.2^2 = 1 from hp).ge.not_gt

/-- A smooth change of parameters on the disk, equal to the identity near the outer rim. -/
structure IsParam (f : Plane → Plane) : Prop where
  smooth : ContDiff ℝ ∞ f
  inj : InjOn f disk2
  reg : ∀ x ∈ disk2, Injective (fderiv ℝ f x)
  interior : MapsTo f openDisk openDisk
  fix : ∀ x ∉ openDisk, f =ᶠ[𝓝 x] id

theorem IsParam.maps {f : Plane → Plane} (h : IsParam f) : MapsTo f disk2 disk2 := by
  intro x hx
  by_cases hi : x ∈ openDisk
  · exact openDisk_sub (h.interior hi)
  · rwa [(h.fix x hi).eq_of_nhds]

theorem IsParam.identity : IsParam id :=
  ⟨contDiff_id, injective_id.injOn, fun _ _ => by simpa using (injective_id : Injective (id : Plane → Plane)), mapsTo_id _, fun _ _ => .rfl⟩

theorem IsParam.comp {f g : Plane → Plane} (hf : IsParam f) (hg : IsParam g) : IsParam (f ∘ g) := by
  refine ⟨hf.smooth.comp hg.smooth, hf.inj.comp hg.inj hg.maps, ?_,
    hf.interior.comp hg.interior, ?_⟩
  · intro x hx
    rw [fderiv_comp _ (hf.smooth.differentiable (by decide) _) (hg.smooth.differentiable (by decide) _)]
    exact (hf.reg _ (hg.maps hx)).comp (hg.reg _ hx)
  · intro x hx
    filter_upwards [hf.fix x hx, hg.fix x hx] with y hy hy'
    simpa only [comp_apply, hy', id_eq] using hy

/-- A perturbation of the identity supported on a compact subset of the open disk
remains an embedded change of parameters for small parameters. -/
theorem eventually_param {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {T : Set Plane} (ht : IsCompact T) (hsub : T ⊆ openDisk)
    (f : A × Plane → Plane) (hs : ContDiff ℝ ∞ f)
    (h0 : ∀ p, f (0,p) = p) (hout : ∀ a x, x ∉ T → f (a,x) = x) :
    ∀ᶠ a in 𝓝 (0 : A), IsParam (fun x => f (a,x)) := by
  have he := Submission.Lib.TransverseDisks.eventually_embedded_slices
    Submission.Lib.SliceHandle.disk2_compact f (hs.of_le (by simp))
    (by simp only [h0]; exact injective_id.injOn)
    (by simp only [h0]; exact IsParam.identity.reg)
  have hm : ∀ᶠ a in 𝓝 (0 : A), ∀ x ∈ T, f (a,x) ∈ openDisk := by
    apply ht.eventually_forall_of_forall_eventually
    intro x hx
    exact (openDisk_open.preimage hs.continuous).mem_nhds (by simpa [h0] using hsub hx)
  filter_upwards [he, hm] with a ha hb
  refine ⟨hs.comp (contDiff_const.prodMk contDiff_id), ha.1, ha.2, ?_, ?_⟩
  · intro x hx
    by_cases hxt : x ∈ T
    · exact hb x hxt
    · change f (a,x) ∈ openDisk
      rwa [hout a x hxt]
  · intro x hx
    filter_upwards [ht.isClosed.isOpen_compl.mem_nhds (show x ∉ T from fun h => hx (hsub h))] with y hy
    exact hout a y hy

private theorem punctured_preconnected {T : Set Plane} (hT : T.Finite) :
    IsPreconnected (openDisk \ T) := by
  let e := Complex.equivRealProdCLM
  let g : ℂ → Plane := fun z => e (Homeomorph.unitBall z : ℂ)
  have gi : Injective g := e.injective.comp (Subtype.val_injective.comp Homeomorph.unitBall.injective)
  have gc : Continuous g := e.continuous.comp (continuous_subtype_val.comp Homeomorph.unitBall.continuous)
  have ball_iff (z : ℂ) : z ∈ ball (0 : ℂ) 1 ↔ e z ∈ openDisk := by
    change _ ↔ z.re ^ 2 + z.im ^ 2 < 1
    rw [mem_ball_zero_iff, Complex.norm_def]
    exact (Real.sqrt_lt' one_pos).trans (by simp [Complex.normSq_apply, sq])
  have range_g : range g = openDisk := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact (ball_iff _).mp (Homeomorph.unitBall x).property
    · intro hp
      let z : ball (0 : ℂ) 1 := ⟨e.symm p, (ball_iff _).mpr (by simpa using hp)⟩
      exact ⟨Homeomorph.unitBall.symm z, by simp [g,z]⟩
  have hrank : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  have h := (hT.preimage gi.injOn).countable.isConnected_compl_of_one_lt_rank hrank
  convert h.isPreconnected.image g gc.continuousOn using 1
  ext p
  rw [← range_g]
  simp only [Set.mem_sdiff, mem_image, mem_compl_iff, mem_preimage, mem_range]
  constructor
  · rintro ⟨⟨x,rfl⟩, hx⟩
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩, hx⟩

private theorem move_one {T : Set Plane} (hT : T.Finite) {x y : Plane}
    (hx : x ∈ openDisk \ T) (hy : y ∈ openDisk \ T) :
    ∃ f, IsParam f ∧ EqOn f id T ∧ f x = y := by
  let U := openDisk \ T
  let P := fun a b : Plane => ∃ f, IsParam f ∧ EqOn f id T ∧ f a = b
  apply (punctured_preconnected hT).induction₂' P _ _ hx hy
  · intro a ha
    have ho : IsOpen U := openDisk_open.sdiff hT.isClosed
    obtain ⟨b,hb,hc,hs,_,hba⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (ho.mem_nhds ha)
    let F (q : Plane × Plane) := q.2 + b q.2 • q.1
    have hF : ContDiff ℝ ∞ F := contDiff_snd.add ((hs.comp contDiff_snd).smul contDiff_fst)
    have hfix (v z : Plane) (hz : z ∉ tsupport b) : F (v,z) = z := by
      simp [F, image_eq_zero_of_notMem_tsupport hz]
    have ev := eventually_param hc (hb.trans sdiff_subset) F hF (by simp [F]) hfix
    have support_fix (v : Plane) : EqOn (fun z => F (v,z)) id T := by
      intro z hz
      exact hfix v z (fun h => (hb h).2 hz)
    have ef : Tendsto (fun z : Plane => z-a) (𝓝 a) (𝓝 0) := by
      have H : ContinuousAt (fun z : Plane => z-a) a := continuousAt_id.sub continuousAt_const
      simpa using H.tendsto
    have eb : Tendsto (fun z : Plane => (b z)⁻¹ • (a-z)) (𝓝 a) (𝓝 0) := by
      have hne : b a ≠ 0 := hba.trans_ne one_ne_zero
      have H : ContinuousAt (fun z : Plane => (b z)⁻¹ • (a-z)) a :=
        (hs.continuous.continuousAt.inv₀ hne).smul (continuousAt_const.sub continuousAt_id)
      simpa using H.tendsto
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [ef ev, eb ev, hs.continuous.continuousAt.eventually_ne (hba.trans_ne one_ne_zero)]
      with z hf hg hn
    refine ⟨⟨_,hf,support_fix _,by simp [F,hba]⟩,
      ⟨_,hg,support_fix _,by simp [F, smul_smul, hn]⟩⟩
  · rintro a b c _ _ _ ⟨f,hf,ft,hfa⟩ ⟨g,hg,gt,hgb⟩
    exact ⟨g ∘ f, hg.comp hf, fun p hp => by simp [ft hp, gt hp], by simp [hfa,hgb]⟩

/-- Match two labelled finite configurations in the open disk, fixing the outer boundary. -/
theorem match_points {ι : Type*} [Fintype ι] {a b : ι → Plane}
    (ai : Injective a) (bi : Injective b) (ha : ∀ i, a i ∈ openDisk) (hb : ∀ i, b i ∈ openDisk) :
    ∃ f, IsParam f ∧ ∀ i, f (a i) = b i := by
  classical
  suffices h : ∀ s : Finset ι, ∃ f, IsParam f ∧ ∀ i ∈ s, f (a i) = b i by
    obtain ⟨f,hf,he⟩ := h Finset.univ
    exact ⟨f,hf,fun i => he i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, IsParam.identity, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,he⟩ := ih
    let T := b '' (s : Set ι)
    have hfa : f (a i) ∉ T := by
      rintro ⟨j,hj,eq⟩
      have := ai (hf.inj (openDisk_sub (ha j)) (openDisk_sub (ha i)) ((he j hj).trans eq))
      exact hi (this ▸ hj)
    have hbi : b i ∉ T := by
      rintro ⟨j,hj,eq⟩
      exact hi (bi eq ▸ hj)
    obtain ⟨g,hg,hfix,hgfa⟩ := move_one (s.finite_toSet.image b)
      ⟨hf.interior (ha i), hfa⟩ ⟨hb i, hbi⟩
    refine ⟨g ∘ f, hg.comp hf, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hgfa
    · simpa only [comp_apply, he j hj, id_eq] using hfix (mem_image_of_mem b hj)

end Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
