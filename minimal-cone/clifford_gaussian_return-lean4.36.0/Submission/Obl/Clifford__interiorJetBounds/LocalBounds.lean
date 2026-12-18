import Submission.Lib.CliffordElliptic
import Submission.Lib.CliffordInterior
import Submission.Obl.Clifford__radialParametrizations.Inverse

/-! Passing local uniform jet estimates through a smooth change of coordinates. -/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordElliptic Submission.Lib.CliffordInterior
open Submission.Obl.Clifford__radialParametrizations (inverseCompact invertible)
noncomputable section
namespace Submission.Obl.Clifford__interiorJetBounds

variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Local (u : I → E → ℝ) (x : E) := ∃ K ∈ 𝓝 x, ∀ n, UJ K n u

theorem local_compact {K : Set E} {u : I → E → ℝ} (hk : IsCompact K)
    (h : ∀ x ∈ K, Local u x) (j : ℕ) :
    ∃ C : ℝ, ∀ i, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (u i) x‖ ≤ C := by
  apply hk.induction_on (p := fun S => ∃ C : ℝ, ∀ i, ∀ x ∈ S, ‖iteratedFDeriv ℝ j (u i) x‖ ≤ C)
  · exact ⟨0, by simp⟩
  · rintro s t hst ⟨C,hC⟩
    exact ⟨C,fun i x hx => hC i x (hst hx)⟩
  · rintro s t ⟨C,hC⟩ ⟨D,hD⟩
    exact ⟨max C D,fun i x hx => hx.elim (fun h => (hC i x h).trans (le_max_left _ _))
      (fun h => (hD i x h).trans (le_max_right _ _))⟩
  intro x hx
  obtain ⟨S,hS,hb⟩ := h x hx
  obtain ⟨C,_,hc⟩ := UJ.bound (hb j) j le_rfl
  exact ⟨S,mem_nhdsWithin_of_mem_nhds hS,C,hc⟩

theorem local_congr {u v : I → E → ℝ} {x : E} (hu : Local u x)
    (he : ∀ᶠ y in 𝓝 x, ∀ i, v i y = u i y) : Local v x := by
  obtain ⟨K,hK,h⟩ := hu
  let S := {y | ∀ᶠ z in 𝓝 y, ∀ i, v i z = u i z}
  exact ⟨K ∩ S,inter_mem hK he.eventually_nhds,fun n =>
    ((h n).restrict inter_subset_left).congr fun i _ hy =>
      Filter.Eventually.mono hy.2 fun _ hz => hz i⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem inverse_smooth {f : E → F} {x : E} (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ g : F → E, g (f x) = x ∧ (∀ᶠ y in 𝓝 x, g (f y) = y) ∧
      ∀ᶠ y in 𝓝 (f x), f (g y) = y ∧ ContDiffAt ℝ ∞ g y := by
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hd.symm
  have hs : ∀ᶠ y in 𝓝ˢ ({x} : Set E), ContDiffAt ℝ ∞ (e ∘ f) y := by
    rw [nhdsSet_singleton]
    exact hf.mono fun y hy => e.contDiff.contDiffAt.comp y hy
  have h : (fderiv ℝ (e ∘ f) x).IsInvertible := by
    apply invertible
    rw [fderiv_comp x e.differentiableAt (hf.self_of_nhds.differentiableAt (by simp)),e.fderiv]
    exact e.injective.comp hi
  obtain ⟨g,hl,hr⟩ := inverseCompact isCompact_singleton (injOn_singleton (e ∘ f) x) hs
    (fun _ hy => (mem_singleton_iff.mp hy).symm ▸ h)
  rw [nhdsSet_singleton] at hl
  rw [image_singleton,nhdsSet_singleton] at hr
  refine ⟨g ∘ e,hl.self_of_nhds,hl,?_⟩
  filter_upwards [(e.continuous.tendsto (f x)).eventually hr] with y hy
  exact ⟨e.injective hy.1,hy.2.comp y e.contDiff.contDiffAt⟩

theorem local_change {f : E → F} {x : E} (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hi : Function.Injective (fderiv ℝ f x)) {u : I → F → ℝ}
    (h : Local (fun i => u i ∘ f) x) : Local u (f x) := by
  obtain ⟨K,hK,hb⟩ := h
  obtain ⟨g,hg,_,hr⟩ := inverse_smooth hd hf hi
  have ht : Tendsto g (𝓝 (f x)) (𝓝 x) := by
    simpa only [hg] using hr.self_of_nhds.2.continuousAt.tendsto
  obtain ⟨r,hr',hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ht hK) |> inter_mem (show {y | ContDiffAt ℝ ∞ g y} ∈ 𝓝 (f x) from hr.mono fun _ hy => hy.2))
  have h' : Local (fun i => (u i ∘ f) ∘ g) (f x) :=
    ⟨_,Metric.closedBall_mem_nhds _ hr',fun n =>
      UJ.comp (UJ.fixed I n (isCompact_closedBall _ _) (fun _ hy => (hs hy).1)) (hb n)
        (fun _ _ hy => (hs hy).2)⟩
  apply local_congr h'
  filter_upwards [hr] with y hy i
  simp only [Function.comp_apply,hy.1]

abbrev Params := Y × ℝ × ℝ

def position {H : Profile} {δ b : ℝ} (C : Chart H δ b) (u : Params) : Point :=
  let p := tube H (C.q u.1) u.2.1
  (u.2.2 • p.1,u.2.2^2 * p.2)

def Traces {H : Profile} {δ b : ℝ} (C : Chart H δ b) (S : Set Profile) :=
  ∀ K : Set Y, IsCompact K → K ⊆ C.U → ∀ j : ℕ, ∃ M : ℝ,
    ∀ V ∈ S, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (V ∘ C.q) y‖ ≤ M

abbrev family (S : Set Profile) := fun V : S => V.val

variable {H : Profile} {δ b : ℝ} {S : Set Profile} {C : Chart H δ b}

theorem traces_uj (hS : ∀ V ∈ S, InBall H δ V) (ht : Traces C S)
    {K : Set Y} (hk : IsCompact K) (hs : K ⊆ C.U) (n : ℕ) :
    UJ K n (fun V : S => V.val ∘ C.q) := by
  refine ⟨fun V y hy => ?_, fun j _ => ?_⟩
  · have hn : C.q y ≠ 0 := fun he => (C.pos _ (hs hy)).ne' (congrArg Prod.snd he)
    exact ((hS _ V.prop).1.1.contDiffAt (isOpen_compl_singleton.mem_nhds hn)).comp y
      (C.smooth_q y (hs hy))
  · obtain ⟨M,hM⟩ := ht K hk hs j
    refine ⟨max M 0,le_max_right _ _,fun V y hy => ?_⟩
    simpa using (hM _ V.prop _ hy).trans (le_max_left M 0)

theorem place_bound (hS : ∀ V ∈ S, InBall H δ V) (ht : Traces C S)
    (z : Params) (hy : z.1 ∈ C.U) (hr : |z.2.1| < δ) (ha : 0 < z.2.2) (hb : 0 < b) :
    Local (fun V : S => V.val ∘ position C) z := by
  let k : Params → ℝ := fun u => u.2.2 *
    (1 - Real.smoothTransition (4 * (u.2.1 / δ)^2 - 1))
  have hsm : ContDiff ℝ ∞ k := by
    have := Real.smoothTransition.contDiff (n := ⊤)
    unfold k
    fun_prop
  have hn : ∀ᶠ w in 𝓝 z, w.1 ∈ C.U ∧ |w.2.1| < δ ∧ 0 < w.2.2 := by
    exact (continuousAt_fst.eventually (C.isOpen.mem_nhds hy)).and
      ((continuousAt_snd.fst.abs.eventually (gt_mem_nhds hr)).and
        (continuousAt_snd.snd.eventually (lt_mem_nhds ha)))
  obtain ⟨r,hr',hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  have hk := isCompact_closedBall z r
  have hsub : Prod.fst '' Metric.closedBall z r ⊆ C.U :=
    image_subset_iff.mpr fun _ hx => (hs hx).1
  have h : Local (fun V : S => fun u : Params => k u * (V.val ∘ C.q) u.1) z := by
    refine ⟨_,Metric.closedBall_mem_nhds _ hr',fun n => UJ.mul
      (UJ.fixed S n hk (fun _ _ => hsm.contDiffAt)) ?_⟩
    exact UJ.comp (f := fun _ : S => Prod.fst (β := ℝ × ℝ) (α := Y)) (b := fun V : S => V.val ∘ C.q) (UJ.fixed S n hk (fun _ _ => contDiffAt_fst))
      (traces_uj hS ht (hk.image continuous_fst) hsub n) (fun _ => mapsTo_image _ _)
  apply local_congr h
  filter_upwards [hn] with w hw V
  have hs' := C.section_mem _ hw.1
  have hz : H (C.q w.1) = 0 := by
    rw [← C.zero _ hw.1]
    exact C.value _ hw.1 0 (by simpa)
  have hm := hS _ V.prop
  change V.val (w.2.2 • (tube H (C.q w.1) w.2.1).1,w.2.2^2 * (tube H (C.q w.1) w.2.1).2) = _
  rw [hm.1.2.1 (tube H (C.q w.1) w.2.1).1 (tube H (C.q w.1) w.2.1).2 hs'.1 _ hw.2.2,Prod.mk.eta,hm.2.1 _ hs' hz _ hw.2.1]
  exact (mul_assoc ..).symm

end Submission.Obl.Clifford__interiorJetBounds
