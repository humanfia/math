import Submission.Obl.Surgery__movingMeridianMoment.MeridianData
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms

/-! Cut off the angular forms near the singular loci. On the drilled body this leaves their
germs unchanged. The difference on the upper face has a primitive relative to the square. -/

namespace Submission.Obl.Surgery__movingMeridianMoment.MeridianComparison

open Set Filter Topology ContinuousAlternatingMap
open scoped ContDiff
open PhysicalPage CoherentDeletions TypeIISurface MeridianData AngularForms RelativePage
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Prism IntervalPrimitive
open CompactPrimitive (ZeroFaces)
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms (pull_eqOn pull_identity)

noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {M : Motion} {F : M.Flags} (C : Cutoff M) {k : ℕ}

def masked (p : X → V) (g : X → E (k+1)) : Form X k :=
  fun x ↦ C.weight (p x) • pull g (angular k) x

theorem smooth_masked {p : X → V} {g : X → E (k+1)} {x : X}
    (hp : ContDiffAt ℝ ∞ p x) (hg : p x ∈ good → ContDiffAt ℝ ∞ g x ∧ g x ≠ 0) :
    ContDiffAt ℝ ∞ (masked C p g) x := by
  by_cases h : p x ∈ good
  · exact (C.smooth.contDiffAt.comp x hp).smul (smooth_pull (hg h).1 (regular (hg h).2))
  · apply (contDiffAt_const (c := (0 : X [⋀^Fin k]→L[ℝ] ℝ))).congr_of_eventuallyEq
    filter_upwards [hp.continuousAt.eventually (C.outside _ h)] with y hy
    simp only [masked,hy,zero_smul]

theorem closed_masked {p : X → V} {g : X → E (k+1)} {x : X}
    (hp : ContinuousAt p x) (hw : p x ∈ W M) (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0) :
    extDeriv (masked C p g) x = 0 := by
  have he : masked C p g =ᶠ[𝓝 x] pull g (angular k) := by
    filter_upwards [hp.eventually (C.inside _ hw)] with y hy
    simp only [masked,hy,one_smul]
  unfold extDeriv
  rw [he.fderiv_eq]
  change extDeriv (pull g (angular k)) x = 0
  rw [extDeriv_pull hg (regular hn)]
  exact pull_eq_zero (closed hn)

theorem pull_masked {p : Y → V} {g : Y → E (k+1)} {f : X → Y} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : p (f x) ∈ good → DifferentiableAt ℝ g (f x)) :
    pull f (masked C p g) x = masked C (p ∘ f) (g ∘ f) x := by
  change (compContinuousLinearMapCLM (fderiv ℝ f x)) (C.weight (p (f x)) • pull g (angular k) (f x)) = _
  rw [_root_.map_smul]
  change C.weight (p (f x)) • pull f (pull g (angular k)) x = C.weight (p (f x)) • _
  by_cases h : p (f x) ∈ good
  · rw [pull_comp _ hf (hg h)]
  · rw [(C.outside _ h).self_of_nhds,zero_smul,zero_smul]

theorem masked_congr {p : X → V} {g j : X → E (k+1)} {S : Set X} {x : X}
    (hx : x ∈ S) (hU : UniqueDiffWithinAt ℝ S x) (he : EqOn g j S)
    (hg : p x ∈ good → DifferentiableAt ℝ g x) (hj : p x ∈ good → DifferentiableAt ℝ j x) :
    masked C p g x = masked C p j x := by
  by_cases h : p x ∈ good
  · exact congrArg (C.weight (p x) • ·) (pull_eqOn (angular k) (hg h) (hj h) hU hx he)
  · simp only [masked,(C.outside _ h).self_of_nhds,zero_smul]

def space (z : D) := z.2.2

theorem smooth_space : ContDiff ℝ ∞ space := contDiff_snd.comp contDiff_snd

variable (L : Leg M F k)

def H : ℝ × D → E (k+1) := L.stat ∘ cylinder (pos M F L.leaf)
def Hslice (t : ℝ) : D → E (k+1) := H L ∘ Prod.mk t

theorem smooth_H {z : ℝ × D} (hz : z ∈ band (square good)) :
    ContDiffAt ℝ ∞ (H L) z ∧ H L z ≠ 0 := by
  obtain ⟨hs,hn⟩ := L.stat_regular _ hz.1 _ hz.2
  exact ⟨hs.comp z (smooth_cylinder (smooth_pos M F L.leaf).contDiffAt),hn⟩

theorem smooth_Hslice {t : ℝ} (ht : t ∈ Icc 0 1) {z : D} (hz : z ∈ square good) :
    ContDiffAt ℝ ∞ (Hslice L t) z ∧ Hslice L t z ≠ 0 := by
  obtain ⟨hs,hn⟩ := smooth_H L (z := (t,z)) ⟨ht,hz⟩
  exact ⟨hs.comp z (contDiffAt_const.prodMk contDiffAt_id),hn⟩

def family := masked C (space ∘ Prod.snd) (H L)
def slice (t : ℝ) := masked C space (Hslice L t)
def finalForm := masked C space L.cal
def difference := finalForm C L - slice C L 1

theorem regular_family : Regular (family C L) (band (ambient V)) :=
  fun _ hz ↦ smooth_masked C (smooth_space.comp contDiff_snd).contDiffAt
    (fun hg ↦ smooth_H L ⟨hz.1,hz.2.1,hz.2.2.1,hg⟩)

theorem regular_slice {t : ℝ} (ht : t ∈ Icc 0 1) : Regular (slice C L t) (ambient V) :=
  fun _ hz ↦ smooth_masked C smooth_space.contDiffAt (fun hg ↦ smooth_Hslice L ht ⟨hz.1,hz.2.1,hg⟩)

theorem regular_final : Regular (finalForm C L) (ambient V) :=
  fun _ hz ↦ smooth_masked C smooth_space.contDiffAt fun hg ↦
    ⟨L.cal_regular _ ⟨hz.1,hz.2.1,hg⟩,L.cal_ne ⟨hz.1,hz.2.1,hg⟩⟩

theorem closed_family : Closed (family C L) (band (square (W M))) := by
  intro z hz
  have Hs := smooth_H L (z := z) ⟨hz.1,hz.2.1,hz.2.2.1,region_good M hz.2.2.2⟩
  exact closed_masked C (smooth_space.comp contDiff_snd).continuous.continuousAt hz.2.2.2 Hs.1 Hs.2

theorem trace_family {t : ℝ} (ht : t ∈ Icc 0 1) :
    EqOn (trace t (family C L)) (slice C L t) (ambient V) := by
  intro z hz
  exact pull_masked C (hasFDerivAt_prodMk_right t z).differentiableAt fun hg ↦
    (smooth_H L (z := (t,z)) ⟨ht,hz.1,hz.2.1,hg⟩).1.differentiableAt (by simp)

theorem regular_difference : Regular (difference C L) (ambient V) := fun z hz ↦
  (regular_final C L z hz).sub (regular_slice C L (by simp) z hz)

theorem pull_difference {f : X → D} {S : Set X}
    (hS : UniqueDiffOn ℝ S) (hf : ContDiff ℝ ∞ f) (hm : MapsTo f S (ambient V))
    (he : ∀ x ∈ S, onEdge M (f x)) : EqOn (pull f (difference C L)) 0 S := by
  intro x hx
  have hg (h : space (f x) ∈ good) : f x ∈ square good := ⟨(hm hx).1,(hm hx).2.1,h⟩
  have df := hf.differentiable (by simp) x
  have dc (h : space (f x) ∈ good) := (L.cal_regular _ (hg h)).differentiableAt (by simp)
  have ds (h : space (f x) ∈ good) := (smooth_Hslice L (t := 1) (by simp) (hg h)).1.differentiableAt (by simp)
  rw [difference,pull_sub]
  change pull f (masked C space L.cal) x - pull f (masked C space (Hslice L 1)) x = 0
  rw [pull_masked C df dc,pull_masked C df ds,sub_eq_zero]
  exact masked_congr C hx (hS x hx) (fun y hy ↦ L.agreement _ (hm hy) (he y hy))
    (fun h ↦ (dc h).comp x df) (fun h ↦ (ds h).comp x df)

theorem away_difference : EqOn (difference C L) 0 (square (W M)ᶜ) := by
  rw [← pull_identity (difference C L)]
  exact pull_difference C L (uniqueDiff_band (uniqueDiff_band (open_exterior M).uniqueDiffOn)) contDiff_id
    (fun _ hz ↦ ⟨hz.1,hz.2.1,trivial⟩) (fun _ hz ↦ .inr (.inr (.inr (.inr hz.2.2))))

theorem faces_difference : ZeroFaces (difference C L) univ := by
  have mem {t : ℝ} (h : t = 0 ∨ t = 1) : t ∈ Icc (0:ℝ) 1 := by rcases h with rfl | rfl <;> simp
  constructor
  · intro t h
    exact pull_difference C L (uniqueDiff_band uniqueDiffOn_univ) (contDiff_const.prodMk contDiff_id)
      (fun _ hx ↦ ⟨mem h,hx⟩) fun _ _ ↦ h.imp_right Or.inl
  · intro s h
    apply pull_difference C L (S := band (univ : Set V)) (uniqueDiff_band uniqueDiffOn_univ)
      (contDiff_iff_contDiffAt.mpr fun _ ↦ smooth_cylinder (contDiffAt_const.prodMk contDiffAt_id))
      (fun _ hx ↦ ⟨hx.1,mem h,hx.2⟩)
    exact fun _ _ ↦ .inr (.inr (h.imp_right Or.inl))

theorem closed_difference : Closed (difference C L) (ambient V) := by
  intro z hz
  by_cases h : space z ∈ W M
  · have hg : z ∈ square good := ⟨hz.1,hz.2.1,region_good M h⟩
    have cs := smooth_Hslice L (t := 1) (by simp) hg
    rw [difference,extDeriv_sub ((regular_final C L _ hz).differentiableAt (by simp))
      ((regular_slice C L (by simp) _ hz).differentiableAt (by simp)),
      show extDeriv (finalForm C L) z = 0 from closed_masked C smooth_space.continuous.continuousAt h
        (L.cal_regular _ hg) (L.cal_ne hg),
      show extDeriv (slice C L 1) z = 0 from closed_masked C smooth_space.continuous.continuousAt h cs.1 cs.2,
      sub_zero]
  · have he : z ∈ square (W M)ᶜ := ⟨hz.1,hz.2.1,h⟩
    exact extDeriv_zero_of_eqOn he (uniqueDiff_band (uniqueDiff_band (open_exterior M).uniqueDiffOn) z he)
      (regular_difference C L z hz) (away_difference C L)

def primitiveOne (L : Leg M F 1) : Primitive (difference C L) (W M)ᶜ :=
  (one (regular_difference C L) (closed_difference C L) (faces_difference C L) (away_difference C L)).some

def primitiveTwo (L : Leg M F 2) : Primitive (difference C L) (W M)ᶜ :=
  (two (regular_difference C L) (closed_difference C L) (faces_difference C L) (away_difference C L)
    (open_exterior M) (exterior_nonempty M)).some

end
end Submission.Obl.Surgery__movingMeridianMoment.MeridianComparison
