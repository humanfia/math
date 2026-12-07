import Submission.Obl.Surgery__movingMeridianMoment.MeridianComparison
import Submission.Obl.Surgery__movingMeridianMoment.Triple

namespace Submission.Obl.Surgery__movingMeridianMoment.Interpolant

open Set Filter Topology ContinuousAlternatingMap
open scoped ContDiff
open PhysicalPage CoherentDeletions TypeIISurface MeridianData AngularForms RelativePage MeridianComparison
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Prism IntervalPrimitive
open CompactPrimitive (ZeroFaces)
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms (pull_add pull_identity pull_value)
open Submission.Lib.SurgeryVertex (Leaf)

noncomputable section
variable {M : Motion} {F : M.Flags} {k : ℕ}

structure Face (M : Motion) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  src : Set X
  unique : UniqueDiffOn ℝ src
  incl : X → D
  smooth : ContDiff ℝ ∞ incl
  mem : MapsTo incl src (ambient V)
  location : X → V
  smooth_location : ContDiff ℝ ∞ location
  common : ∀ (F : M.Flags) (c : Leaf), EqOn (pos M F c ∘ incl) location src
  zeroTrace : ∀ {d : ℕ} (a : Form D d), ZeroFaces a univ → EqOn a 0 (square (W M)ᶜ) →
    EqOn (pull incl a) 0 src

def timeLocation (M : Motion) (t : ℝ) : ℝ × V → V := if t = 0 then Prod.snd else endpoint M

def timeFace (M : Motion) (t : ℝ) (ht : t = 0 ∨ t = 1) : Face M (ℝ × V) where
  src := band univ
  unique := uniqueDiff_band uniqueDiffOn_univ
  incl := Prod.mk t
  smooth := contDiff_const.prodMk contDiff_id
  mem := fun _ hz ↦ ⟨by rcases ht with rfl | rfl <;> simp,hz⟩
  location := timeLocation M t
  smooth_location := by
    unfold timeLocation
    split
    · exact contDiff_snd
    · exact smooth_endpoint M
  common := by
    intro F c x _
    rcases ht with rfl | rfl
    · simpa [timeLocation] using start M F c x
    · simpa [timeLocation] using finish M F c x
  zeroTrace := fun _ hf _ ↦ hf.first t ht

def heightFace (M : Motion) (s : ℝ) (hs : s = 0 ∨ s = 1) : Face M (ℝ × V) where
  src := band univ
  unique := uniqueDiff_band uniqueDiffOn_univ
  incl := cylinder (Prod.mk s)
  smooth := contDiff_iff_contDiffAt.mpr fun _ ↦ smooth_cylinder (contDiffAt_const.prodMk contDiffAt_id)
  mem := fun _ hz ↦ ⟨hz.1,by change s ∈ Icc (0:ℝ) 1; rcases hs with rfl | rfl <;> simp,hz.2⟩
  location := Prod.snd
  smooth_location := contDiff_snd
  common := fun F c x _ ↦ seam M F c x.1 (s,x.2) (by rcases hs with rfl | rfl <;> norm_num)
  zeroTrace := fun _ hf _ ↦ hf.second s hs

def outerFace (M : Motion) : Face M D where
  src := square (W M)ᶜ
  unique := uniqueDiff_band (uniqueDiff_band (open_exterior M).uniqueDiffOn)
  incl := id
  smooth := contDiff_id
  mem := fun _ hz ↦ ⟨hz.1,hz.2.1,trivial⟩
  location := space
  smooth_location := smooth_space
  common := fun F c _ hz ↦ outside M F c _ hz.2.1 hz.2.2
  zeroTrace := fun a _ ha ↦ (pull_identity a).symm ▸ ha

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (C : Cutoff M) (L : Leg M F (k+1))
variable (B : Primitive (difference C L) (W M)ᶜ)

def field : Form (ℝ × D) (k+1) := family C L + extDeriv (weighted B.form)

theorem field_regular : Regular (field C L B) (band (ambient V)) :=
  fun z hz ↦ (regular_family C L z hz).add (smooth_d (smooth_weighted (B.regular _ hz.2)))

theorem field_closed : Closed (field C L B) (band (square (W M))) := by
  intro z hz
  have hw := smooth_weighted (z := z) (B.regular z.2 ⟨hz.2.1,hz.2.2.1,trivial⟩)
  rw [field,extDeriv_add ((regular_family C L z ⟨hz.1,hz.2.1,hz.2.2.1,trivial⟩).differentiableAt (by simp))
    ((smooth_d hw).differentiableAt (by simp)),extDeriv_extDeriv_apply hw (by simp),add_zero]
  exact closed_family C L z hz

theorem trace_field {z : D} (hz : z ∈ ambient V) {t : ℝ} (ht : t ∈ Icc 0 1) :
    trace t (field C L B) z = slice C L t z + t • difference C L z := by
  rw [trace,field,pull_add]
  change trace t (family C L) z + trace t (extDeriv (weighted B.form)) z = _
  rw [trace_family C L ht hz,← extDeriv_trace (smooth_weighted (z := (t,z)) (B.regular _ hz)),
    trace_weighted,extDeriv_smul,B.deriv hz]

theorem trace_field_zero : EqOn (trace 0 (field C L B)) (slice C L 0) (ambient V) := by
  intro z hz
  rw [trace_field C L B hz (by simp),zero_smul,add_zero]

theorem trace_field_one : EqOn (trace 1 (field C L B)) (finalForm C L) (ambient V) := by
  intro z hz
  rw [trace_field C L B hz (by simp),one_smul]
  simp only [difference,Pi.sub_apply]
  abel

theorem face_field (A : Face M X) {z : ℝ × X} (hz : z ∈ band A.src) :
    pull (cylinder A.incl) (field C L B) z =
    C.weight (space (A.incl z.2)) • pull (cylinder A.location) (pull L.stat (angular (k+1))) z := by
  have hc := smooth_cylinder (w := z) A.smooth.contDiffAt
  have hg := smooth_cylinder (w := z) A.smooth_location.contDiffAt
  have hm := A.mem hz.2
  have hb := A.zeroTrace B.form B.faces B.away
  have he : EqOn (weighted (pull A.incl B.form)) 0 (band A.src) := by
    intro w hw
    change w.1 • pull Prod.snd (pull A.incl B.form) w = 0
    rw [pull_eq_zero (hb hw.2),smul_zero]
  have hw := smooth_weighted (z := cylinder A.incl z) (B.regular _ hm)
  have hw' := smooth_weighted (z := z) (smooth_pull A.smooth.contDiffAt (B.regular _ hm))
  rw [field,pull_add]
  change pull (cylinder A.incl) (family C L) z + pull (cylinder A.incl) (extDeriv (weighted B.form)) z = _
  rw [← extDeriv_pull hc hw,pull_weighted A.smooth,
    extDeriv_zero_of_eqOn hz (uniqueDiff_band A.unique z hz) hw' he, add_zero]
  have hzG (h : space (A.incl z.2) ∈ good) : A.incl z.2 ∈ square good := ⟨hm.1,hm.2.1,h⟩
  rw [family,pull_masked C (hc.differentiableAt (by simp)) (fun h ↦
    (smooth_H L (z := cylinder A.incl z) ⟨hz.1,hzG h⟩).1.differentiableAt (by simp))]
  change C.weight (space (A.incl z.2)) • pull (H L ∘ cylinder A.incl) (angular (k+1)) z = _
  by_cases h : space (A.incl z.2) ∈ good
  · apply congrArg (C.weight (space (A.incl z.2)) • ·)
    have hl : pos M F L.leaf (A.incl z.2) = A.location z.2 := A.common F L.leaf hz.2
    have hs := (L.stat_regular _ hz.1 _ (hzG h)).1
    rw [hl] at hs
    rw [pull_comp _ (hg.differentiableAt (by simp)) (hs.differentiableAt (by simp))]
    apply Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms.pull_eqOn _
      (((smooth_H L (z := cylinder A.incl z) ⟨hz.1,hzG h⟩).1.comp z hc).differentiableAt (by simp))
      ((hs.comp z hg).differentiableAt (by simp)) (uniqueDiff_band A.unique z hz) hz
    intro w hw
    exact congrArg (fun v ↦ L.stat (w.1,v)) (A.common F L.leaf hw.2)
  · rw [(C.outside _ h).self_of_nhds,zero_smul,zero_smul]

variable (M F) in
def total (C : Cutoff M) : Form (ℝ × D) 5 :=
  fun z ↦ Triple.product
    (field C (phaseLeg M F) (primitiveOne C _) z)
    (field C (pegLeg M F) (primitiveTwo C _) z)
    (field C (markLeg M F) (primitiveTwo C _) z)

theorem total_regular : Regular (total M F C) (band (ambient V)) :=
  fun z hz ↦ Triple.smoothAt_product (field_regular C _ _ z hz) (field_regular C _ _ z hz)
    (field_regular C _ _ z hz)

theorem pull_product {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y)
    (a : Form Y 1) (b c : Form Y 2) (x : X) :
    pull f (fun y ↦ Triple.product (a y) (b y) (c y)) x =
    Triple.product (pull f a x) (pull f b x) (pull f c x) :=
  (Triple.pull _ _ _ _).symm

theorem face_total (A : Face M X) : EqOn (pull (cylinder A.incl) (total M F C)) 0 (band A.src) := by
  intro z hz
  change pull _ (fun y ↦ Triple.product _ _ _) z = 0
  rw [pull_product,face_field C _ _ A hz,face_field C _ _ A hz,face_field C _ _ A hz,Triple.scale]
  rw [← pull_product]
  have zero5 (a : (ℝ × V) [⋀^Fin 5]→L[ℝ] ℝ) : a = 0 := by
    have hr : Module.finrank ℝ (ℝ × V) = 4 := by
      rw [Module.finrank_prod,(WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).toLinearEquiv.finrank_eq,
        Module.finrank_prod,Module.finrank_self,Complex.finrank_real_complex]
    ext v
    exact a.toAlternatingMap.map_linearDependent v fun h ↦ by
      have hn := h.fintype_card_le_finrank
      simp [hr] at hn
  rw [pull_eq_zero (zero5 _),smul_zero]

theorem away_total : EqOn (total M F C) 0 (band (square (W M)ᶜ)) := by
  intro z hz
  have h := face_total (F := F) C (outerFace M) hz
  change pull id (total M F C) z = 0 at h
  rwa [pull_identity] at h

theorem total_closed : Closed (total M F C) (band (ambient V)) := by
  intro z hz
  by_cases h : z.2.2.2 ∈ W M
  · have hw : z ∈ band (square (W M)) := ⟨hz.1,hz.2.1,hz.2.2.1,h⟩
    exact Triple.closed_product (field_regular C _ _ z hz) (field_regular C _ _ z hz)
      (field_regular C _ _ z hz) (field_closed C _ _ z hw) (field_closed C _ _ z hw) (field_closed C _ _ z hw)
  · have he : z ∈ band (square (W M)ᶜ) := ⟨hz.1,hz.2.1,hz.2.2.1,h⟩
    exact extDeriv_zero_of_eqOn he (uniqueDiff_band (outerFace M).unique z he)
      (total_regular C z hz) (away_total C)

end
end Submission.Obl.Surgery__movingMeridianMoment.Interpolant
