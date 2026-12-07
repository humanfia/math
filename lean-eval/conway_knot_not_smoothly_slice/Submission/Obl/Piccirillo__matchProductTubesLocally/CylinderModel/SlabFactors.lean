-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/CylinderModel/SlabFactors.lean.
-- Adapted from this LOT tree, o014/x0025 at 8c24416, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/SlabFactors.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.RadialPacking
import Submission.Lib.TorusChartGluing

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization

open Set Function
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Cover (F : Type*) := ℝ × F

def moveOrigin (c : ℝ) : Cover F ≃ₜ Cover F := Homeomorph.addRight (c,(0:F))

omit [NormedSpace ℝ F] in
@[simp] theorem moveOrigin_apply (c : ℝ) (x : Cover F) :
    moveOrigin c x = (x.1+c,x.2) := by
  apply Prod.ext
  · rfl
  · exact add_zero _

omit [NormedSpace ℝ F] in
@[simp] theorem moveOrigin_symm_apply (c : ℝ) (x : Cover F) :
    (moveOrigin c).symm x = (x.1-c,x.2) := by
  apply (moveOrigin c).symm_apply_eq.mpr
  simp

theorem moveOrigin_control (c : ℝ) : RadialControl (moveOrigin (F := F) c) := by
  apply RadialControl.of_bounded (D := ‖(c,(0:F))‖)
  intro x
  change ‖x+(c,0)-x‖ ≤ _
  simp

def copyAt (c : ℝ) (g : Cover F ≃ₜ Cover F) : Cover F ≃ₜ Cover F :=
  (moveOrigin c).symm.trans (g.trans (moveOrigin c))

theorem copyAt_control (c : ℝ) {g : Cover F ≃ₜ Cover F} (hg : RadialControl g) :
    RadialControl (copyAt c g) :=
  ((moveOrigin_control c).comp hg).comp (moveOrigin_control c).symm

omit [NormedSpace ℝ F] in
theorem copyAt_apply (c : ℝ) (g : Cover F ≃ₜ Cover F) (x : Cover F) :
    copyAt c g x = moveOrigin c (g ((moveOrigin c).symm x)) := rfl

omit [NormedSpace ℝ F] in
/-- A homeomorphism fixing both boundary planes preserves their closed
slab. Apply the intermediate value theorem on a transverse segment. -/
private theorem maps_band (g : Cover F ≃ₜ Cover F)
    (edge : ∀ x : Cover F, x.1 = 0 ∨ x.1 = 1 → g x = x) :
    MapsTo g (Prod.fst ⁻¹' Icc (0:ℝ) 1) (Prod.fst ⁻¹' Icc (0:ℝ) 1) := by
  rintro ⟨s,w⟩ hs
  change s ∈ Icc (0:ℝ) 1 at hs
  let q (t : ℝ) := (g (t,w)).1
  have qc : Continuous q := continuous_fst.comp (g.continuous.comp (continuous_id.prodMk continuous_const))
  have q0 : q 0 = 0 := congrArg Prod.fst (edge (0,w) (Or.inl rfl))
  have q1 : q 1 = 1 := congrArg Prod.fst (edge (1,w) (Or.inr rfl))
  have hit (t a : ℝ) (atEnd : a=0 ∨ a=1) (ha : q t = a) : t = a := by
    have h := edge (g (t,w)) (ha ▸ atEnd : q t = 0 ∨ q t = 1)
    have e : g (t,w) = (t,w) := g.injective h
    exact (congrArg Prod.fst e).symm.trans ha
  change q s ∈ Icc (0:ℝ) 1
  constructor
  · by_contra! h
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hs.2 qc.continuousOn (show (0:ℝ) ∈ Icc (q s) (q 1) from
      ⟨h.le,by rw [q1]; norm_num⟩)
    have h0 := hit t 0 (Or.inl rfl) he
    have eq := le_antisymm (ht.1.trans_eq h0) hs.1
    linarith [show q s = 0 from eq ▸ q0]
  · by_contra! h
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hs.1 qc.continuousOn (show (1:ℝ) ∈ Icc (q 0) (q s) from
      ⟨by rw [q0]; norm_num,h.le⟩)
    have h1 := hit t 1 (Or.inr rfl) he
    have eq := le_antisymm hs.2 (h1 ▸ ht.2)
    linarith [show q s = 1 from eq ▸ q1]

private theorem cut_band (g : Cover F ≃ₜ Cover F) (hg : RadialControl g)
    (edge : ∀ x : Cover F, x.1 = 0 ∨ x.1 = 1 → g x = x) :
    ∃ d : Cover F ≃ₜ Cover F, RadialControl d ∧
      EqOn d g (Prod.fst ⁻¹' Icc (0:ℝ) 1) ∧ EqOn d id (Prod.fst ⁻¹' Icc (0:ℝ) 1)ᶜ := by
  let S := Prod.fst (α := ℝ) (β := F) ⁻¹' Icc (0:ℝ) 1
  have hS : IsClosed S := isClosed_Icc.preimage continuous_fst
  have inv := maps_band g.symm (fun x hx => g.symm_apply_eq.mpr (edge x hx).symm)
  have mem (x : Cover F) : x ∈ S ↔ g x ∈ S := ⟨fun hx => maps_band g edge hx,fun hx => by
    simpa only [g.symm_apply_apply] using inv hx⟩
  let j := g.subtype mem
  have bound : ∀ x : S, x.val ∈ frontier S → j x = x := by
    intro x hx
    apply Subtype.ext
    apply edge
    by_contra! ne
    have hi : x.val.1 ∈ Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_ne x.property.1 ne.1.symm,lt_of_le_of_ne x.property.2 ne.2⟩
    let O := Prod.fst (α := ℝ) (β := F) ⁻¹' Ioo (0:ℝ) 1
    have ho : IsOpen O := isOpen_Ioo.preimage continuous_fst
    exact hx.2 (interior_mono (show O ⊆ S from preimage_mono Ioo_subset_Icc_self) (ho.interior_eq.symm ▸ hi))
  obtain ⟨d,act,fix⟩ := Lib.TorusChartGluing.extend_fixed_region hS j bound
  have he : EqOn d g S := fun x hx => act ⟨x,hx⟩
  obtain ⟨m,M,D,hm,H⟩ := hg
  have hp : 0 ≤ D := by obtain ⟨a,_,_,ha⟩ := H 0; exact (norm_nonneg _).trans ha
  refine ⟨d,⟨min 1 m,max 1 M,D,lt_min one_pos hm,fun x => ?_⟩,he,fix⟩
  by_cases hx : x ∈ S
  · obtain ⟨a,ma,aM,ha⟩ := H x
    exact ⟨a,(min_le_right ..).trans ma,aM.trans (le_max_right ..),he hx ▸ ha⟩
  · refine ⟨1,min_le_left ..,le_max_left ..,?_⟩
    simpa [fix hx] using hp

private theorem seam_factor (f : Cover F ≃ₜ Cover F) (rc : RadialControl f)
    (small : ∀ x, |(f x).1-x.1| ≤ 1/32) :
    ∃ d : Cover F ≃ₜ Cover F, RadialControl d ∧ (∀ x, 1/4 ≤ |x.1| → d x = x) ∧
      (∀ x, |x.1| ≤ 1/16 → d x = f x) := by
  let P : Cover F →L[ℝ] ℝ := (8:ℝ) • ContinuousLinearMap.fst ℝ ℝ F
  have normP (x : Cover F) : ‖P x‖ = 8*|x.1| := by simp [P,Real.norm_eq_abs]
  let d := RadialPacking.localizeControlled P f (r := 1) zero_le_one rc
  have drc : RadialControl d := RadialPacking.controlled_radial P f zero_le_one rc
  have df (x : Cover F) (hx : 1/4 ≤ |x.1|) : d x = x := by
    apply RadialPacking.controlled_outside P f zero_le_one rc
    rw [normP]; linarith
  have da (x : Cover F) (hx : |x.1| ≤ 1/16) : d x = f x := by
    apply RadialPacking.controlled_agrees P f zero_le_one rc
    · rw [normP]; linarith
    · rw [normP]
      have h := abs_le.mp (small x)
      have hy := abs_le.mp hx
      have hb : |(f x).1| ≤ 1/8 := abs_le.mpr ⟨by linarith [h.1,hy.1],by linarith [h.2,hy.2]⟩
      linarith
  exact ⟨d,drc,df,da⟩

/-- Factor a periodic ambient map on a complete longitudinal period into
maps carried by two proper circular intervals. Each lifted factor has
radial control, so it admits a compactly supported realization in its
own interval. -/
theorem factor_small_longitude (f : Cover F ≃ₜ Cover F) (rc : RadialControl f)
    (small : ∀ x, |(f x).1-x.1| ≤ 1/32)
    (deck : ∀ x, f (moveOrigin 1 x) = moveOrigin 1 (f x)) :
    ∃ d e : Cover F ≃ₜ Cover F, RadialControl d ∧ RadialControl e ∧
      (∀ x, 1/4 ≤ |x.1| → d x = x) ∧
      (∀ x, x.1 ∉ Ioo (1/16:ℝ) (1-1/16) → e x = x) ∧
      ∀ x, x.1 ∈ Icc (0:ℝ) 1 → f x = copyAt 1 d (d (e x)) := by
  obtain ⟨d,drc,df,da⟩ := seam_factor f rc small
  let v := copyAt 1 d
  let J := d.trans v
  let g := f.trans J.symm
  have jrc : RadialControl J := (copyAt_control 1 drc).comp drc
  have gcontrol : RadialControl g := (RadialControl.symm (f := J) jrc).comp rc
  have ends (x : Cover F) (hx : |x.1| ≤ 1/16 ∨ |x.1-1| ≤ 1/16) : g x = x := by
    change J.symm (f x) = x
    rw [J.symm_apply_eq]
    change f x = v (d x)
    rcases hx with hx | hx
    · rw [da x hx]
      apply Eq.symm
      unfold v
      rw [copyAt_apply,df]
      · exact (moveOrigin 1).apply_symm_apply _
      · rw [moveOrigin_symm_apply]
        apply le_trans _ (neg_le_abs _)
        linarith [(abs_le.mp (small x)).2,(abs_le.mp hx).2]
    · have xd : d x = x := df x (le_trans (by linarith [(abs_le.mp hx).1]) (le_abs_self _))
      rw [xd,copyAt_apply,da]
      · simpa only [Homeomorph.apply_symm_apply] using deck ((moveOrigin 1).symm x)
      · simpa only [moveOrigin_symm_apply] using hx
  obtain ⟨e,erc,agree,fix⟩ := cut_band g gcontrol (fun x hx => ends x (by
    rcases hx with h | h <;> simp [h]))
  refine ⟨d,e,drc,erc,df,fun x hx => ?_,fun x hx => ?_⟩
  · by_cases h : x.1 ∈ Icc (0:ℝ) 1
    · rw [agree h]
      apply ends
      rcases not_and_or.mp hx with lo | hi
      · left; rw [abs_of_nonneg h.1]; linarith
      · right; rw [abs_of_nonpos (sub_nonpos.mpr h.2)]; linarith
    · exact fix h
  · rw [agree hx]
    exact (J.apply_symm_apply (f x)).symm

end Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization
