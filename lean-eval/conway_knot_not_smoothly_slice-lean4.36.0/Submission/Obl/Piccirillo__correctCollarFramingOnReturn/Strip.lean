import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Frame
import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Paths

namespace Submission.Obl.Piccirillo__correctCollarFramingOnReturn

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
open AffineMap
open Submission.Obl.Piccirillo__zeroLinkOfBalancedCone (disk_weights disk_subset bary)

noncomputable section

/-- A strip over part of the closing edge. Its station is preserved, its
vertical fibers are embedded, and every change to the straight strip lies in U. -/
structure Strip {a b : Point} (F : Frame a b) (U : Set Point) (l r : ℚ) (A B : Plane) where
  map : Plane → Point
  pl : TriOn map (rect l r)
  station : ∀ z ∈ rect l r, F.station (map z) = z.1
  fiber : ∀ t ∈ Icc l r, InjOn (fun h => map (t,h)) I
  base : ∀ t ∈ Icc l r, map (t,0) = lineMap a b t
  left : ∀ h ∈ I, map (l,h) = F.pt l (h • A)
  right : ∀ h ∈ I, map (r,h) = F.pt r (h • B)
  controlled : ∀ z ∈ rect l r, map z ∈ U ∨ map z = F.pt z.1 (z.2 • R₀)
  mid : Loop
  rim : map '' (Icc l r ×ˢ ({1} : Set ℚ)) = carrier (chain (F.pt l A) mid (F.pt r B))
  incr : ∀ e ∈ chain (F.pt l A) mid (F.pt r B), F.station e.1 < F.station e.2

def Compatible (A B : Plane) : Prop := ∃ k : Plane →ₗ[ℚ] ℚ, k A = 1 ∧ k B = 1

theorem Compatible.symm {A B : Plane} : Compatible A B → Compatible B A :=
  fun ⟨k,h⟩ => ⟨k,h.symm⟩

theorem compat00 : Compatible R₀ R₀ := ⟨LinearMap.fst ..,rfl,rfl⟩

theorem compat01 : Compatible R₀ R₁ :=
  ⟨LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ,by norm_num,by norm_num⟩

theorem compat12 : Compatible R₁ R₂ :=
  ⟨(-2 : ℚ) • LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ,by norm_num,by norm_num⟩

theorem compat20 : Compatible R₂ R₀ :=
  ⟨LinearMap.fst ℚ ℚ ℚ + (-2 : ℚ) • LinearMap.snd ℚ ℚ ℚ,by norm_num,by norm_num⟩

namespace Strip
variable {a b : Point} {F : Frame a b} {U : Set Point} {l m r : ℚ} {A B C : Plane}

/-- Interpolate the four vertices of one panel on the two sides of its diagonal. -/
def panel (hlr : l < r) (hab : Compatible A B) (cv : Convex ℚ U)
    (safe : (A = R₀ ∧ B = R₀) ∨
      (F.pt l 0 ∈ U ∧ F.pt r 0 ∈ U ∧ F.pt l A ∈ U ∧ F.pt r B ∈ U)) :
    Strip F U l r A B := by
  let H : Plane →ᵃ[ℚ] ℚ := AffineMap.snd
  let T : Plane →ᵃ[ℚ] ℚ := (r-l)⁻¹ • (AffineMap.fst - AffineMap.const ℚ Plane l)
  have Tval (t h : ℚ) : T (t,h) = (r-l)⁻¹ * (t-l) := rfl
  have Tmix (s h : ℚ) : T (lineMap l r s,h) = s := by
    rw [Tval,lineMap_apply_module]
    simp only [smul_eq_mul]
    field_simp [(sub_pos.mpr hlr).ne']
    ring
  let rad (t h : ℚ) := (h-min h (T (t,h))) • A + min h (T (t,h)) • B
  let f (z : Plane) := F.pt z.1 (rad z.1 z.2)
  let sc (u : Plane) (L : Plane →ᵃ[ℚ] ℚ) : Plane →ᵃ[ℚ] Point :=
    ((LinearMap.id (R := ℚ) (M := ℚ)).smulRight (F.radial u)).toAffineMap.comp L
  let formula (S : Plane →ᵃ[ℚ] ℚ) : Plane →ᵃ[ℚ] Point :=
    (lineMap a b).comp AffineMap.fst + sc A (H-S) + sc B S
  have form (t h : ℚ) (S : Plane →ᵃ[ℚ] ℚ) (e : min h (T (t,h)) = S (t,h)) :
      f (t,h) = formula S (t,h) := by
    change lineMap a b t + F.radial (rad t h) =
      lineMap a b t + (h-S (t,h)) • F.radial A + S (t,h) • F.radial B
    simp [rad,e,add_assoc]
  have interval {t : ℚ} (ht : t ∈ Icc l r) : ∃ s ∈ I, lineMap l r s = t := by
    rw [← segment_eq_Icc hlr.le,segment_eq_image_lineMap] at ht
    exact ht
  have top (s : ℚ) (hs : s ∈ I) :
      f (lineMap l r s,1) = lineMap (F.pt l A) (F.pt r B) s := by
    rw [F.pt_mix]
    change F.pt _ ((1-min 1 (T (lineMap l r s,1))) • A + min 1 (T (lineMap l r s,1)) • B) = _
    rw [Tmix,min_eq_right hs.2,lineMap_apply_module A B]
  refine {
    map := f, pl := ?_, station := fun _ _ => F.station_pt .., fiber := ?_,
    base := ?_, left := ?_, right := ?_, controlled := ?_, mid := [], rim := ?_, incr := ?_ }
  · change TriOn f (Icc l r ×ˢ I)
    rw [← segment_eq_Icc hlr.le]
    apply panel_faces f l r (formula H) (formula T)
    · intro t ht h hh hd
      exact form _ _ _ (by rw [Tmix,min_eq_left hd]; rfl)
    · intro t ht h hh hd
      exact form _ _ _ (by rw [min_eq_right (by rw [Tmix]; exact hd)])
  · intro t _ h₁ _ h₂ _ he
    obtain ⟨k,ka,kb⟩ := hab
    have get (h : ℚ) : k (rad t h) = h := by simp [rad,ka,kb]
    simpa only [get] using congrArg k ((F.pt_inj he).2)
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := interval ht
    simp [f,rad,Tmix,min_eq_left hs.1,Frame.pt]
  · intro h hh
    have t₀ : T (l,h) = 0 := by simp [Tval]
    simp [f,rad,t₀,min_eq_right hh.1]
  · intro h hh
    have t₁ : T (r,h) = 1 := by simp [Tval,(sub_pos.mpr hlr).ne']
    simp [f,rad,t₁,min_eq_left hh.2]
  · rintro ⟨t,h⟩ ⟨ht,hh⟩
    rcases safe with ⟨rfl,rfl⟩ | ⟨u₀,u₁,v₀,v₁⟩
    · right
      simp [f,rad]
    · left
      obtain ⟨s,hs,rfl⟩ := interval ht
      have Hs := hs.1
      have Hs' := hs.2
      have Hh := hh.1
      have Hh' := hh.2
      rcases le_total h s with hle|hle
      · apply disk_subset cv u₀ u₁ v₁
        apply disk_weights.mpr
        refine ⟨1-s,s-h,h,by linarith,by linarith,Hh,by ring,?_⟩
        dsimp only [f,rad]
        rw [Tmix,min_eq_left hle]
        simp only [Frame.pt,lineMap_apply_module,bary,map_add,map_zero,map_smul,smul_eq_mul]
        module
      · apply disk_subset cv u₀ v₀ v₁
        apply disk_weights.mpr
        refine ⟨1-h,h-s,s,by linarith,by linarith,Hs,by ring,?_⟩
        dsimp only [f,rad]
        rw [Tmix,min_eq_right hle]
        simp only [Frame.pt,lineMap_apply_module,bary,map_add,map_zero,map_smul,smul_eq_mul]
        module
  · rw [chain,carrier_single,segment_eq_image_lineMap]
    ext y
    constructor
    · rintro ⟨⟨t,h⟩,⟨ht,rfl : h=1⟩,rfl⟩
      obtain ⟨s,hs,rfl⟩ := interval ht
      exact ⟨s,hs,(top s hs).symm⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨(lineMap l r s,1),⟨segment_eq_Icc hlr.le ▸
        segment_eq_image_lineMap (𝕜 := ℚ) l r ▸ ⟨s,hs,rfl⟩,rfl⟩,top s hs⟩
  · simp [chain,F.station_pt,hlr]

/-- Sew consecutive panels at a common radial section. -/
def join (hl : l ≤ m) (hr : m ≤ r) (L : Strip F U l m A B) (R : Strip F U m r B C) :
    Strip F U l r A C := by
  let f (z : Plane) := if z.1 ≤ m then L.map z else R.map z
  have left_eq (z : Plane) (hz : z.1 ≤ m) : f z = L.map z := ite_eq_left hz
  have right_eq (z : Plane) (hz : m ≤ z.1) (hh : z.2 ∈ I) : f z = R.map z := by
    obtain ⟨t,h⟩ := z
    rcases hz.eq_or_lt with e|lt
    · change m = t at e
      subst t
      exact (left_eq _ le_rfl).trans ((L.right h hh).trans (R.left h hh).symm)
    · exact ite_eq_right (not_le_of_gt lt)
  have cover : rect l r = rect l m ∪ rect m r := by
    rw [← union_prod,Icc_union_Icc_eq_Icc hl hr]
  refine {
    map := f, pl := ?_, station := ?_, fiber := ?_, base := ?_, controlled := ?_,
    left := fun h hh => (left_eq _ hl).trans (L.left h hh),
    right := fun h hh => (right_eq _ hr hh).trans (R.right h hh),
    mid := L.mid ++ (F.pt m B :: R.mid), rim := ?_, incr := ?_ }
  · rw [cover]
    exact (L.pl.congr (fun z hz => left_eq _ hz.1.2)).union
      (R.pl.congr (fun z hz => right_eq _ hz.1.1 hz.2))
  · intro z hz
    rw [cover] at hz
    rcases hz with h|h
    · rw [left_eq _ h.1.2]; exact L.station _ h
    · rw [right_eq _ h.1.1 h.2]; exact R.station _ h
  · intro t ht h₁ i₁ h₂ i₂ he
    by_cases hm : t ≤ m
    · simp only [left_eq (t,_) hm] at he
      exact L.fiber _ ⟨ht.1,hm⟩ i₁ i₂ he
    · simp only [f,ite_eq_right hm] at he
      exact R.fiber _ ⟨(not_le.mp hm).le,ht.2⟩ i₁ i₂ he
  · intro t ht
    by_cases hm : t ≤ m
    · exact (left_eq _ hm).trans (L.base _ ⟨ht.1,hm⟩)
    · exact (ite_eq_right hm).trans (R.base t ⟨(not_le.mp hm).le,ht.2⟩)
  · intro z hz
    rw [cover] at hz
    rcases hz with h|h
    · rw [left_eq _ h.1.2]; exact L.controlled _ h
    · rw [right_eq _ h.1.1 h.2]; exact R.controlled _ h
  · rw [chain_join,carrier_append,← L.rim,← R.rim,← Icc_union_Icc_eq_Icc hl hr,union_prod,image_union]
    congr 1
    · exact image_congr fun z hz => left_eq _ hz.1.2
    · apply image_congr
      rintro ⟨t,h⟩ ⟨ht,rfl : h=1⟩
      exact right_eq _ ht.1 ⟨zero_le_one,le_rfl⟩
  · rw [chain_join,List.forall_mem_append]
    exact ⟨L.incr,R.incr⟩

end Strip

end
end Submission.Obl.Piccirillo__correctCollarFramingOnReturn
