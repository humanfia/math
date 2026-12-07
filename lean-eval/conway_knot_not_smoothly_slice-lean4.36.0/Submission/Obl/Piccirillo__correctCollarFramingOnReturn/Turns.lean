import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Meridian
import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Strip

namespace Submission.Obl.Piccirillo__correctCollarFramingOnReturn

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
open AffineMap Filter Submission.Obl.Piccirillo__zeroLinkOfBalancedCone

noncomputable section

variable {a b : Point} {F : Frame a b} {Q U : Set Point}
abbrev center (a b : Point) := lineMap a b (1/2 : ℚ)

private theorem radial_area (t s : ℚ) (u v : Plane) :
    area (b-a) (F.pt t u-center a b) (F.pt s v-center a b) =
      area (b-a) (F.radial u) (F.radial v) := by
  have eqn (t : ℚ) (v : Plane) :
      F.pt t v-center a b = (t-1/2) • (b-a) + F.radial v := by
    simp only [Frame.pt,center,lineMap_apply_module]
    module
  have zero (w : Point) : area (b-a) (b-a) w = 0 := by
    rw [area_swap (b-a) w (b-a),area_dir,neg_zero]
  simp only [eqn,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,zero,area_dir,mul_zero,zero_add,add_zero]

theorem positive_corners (t s r : ℚ) :
    Positive (b-a) (center a b) (F.pt t R₀) (F.pt s R₁) (F.pt r R₂) := by
  have k := positive_frame F.regular
  unfold Positive at k ⊢
  rw [radial_area,radial_area,radial_area]
  simpa only [Frame.radial_eq,R₀,R₁,R₂,one_smul,zero_smul,add_zero,zero_add,neg_smul,
    sub_zero,sub_eq_add_neg,neg_zero] using k

/-- A transverse triangle anywhere in the convex axis chart represents the
local meridian. Its vertices can lie at different longitudinal stations. -/
theorem meridian_triangle {G : Classes Q}
    (C : AxisChart Q (center a b) (b-a)) (germ : LocalClass Q (center a b) (b-a) G)
    (t s r : ℚ) (ht : F.pt t R₀ ∈ C.U) (hs : F.pt s R₁ ∈ C.U) (hr : F.pt r R₂ ∈ C.U) :
    face Q (F.pt t R₀) (F.pt s R₁) (F.pt r R₂) = G := by
  let u := F.W
  let v := F.V
  have pos := positive_frame F.regular
  obtain ⟨h,hp,mem,val⟩ := (small_pos.and ((near_triple C.isOpen C.center u v (-u-v)).and
    (germ u v (-u-v) pos))).exists
  exact (C.compare ht hs hr mem.1 mem.2.1 mem.2.2 (positive_corners ..)
    (positive_scale pos _ hp)).trans val

theorem triangle_same_side (C : AxisChart Q (center a b) (b-a)) {B : Plane}
    (comp : Compatible R₀ B) {t s r : ℚ}
    (ht : F.pt t R₀ ∈ C.U) (hs : F.pt s B ∈ C.U) (hr : F.pt r R₀ ∈ C.U) :
    face Q (F.pt t R₀) (F.pt s B) (F.pt r R₀) = 0 := by
  apply face_clear (disjoint_left.mpr ?_)
  intro z hz hzQ
  obtain ⟨k,ka,kb⟩ := comp
  obtain ⟨j,hj⟩ := C.onAxis z (disk_subset C.convex ht hs hr hz) hzQ
  obtain ⟨x,y,w,hx,hy,hw,sum,he⟩ := disk_weights.mp hz
  have p₁ : z = F.pt (x*t+y*s+w*r) (x • R₀+y • B+w • R₀) := by
    rw [he]
    simp only [bary,Frame.pt,lineMap_apply_module,map_add,map_smul]
    rw [show w=1-x-y by linarith]
    module
  have p₂ : z = F.pt (1/2+j) 0 := by
    rw [hj,F.pt_zero]
    simp only [center,lineMap_apply_module]
    module
  have eq := congrArg k ((F.pt_inj (p₁.symm.trans p₂)).2)
  simp only [map_add,map_smul,map_zero,ka,kb,smul_eq_mul,mul_one] at eq
  linarith

def chord (F : Frame a b) (Q : Set Point) (l r : ℚ) : Classes Q :=
  edgeClass Q (F.pt l R₀) (F.pt r R₀)

def changeClass {l r : ℚ} (S : Strip F U l r R₀ R₀) (Q : Set Point) : Classes Q :=
  value Q (chain (F.pt l R₀) S.mid (F.pt r R₀)) - chord F Q l r

theorem on_chord {l m r : ℚ} (hl : l ≤ m) (hr : m ≤ r) :
    F.pt m R₀ ∈ segment ℚ (F.pt l R₀) (F.pt r R₀) := by
  have hm : m ∈ segment ℚ l r := by rw [segment_eq_Icc (hl.trans hr)]; exact ⟨hl,hr⟩
  obtain ⟨s,hs,rfl⟩ := segment_eq_image_lineMap (𝕜 := ℚ) l r ▸ hm
  rw [segment_eq_image_lineMap]
  exact ⟨s,hs,by rw [F.pt_mix,lineMap_same]; rfl⟩

theorem join_class {l m r : ℚ} (hl : l ≤ m) (hr : m ≤ r)
    (L : Strip F U l m R₀ R₀) (R : Strip F U m r R₀ R₀)
    (hlI : 0 ≤ l) (hrI : r ≤ 1)
    (clear : Disjoint (segment ℚ (F.pt 0 R₀) (F.pt 1 R₀)) Q) :
    changeClass (L.join hl hr R) Q = changeClass L Q + changeClass R Q := by
  have sub := (convex_segment (𝕜 := ℚ) (F.pt 0 R₀) (F.pt 1 R₀)).segment_subset
    (on_chord hlI (hl.trans (hr.trans hrI))) (on_chord (hlI.trans (hl.trans hr)) hrI)
  have eqn := edge_split (on_chord hl hr) (clear.mono_left sub)
  change value Q (chain _ (L.mid ++ (F.pt m R₀ :: R.mid)) _) - _ = _
  rw [chain_join,value_append]
  unfold changeClass chord
  linear_combination (norm := abel) eqn

def standard (F : Frame a b) (cv : Convex ℚ U) {l r : ℚ} (hlr : l < r) :
    Strip F U l r R₀ R₀ := Strip.panel hlr compat00 cv (Or.inl ⟨rfl,rfl⟩)

theorem standard_class (cv : Convex ℚ U) {l r : ℚ} (hlr : l < r) :
    changeClass (standard F cv hlr) Q = 0 := by
  change value Q [(F.pt l R₀,F.pt r R₀)] - _ = _
  simp [value,chord]

/-- One three-panel turn. The second and third transverse directions determine
its handedness. -/
theorem one_turn {l r : ℚ} {G : Classes Q} (C : AxisChart Q (center a b) (b-a))
    (germ : LocalClass Q (center a b) (b-a) G)
    (hlr : l < r) (safe : ∀ t ∈ Icc l r, ∀ u ∈ ([0,R₀,R₁,R₂] : List Plane), F.pt t u ∈ C.U)
    (rev : Bool) : ∃ S : Strip F C.U l r R₀ R₀, changeClass S Q = if rev then -G else G := by
  let i := (2*l+r)/3
  let j := (l+2*r)/3
  have li : l < i := by dsimp [i]; linarith
  have ij : i < j := by dsimp [i,j]; linarith
  have jr : j < r := by dsimp [j]; linarith
  have localTurn (A B : Plane) (ha : A ∈ ([0,R₀,R₁,R₂] : List Plane)) (hb : B ∈ ([0,R₀,R₁,R₂] : List Plane))
      (k₁ : Compatible R₀ A) (k₂ : Compatible A B) (k₃ : Compatible B R₀) :
      ∃ S : Strip F C.U l r R₀ R₀,
        changeClass S Q = face Q (F.pt l R₀) (F.pt i A) (F.pt j B) := by
    have sl := safe l ⟨le_rfl,hlr.le⟩
    have si := safe i ⟨li.le,(ij.trans jr).le⟩
    have sj := safe j ⟨(li.trans ij).le,jr.le⟩
    have sr := safe r ⟨hlr.le,le_rfl⟩
    let L : Strip F C.U l i R₀ A := Strip.panel li k₁ C.convex (Or.inr
      ⟨sl _ (by simp),si _ (by simp),sl _ (by simp),si _ ha⟩)
    let M : Strip F C.U i j A B := Strip.panel ij k₂ C.convex (Or.inr
      ⟨si _ (by simp),sj _ (by simp),si _ ha,sj _ hb⟩)
    let R : Strip F C.U j r B R₀ := Strip.panel jr k₃ C.convex (Or.inr
      ⟨sj _ (by simp),sr _ (by simp),sj _ hb,sr _ (by simp)⟩)
    refine ⟨(L.join li.le ij.le M).join (li.trans ij).le jr.le R,?_⟩
    have eqn := triangle_same_side C k₃.symm (sl R₀ (by simp)) (sj B hb) (sr R₀ (by simp))
    change value Q (chain _ [F.pt i A,F.pt j B] _) - _ = _
    simp only [chain,value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,chord,face] at eqn ⊢
    rw [edge_swap Q (F.pt l R₀) (F.pt r R₀)] at eqn
    rw [edge_swap Q (F.pt l R₀) (F.pt j B)]
    linear_combination (norm := abel) eqn
  cases rev
  · obtain ⟨S,hs⟩ := localTurn R₁ R₂ (by simp) (by simp) compat01 compat12 compat20
    exact ⟨S,hs.trans (meridian_triangle C germ _ _ _ (safe _ ⟨le_rfl,hlr.le⟩ _ (by simp))
      (safe _ ⟨li.le,(ij.trans jr).le⟩ _ (by simp)) (safe _ ⟨(li.trans ij).le,jr.le⟩ _ (by simp)))⟩
  · obtain ⟨S,hs⟩ := localTurn R₂ R₁ (by simp) (by simp) compat20.symm compat12.symm compat01.symm
    refine ⟨S,?_⟩
    rw [hs,face_swap Q (F.pt l R₀) (F.pt j R₁) (F.pt i R₂)]
    rw [meridian_triangle C germ _ _ _ (safe _ ⟨le_rfl,hlr.le⟩ _ (by simp))
      (safe _ ⟨(li.trans ij).le,jr.le⟩ _ (by simp)) (safe _ ⟨li.le,(ij.trans jr).le⟩ _ (by simp))]
    rfl

theorem many_turns {G : Classes Q} (C : AxisChart Q (center a b) (b-a))
    (germ : LocalClass Q (center a b) (b-a) G)
    (clear : Disjoint (segment ℚ (F.pt 0 R₀) (F.pt 1 R₀)) Q)
    (n : ℕ) (rev : Bool) {l r : ℚ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r)
    (safe : ∀ t ∈ Icc l r, ∀ u ∈ ([0,R₀,R₁,R₂] : List Plane), F.pt t u ∈ C.U) :
    ∃ S : Strip F C.U l r R₀ R₀, changeClass S Q = n • (if rev then -G else G) := by
  induction n generalizing l r with
  | zero => exact ⟨standard F C.convex hlr,by rw [standard_class,zero_nsmul]⟩
  | succ n ih =>
    let m := (l+r)/2
    have lm : l < m := by dsimp [m]; linarith
    have mr : m < r := by dsimp [m]; linarith
    obtain ⟨L,hL⟩ := ih hl (mr.le.trans hr) lm (fun t ht => safe t ⟨ht.1,ht.2.trans mr.le⟩)
    obtain ⟨R,hR⟩ := one_turn C germ mr (fun t ht => safe t ⟨lm.le.trans ht.1,ht.2⟩) rev
    exact ⟨L.join lm.le mr.le R,by rw [join_class _ _ _ _ hl hr clear,hL,hR,succ_nsmul]⟩

theorem corrected_strip {G : Classes Q} (C : AxisChart Q (center a b) (b-a))
    (germ : LocalClass Q (center a b) (b-a) G)
    (clear : Disjoint (segment ℚ (F.pt 0 R₀) (F.pt 1 R₀)) Q)
    (m : ℤ) {l r : ℚ} (hl : 0 < l) (hr : r < 1) (hlr : l < r)
    (safe : ∀ t ∈ Icc l r, ∀ u ∈ ([0,R₀,R₁,R₂] : List Plane), F.pt t u ∈ C.U) :
    ∃ S : Strip F C.U 0 1 R₀ R₀, changeClass S Q = m • G := by
  obtain ⟨rev,n,h⟩ : ∃ (rev : Bool) (n : ℕ), n • (if rev then -G else G) = m • G := by
    cases m with
    | ofNat n => exact ⟨false,n,by simp⟩
    | negSucc n => exact ⟨true,n+1,by rw [Int.negSucc_eq]; simp [add_zsmul,add_nsmul]⟩
  obtain ⟨M,hM⟩ := many_turns C germ clear n rev hl.le hr.le hlr safe
  let L := standard F C.convex hl
  let R := standard F C.convex hr
  refine ⟨(L.join hl.le hlr.le M).join (hl.trans hlr).le hr.le R,?_⟩
  rw [join_class _ _ _ _ le_rfl le_rfl clear,join_class _ _ _ _ le_rfl hr.le clear,
    standard_class,standard_class,hM,zero_add,add_zero,h]

end
end Submission.Obl.Piccirillo__correctCollarFramingOnReturn
