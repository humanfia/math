import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone.Local
import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone.Separation

/-! Transport of the local meridian class along edges and through the vertices of a simple polygon. -/

namespace Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
open Set Filter Submission.Lib.KirbyBands
open scoped Topology
noncomputable section

abbrev Ix (q : Loop) := Fin (edges q).length

def edge {q : Loop} (i : Ix q) : Edge := (edges q)[i.val]

def dir {q : Loop} (i : Ix q) := (edge i).2 - (edge i).1

def posn {q : Loop} (i : Ix q) (t : ℚ) := mix (edge i).1 (edge i).2 t

theorem posn_eq {q : Loop} (i : Ix q) (s : ℚ) : posn i s = (edge i).1 + s • dir i := by
  unfold posn mix dir; module

theorem posn_axis {q : Loop} (i : Ix q) (s t : ℚ) : posn i t ∈ axis (posn i s) (dir i) :=
  ⟨t-s,by simp only [posn_eq]; module⟩

theorem posn_zero {q : Loop} (i : Ix q) : posn i 0 = (edge i).1 := by simp [posn,mix]
theorem posn_one {q : Loop} (i : Ix q) : posn i 1 = (edge i).2 := by simp [posn,mix]

def next {q : Loop} (i : Ix q) : Ix q :=
  if h : i.val+1 < (edges q).length then ⟨i.val+1,h⟩ else ⟨0,by have := i.isLt; omega⟩

theorem next_injective {q : Loop} : Function.Injective (@next q) := by
  intro i j h
  have hh := congrArg Fin.val h
  have hi := i.isLt; have hj := j.isLt
  apply Fin.ext
  dsimp [next] at hh
  split at hh <;> split at hh <;> dsimp at hh <;> omega

theorem posn_end {q : Loop} (i : Ix q) : posn i 1 = posn (next i) 0 := by
  rw [posn_zero,posn_one]
  have hn : (edges q).length = q.length := by simp [edges]
  have hi : i.val < q.length := lt_of_lt_of_eq i.isLt hn
  have form (k : ℕ) (hk : k < (edges q).length) : (edges q)[k] =
      (q[k]'(by omega),q[(k+1)%q.length]'(Nat.mod_lt _ (by omega))) := by
    unfold edges at hk ⊢
    simp [List.getElem_zip,List.getElem_rotate]
  unfold edge
  rw [form,form]
  unfold next
  split <;> rename_i h
  · have hh : i.val+1 < q.length := by omega
    simp [Nat.mod_eq_of_lt hh]
  · simp [show i.val+1=q.length by omega]

theorem next_ne {q : Loop} (hq : Simple q) (i : Ix q) : i ≠ next i := by
  have hl : 3 ≤ (edges q).length := by simpa [edges] using hq.1
  intro h
  have hh := congrArg Fin.val h
  have hi := i.isLt
  dsimp [next] at hh
  split at hh <;> dsimp at hh <;> omega

theorem posn_inj {q : Loop} (hq : Simple q) {i j : Ix q} {t s : ℚ}
    (ht : t ∈ Ico 0 1) (hs : s ∈ Ico 0 1) (h : posn i t = posn j s) :
    i = j ∧ t = s := hq.2 i j t s ht hs h

private theorem dir_ne {q : Loop} (hq : Simple q) (i : Ix q) : dir i ≠ 0 := by
  intro h
  have hh := posn_inj hq (i := i) (j := i) (t := 0) (s := 1/2) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by simp [posn_eq,h])
  norm_num at hh

theorem edge_params {q : Loop} (i : Ix q) :
    segment ℚ (edge i).1 (edge i).2 = posn i '' Icc 0 1 := segment_eq_image ..

/-- Closed edges meet only at their successive endpoints. -/
private theorem meeting {q : Loop} (hq : Simple q) {i j : Ix q} {t s : ℚ}
    (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (h : posn i t = posn j s) :
    j=i ∨ (t=0 ∧ next j=i) ∨ (t=1 ∧ j=next i) := by
  rcases ht.2.lt_or_eq with ht'|rfl <;> rcases hs.2.lt_or_eq with hs'|rfl
  · exact Or.inl (posn_inj hq ⟨ht.1,ht'⟩ ⟨hs.1,hs'⟩ h).1.symm
  · rw [posn_end j] at h
    have hh := posn_inj hq ⟨ht.1,ht'⟩ ⟨le_rfl,zero_lt_one⟩ h
    exact Or.inr (Or.inl ⟨hh.2,hh.1.symm⟩)
  · rw [posn_end i] at h
    exact Or.inr (Or.inr ⟨rfl,(posn_inj hq ⟨le_rfl,zero_lt_one⟩ ⟨hs.1,hs'⟩ h).1.symm⟩)
  · rw [posn_end i,posn_end j] at h
    exact Or.inl (next_injective (posn_inj hq ⟨le_rfl,zero_lt_one⟩ ⟨le_rfl,zero_lt_one⟩ h).1.symm)

private theorem sub_params {q : Loop} (i : Ix q) {s t : ℚ} {I : Set ℚ}
    (hI : Convex ℚ I) (hs : s ∈ I) (ht : t ∈ I) :
    segment ℚ (posn i s) (posn i t) ⊆ posn i '' I := by
  rintro z ⟨u,v,hu,hv,hsum,rfl⟩
  refine ⟨u*s+v*t,hI hs ht hu hv hsum,?_⟩
  simp only [posn_eq]
  rw [show u=1-v by linarith]
  module

private theorem neighborhood {q : Loop} (hq : Simple q) (i : Ix q) {s t : ℚ}
    (I : Set ℚ) (hI : Convex ℚ I) (hsub : I ⊆ Icc 0 1) (hs : s ∈ I) (ht : t ∈ I)
    (good : Finset (Ix q)) (hi : i ∈ good)
    (hz : (0 : ℚ) ∈ I → ∀ j, next j = i → j ∈ good)
    (ho : (1 : ℚ) ∈ I → next i ∈ good) :
    ∃ U : Set Point, Convex ℚ U ∧ IsOpen U ∧ posn i s ∈ U ∧ posn i t ∈ U ∧
      ∀ z ∈ U, z ∈ locus q → ∃ j ∈ good, ∃ r ∈ Icc (0:ℚ) 1, posn j r = z := by
  classical
  let bad := goodᶜ
  obtain ⟨U,hU,op,h₁,h₂,hh⟩ := open_avoid_segments bad (@edge q) (a := posn i s) (b := posn i t)
    (by
      intro j hj
      apply disjoint_left.mpr
      intro z ha hb
      obtain ⟨r,hr,rfl⟩ := sub_params i hI hs ht ha
      rw [edge_params] at hb
      obtain ⟨w,hw,he⟩ := hb
      apply Finset.mem_compl.mp hj
      rcases meeting hq (hsub hr) hw he.symm with rfl|⟨rfl,hjNext⟩|⟨rfl,rfl⟩
      · exact hi
      · exact hz hr _ hjNext
      · exact ho hr)
  refine ⟨U,hU,op,h₁,h₂,?_⟩
  rintro z hzu ⟨e,hem,hze⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hem
  let j' : Ix q := ⟨j,hj⟩
  change z ∈ segment ℚ (edge j').1 (edge j').2 at hze
  by_cases h : j' ∈ good
  · rw [edge_params j'] at hze
    exact ⟨j',h,hze⟩
  · exact False.elim (disjoint_left.mp (hh _ (Finset.mem_compl.mpr h)) hzu hze)

theorem interior_region {q : Loop} (hq : Simple q) (i : Ix q) {s t : ℚ}
    (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) :
    ∃ U : Set Point, Convex ℚ U ∧ IsOpen U ∧ posn i s ∈ U ∧ posn i t ∈ U ∧
      ∀ z ∈ U, z ∈ locus q → z ∈ axis (posn i s) (dir i) := by
  obtain ⟨U,hU,op,h₁,h₂,h⟩ := neighborhood hq i (Ioo 0 1) (convex_Ioo ..) Ioo_subset_Icc_self
    hs ht {i} (by simp) (by simp) (by simp)
  refine ⟨U,hU,op,h₁,h₂,fun z hz hzQ => ?_⟩
  obtain ⟨j,hj,w,_,rfl⟩ := h z hz hzQ
  have he := Finset.mem_singleton.mp hj
  subst j
  exact posn_axis i s w

theorem corner_frame {q : Loop} (hq : Simple q) (i : Ix q) :
    ∃ (L : Point →ₗ[ℚ] ℚ) (u v : Point), L u=0 ∧ L v=0 ∧
      area (dir i) u v = L (dir i) ∧ area (dir (next i)) u v = L (dir (next i)) ∧
      0 < L (dir i) ∧ 0 < L (dir (next i)) := by
  have hd : Disjoint (segment ℚ (0:Point) 0) (segment ℚ (dir i) (dir (next i))) := by
    rw [segment_same,disjoint_singleton_left,segment_eq_image]
    rintro ⟨s,hs,he⟩
    have ht : s < 1 := by
      refine lt_of_le_of_ne hs.2 ?_
      rintro rfl
      exact dir_ne hq _ (by simpa using he)
    let t := 1-(1-s)/2
    have heq : posn i t = posn (next i) (s/2) := by
      calc
        _ = posn i 1 - ((1-s)/2) • dir i := by simp only [t,posn_eq]; module
        _ = posn (next i) 0 + (s/2) • dir (next i) := by
          rw [posn_end i]
          ext k
          have hh := congrFun he k
          dsimp at hh ⊢
          linarith only [hh]
        _ = _ := by simp [posn_eq]
    apply next_ne hq i
    exact (posn_inj hq (by constructor <;> dsimp [t] <;> linarith [hs.1])
      (by constructor <;> linarith [hs.1]) heq).1
  obtain ⟨L,t,h₁,_,h₂,h₃⟩ := separate_segments hd
  rw [map_zero] at h₁
  obtain ⟨u,v,hu,hv,hh⟩ := frame_of_linear (L := L) (by rintro rfl; simp_all; linarith)
  exact ⟨L,u,v,hu,hv,hh _,hh _,h₁.trans h₂,h₁.trans h₃⟩

private theorem along {Q U V : Set Point} {x y d u v : Point} (L : Point →ₗ[ℚ] ℚ)
    (hU : Convex ℚ U) (op : IsOpen U) (hx : x ∈ U) (hy : y ∈ U) (hV : Convex ℚ V)
    (hxy : y ∈ axis x d) (hu : L u = 0) (hv : L v = 0) (hd : 0 < area d u v)
    (sites : ∀ p : Point, L p = 0 → x+p ∈ V ∧ y+p ∈ V)
    (onAxis : ∀ z ∈ U, z ∈ V → z ∈ Q → z ∈ axis x d) :
    ∀ᶠ r : ℚ in smallPos, localFace Q x u v (-u-v) r = localFace Q y u v (-u-v) r := by
  filter_upwards [small_pos,near_triple op hx u v (-u-v),near_triple op hy u v (-u-v)] with r hr H K
  have S (p : Point) (hp : L p = 0) := sites (r • p) (by simp [hp])
  have s₁ := S u hu; have s₂ := S v hv; have s₃ := S (-u-v) (by simp [hu,hv])
  have hpos := positive_scale (positive_frame hd) (0:Point) hr
  simp only [zero_add] at hpos
  have hh := axis_prism (W := U ∩ V) (hU.inter hV) (fun z hz => onAxis z hz.1 hz.2) hxy
    (r := 1) zero_lt_one hpos ⟨⟨H.1,s₁.1⟩,⟨H.2.1,s₂.1⟩,⟨H.2.2,s₃.1⟩⟩
    (by simpa only [one_smul] using (show (y+r • u ∈ U ∩ V ∧ y+r • v ∈ U ∩ V ∧
      y+r • (-u-v) ∈ U ∩ V) from ⟨⟨K.1,s₁.2⟩,⟨K.2.1,s₂.2⟩,⟨K.2.2,s₃.2⟩⟩))
  simpa only [localFace,one_smul] using hh

private theorem along_interior {q : Loop} (hq : Simple q) (i : Ix q) {s t : ℚ}
    (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) {g k : Classes (locus q)}
    (hg : LocalClass (locus q) (posn i s) (dir i) g)
    (hk : LocalClass (locus q) (posn i t) (dir i) k) : g = k := by
  obtain ⟨L,u,v,hu,hv,hl,_,hpos,_⟩ := corner_frame hq i
  obtain ⟨U,hU,op,h₁,h₂,h⟩ := interior_region hq i hs ht
  have H := along (V := univ) L hU op h₁ h₂ (convex_univ ..) (posn_axis i s t) hu hv
    (hl.trans_gt hpos) (by simp) (fun z hz _ => h z hz)
  have pp := positive_frame (hl.trans_gt hpos)
  obtain ⟨r,hr,hg',hk'⟩ := (H.and ((hg _ _ _ pp).and (hk _ _ _ pp))).exists
  exact hg'.symm.trans (hr.trans hk')

private theorem along_corner {q : Loop} (hq : Simple q) (i : Ix q) {g k : Classes (locus q)}
    (hg : LocalClass (locus q) (posn i (1/2)) (dir i) g)
    (hk : LocalClass (locus q) (posn (next i) (1/2)) (dir (next i)) k) : g = k := by
  obtain ⟨L,u,v,hu,hv,hl,hn,hpos,hnext⟩ := corner_frame hq i
  let j := next i
  let z := posn i 1
  have Z : posn j 0 = z := (posn_end i).symm
  have lin (k : Ix q) (s t : ℚ) :
      L (posn k t) = L (posn k s) + (t-s) * L (dir k) := by
    simp only [posn_eq,map_add,map_smul,smul_eq_mul]
    ring
  let good : Finset (Ix q) := {i,j}
  obtain ⟨U,hU,op,h₁,h₂,H⟩ := neighborhood hq i (Ioc 0 1) (convex_Ioc ..) Ioc_subset_Icc_self
    (s := 1/2) (t := 1) (by constructor <;> norm_num) (by simp) good (by simp [good])
    (by simp) (by simp [good,j])
  have H₁ := along (Q := locus q) (V := L ⁻¹' Iic (L z)) L hU op h₁ h₂
    ((convex_Iic _).linear_preimage L) (posn_axis i (1/2) 1) hu hv (hl.trans_gt hpos)
    (by
      intro p hp
      simp only [mem_preimage,mem_Iic,map_add,hp,add_zero]
      exact ⟨by dsimp [z]; rw [lin i (1/2) 1]; linarith,le_rfl⟩)
    (by
      intro a ha hle hQ
      obtain ⟨n,hm,t,ht,rfl⟩ := H a ha hQ
      rcases Finset.mem_insert.mp hm with rfl|hm
      · exact posn_axis _ _ _
      · obtain rfl := Finset.mem_singleton.mp hm
        change L (posn _ t) ≤ L z at hle
        rw [lin _ 0 t,Z,sub_zero] at hle
        have ht0 : t=0 := by
          by_contra hne
          have hh : 0 < L (dir j) := hnext
          linarith only [hle,mul_pos (lt_of_le_of_ne ht.1 (Ne.symm hne)) hh]
        rw [ht0,Z]
        exact posn_axis _ _ _)
  obtain ⟨V,hV,op',h₃,h₄,K⟩ := neighborhood hq j (Ico 0 1) (convex_Ico ..) Ico_subset_Icc_self
    (s := 0) (t := 1/2) (by simp) (by constructor <;> norm_num) good (by simp [good])
    (by intro _ m hm; exact Finset.mem_insert.mpr (Or.inl (next_injective hm))) (by simp)
  have H₂ := along (Q := locus q) (V := L ⁻¹' Ici (L z)) L hV op' h₃ h₄
    ((convex_Ici _).linear_preimage L) (posn_axis j 0 (1/2)) hu hv (hn.trans_gt hnext)
    (by
      intro p hp
      simp only [mem_preimage,mem_Ici,map_add,hp,add_zero]
      rw [lin j 0 (1/2),Z]
      exact ⟨le_rfl,by change 0 < L (dir j) at hnext; linarith⟩)
    (by
      intro a ha hle hQ
      obtain ⟨n,hm,t,ht,rfl⟩ := K a ha hQ
      rcases Finset.mem_insert.mp hm with he|hm
      · subst n
        change L z ≤ L (posn i t) at hle
        rw [lin i 1 t] at hle
        have ht1 : t=1 := by
          by_contra hn
          linarith only [hle,mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_ne ht.2 hn)) hpos]
        rw [ht1,posn_end i]
        exact posn_axis _ _ _
      · rw [Finset.mem_singleton.mp hm]
        exact posn_axis _ _ _)
  rw [posn_end i] at H₁
  obtain ⟨r,A,B,G,K'⟩ := (H₁.and (H₂.and ((hg _ _ _ (positive_frame (hl.trans_gt hpos))).and
    (hk _ _ _ (positive_frame (hn.trans_gt hnext)))))).exists
  exact G.symm.trans (A.trans (B.trans K'))

theorem polygon_localClass {q : Loop} (hq : Simple q) :
    ∃ g : Classes (locus q), ∀ (i : Ix q) (t : ℚ), t ∈ Ioo 0 1 →
      LocalClass (locus q) (posn i t) (dir i) g := by
  have ex (i : Ix q) (s : ℚ) (hs : s ∈ Ioo 0 1) :
      ∃ g, LocalClass (locus q) (posn i s) (dir i) g := by
    obtain ⟨U,hU,op,H,_,hh⟩ := interior_region hq i hs hs
    obtain ⟨_,u,v,_,_,he,_,hp,_⟩ := corner_frame hq i
    exact (AxisChart.mk U hU op H hh).exists_localClass (he.trans_gt hp)
  have half : (1/2 : ℚ) ∈ Ioo 0 1 := by constructor <;> norm_num
  choose g hg using fun i => ex i (1/2) half
  have allnext (i : Ix q) : g i = g (next i) := along_corner hq i (hg _) (hg _)
  have npos : 0 < (edges q).length := by have := hq.1; simp [edges]; omega
  let first : Ix q := ⟨0,npos⟩
  have eq (k : ℕ) (hk : k < (edges q).length) : g ⟨k,hk⟩ = g first := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hh : k < (edges q).length := by omega
      simpa [next,hk] using ((allnext ⟨k,hh⟩).symm.trans (ih hh))
  refine ⟨g first,fun i t ht => ?_⟩
  obtain ⟨G,hG⟩ := ex i t ht
  rwa [← eq i i.isLt,← along_interior hq i ht half hG (hg i)]

end
end Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
