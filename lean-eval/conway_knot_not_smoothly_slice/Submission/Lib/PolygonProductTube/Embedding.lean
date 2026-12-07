import Submission.Lib.PolygonProductTube.Frames

/-! Assembly of the edge prisms around a simple polygon. -/

namespace Submission.Lib.PolygonProductTube

open LeanEval.KnotTheory Set Function Filter
open Submission.Lib.PolygonMotion
open scoped Topology
noncomputable section

structure Frame (P : PLKnot) where
  d : R3
  w : ℤ → R3
  height : d 2 = 1
  periodic : Periodic w (P.vertices.length : ℤ)
  left : ∀ i, 0 < crossForm d (edgeVelocity P (i-1)) (w i)
  right : ∀ i, 0 < crossForm d (edgeVelocity P i) (w i)

theorem frame_nonempty (P : PLKnot) (hP : P.IsSimple) : Nonempty (Frame P) := by
  obtain ⟨d,w,hd,hw,h⟩ := exists_polygon_frames P hP
  exact ⟨⟨d,w,hd,hw,fun i => (h i).1,fun i => (h i).2⟩⟩

abbrev Fiber := Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1

variable {P : PLKnot} (F : Frame P)

def cell (i : ℤ) (ε t : ℝ) (a : Fiber) : R3 :=
  point (vertex P i) (edgeVelocity P i) (F.w i) (F.w (i+1)) F.d |ε| t
    (ε*(a.1:ℝ)) (ε*(a.2:ℝ))

theorem transverse_bound (ε : ℝ) (a : Icc (-1 : ℝ) 1) : |ε*(a:ℝ)| ≤ |ε| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr a.2)

theorem cell_join (i : ℤ) (ε : ℝ) (a : Fiber) : cell F i ε 1 a = cell F (i+1) ε 0 a := by
  simp only [cell,point_end _ _ _ _ _ _ _ _ (transverse_bound ε a.1),point_start,edgeVelocity]
  abel

theorem cell_zero (i : ℤ) (t : ℝ) (a : Fiber) : cell F i 0 t a = vertex P i + t • edgeVelocity P i := by
  simp [cell,point,bend]

def sweep (ε s : ℝ) (a : Fiber) : R3 := cell F ⌊s⌋ ε (Int.fract s) a

theorem sweep_cell (i : ℤ) {s : ℝ} (hs : s ∈ Icc (i:ℝ) (i+1)) (ε : ℝ) (a : Fiber) :
    sweep F ε s a = cell F i ε (s-i) a := by
  rcases hs.2.lt_or_eq with h | he
  · simp [sweep,Int.fract, Int.floor_eq_iff.mpr ⟨hs.1,h⟩]
  · subst s
    have he : (i:ℝ)+1 = (i+1:ℤ) := by norm_cast
    rw [sweep, show ⌊(i:ℝ)+1⌋ = i+1 by rw [he,Int.floor_intCast],
      show Int.fract ((i:ℝ)+1) = 0 by rw [he,Int.fract_intCast],
      show (i:ℝ)+1-i = 1 by ring,cell_join]

theorem sweep_periodic (ε : ℝ) (a : Fiber) : Periodic (fun s => sweep F ε s a) (P.vertices.length : ℝ) := by
  intro s
  simp only [sweep,Int.floor_add_natCast,Int.fract_add_natCast,cell,edge_periodic P _,
    add_right_comm ⌊s⌋ (P.vertices.length : ℤ) 1,F.periodic _,vertex,Int.add_emod_right]

theorem continuous_sweep : Continuous (fun z : ℝ × ℝ × Fiber => sweep F z.1 z.2.1 z.2.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨ε,s,a⟩
  obtain ⟨i,hi⟩ := exists_corner s
  let side (j : ℤ) (z : ℝ × ℝ × Fiber) := cell F j z.1 (z.2.1-j) z.2.2
  have hc (j : ℤ) : Continuous (side j) := by
    unfold side cell point bend
    fun_prop
  have hjoin (z : ℝ × ℝ × Fiber) (hz : z.2.1 = i) : side (i-1) z = side i z := by
    simp [side,hz,cell_join]
  have hnear := (hc (i-1)).if_le (hc i) (continuous_fst.comp continuous_snd)
    (continuous_const (y := (i:ℝ))) hjoin
  have hdom : ∀ᶠ z : ℝ × ℝ × Fiber in 𝓝 (ε,s,a), z.2.1 ∈ Ioo ((i:ℝ)-1) (i+1) :=
    (continuous_fst.comp continuous_snd).continuousAt (Ioo_mem_nhds hi.1 hi.2)
  apply hnear.continuousAt.congr_of_eventuallyEq
  filter_upwards [hdom] with z hz
  split_ifs with h
  all_goals dsimp only [comp_apply] at h
  · apply sweep_cell
    push_cast
    constructor <;> linarith [hz.1]
  · exact sweep_cell F i ⟨le_of_not_ge h,hz.2.le⟩ _ _

theorem sweep_zero (s : ℝ) (a : Fiber) : sweep F 0 s a = plCurve P.vertices s := by
  rw [sweep,cell_zero,pl_floor]

theorem sweep_core (ε s : ℝ) : sweep F ε s (⟨0,by norm_num⟩,⟨0,by norm_num⟩) = plCurve P.vertices s := by
  rw [sweep,cell,pl_floor]
  simp only [mul_zero]
  apply point_core
  positivity [Int.fract_nonneg s]

/-- The plane of the transverse disk at one vertex, oriented in the direction
of travel. -/
def sideForm (i : ℤ) : R3 →ₗ[ℝ] ℝ := -(crossForm F.d (F.w i))

theorem side_eval (i : ℤ) (e : R3) : sideForm F i e = crossForm F.d e (F.w i) := by
  rw [cross_swap F.d e (F.w i)]
  rfl

private theorem side_width (i : ℤ) : sideForm F i (F.w i) = 0 := by rw [side_eval,cross_self]
private theorem side_vertical (i : ℤ) : sideForm F i F.d = 0 := by
  simp [sideForm,cross_direction F.height]

def transverseForm (i : ℤ) : R3 →ₗ[ℝ] ℝ :=
  (crossForm F.d (edgeVelocity P i) (F.w i))⁻¹ • crossForm F.d (edgeVelocity P i)

def alongForm (i : ℤ) : R3 →ₗ[ℝ] ℝ :=
  (sideForm F i (edgeVelocity P i))⁻¹ • sideForm F i

/-- Three strict scalar inequalities control all possible contacts of a cell
with itself or its neighboring cells. -/
def Small (i : ℤ) (ε : ℝ) : Prop :=
  |alongForm F i (F.w (i+1))| * |ε| < 1 ∧
  |sideForm F i (F.w (i+1))| * |ε| < sideForm F i (edgeVelocity P i) ∧
  |sideForm F (i+1) (F.w i)| * |ε| < sideForm F (i+1) (edgeVelocity P i)

theorem small_periodic (ε : ℝ) : Periodic (fun i => Small F i ε) (P.vertices.length : ℤ) := by
  intro i
  simp only [Small,alongForm,sideForm,add_right_comm i (P.vertices.length : ℤ) 1,
    F.periodic _,edge_periodic P _]

theorem eventually_small : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, Small F i ε := by
  have he (i : ℤ) : ∀ᶠ ε : ℝ in 𝓝 0, Small F i ε := by
    have hR : 0 < sideForm F i (edgeVelocity P i) := (side_eval F i _).symm ▸ F.right i
    have hL : 0 < sideForm F (i+1) (edgeVelocity P i) := by
      rw [side_eval]
      simpa using F.left (i+1)
    have h (b c : ℝ) (hc : 0 < c) : ∀ᶠ ε : ℝ in 𝓝 0, b * |ε| < c :=
      (continuous_const.mul continuous_id.abs).continuousAt
        (Iio_mem_nhds (by simpa using hc))
    exact (h _ 1 zero_lt_one).and ((h _ _ hR).and (h _ _ hL))
  have hall := eventually_all.mpr (fun i : Fin P.vertices.length => he i.val)
  filter_upwards [hall] with ε hε i
  exact (periodic_index (small_periodic F ε) i) ▸ hε (index P i)

theorem cell_inj {i : ℤ} {ε t s : ℝ} (hε : 0 < ε) (hsmall : Small F i ε)
    (ht : 0 ≤ t) (hs : 0 ≤ s) {a b : Fiber} (heq : cell F i ε t a = cell F i ε s b) :
    t = s ∧ a = b := by
  have hR := F.right i
  have hL : 0 < crossForm F.d (edgeVelocity P i) (F.w (i+1)) := by simpa using F.left (i+1)
  have hd : F.d ≠ 0 := by intro h; simpa [h] using F.height
  obtain ⟨ht,hu,hv⟩ := point_injective (transverseForm F i) (alongForm F i)
    (by simp [transverseForm,cross_self]) (by simp [transverseForm,cross_direction F.height])
    (by simp [transverseForm,inv_mul_cancel₀ hR.ne'])
    (show 0 < (crossForm F.d (edgeVelocity P i) (F.w i))⁻¹ *
      crossForm F.d (edgeVelocity P i) (F.w (i+1)) from mul_pos (inv_pos.mpr hR) hL)
    (by simp [alongForm,side_eval,inv_mul_cancel₀ hR.ne'])
    (by simp [alongForm,side_vertical]) (by simp [alongForm,side_width]) hd
    (abs_nonneg ε) hsmall.1 ht hs heq
  exact ⟨ht,Prod.ext (Subtype.ext (mul_left_cancel₀ hε.ne' hu))
    (Subtype.ext (mul_left_cancel₀ hε.ne' hv))⟩

theorem cell_adjacent {i : ℤ} {ε t s : ℝ} (hε : 0 < ε) (hl : Small F i ε)
    (hr : Small F (i+1) ε) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    {a b : Fiber} (he : cell F i ε t a = cell F (i+1) ε s b) :
    t = 1 ∧ s = 0 ∧ a = b := by
  let A := sideForm F (i+1)
  have hside {s : ℝ} (hs : 0 ≤ s) (b : Fiber) :
      0 ≤ A (cell F (i+1) ε s b - vertex P (i+1)) := by
    rcases hs.eq_or_lt with rfl | h
    · simp [cell,point_start,A,map_sub,map_add,map_smul,side_width,side_vertical]
    · exact (start_side A (side_width F _) (side_vertical F _) (abs_nonneg ε)
        h hr.2.1 _ _).le
  have ht1 : t = 1 := by
    apply ht.2.eq_of_not_lt
    intro h
    have hneg := end_side (p := vertex P i) A (side_width F _) (side_vertical F _) (abs_nonneg ε)
      ⟨ht.1,h⟩ (transverse_bound ε a.1) hl.2.2 (ε*(a.2:ℝ))
    change A (cell F i ε t a - (vertex P i + edgeVelocity P i)) < 0 at hneg
    rw [show vertex P i + edgeVelocity P i = vertex P (i+1) by simp [edgeVelocity],he] at hneg
    exact (not_lt.mpr (hside hs.1 _)) hneg
  subst t
  rw [cell_join] at he
  obtain ⟨h₀,hab⟩ := cell_inj F hε hr le_rfl hs.1 he
  exact ⟨rfl,h₀.symm,hab⟩


private theorem sweep_same {i : ℤ} {ε s t : ℝ} (hε : 0 < ε) (hm : Small F i ε)
    (hs : s ∈ Icc (i:ℝ) (i+1)) (ht : t ∈ Icc (i:ℝ) (i+1)) {a b : Fiber}
    (h : sweep F ε s a = sweep F ε t b) : s = t ∧ a = b := by
  rw [sweep_cell F i hs,sweep_cell F i ht] at h
  obtain ⟨he,hab⟩ := cell_inj F hε hm (sub_nonneg.mpr hs.1) (sub_nonneg.mpr ht.1) h
  exact ⟨by linarith,hab⟩

private theorem sweep_across {i : ℤ} {ε s t : ℝ} (hε : 0 < ε) (hm : ∀ j, Small F j ε)
    (hs : s ∈ Icc ((i:ℝ)-1) i) (ht : t ∈ Icc (i:ℝ) (i+1)) {a b : Fiber}
    (h : sweep F ε s a = sweep F ε t b) : s = t ∧ a = b := by
  have hs' : s ∈ Icc ((i-1:ℤ):ℝ) (((i-1:ℤ):ℝ)+1) := by
    push_cast
    simpa using hs
  rw [sweep_cell F (i-1) hs',sweep_cell F i ht] at h
  have hadd : i-1+1 = i := by omega
  have h₁ : s-((i-1:ℤ):ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [hs'.1,hs'.2]
  have h₂ : t-i ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  have hstep : cell F (i-1) ε (s-((i-1:ℤ):ℝ)) a = cell F ((i-1)+1) ε (t-i) b := by
    simpa only [hadd] using h
  obtain ⟨hx,hy,hab⟩ := cell_adjacent F hε (hm (i-1)) (hm _) h₁ h₂ hstep
  push_cast at hx
  exact ⟨by linarith,hab⟩

theorem sweep_corner_inj {i : ℤ} {ε s t : ℝ} (hε : 0 < ε) (hm : ∀ j, Small F j ε)
    (hs : s ∈ Icc ((i:ℝ)-1) (i+1)) (ht : t ∈ Icc ((i:ℝ)-1) (i+1)) {a b : Fiber}
    (h : sweep F ε s a = sweep F ε t b) : s = t ∧ a = b := by
  by_cases hsL : s ≤ i <;> by_cases htL : t ≤ i
  · apply sweep_same F (i := i-1) hε (hm _) _ _ h
    · push_cast; constructor <;> linarith [hs.1]
    · push_cast; constructor <;> linarith [ht.1]
  · exact sweep_across F hε hm ⟨hs.1,hsL⟩ ⟨le_of_not_ge htL,ht.2⟩ h
  · have he := sweep_across F hε hm ⟨ht.1,htL⟩ ⟨le_of_not_ge hsL,hs.2⟩ h.symm
    exact ⟨he.1.symm,he.2.symm⟩
  · exact sweep_same F hε (hm _) ⟨le_of_not_ge hsL,hs.2⟩ ⟨le_of_not_ge htL,ht.2⟩ h

/-- For all sufficiently small positive widths the unwrapped coordinates are
injective on parameters separated by at most half a period. -/
theorem exists_injective_radius (hP : P.IsSimple) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ x ∈ Icc (0:ℝ) P.vertices.length,
      ∀ y : ℝ, |y-x| ≤ P.vertices.length/2 → ∀ a b : Fiber,
      sweep F ε x a = sweep F ε y b → x = y ∧ a = b := by
  let n : ℝ := P.vertices.length
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (by have := P.three_le; omega : 0 < P.vertices.length)
  by_contra! hbad
  have hchoose (k : ℕ) := hbad ((k:ℝ)+1)⁻¹ (by positivity)
  choose ε hε x hx y hdiff a b he hne using hchoose
  have hzero : Tendsto ε atTop (𝓝 0) := by
    apply squeeze_zero (fun i => (hε i).1.le) (fun i => (hε i).2.le)
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let S := Icc (0:ℝ) n ×ˢ Icc (-(n/2)) (n+n/2) ×ˢ (univ : Set Fiber) ×ˢ (univ : Set Fiber)
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_univ.prod isCompact_univ))
  obtain ⟨⟨s,t,a₀,b₀⟩,_,φ,hφ,hl⟩ := hc.tendsto_subseq (x := fun i => (x i,y i,a i,b i)) (by
    intro i
    have h := abs_le.mp (hdiff i)
    refine ⟨hx i,?_,mem_univ _,mem_univ _⟩
    dsimp [n]
    constructor <;> linarith [h.1,h.2,(hx i).1,(hx i).2])
  have hε' := hzero.comp hφ.tendsto_atTop
  have hs : Tendsto (x ∘ φ) atTop (𝓝 s) := hl.fst_nhds
  have ht : Tendsto (y ∘ φ) atTop (𝓝 t) := hl.snd_nhds.fst_nhds
  have ha : Tendsto (a ∘ φ) atTop (𝓝 a₀) := hl.snd_nhds.snd_nhds.fst_nhds
  have hb : Tendsto (b ∘ φ) atTop (𝓝 b₀) := hl.snd_nhds.snd_nhds.snd_nhds
  have h₁ := (continuous_sweep F).continuousAt.tendsto.comp (hε'.prodMk_nhds (hs.prodMk_nhds ha))
  have h₂ := (continuous_sweep F).continuousAt.tendsto.comp (hε'.prodMk_nhds (ht.prodMk_nhds hb))
  have heq : sweep F 0 s a₀ = sweep F 0 t b₀ := tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    (.of_forall fun i => he (φ i))
  rw [sweep_zero,sweep_zero] at heq
  have hdiff' : |t-s| ≤ n/2 := le_of_tendsto (ht.sub hs).abs (.of_forall fun i => hdiff (φ i))
  have hspan : max s t - min s t < n := by rw [max_sub_min_eq_abs]; linarith [abs_sub_comm s t]
  have hst : s = t := (injOn_shift hn (pl_periodic P) (fun _ hu _ hv => hP _ _ hu hv) (min s t))
    ⟨min_le_left ..,by linarith [le_max_left s t]⟩ ⟨min_le_right ..,by linarith [le_max_right s t]⟩ heq
  subst t
  obtain ⟨j,hj⟩ := exists_corner s
  have hloc := Ioo_mem_nhds hj.1 hj.2
  obtain ⟨i,hi₁,hi₂,hi₃⟩ := ((hs.eventually hloc).and
    ((ht.eventually hloc).and (hε'.eventually (eventually_small F)))).exists
  have hh := sweep_corner_inj F (hε (φ i)).1 hi₃
    (Ioo_subset_Icc_self hi₁) (Ioo_subset_Icc_self hi₂) (he (φ i))
  exact hne (φ i) hh.1 hh.2

def solidMap (ε : ℝ) (z : AddCircle (P.vertices.length : ℝ) × Fiber) : R3 :=
  (sweep_periodic F ε z.2).lift z.1

theorem solidMap_coe (ε s : ℝ) (a : Fiber) :
    solidMap F ε ((s : AddCircle (P.vertices.length : ℝ)),a) = sweep F ε s a := rfl

theorem continuous_solidMap : Continuous (fun z : ℝ × AddCircle (P.vertices.length : ℝ) × Fiber =>
    solidMap F z.1 z.2) := by
  have hq : IsOpenQuotientMap ((↑) : ℝ → AddCircle (P.vertices.length : ℝ)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.id.prodMap (hq.prodMap IsOpenQuotientMap.id)).continuous_comp_iff.mp
    (continuous_sweep F)

private theorem injective_of_half_period {A B : Type*} {n : ℝ} (hn : 0 < n)
    (G : AddCircle n × A → B)
    (h : ∀ x ∈ Icc 0 n, ∀ y : ℝ, |y-x| ≤ n/2 → ∀ a b : A,
      G ((x : AddCircle n),a) = G ((y : AddCircle n),b) → x = y ∧ a = b) :
    Injective G := by
  let : Fact (0 < n) := ⟨hn⟩
  rintro ⟨x,a⟩ ⟨y,b⟩ he
  let u := AddCircle.equivIco n 0 x
  let v := AddCircle.equivIco n ((u:ℝ)-n/2) y
  have hu : ((u:ℝ) : AddCircle n) = x := AddCircle.coe_equivIco (a := 0)
  have hv : ((v:ℝ) : AddCircle n) = y := AddCircle.coe_equivIco (a := (u:ℝ)-n/2)
  have hdiff : |(v:ℝ)-u| ≤ n/2 := by
    have hlo : (u:ℝ)-n/2 ≤ (v:ℝ) := v.2.1
    have hhi : (v:ℝ) < (u:ℝ)-n/2+n := v.2.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he' : G (((u:ℝ) : AddCircle n),a) = G (((v:ℝ) : AddCircle n),b) := by rw [hu,hv,he]
  have heq := h u ⟨u.2.1,u.2.2.le.trans_eq (zero_add n)⟩ v hdiff a b he'
  exact Prod.ext (hu.symm.trans ((congrArg ((↑) : ℝ → AddCircle n) heq.1).trans hv)) heq.2

/-- The solid torus is embedded around the whole polygon, with the prescribed
parametrization on the core. The width can be taken arbitrarily small. -/
theorem exists_embedded_tube (hP : P.IsSimple) : ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
    Topology.IsEmbedding (solidMap F ε) := by
  have hn : (0:ℝ) < P.vertices.length := by exact_mod_cast (by have := P.three_le; omega : 0 < P.vertices.length)
  let : Fact ((0:ℝ) < P.vertices.length) := ⟨hn⟩
  obtain ⟨δ,hδ,h⟩ := exists_injective_radius F hP
  refine ⟨δ,hδ,fun ε hε => ?_⟩
  have hc : Continuous (solidMap F ε) :=
    (continuous_solidMap F).comp (f := fun z : AddCircle (P.vertices.length:ℝ) × Fiber => (ε,z))
      (continuous_const.prodMk continuous_id)
  have hinj : Injective (solidMap F ε) := by
    apply injective_of_half_period hn
    simpa only [solidMap_coe] using h ε hε
  exact (hc.isClosedEmbedding hinj).isEmbedding

end
end Submission.Lib.PolygonProductTube
