import Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube.Pack

noncomputable section
namespace Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
open Set Metric Filter Topology Function Change

def Extends {X : Type*} [TopologicalSpace X] (a : Change X) (K W : Set X) :=
  ∃ (b : Change X) (L : Set X), IsCompact L ∧ L ⊆ W ∧ (∀ x, b.At x x) ∧
    (∀ n x, x ∉ L → b.f n x = x ∧ b.g n x = x) ∧ ∀ x ∈ K, b.Same a x

theorem carry_refl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    carry e refl = refl := by simp [carry,Change.refl]; rfl

theorem carry_cancel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (a : Change Y) : carry e (carry e.symm a) = a := by simp [carry]

theorem extends_of_chart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {a : Change Y} {K W : Set Y} (h : Extends (carry e.symm a) (e ⁻¹' K) (e ⁻¹' W)) :
    Extends a K W := by
  obtain ⟨b,L,hL,hw,hr,hf,he⟩ := h
  refine ⟨carry e b,e '' L,hL.image e.continuous,image_subset_iff.mpr hw,
    fun x => carry_at _ (hr _),?_,?_⟩
  · intro n x hx
    obtain ⟨f,g⟩ := hf n (e.symm x) (fun hh => hx ⟨_,hh,e.apply_symm_apply _⟩)
    simp [carry,f,g]
  · intro x hx
    simpa only [carry_cancel] using carry_same e (y := x) (he (e.symm x) (by simpa using hx))

def proj (S : Finset (Fin 3)) (x : E) : E := fun i => if i ∈ S then 0 else x i

theorem proj_mem (S) (x : E) : proj S x ∈ plane S := fun i hi => by simp [proj,hi]
theorem proj_plane {S} {x : E} (h : x ∈ plane S) : proj S x = x := by
  ext i; by_cases hi : i ∈ S
  · simp [proj,hi,h i hi]
  · simp [proj,hi]
theorem cont_proj (S) : Continuous (proj S) := continuous_pi fun i => by unfold proj; split_ifs <;> fun_prop
theorem closed_plane (S) : IsClosed (plane S) := by
  have eq : plane S = {x | proj S x = x} := Set.ext (fun x =>
    ⟨proj_plane,fun h => h ▸ proj_mem S x⟩)
  exact eq ▸ isClosed_eq (cont_proj S) continuous_id

def plate (S) (r : ℝ) := plane S ∩ closedBall (0:E) r
def rim (S) := plane S ∩ sphere (0:E) 1
def plateOpen (S) := plane S ∩ ball (0:E) 1

theorem compact_plate (S r) : IsCompact (plate S r) := (isCompact_closedBall _ _).inter_left (closed_plane S)

theorem far_iff {S} {x : E} {r : ℝ} (hr : 0 ≤ r) : far S r x ↔ r < ‖proj S x‖ := by
  rw [← not_le,pi_norm_le_iff_of_nonempty]
  simp only [Real.norm_eq_abs,not_forall,not_le]
  constructor
  · rintro ⟨i,hi,h⟩; exact ⟨i,by simpa [proj,hi] using h⟩
  · rintro ⟨i,hi⟩
    by_cases h : i ∈ S
    · simp [proj,h,not_lt.mpr hr] at hi
    · exact ⟨i,h,by simpa [proj,h] using hi⟩

def normalScale (S : Finset (Fin 3)) (t : ℝ) (ht : 0 < t) : E ≃ₜ E :=
  Homeomorph.piCongrRight fun i => if i ∈ S then Homeomorph.smulOfNeZero t ht.ne' else Homeomorph.refl ℝ

theorem scale_plane {S t ht} {x : E} (hx : x ∈ plane S) : normalScale S t ht x = x := by
  ext i; by_cases h : i ∈ S
  · simp [normalScale,h,hx i h]
  · simp [normalScale,h]

theorem scale_dist {S t ht} {x : E} (hx : x ∈ slab S) :
    dist (normalScale S t ht x) (proj S x) ≤ t*3 := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonempty]
  intro i
  by_cases hi : i ∈ S
  · simpa [normalScale,proj,hi,Real.norm_eq_abs,abs_mul,abs_of_pos ht] using mul_le_mul_of_nonneg_left (hx i hi) ht.le
  · simp [normalScale,proj,hi,ht.le]

private def cut (a : Change E) (S : Finset (Fin 3)) (r : ℝ) : Change E :=
  ⟨fun n x => if ‖proj S x‖ ≤ r then a.f n x else x,fun n x => if ‖proj S x‖ ≤ r then a.g n x else x⟩

private theorem cut_low (a : Change E) {S r x} (h : ‖proj S x‖ < r) : Same (cut a S r) a x := by
  have he : ∀ᶠ p in near x, ‖proj S p.2‖ < r :=
    tendsto_snd.eventually ((cont_proj S).norm.continuousAt.eventually_lt continuousAt_const h)
  exact ⟨he.mono fun _ hh => ite_eq_left hh.le,he.mono fun _ hh => ite_eq_left hh.le⟩

private theorem cut_high (a : Change E) {S r x} (h : r < ‖proj S x‖) : Same (cut a S r) refl x := by
  have he : ∀ᶠ p in near x, r < ‖proj S p.2‖ :=
    tendsto_snd.eventually (continuousAt_const.eventually_lt (cont_proj S).norm.continuousAt h)
  exact ⟨he.mono fun _ hh => ite_eq_right hh.not_ge,he.mono fun _ hh => ite_eq_right hh.not_ge⟩

private theorem cut_fixed {a : Change E} (S r) {x : E} (h : Same a refl x) : Same (cut a S r) refl x := by
  constructor
  · filter_upwards [h.1] with p he; change (if _ then _ else _) = p.2; simp [he,Change.refl]
  · filter_upwards [h.2] with p he; change (if _ then _ else _) = p.2; simp [he,Change.refl]

/-- Correct a coordinate cell relative to its boundary. In directions tangent to the
cell the support stays strictly inside its sides. Its normal thickness can be made
as small as the open set around the relative interior requires. -/
theorem extend_plate {a : Change E} {S : Finset (Fin 3)} {O W : Set E}
    (ho : IsOpen O) (hw : IsOpen W) (hco : plate S 1 ⊆ O) (hiw : plateOpen S ⊆ W)
    (ha : ∀ x ∈ O, a.At x x) (hfixed : ∀ x ∈ rim S, Same a refl x) :
    Extends a (plate S 1) W := by
  let F := {x | Same a refl x}
  have hF : IsOpen F := isOpen_same _ _
  let B := insert 0 (plate S 1 \ F)
  have hc : IsCompact B := ((compact_plate S 1).diff hF).insert _
  obtain ⟨p,hp,H⟩ := hc.exists_isMaxOn (insert_nonempty _ _) continuous_norm.continuousOn
  have psmall : ‖p‖ < 1 := by
    rcases hp with h|⟨hp,hn⟩
    · simp [h]
    · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hp.2) fun eq => hn (hfixed p ⟨hp.1,mem_sphere_zero_iff_norm.mpr eq⟩)
  let r := (‖p‖+1)/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hpr : ‖p‖ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have inactive {x : E} (hx : x ∈ plate S 1) (hsize : r ≤ ‖x‖) : Same a refl x := by
    by_contra h
    exact (hpr.trans_le hsize).not_ge (H (show x ∈ B from Or.inr ⟨hx,h⟩))
  have smallplate : plate S r ⊆ plateOpen S := fun _ h => ⟨h.1,closedBall_subset_ball hr1 h.2⟩
  let A := plane S ∩ sphere (0:E) r
  have hA : IsCompact A := (isCompact_sphere _ _).inter_left (closed_plane S)
  have subA : A ⊆ F := fun x ⟨h,hx⟩ =>
    inactive ⟨h,mem_closedBall_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hx).le.trans hr1.le)⟩
      (mem_sphere_zero_iff_norm.mp hx).ge
  obtain ⟨d₁,hd₁,h₁⟩ := (compact_plate S 1).exists_cthickening_subset_open ho hco
  obtain ⟨d₂,hd₂,h₂⟩ := (compact_plate S r).exists_cthickening_subset_open hw (smallplate.trans hiw)
  obtain ⟨d₃,hd₃,h₃⟩ := hA.exists_cthickening_subset_open hF subA
  let t := min d₁ (min d₂ d₃) / 3
  have ht : 0 < t := by dsimp [t]; positivity
  let e := normalScale S t ht
  let u := carry e.symm a
  have distB {x : E} (hs : x ∈ slab S) : dist (e x) (proj S x) ≤ min d₁ (min d₂ d₃) := by
    simpa [t] using scale_dist (t := t) (ht := ht) hs
  have reg {x : E} (hs : x ∈ slab S) (hl : ‖proj S x‖ ≤ r) : u.At x x := by
    apply carry_at e.symm
    apply ha _ (h₁ _)
    exact closedBall_subset_cthickening (show proj S x ∈ plate S 1 from ⟨proj_mem _ _,mem_closedBall_zero_iff.mpr (hl.trans hr1.le)⟩) _
      ((distB hs).trans (min_le_left ..))
  have fix {x : E} (hh : e x ∈ F) : Same u refl x := by simpa only [carry_refl] using carry_same e.symm (y := x) hh
  have oncut {x : E} (hs : x ∈ slab S) (he : ‖proj S x‖ = r) : Same u refl x :=
    fix (h₃ (closedBall_subset_cthickening (show proj S x ∈ A from
      ⟨proj_mem _ _,mem_sphere_zero_iff_norm.mpr he⟩) _
        ((distB hs).trans ((min_le_right ..).trans (min_le_right ..)))))
  let d := cut u S r
  have dh (x : E) (hx : x ∈ slab S) : d.At x x := by
    rcases lt_trichotomy (‖proj S x‖) r with h|h|h
    · exact (reg hx h.le).congr (cut_low _ h)
    · exact (refl_at x).congr (cut_fixed _ _ (oncut hx h))
    · exact (refl_at x).congr (cut_high _ h)
  have df (n) (x : E) (hx : far S r x) : d.f n x = x ∧ d.g n x = x := by
    have h := ((far_iff hr.le).mp hx).not_ge
    simp [d,cut,h]
  obtain ⟨b,br,bp,ba,bf⟩ := normal_model S d r dh df
  let v := packed b
  let K := closedBall (0:E) 2 ∩ (proj S ⁻¹' closedBall 0 r)
  have hcK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_closedBall.preimage (cont_proj S))
  have vfix (n) (x : E) (hx : x ∉ K) : v.f n x = x ∧ v.g n x = x := by
    apply packed_fixed bf
    by_cases h : 2 ≤ ‖x‖
    · exact Or.inl h
    · exact Or.inr ((far_iff hr.le).mpr (lt_of_not_ge (fun hh =>
        hx ⟨mem_closedBall_zero_iff.mpr (le_of_not_ge h),mem_closedBall_zero_iff.mpr hh⟩)))
  apply extends_of_chart e
  refine ⟨v,K,hcK,?_,fun x => packed_at (fun ε he => eventually_good br bp bf he) x,vfix,?_⟩
  · intro x ⟨hx,hy⟩
    have sx : x ∈ slab S := fun i _ => (norm_le_pi_norm x i).trans
      ((mem_closedBall_zero_iff.mp hx).trans (by norm_num))
    exact h₂ (closedBall_subset_cthickening (show proj S x ∈ plate S r from ⟨proj_mem _ _,hy⟩) _
      ((distB sx).trans ((min_le_right ..).trans (min_le_left ..))))
  · intro x hx
    have xe : e x = x := by
      have h := scale_plane (S := S) (t := t) (ht := ht) (x := e x) hx.1
      exact e.injective h
    change e x ∈ plate S 1 at hx
    rw [xe] at hx
    have projx := proj_plane hx.1
    by_cases hxraw : ‖x‖ < r
    · exact (packed_core (hxraw.trans hr1) (br x)).trans ((ba _ hx.1).trans
        (cut_low _ (by rwa [projx])))
    · have hu : Same u refl x := fix (by rw [xe]; exact inactive hx (le_of_not_gt hxraw))
      by_cases h₁ : ‖x‖ < 1
      · exact ((packed_core h₁ (br x)).trans ((ba _ hx.1).trans (cut_fixed _ _ hu))).trans hu.symm
      · have hout : x ∉ K := fun hk => hr1.not_ge ((le_of_not_gt h₁).trans
          (projx ▸ mem_closedBall_zero_iff.mp hk.2))
        have H : ∀ᶠ p in near x, p.2 ∉ K := tendsto_snd.eventually (hcK.isClosed.isOpen_compl.mem_nhds hout)
        exact (show Same v refl x from ⟨H.mono fun p hp => (vfix _ _ hp).1,
          H.mono fun p hp => (vfix _ _ hp).2⟩).trans hu.symm

end Submission.Obl.Piccirillo__extendSmallEmbeddingOnEdgeTube
