import Submission.Obl.br3_averaged_raw_chart_normalization.Transport
import Submission.Obl.br3_averaged_raw_chart_normalization.Scales
import Submission.Lib.BR3ABCTools.WeightedOverlap

set_option autoImplicit false

namespace Submission.Obl.br3_averaged_raw_chart_normalization

open Finset
open scoped Classical

/-- Normalize the actual chart populations, transporting the joint richness and
charging the two actual retained probability masses. -/
theorem normalize_at_scale {a b g h θ t : ℝ} (A : RawData a b g θ t)
    (ht : 0 < t) (ht1 : t < 1) (hθ : 0 < θ)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (budget : ScaleBounds a h θ t) :
    br3_rw_local_strip_abc_exclusion.LocalModel a b g h (t/16) := by
  classical
  let r := t/16
  let L := r^(-a+h)
  have hr : 0 < r := by dsimp [r]; positivity
  have hL : 0 < L := Real.rpow_pos_of_pos hr _
  have hμ : ∀ y ∈ A.Y, 0 ≤ A.μ y := fun y hy => (A.hY y hy).1
  have hω : ∀ k ∈ A.K, 0 ≤ A.ω k := fun k hk => (A.hK k hk).1
  let G : ℕ → Plane → Prop := fun k => rich t A.u (t^(-a+θ)) A.P (A.Q k)
  obtain ⟨σ, K₀, hσ, hK₀, hside, hhalf⟩ := choose_sign A.K A.u A.v
    (fun k => A.ω k * ∑ y ∈ A.Y.filter (G k), A.μ y)
  have hraw : t^θ/2 ≤ ∑ k ∈ K₀, A.ω k * ∑ y ∈ A.Y.filter (G k), A.μ y :=
    (div_le_div_of_nonneg_right A.havg (by norm_num)).trans hhalf
  let P₀ := nearCells t A.Y A.P
  let P₁ := P₀.image (chart σ)
  let Q₁ : ℕ → Finset Plane := fun k => (A.Q k).image (chart σ)
  let u₁ := direction σ A.u
  let v₁ : ℕ → ℝ := fun k => direction σ (A.v k)
  let H : ℕ → Plane → Prop := fun k x => rich r u₁ L P₁ (Q₁ k) (chart σ x)
  have hP₀ : P₀ ⊆ A.P := filter_subset _ _
  have hYP₀ : A.Y ⊆ P₀ := by
    intro y hy
    exact mem_filter.mpr ⟨A.hYP hy, mem_image_of_mem _ hy⟩
  obtain ⟨T, hTP₀, hTinj, hTcover, htransfer⟩ := transport_cells A.Y P₀ K₀
    (cell t) (fun x => cell r (chart σ x)) A.μ A.ω G H 512 hYP₀ hμ
    (fun k hk => hω k (hK₀ hk)) (by norm_num)
    (fun c => chart_cell_count hσ ht P₀ c)
    (by
      intro k hk y hy hGy
      exact rich_cell_refines hσ ht hL A.Y A.P (A.Q k) hy (budget.rich.trans hGy))
    (by
      intro k x y hxy
      exact rich_congr_cell r u₁ L P₁ (Q₁ k) hxy)
  let ν := br3_weighted_graph_separation.cellWeight A.Y (cell t) A.μ
  have hν (x : Plane) : 0 ≤ ν x :=
    br3_weighted_graph_separation.cellWeight_nonneg A.Y (cell t) A.μ hμ x
  have hνsum : (∑ x ∈ T, ν x) = 1 := by
    rw [br3_weighted_graph_separation.sum_cellWeight A.Y T (cell t) A.μ hTinj]
    · exact A.hμsum
    · rw [hTcover]
      exact image_subset_image hYP₀
  have hω₀sum : (∑ k ∈ K₀, A.ω k) ≤ 1 := by
    rw [← A.hωsum]
    exact sum_le_sum_of_subset_of_nonneg hK₀ (fun k hk _ => hω k hk)
  have hjoint : t^θ/1024 ≤ ∑ k ∈ K₀, A.ω k * ∑ x ∈ T.filter (H k), ν x := by
    dsimp [ν] at *
    linarith
  have hcount : ((T.image (fun x => coarse r u₁ (chart σ x))).card : ℝ) ≤ 64 := by
    apply le_trans _ (near_chart_coarse_card hσ ht A.hu A.Y A.P
      (fun y hy => (A.hY y hy).2))
    exact_mod_cast card_le_card (image_subset_image hTP₀)
  have hq₀ : 0 < t^θ/1024 := by positivity
  obtain ⟨i, hi, hclass, hmass⟩ := select_joint_class T K₀ ν A.ω
    (fun x => coarse r u₁ (chart σ x)) H (fun x _ => hν x) hνsum
    (fun k hk => hω k (hK₀ hk)) hω₀sum hq₀ (by norm_num) hcount hjoint
  let S := T.filter (fun x => coarse r u₁ (chart σ x) = i)
  let m := ∑ x ∈ S, ν x
  let q := t^θ/65536
  have hq : 0 < q := by dsimp [q]; positivity
  have hquot : (t^θ/1024)/64 = q := by dsimp [q]; ring
  rw [hquot] at hmass hclass
  have hqm : q ≤ m := hmass
  have hm : 0 < m := hq.trans_le hqm
  have hm1 : m ≤ 1 := by
    rw [← hνsum]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hν x)
  have hclass' : q ≤ ∑ k ∈ K₀, A.ω k * ∑ x ∈ S.filter (H k), ν x := by
    exact hclass
  let Y₁ := S.image (chart σ)
  let μ₁ : Plane → ℝ := fun y => ν (chartInv σ y) / m
  let f : ℕ → ℝ := fun k => (∑ x ∈ S.filter (H k), ν x) / m
  have hf0 (k : ℕ) : 0 ≤ f k := div_nonneg (sum_nonneg fun x hx => hν x) hm.le
  have hf1 (k : ℕ) : f k ≤ 1 := by
    apply (div_le_one hm).mpr
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hν x)
  have hfavg : q ≤ ∑ k ∈ K₀, A.ω k * f k := by
    change q ≤ ∑ k ∈ K₀, A.ω k * ((∑ x ∈ S.filter (H k), ν x)/m)
    simp_rw [← mul_div_assoc]
    rw [← sum_div]
    apply (le_div_iff₀ hm).mpr
    exact (mul_le_of_le_one_right hq.le hm1).trans hclass'
  let f₀ : ℕ → ℝ := fun k => if k ∈ K₀ then f k else 0
  have hfilter : A.K.filter (fun k => k ∈ K₀) = K₀ := by
    ext k
    simp only [mem_filter]
    exact ⟨fun hk => hk.2, fun hk => ⟨hK₀ hk, hk⟩⟩
  have hf₀avg : q ≤ ∑ k ∈ A.K, A.ω k * f₀ k := by
    have heq : (∑ k ∈ A.K, A.ω k * f₀ k) = ∑ k ∈ K₀, A.ω k * f k := by
      simp only [f₀, mul_ite, mul_zero]
      rw [← sum_filter, hfilter]
    rwa [heq]
  let K₁ := A.K.filter (fun k => q/2 ≤ f₀ k)
  have hK₁ : K₁ ⊆ A.K := filter_subset _ _
  have hK₁₀ : K₁ ⊆ K₀ := by
    intro k hk
    have hh := (mem_filter.mp hk).2
    by_contra hn
    simp only [f₀, if_neg hn] at hh
    linarith
  have hnfloor : q/2 ≤ ∑ k ∈ K₁, A.ω k :=
    Submission.Lib.BR3ABCTools.popular_weight_mass A.K A.ω f₀ hω A.hωsum hq.le
      (by intro k hk; dsimp [f₀]; split <;> simp_all [hf1]) hf₀avg
  let n := ∑ k ∈ K₁, A.ω k
  have hn : 0 < n := lt_of_lt_of_le (by positivity : 0 < q/2) hnfloor
  let ω₁ : ℕ → ℝ := fun k => A.ω k / n
  have hμ₁sum : (∑ y ∈ Y₁, μ₁ y) = 1 := by
    rw [sum_image (fun x _ y _ hxy => chart_injective hσ hxy)]
    simp only [μ₁, chartInv_chart hσ]
    rw [← sum_div]
    exact div_self hm.ne'
  have hω₁sum : (∑ k ∈ K₁, ω₁ k) = 1 := by
    dsimp [ω₁]
    rw [← sum_div]
    exact div_self hn.ne'
  have hgoodmass (k : ℕ) : (∑ y ∈ Y₁.filter (rich r u₁ L P₁ (Q₁ k)), μ₁ y) = f k := by
    have heq : Y₁.filter (rich r u₁ L P₁ (Q₁ k)) = (S.filter (H k)).image (chart σ) := by
      simp only [Y₁, filter_image, H, Function.comp_def]
    rw [heq, sum_image (fun x _ y _ hxy => chart_injective hσ hxy)]
    simp only [μ₁, chartInv_chart hσ]
    exact (sum_div _ _ _).symm
  have hspaceC : 18*t^(-θ)/m ≤ r^(-5*h) := by
    apply (div_le_iff₀ hm).mpr
    have hb := (div_le_iff₀ hq).mp budget.spatial
    exact hb.trans (mul_le_mul_of_nonneg_left hqm (Real.rpow_nonneg hr.le _))
  have hqhalf : q/2 = t^θ/131072 := by dsimp [q]; ring
  have hangleC : 16*t^(-θ)/n ≤ r^(-5*h) := by
    apply (div_le_iff₀ hn).mpr
    have hb := (div_le_iff₀ (show 0 < t^θ/131072 by positivity)).mp budget.angular
    rw [← hqhalf] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hnfloor (Real.rpow_nonneg hr.le _))
  refine ⟨Y₁, P₁, μ₁, K₁, v₁, ω₁, Q₁, u₁, i,
    direction_box hσ A.hu, ?_, ?_, ?_, hμ₁sum, ?_, ?_, hω₁sum, ?_, ?_, ?_, ?_⟩
  · exact image_subset_image ((filter_subset _ _).trans hTP₀)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact chart_box hσ (A.hP x (hP₀ hx))
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    refine ⟨div_nonneg (hν _) hm.le, ?_⟩
    exact (mem_filter.mp hx).2
  · intro j
    apply le_trans (chart_strip_cap hσ ht (Real.rpow_nonneg ht.le _) P₀ ?_ j) budget.cap
    intro c
    apply le_trans _ (A.hPcap c)
    exact_mod_cast card_le_card (image_subset_image (filter_subset_filter _ hP₀))
  · intro k hk
    have hk₀ := hK₁₀ hk
    have hkA := hK₁ hk
    refine ⟨div_nonneg (hω k hkA) hn.le, direction_box hσ (A.hK k hkA).2.1, ?_, ?_⟩
    · have hs := hside k hk₀
      have hd := abs_le.mp (A.hK k hkA).2.2.1
      rcases hσ with rfl | rfl <;> dsimp [v₁, u₁, direction, r] at * <;>
        constructor <;> nlinarith
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact chart_box hσ ((A.hK k hkA).2.2.2 x hx)
  · intro z R hR hR1
    have hbnd := spatial_transport A ht ht1.le hθ.le hσ hb hb1 T hTinj z R hR hR1
    have heq : Y₁.filter (fun y => |y 0-z| ≤ R) =
        (S.filter (fun x => |chart σ x 0-z| ≤ R)).image (chart σ) := by
      simp only [Y₁, filter_image, Function.comp_def]
    rw [heq, sum_image (fun x _ y _ hxy => chart_injective hσ hxy)]
    simp only [μ₁, chartInv_chart hσ]
    rw [← sum_div]
    calc
      _ ≤ (18*t^(-θ)*R^b)/m := div_le_div_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ (filter_subset _ _)) (fun x hx _ => hν x)).trans hbnd) hm.le
      _ = (18*t^(-θ)/m)*R^b := by ring
      _ ≤ r^(-5*h)*R^b := mul_le_mul_of_nonneg_right hspaceC (Real.rpow_nonneg (by linarith) _)
  · intro z R hR hR1
    have hbnd := angular_transport A ht ht1.le hθ.le hσ hg hg1 z R hR hR1
    change (∑ k ∈ A.K.filter (fun k => |(u₁-v₁ k)/r-z| ≤ R), A.ω k) ≤
      16*t^(-θ)*R^g at hbnd
    change (∑ k ∈ K₁.filter (fun k => |(u₁-v₁ k)/r-z| ≤ R), A.ω k/n) ≤ _
    rw [← sum_div]
    calc
      _ ≤ (16*t^(-θ)*R^g)/n := div_le_div_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hK₁)
          (fun k hk _ => hω k (mem_filter.mp hk).1)).trans hbnd) hn.le
      _ = (16*t^(-θ)/n)*R^g := by ring
      _ ≤ r^(-5*h)*R^g := mul_le_mul_of_nonneg_right hangleC (Real.rpow_nonneg (by linarith) _)
  · intro k hk hωk j
    have hkA := hK₁ hk
    have hpos : 0 < A.ω k := by
      have hh := mul_pos hωk hn
      dsimp [ω₁] at hh
      rwa [div_mul_cancel₀ _ hn.ne'] at hh
    exact (chart_strip_cap hσ ht (Real.rpow_nonneg ht.le _) (A.Q k)
      (A.hQcap k hkA hpos) j).trans budget.cap
  · intro k hk hωk
    change r^h ≤ ∑ y ∈ Y₁.filter (rich r u₁ L P₁ (Q₁ k)), μ₁ y
    rw [hgoodmass]
    have hpop := (mem_filter.mp hk).2
    rw [show f₀ k = f k by simp [f₀, hK₁₀ hk]] at hpop
    exact (budget.density.trans_eq hqhalf.symm).trans hpop

end Submission.Obl.br3_averaged_raw_chart_normalization
