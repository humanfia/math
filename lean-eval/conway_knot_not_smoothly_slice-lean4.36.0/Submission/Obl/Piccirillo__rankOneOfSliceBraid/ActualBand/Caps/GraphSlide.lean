-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Caps/GraphSlide.lean.
-- Adapted from o108/x0322, GraphSlide.lean at ec54978.
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.SmallFiberMoves

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps

open Function Set Filter Metric Topology
open scoped unitInterval NNReal

noncomputable section

namespace GraphSlide

/-- A homeomorphism with compact support inside an open set. -/
def Supported {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X) (U : Set X) : Prop :=
  ∃ K, IsCompact K ∧ K ⊆ U ∧ EqOn h id Kᶜ

theorem Supported.symm {X : Type*} [TopologicalSpace X] {h : X ≃ₜ X} {U : Set X}
    (a : Supported h U) : Supported h.symm U := by
  obtain ⟨K,c,sub,fix⟩ := a
  exact ⟨K,c,sub,fun x hx => h.symm_apply_eq.mpr (fix hx).symm⟩

theorem Supported.trans {X : Type*} [TopologicalSpace X] {h g : X ≃ₜ X} {U : Set X}
    (a : Supported h U) (b : Supported g U) : Supported (h.trans g) U := by
  obtain ⟨K,c,sub,fix⟩ := a
  obtain ⟨L,c',sub',fix'⟩ := b
  exact ⟨K ∪ L,c.union c',union_subset sub sub',fun x hx => by
    change g (h x) = x
    rw [fix (fun k => hx (Or.inl k))]
    exact fix' (fun k => hx (Or.inr k))⟩

open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PageMoves
  (inverse_family displacement continuous_displacement displacement_lip tent)

private def clamp (z : ℝ) : I := Set.projIcc 0 1 zero_le_one z

private theorem clamp_coe (z : I) : clamp z = z := Subtype.ext (by simp [clamp])

private theorem nearby {a b : I → ℂ} (ca : Continuous a) (cb : Continuous b)
    (left : a 0 = b 0) (right : a 1 = b 1) {r : ℝ} (hr : 0 < r)
    (near : ∀ t, dist (b t) (a t) < r/2) {U : Set (ℝ × ℂ)}
    (clear : ∀ (t : I) x, dist x (a t) ≤ r → ((t : ℝ), x) ∈ U) :
    ∃ h : (ℝ × ℂ) ≃ₜ (ℝ × ℂ), Supported h U ∧
      (∀ t : I, h (t,a t) = ((t : ℝ),b t)) ∧
      ∀ p, p.1 ∉ Ioo (0 : ℝ) 1 → h p = p := by
  let A (z : ℝ) (_ : Unit) := a (clamp z)
  let B (z : ℝ) (_ : Unit) := b (clamp z)
  have cc : Continuous clamp := continuous_projIcc (h := zero_le_one)
  let v (z : ℝ) := displacement r (A z) (B z)
  have cv : Continuous (fun p : ℝ × ℂ => v p.1 p.2) :=
    continuous_displacement r A B (fun _ => ca.comp cc) (fun _ => cb.comp cc)
  have lip (z : ℝ) : LipschitzWith (1/2 : ℝ≥0) (v z) := by
    apply displacement_lip
    simp only [Fintype.sum_unique, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    rw [inv_mul_eq_div, div_le_iff₀ hr]
    simpa [A,B,dist_eq_norm,div_eq_mul_inv, mul_comm] using (near (clamp z)).le
  obtain ⟨w,cw,lw,rw'⟩ := inverse_family v cv lip
  let h : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) := {
    toFun p := (p.1,p.2 + v p.1 p.2)
    invFun p := (p.1,w p.1 p.2)
    continuous_toFun := continuous_fst.prodMk (continuous_snd.add cv)
    continuous_invFun := continuous_fst.prodMk cw
    left_inv p := Prod.ext rfl (lw p.1 p.2)
    right_inv p := Prod.ext rfl (rw' p.1 p.2) }
  have outside {z : ℝ} (hz : z ∉ Ioo (0 : ℝ) 1) : b (clamp z) = a (clamp z) := by
    by_cases lo : z ≤ 0
    · rw [show clamp z = 0 from Subtype.ext (by simp [clamp,lo])]
      exact left.symm
    · have hi : 1 ≤ z := le_of_not_gt fun h => hz ⟨lt_of_not_ge lo,h⟩
      rw [show clamp z = 1 from Subtype.ext (by simp [clamp,Set.projIcc_of_right_le _ hi])]
      exact right.symm
  have fixed (p : ℝ × ℂ) (hp : p.1 ∉ Ioo (0 : ℝ) 1) : h p = p := by
    exact Prod.ext rfl (by change p.2 + v p.1 p.2 = _; simp [v,displacement,A,B,outside hp])
  let K := (fun p : I × ℂ => ((p.1 : ℝ),a p.1 + p.2)) '' (univ ×ˢ closedBall 0 r)
  have compact : IsCompact K := (isCompact_univ.prod (isCompact_closedBall _ _)).image
    ((continuous_subtype_val.comp continuous_fst).prodMk ((ca.comp continuous_fst).add continuous_snd))
  refine ⟨h,⟨K,compact,?_,?_⟩,?_,fixed⟩
  · rintro _ ⟨⟨t,x⟩,⟨_,hx⟩,rfl⟩
    exact clear t _ (by simpa [dist_eq_norm] using hx)
  · intro p hK
    by_cases hp : p.1 ∈ Ioo (0 : ℝ) 1
    · let t : I := ⟨p.1, Ioo_subset_Icc_self hp⟩
      have ht : clamp p.1 = t := clamp_coe t
      have far : r < dist p.2 (a t) := lt_of_not_ge fun hn => hK
        ⟨(t,p.2 - a t),⟨trivial,by simpa [dist_eq_norm] using hn⟩,Prod.ext rfl (by simp)⟩
      refine Prod.ext ?_ ?_
      · rfl
      change p.2 + v p.1 p.2 = _
      simp [v,displacement,A,ht,tent,max_eq_right (sub_nonpos.mpr far.le)]
    · exact fixed p hp
  · intro t
    refine Prod.ext ?_ ?_
    · rfl
    change a t + v t (a t) = b t
    simp [v,displacement,A,B,clamp_coe,tent,hr.le,hr.ne']

/-- Move a continuous path of graphs over the height interval. The endpoints
of each arc stay fixed, as do both closed exterior half-spaces. -/
theorem move {A : I → I → ℂ} (ca : Continuous (uncurry A))
    (left : ∀ s, A s 0 = A 0 0) (right : ∀ s, A s 1 = A 0 1)
    {U : Set (ℝ × ℂ)} (ho : IsOpen U) (inside : ∀ s t : I, ((t : ℝ),A s t) ∈ U) :
    ∃ h : (ℝ × ℂ) ≃ₜ (ℝ × ℂ), Supported h U ∧
      (∀ t : I, h (t,A 0 t) = ((t : ℝ),A 1 t)) ∧
      ∀ p, p.1 ∉ Ioo (0 : ℝ) 1 → h p = p := by
  let P (a b : I) := ∃ h : (ℝ × ℂ) ≃ₜ (ℝ × ℂ), Supported h U ∧
    (∀ t : I, h (t,A a t) = ((t : ℝ),A b t)) ∧ ∀ p, p.1 ∉ Ioo (0 : ℝ) 1 → h p = p
  apply isPreconnected_univ.induction₂ P _ _ _ (mem_univ (0 : I)) (mem_univ (1 : I))
  · intro s _
    have cs (s : I) : Continuous (A s) := ca.comp (continuous_const.prodMk continuous_id)
    let tr (t : I) : ℝ × ℂ := ((t : ℝ),A s t)
    have ct : Continuous tr := continuous_subtype_val.prodMk (cs s)
    have sub : range tr ⊆ U := by rintro _ ⟨t,rfl⟩; exact inside s t
    obtain ⟨r,hr,clear⟩ := (isCompact_range ct).exists_cthickening_subset_open ho sub
    have close : ∀ᶠ q in 𝓝 s, ∀ t ∈ (univ : Set I), dist (A q t) (A s t) < r/2 := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro t _
      exact (isOpen_lt (ca.dist ((cs s).comp continuous_snd)) continuous_const).mem_nhds
        (by change dist (A s t) (A s t) < _; rw [dist_self]; exact half_pos hr)
    filter_upwards [close.filter_mono nhdsWithin_le_nhds] with q hq
    apply nearby (cs s) (cs q) ((left s).trans (left q).symm) ((right s).trans (right q).symm)
      hr (fun t => hq t trivial)
    intro t x hx
    apply clear
    apply mem_cthickening_of_dist_le _ (tr t) _ _ (mem_range_self t)
    simpa [tr,Prod.dist_eq] using hx
  · rintro a b c _ _ _ ⟨f,sf,hf,ff⟩ ⟨g,sg,hg,fg⟩
    exact ⟨f.trans g,sf.trans sg,fun t => by change g (f _) = _; rw [hf,hg],
      fun p hp => by change g (f p) = p; rw [ff p hp,fg p hp]⟩
  · rintro a b _ _ ⟨h,sup,eq,fix⟩
    exact ⟨h.symm,sup.symm,fun t => h.symm_apply_eq.mpr (eq t).symm,
      fun p hp => h.symm_apply_eq.mpr (fix p hp).symm⟩

end GraphSlide
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps
