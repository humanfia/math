import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.WallStack

open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
open Slicing

private def Gap (H : Finset ℝ) (p q : ℝ) : Prop :=
  p ∈ H ∧ q ∈ H ∧ p < q ∧ Disjoint (Ioo p q) (H : Set ℝ)

private theorem Gap.eq_of_inter {H : Finset ℝ} {p q v w t : ℝ} (d : Gap H p q) (e : Gap H v w)
    (ht : t ∈ Ioo p q) (ht' : t ∈ Icc v w) : p = v ∧ q = w := by
  have hpv : p = v := le_antisymm
    (le_of_not_gt fun h => disjoint_left.mp e.2.2.2 ⟨h,ht.1.trans_le ht'.2⟩ d.1)
    (le_of_not_gt fun h => disjoint_left.mp d.2.2.2 ⟨h,ht'.1.trans_lt ht.2⟩ e.1)
  have hqw : q = w := le_antisymm
    (le_of_not_gt fun h => disjoint_left.mp d.2.2.2 ⟨ht.1.trans_le ht'.2,h⟩ e.2.1)
    (le_of_not_gt fun h => disjoint_left.mp e.2.2.2 ⟨ht'.1.trans_lt ht.2,h⟩ d.2.1)
  exact ⟨hpv,hqw⟩

private theorem find_gap {H : Finset ℝ} {a b t : ℝ} (ha : a ∈ H) (hb : b ∈ H)
    (at' : a < t) (tb : t < b) (fresh : t ∉ H) :
    ∃ p q, Gap H p q ∧ t ∈ Ioo p q := by
  classical
  let L := H.filter (· ≤ t)
  let R := H.filter (t ≤ ·)
  have neL : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,at'.le⟩⟩
  have neR : R.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,tb.le⟩⟩
  let p := L.max' neL
  let q := R.min' neR
  have hp := Finset.mem_filter.mp (L.max'_mem neL)
  have hq := Finset.mem_filter.mp (R.min'_mem neR)
  have pt : p < t := lt_of_le_of_ne hp.2 (fun h => fresh (h ▸ hp.1))
  have tq : t < q := lt_of_le_of_ne hq.2 (fun h => fresh (h ▸ hq.1))
  refine ⟨p,q,⟨hp.1,hq.1,pt.trans tq,disjoint_left.mpr ?_⟩,pt,tq⟩
  intro x hx hH
  rcases le_total x t with he|he
  · exact hx.1.not_ge (L.le_max' x (Finset.mem_filter.mpr ⟨hH,he⟩))
  · exact hx.2.not_ge (R.min'_le x (Finset.mem_filter.mpr ⟨hH,he⟩))

private theorem cell_family {H : Finset ℝ} (f : ℝ → Finset PolygonalCircle)
    (sep : ∀ p, ∀ J ∈ f p, ∀ K ∈ f p, J ≠ K → Disjoint J.carrier K.carrier)
    (comp : ∀ p q v w, Gap H p q → Gap H v w → (Icc p q ∩ Icc v w).Nonempty →
      ∀ J ∈ f p, ∀ K ∈ f v, NestedOrDisjoint J K) :
    ∃ F : Finset StackWall, WallStack H F ∧ ∀ p q, Gap H p q → ∀ J ∈ f p, (⟨J,p,q⟩ : StackWall) ∈ F := by
  classical
  let F := H.biUnion fun p => (H.filter (Gap H p)).biUnion fun q => (f p).image fun J => (⟨J,p,q⟩ : StackWall)
  have mem (w : StackWall) : w ∈ F ↔ Gap H w.lo w.hi ∧ w.loop ∈ f w.lo := by
    constructor
    · intro hw
      obtain ⟨p,_,hs⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨q,hq,hk⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hk
      exact ⟨(Finset.mem_filter.mp hq).2,hJ⟩
    · rintro ⟨h,hj⟩
      exact Finset.mem_biUnion.mpr ⟨w.lo,h.1,Finset.mem_biUnion.mpr
        ⟨w.hi,Finset.mem_filter.mpr ⟨h.2.1,h⟩,Finset.mem_image.mpr ⟨w.loop,hj,rfl⟩⟩⟩
  refine ⟨F,⟨fun w hw => ((mem w).mp hw).1.2.2.1,fun w hw => ?_,fun w hw => ((mem w).mp hw).1.2.2.2,?_,?_⟩,
    fun p q h J hj => (mem _).mpr ⟨h,hj⟩⟩
  · obtain ⟨h,_⟩ := (mem w).mp hw
    exact ⟨h.1,h.2.1⟩
  · intro w hw k hk hn
    obtain ⟨dw,jw⟩ := (mem w).mp hw
    obtain ⟨dk,jk⟩ := (mem k).mp hk
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨e₁,e₂⟩ := dw.eq_of_inter dk hx.2 hy.2
    have ne : w.loop ≠ k.loop := fun e => hn (by cases w; cases k; congr)
    exact disjoint_left.mp (sep _ _ jw _ (e₁.symm ▸ jk) ne) hx.1 hy.1
  · intro w hw k hk meet
    obtain ⟨dw,jw⟩ := (mem w).mp hw
    obtain ⟨dk,jk⟩ := (mem k).mp hk
    exact comp _ _ _ _ dw dk meet _ jw _ jk

private theorem compatible_family {F : Finset PolygonalCircle}
    (sep : ∀ J ∈ F, ∀ K ∈ F, J ≠ K → Disjoint J.carrier K.carrier)
    {J K : PolygonalCircle} (hj : J ∈ F) (hk : K ∈ F) : NestedOrDisjoint J K := by
  by_cases h : J = K
  · exact Or.inl (h ▸ Subset.rfl)
  rcases polygon_separates K J.isConnected_carrier.isPreconnected (sep J hj K hk h) with hi|he
  · exact nested_or_disjoint_of_one_side _ _ (Or.inl (hi.trans subset_closure))
  · exact nested_or_disjoint_of_one_side _ _ (Or.inr (K.disjoint_interior_exterior.symm.mono_left he))

/-- Subdivide each of the three stationary slabs at all inherited cap planes.
The lower and upper polygon systems are independent. -/
theorem wall_stack_of_three {a l u b : ℝ} (hlu : l < u)
    (H : Finset ℝ) (ha : a ∈ H) (hl : l ∈ H) (hu : u ∈ H) (hb : b ∈ H)
    (L M U : Finset PolygonalCircle)
    (sL : ∀ J ∈ L, ∀ K ∈ L, J ≠ K → Disjoint J.carrier K.carrier)
    (sM : ∀ J ∈ M, ∀ K ∈ M, J ≠ K → Disjoint J.carrier K.carrier)
    (sU : ∀ J ∈ U, ∀ K ∈ U, J ≠ K → Disjoint J.carrier K.carrier)
    (cL : ∀ J ∈ M, ∀ K ∈ L, NestedOrDisjoint J K)
    (cU : ∀ J ∈ M, ∀ K ∈ U, NestedOrDisjoint J K)
    {S : Set (Plane × ℝ)} (span : ∀ x ∈ S, x.2 ∈ Ioo a b)
    (walls : ∀ x ∈ S, x.2 ∉ H →
      ∃ J ∈ (if x.2 < l then L else if x.2 < u then M else U), x.1 ∈ J.carrier) :
    ∃ F : Finset StackWall, WallStack H F ∧ StackedPanels H F S := by
  classical
  let f (p : ℝ) := if p < l then L else if p < u then M else U
  have sep (p) : ∀ J ∈ f p, ∀ K ∈ f p, J ≠ K → Disjoint J.carrier K.carrier := by
    unfold f
    split_ifs <;> assumption
  have bound {p q z : ℝ} (d : Gap H p q) (hz : z ∈ H) (hp : p < z) : q ≤ z :=
    le_of_not_gt (fun h => disjoint_left.mp d.2.2.2 ⟨hp,h⟩ hz)
  have compat (p q v w) (d : Gap H p q) (e : Gap H v w) (meet : (Icc p q ∩ Icc v w).Nonempty) :
      ∀ J ∈ f p, ∀ K ∈ f v, NestedOrDisjoint J K := by
    obtain ⟨t,⟨hp,hq⟩,hv,hw⟩ := meet
    dsimp only [f]
    split_ifs with pL vL vU pU vL vU vL vU <;> intro J hj K hk
    all_goals first
      | exact compatible_family sL hj hk
      | exact compatible_family sM hj hk
      | exact compatible_family sU hj hk
      | exact cL _ hj _ hk
      | exact cU _ hj _ hk
      | exact (cL _ hk _ hj).symm
      | exact (cU _ hk _ hj).symm
      | exfalso; linarith [bound d hl (by assumption)]
      | exfalso; linarith [bound e hl (by assumption)]
  obtain ⟨F,hF,inc⟩ := cell_family f sep compat
  refine ⟨F,hF,fun x hx => ?_⟩
  by_cases on : x.2 ∈ H
  · exact Or.inl on
  obtain ⟨p,q,gap,ht⟩ := find_gap ha hb (span x hx).1 (span x hx).2 on
  have cmp (z : ℝ) (hz : z ∈ H) : x.2 < z ↔ p < z :=
    ⟨ht.1.trans,fun hp => ht.2.trans_le (bound gap hz hp)⟩
  obtain ⟨J,hJ,hxJ⟩ := walls x hx on
  simp only [cmp l hl,cmp u hu] at hJ
  exact Or.inr ⟨⟨J,p,q⟩,inc p q gap J hJ,hxJ,ht⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
