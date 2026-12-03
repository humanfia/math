import Submission.Obl.hs304_as_polyhedral_refinement.Nerve

namespace Submission.Obl.hs304_as_polyhedral_refinement

open Set Function Geometry

noncomputable section

variable {X E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} (U : Fin m → Set X) (K : SimplicialComplex ℝ E)
  (a : C(X, K.space)) (z : Fin m → E)
  (hz : ∀ i, ∀ x ∈ U i, a x ∈ star K (z i))

def nerveAffine (y : (nerve U).space) : E := ∑ i, (y : Fin m → ℝ) i • z i

include hz in
theorem nerveAffine_carrier (y : (nerve U).space) :
    ∃ s ∈ K.faces, (a (sample y) : E) ∈ convexHull ℝ (s : Set E) ∧
      nerveAffine U z y ∈ convexHull ℝ (s : Set E) := by
  apply star_combination K (a (sample y)) z y.val (nerve_nonneg y) (nerve_sum y)
  exact fun i hi => hz i _ (sample_mem y i hi)

include hz in
theorem nerveAffine_mem (y : (nerve U).space) : nerveAffine U z y ∈ K.space := by
  obtain ⟨s, hs, _, hy⟩ := nerveAffine_carrier U K a z hz y
  exact K.convexHull_subset_space hs hy

def nerveMap : C((nerve U).space, K.space) where
  toFun y := ⟨nerveAffine U z y, nerveAffine_mem U K a z hz y⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold nerveAffine
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

def mix (t : ℝ) (x y : E) : E := (1 - t) • x + t • y

theorem mix_mem {S : Set E} (hS : Convex ℝ S) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : mix t x y ∈ S :=
  hS hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem sample_mix_mem (y : (nerve U).space) (t : unitInterval) :
    mix (t : ℝ) (a (sample y) : E) (nerveMap U K a z hz y : E) ∈ K.space := by
  obtain ⟨s, hs, hx, hy⟩ := nerveAffine_carrier U K a z hz y
  exact K.convexHull_subset_space hs (mix_mem (convex_convexHull ℝ _) hx hy t.property)

variable (P : PartitionOfUnity (Fin m) X) (hP : P.IsSubordinate U)

def partitionMap : C(X, (nerve U).space) where
  toFun x := ⟨fun i => P i x, nerve_mem U _ (fun i => P.nonneg i x)
    (by simpa only [finsum_eq_sum_of_fintype] using P.sum_eq_one (mem_univ x))
    ⟨x, fun i hi => hP i (subset_closure hi)⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (P i).continuous

theorem partition_mix_mem (x : X) (t : unitInterval) :
    mix (t : ℝ) (a x : E) (nerveMap U K a z hz (partitionMap U P hP x) : E) ∈ K.space := by
  obtain ⟨s, hs, hx, hy⟩ :=
    star_combination K (a x) z (fun i => P i x) (fun i => P.nonneg i x)
      (by simpa only [finsum_eq_sum_of_fintype] using P.sum_eq_one (mem_univ x))
      (fun i hi => hz i x (hP i (subset_closure hi)))
  exact K.convexHull_subset_space hs (mix_mem (convex_convexHull ℝ _) hx hy t.property)

def nerveHomotopy : ContinuousMap.Homotopy a ((nerveMap U K a z hz).comp (partitionMap U P hP)) where
  toFun tx := ⟨mix (tx.1 : ℝ) (a tx.2 : E)
      (nerveMap U K a z hz (partitionMap U P hP tx.2) : E),
    partition_mix_mem U K a z hz P hP tx.2 tx.1⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold mix
    have ht : Continuous (fun tx : unitInterval × X => (tx.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ha : Continuous (fun tx : unitInterval × X => (a tx.2 : E)) :=
      continuous_subtype_val.comp (a.continuous.comp continuous_snd)
    have hb : Continuous (fun tx : unitInterval × X =>
        (nerveMap U K a z hz (partitionMap U P hP tx.2) : E)) :=
      continuous_subtype_val.comp ((nerveMap U K a z hz).continuous.comp
        ((partitionMap U P hP).continuous.comp continuous_snd))
    exact (continuous_const.sub ht).smul ha |>.add (ht.smul hb)
  map_zero_left x := by apply Subtype.ext; simp [mix]
  map_one_left x := by apply Subtype.ext; simp [mix]

end

end Submission.Obl.hs304_as_polyhedral_refinement
