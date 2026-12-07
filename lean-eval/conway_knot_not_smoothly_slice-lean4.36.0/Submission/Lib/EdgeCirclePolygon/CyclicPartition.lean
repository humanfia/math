-- Adapted from: here:o041
import Submission.Lib.EdgeCirclePolygon.EdgeArcs

/-! Cyclically ordered straight segments for a topological circle in an edge complex. -/

namespace Submission.Lib.EdgeCirclePolygon

open Set LeanEval.KnotTheory Geometry Function AffineMap

/-- One traversal with strictly ordered breakpoints. Closed parameter gaps are
embedded and map onto straight segments. The two extreme endpoints agree. -/
structure CyclicPartition (A : Set R3) where
  n : ℕ
  three_le : 3 ≤ n
  times : Fin (n + 1) ↪o ℝ
  first : times 0 = 0
  last : times (Fin.last n) = 1
  curve : ℝ → R3
  continuous_curve : Continuous curve
  period : curve 1 = curve 0
  injectiveOn : InjOn curve (Ico 0 1)
  image : curve '' Ico 0 1 = A
  edge_inj : ∀ i : Fin n, InjOn curve (Icc (times i.castSucc) (times i.succ))
  edge_image : ∀ i : Fin n, curve '' Icc (times i.castSucc) (times i.succ) =
    segment ℝ (curve (times i.castSucc)) (curve (times i.succ))

/-- Place breakpoints at every vertex preimage and include three distinct phases even
if some chosen points are in the interiors of straight edges. -/
theorem cyclicPartition_of_edgeCircle {D A : Set R3} (htri : Submission.Lib.PolyhedralPairs.HasEdgeTriangulation D A)
    (e : Circle ≃ₜ A) : Nonempty (CyclicPartition A) := by
  classical
  obtain ⟨T, E, hT, _, hET, hdim, hEA⟩ := htri
  have hE : E.faces.Finite := hT.subset hET
  let d := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans e
  let f (t : ℝ) := (d (t : UnitAddCircle)).val
  have hf : Continuous f := continuous_subtype_val.comp (d.continuous.comp (AddCircle.continuous_mk' 1))
  have hi (a : ℝ) : InjOn f (Ico a (a + 1)) := fun _ hs _ ht h =>
    AddCircle.injOn_coe_Ico (1 : ℝ) a hs ht (d.injective (Subtype.ext h))
  have hii : InjOn f (Ico 0 1) := by simpa only [zero_add] using hi 0
  have hrange : f '' Ico 0 1 = A := by
    refine Subset.antisymm (fun _ ⟨x, _, h⟩ => h ▸ (d x).2) ?_
    intro x hx
    let q := d.symm ⟨x, hx⟩
    let t := AddCircle.equivIco 1 0 q
    refine ⟨t.val, by simpa only [zero_add] using t.2, ?_⟩
    change (d (t.val : UnitAddCircle)).val = x
    rw [show (t.val : UnitAddCircle) = q from AddCircle.coe_equivIco, show d q = ⟨x, hx⟩ from d.apply_symm_apply _]
  let V := Ico 0 1 ∩ f ⁻¹' E.vertices
  have hV : V.Finite := ((finite_vertices hE).subset
    (image_subset_iff.mpr inter_subset_right)).of_finite_image (hii.mono inter_subset_left)
  let Q : Finset ℝ := {0, 1/3, 2/3, 1}
  let K := Q ∪ hV.toFinset
  have hK : (K : Set ℝ) ⊆ Icc 0 1 := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> norm_num
    · exact Ico_subset_Icc_self (hV.mem_toFinset.mp ht).1
  have hq {x : ℝ} (hx : x ∈ Q) : x ∈ K := Finset.mem_union_left _ hx
  have hfour : 4 ≤ K.card := by
    calc
      4 = Q.card := by norm_num [Q]
      _ ≤ _ := Finset.card_le_card (Finset.subset_union_left)
  let n := K.card - 1
  have hn : 3 ≤ n := by dsimp [n]; omega
  have he : K.card = n + 1 := by dsimp [n]; omega
  let times := K.orderEmbOfFin he
  have hR : range times = K := K.range_orderEmbOfFin he
  have hmem (i) : times i ∈ K := K.orderEmbOfFin_mem he i
  have hfirst : times 0 = 0 := by
    obtain ⟨j, hj⟩ := (hR ▸ hq (x := 0) (by simp [Q]) : (0 : ℝ) ∈ range times)
    exact le_antisymm ((times.monotone (Fin.zero_le j)).trans_eq hj) (hK (hmem _)).1
  have hlast : times (Fin.last n) = 1 := by
    obtain ⟨j, hj⟩ := (hR ▸ hq (x := 1) (by simp [Q]) : (1 : ℝ) ∈ range times)
    exact le_antisymm (hK (hmem _)).2 (hj ▸ times.monotone (Fin.le_last j))
  have gap (i : Fin n) : Disjoint (Ioo (times i.castSucc) (times i.succ)) (K : Set ℝ) := by
    refine Set.disjoint_left.mpr ?_
    rintro t ⟨hlt, hgt⟩ htk
    obtain ⟨j, rfl⟩ := (hR ▸ htk : t ∈ range times)
    have h₁ := times.lt_iff_lt.mp hlt
    have h₂ := times.lt_iff_lt.mp hgt
    exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt (show i.val < j.val from h₁)))
      (show j.val < i.val + 1 from h₂)
  have short (i : Fin n) : times i.succ < times i.castSucc + 1 := by
    have h₁ := (hK (hmem i.castSucc)).1
    have h₂ := (hK (hmem i.succ)).2
    by_contra! h
    have he₁ : times i.castSucc = 0 := by linarith
    have he₂ : times i.succ = 1 := by linarith
    have hmid : (1/3 : ℝ) ∈ Ioo (times i.castSucc) (times i.succ) := by
      rw [he₁, he₂]; norm_num
    exact Set.disjoint_left.mp (gap i) hmid (hq (by simp [Q]))
  have hlocal (i : Fin n) : InjOn f (Icc (times i.castSucc) (times i.succ)) :=
    (hi (times i.castSucc)).mono (Icc_subset_Ico_right (short i))
  refine ⟨⟨n, hn, times, hfirst, hlast, f, hf, ?_, hii, hrange, hlocal, ?_⟩⟩
  · dsimp [f]
    rw [show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period _]
  · intro i
    apply image_interval_off_vertices hE hdim (times.strictMono i.castSucc_lt_succ)
      hf.continuousOn (hlocal i) (fun t _ => hEA ▸ (d t).property)
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t, ht, rfl⟩ htv
    have htt : t ∈ Ico 0 1 := ⟨(hK (hmem i.castSucc)).1.trans ht.1.le,
      ht.2.trans_le (hK (hmem i.succ)).2⟩
    exact Set.disjoint_left.mp (gap i) ht (Finset.mem_union_right _ (hV.mem_toFinset.mpr ⟨htt,htv⟩))

end Submission.Lib.EdgeCirclePolygon
