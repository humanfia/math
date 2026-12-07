-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BrokenLine.lean, DifferentialGeometry/Topology/PiecewiseLinear/PrismMap.lean, DifferentialGeometry/Topology/PiecewiseLinear/PrismInterval.lean, DifferentialGeometry/Topology/PiecewiseLinear/PrismHomotopy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PiecewiseAffineSimplicial
import Submission.DG.Topology.PiecewiseLinear.PLPath
import Submission.DG.Topology.PiecewiseLinear.Mesh
import Submission.DG.Topology.PiecewiseLinear.Combinatorial
import Submission.DG.Topology.PiecewiseLinear.Pasting
import Submission.DG.Topology.PiecewiseLinear.Product
import Submission.DG.Topology.PiecewiseLinear.Cone

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BrokenLine.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affineMap_apply_eq_interp (A : ℝ →ᵃ[ℝ] F) {p q : ℝ} (hpq : p ≠ q) (x : ℝ) :
    A x = A p + ((x - p) / (q - p)) • (A q - A p) := by
  have hd : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  have e1 : A x - A p = (x - p) • A.linear 1 := by
    have h := A.linearMap_vsub x p
    simp only [vsub_eq_sub] at h
    rw [← h, ← LinearMap.map_smul]
    simp
  have e2 : A q - A p = (q - p) • A.linear 1 := by
    have h := A.linearMap_vsub q p
    simp only [vsub_eq_sub] at h
    rw [← h, ← LinearMap.map_smul]
    simp
  rw [e2, smul_smul, div_mul_cancel₀ _ hd, ← e1]
  abel

theorem convexHull_coe_finset_real {u : Finset ℝ} (hu : u.Nonempty) :
    convexHull ℝ (u : Set ℝ) = Icc (u.min' hu) (u.max' hu) := by
  refine Subset.antisymm (convexHull_min (fun x hx => ⟨u.min'_le x hx, u.le_max' x hx⟩)
    (convex_Icc _ _)) ?_
  rw [← segment_eq_Icc (u.min'_le _ (u.max'_mem hu))]
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (u.min'_mem hu))
    (subset_convexHull ℝ _ (u.max'_mem hu))

open Classical in
theorem exists_partition_affineOn_two {f g : ℝ → F}
    (hf : IsPiecewiseAffineOn f (Icc (0 : ℝ) 1)) (hg : IsPiecewiseAffineOn g (Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 < δ) (T : Finset ℝ) (hT : ∀ x ∈ T, x ∈ Icc (0 : ℝ) 1) :
    ∃ (n : ℕ) (s : ℕ → ℝ), s 0 = 0 ∧ s n = 1 ∧ (∀ i < n, s i < s (i + 1)) ∧
      (∀ i < n, s (i + 1) - s i < δ) ∧ (∀ x ∈ T, ∃ i ≤ n, s i = x) ∧
      (∀ i < n, ∀ x ∈ T, ¬(s i < x ∧ x < s (i + 1))) ∧
      (∀ i < n, ∀ x ∈ Icc (s i) (s (i + 1)),
        f x = f (s i) + ((x - s i) / (s (i + 1) - s i)) • (f (s (i + 1)) - f (s i))) ∧
      (∀ i < n, ∀ x ∈ Icc (s i) (s (i + 1)),
        g x = g (s i) + ((x - s i) / (s (i + 1) - s i)) • (g (s (i + 1)) - g (s i))) := by
  classical
  obtain ⟨K, hKfin, hKspace⟩ :=
    IsPolyhedron.exists_simplicialComplex (isHPolytope_Icc (a := (0 : ℝ)) (b := 1)).isPolyhedron
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨K₀, hK₀, hK₀fin, haff₀⟩ :=
    exists_isSubdivision_affineOn_faces_finite K (fun i : Bool => cond i f g) (by
      intro i
      rw [hKspace]
      cases i
      · exact hg
      · exact hf)
  let _ : Finite K₀.faces := hK₀fin.to_subtype
  obtain ⟨K', hK'sub, hK'fin, -, hK'diam⟩ :=
    exists_isSubdivision_diam_lt K₀ (N := Module.finrank ℝ ℝ)
      (fun t ht => card_le_finrank_succ_of_mem_faces K₀ ht) hδ
  have haff : ∀ i : Bool, ∀ t ∈ K'.faces, ∃ A : ℝ →ᵃ[ℝ] F,
      EqOn (cond i f g) A (convexHull ℝ (t : Set ℝ)) := by
    intro i t ht
    obtain ⟨t₀, ht₀, hsub⟩ := hK'sub.exists_face_subset ht
    obtain ⟨A, hA⟩ := haff₀ i t₀ ht₀
    exact ⟨A, fun x hx => hA (hsub hx)⟩
  have hK' : IsSubdivision K' K := hK'sub.trans hK₀
  have hK'space : K'.space = Icc (0 : ℝ) 1 := by rw [hK'.space_eq, hKspace]
  set P : Finset ℝ := hK'fin.toFinset.biUnion id ∪ T with hPdef
  have hmemP : ∀ x, (∃ u ∈ K'.faces, x ∈ u) → x ∈ P := by
    intro x ⟨u, hu, hx⟩
    rw [hPdef, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl ⟨u, hK'fin.mem_toFinset.mpr hu, hx⟩
  have hPsub : ∀ x ∈ P, x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    rw [hPdef, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with ⟨u, hu, hxu⟩ | hxT
    · rw [← hK'space]
      exact K'.convexHull_subset_space (hK'fin.mem_toFinset.mp hu) (subset_convexHull ℝ _ hxu)
    · exact hT x hxT
  have hend : ∀ y ∈ Icc (0 : ℝ) 1, (∀ z ∈ Icc (0 : ℝ) 1, y ≤ z) ∨ (∀ z ∈ Icc (0 : ℝ) 1, z ≤ y) →
      y ∈ P := by
    intro y hy hext
    obtain ⟨u, hu, hyu⟩ := K'.mem_space_iff.mp (by rw [hK'space]; exact hy)
    have hune : u.Nonempty := K'.nonempty_of_mem_faces hu
    rw [convexHull_coe_finset_real hune] at hyu
    have husub : ∀ z ∈ u, z ∈ Icc (0 : ℝ) 1 := fun z hz =>
      hPsub z (hmemP z ⟨u, hu, hz⟩)
    rcases hext with h | h
    · have : y = u.min' hune := le_antisymm (h _ (husub _ (u.min'_mem hune))) hyu.1
      rw [this]
      exact hmemP _ ⟨u, hu, u.min'_mem hune⟩
    · have : y = u.max' hune := le_antisymm hyu.2 (h _ (husub _ (u.max'_mem hune)))
      rw [this]
      exact hmemP _ ⟨u, hu, u.max'_mem hune⟩
  have h0P : (0 : ℝ) ∈ P := hend 0 ⟨le_rfl, zero_le_one⟩ (Or.inl fun z hz => hz.1)
  have h1P : (1 : ℝ) ∈ P := hend 1 ⟨zero_le_one, le_rfl⟩ (Or.inr fun z hz => hz.2)
  have hN2 : 2 ≤ P.card := Finset.one_lt_card.mpr ⟨0, h0P, 1, h1P, by norm_num⟩
  set N := P.card with hNdef
  set e := P.orderIsoOfFin (rfl : P.card = N) with hedef
  set s : ℕ → ℝ := fun i => if h : i < N then ((e ⟨i, h⟩ : ℝ)) else 1 with hsdef
  have hsval : ∀ i, ∀ h : i < N, s i = ((e ⟨i, h⟩ : ℝ)) := by
    intro i h
    rw [hsdef]
    simp only [dite_eq_left h]
  have hsmem : ∀ i, ∀ h : i < N, s i ∈ P := by
    intro i h
    rw [hsval i h]
    exact (e ⟨i, h⟩).2
  have hsmono : ∀ i j, ∀ (hi : i < N) (hj : j < N), i < j → s i < s j := by
    intro i j hi hj hij
    rw [hsval i hi, hsval j hj]
    exact e.lt_iff_lt.mpr (by exact hij)
  have hsmin : ∀ x ∈ P, s 0 ≤ x := by
    intro x hx
    rw [hsval 0 (by omega)]
    have := e.monotone (show (⟨0, by omega⟩ : Fin N) ≤ e.symm ⟨x, hx⟩ from
      Fin.le_def.mpr (Nat.zero_le _))
    rw [e.apply_symm_apply] at this
    exact this
  have hsmax : ∀ x ∈ P, x ≤ s (N - 1) := by
    intro x hx
    rw [hsval (N - 1) (by omega)]
    have hlt := (e.symm ⟨x, hx⟩).is_lt
    have := e.monotone (show e.symm ⟨x, hx⟩ ≤ (⟨N - 1, by omega⟩ : Fin N) from
      Fin.le_def.mpr (show ((e.symm ⟨x, hx⟩ : Fin N) : ℕ) ≤ N - 1 by omega))
    rw [e.apply_symm_apply] at this
    exact this
  have hs0 : s 0 = 0 := le_antisymm (hsmin 0 h0P) (hPsub _ (hsmem 0 (by omega))).1
  have hsn : s (N - 1) = 1 := le_antisymm (hPsub _ (hsmem (N - 1) (by omega))).2 (hsmax 1 h1P)
  have hgap : ∀ i, i + 1 < N → ∀ x ∈ P, ¬(s i < x ∧ x < s (i + 1)) := by
    rintro i hi1 x hx ⟨h1, h2⟩
    rw [hsval i (by omega)] at h1
    rw [hsval (i + 1) hi1] at h2
    have k1 : (⟨i, by omega⟩ : Fin N) < e.symm ⟨x, hx⟩ := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      exact h1
    have k2 : e.symm ⟨x, hx⟩ < (⟨i + 1, hi1⟩ : Fin N) := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      exact h2
    simp only [Fin.lt_def] at k1 k2
    omega
  have hcell : ∀ i, i < N - 1 → ∃ u ∈ K'.faces,
      Icc (s i) (s (i + 1)) ⊆ convexHull ℝ (u : Set ℝ) := by
    intro i hi
    have hi1 : i + 1 < N := by omega
    have hlt : s i < s (i + 1) := hsmono i (i + 1) (by omega) hi1 (by omega)
    have hm : (s i + s (i + 1)) / 2 ∈ Icc (0 : ℝ) 1 := by
      have h1 := hPsub _ (hsmem i (by omega))
      have h2 := hPsub _ (hsmem (i + 1) hi1)
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    obtain ⟨u, hu, hmu⟩ := K'.mem_space_iff.mp (by rw [hK'space]; exact hm)
    have hune := K'.nonempty_of_mem_faces hu
    rw [convexHull_coe_finset_real hune] at hmu
    refine ⟨u, hu, ?_⟩
    rw [convexHull_coe_finset_real hune]
    refine Icc_subset_Icc ?_ ?_
    · by_contra hcon
      push Not at hcon
      exact hgap i hi1 (u.min' hune) (hmemP _ ⟨u, hu, u.min'_mem hune⟩)
        ⟨hcon, lt_of_le_of_lt hmu.1 (by linarith)⟩
    · by_contra hcon
      push Not at hcon
      exact hgap i hi1 (u.max' hune) (hmemP _ ⟨u, hu, u.max'_mem hune⟩)
        ⟨lt_of_lt_of_le (by linarith) hmu.2, hcon⟩
  refine ⟨N - 1, s, hs0, hsn, fun i hi => hsmono i (i + 1) (by omega) (by omega) (by omega),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨u, hu, hsub⟩ := hcell i hi
    have hlt : s i < s (i + 1) := hsmono i (i + 1) (by omega) (by omega) (by omega)
    have hbdd : Bornology.IsBounded (convexHull ℝ (u : Set ℝ)) :=
      isBounded_convexHull.mpr u.finite_toSet.isBounded
    have hd := dist_le_diam_of_mem hbdd (hsub ⟨le_rfl, hlt.le⟩) (hsub ⟨hlt.le, le_rfl⟩)
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hd
    have := hK'diam u hu
    linarith
  · intro x hxT
    have hxP : x ∈ P := by rw [hPdef, Finset.mem_union]; exact Or.inr hxT
    refine ⟨(e.symm ⟨x, hxP⟩ : Fin N), by have := (e.symm ⟨x, hxP⟩).is_lt; omega, ?_⟩
    rw [hsval _ (e.symm ⟨x, hxP⟩).is_lt]
    have : e ⟨(e.symm ⟨x, hxP⟩ : Fin N), (e.symm ⟨x, hxP⟩).is_lt⟩ = e (e.symm ⟨x, hxP⟩) := rfl
    rw [this, e.apply_symm_apply]
  · intro i hi x hxT
    refine hgap i (by omega) x ?_
    rw [hPdef, Finset.mem_union]
    exact Or.inr hxT
  · intro i hi x hx
    obtain ⟨u, hu, hsub⟩ := hcell i hi
    obtain ⟨A, hA⟩ := haff true u hu
    have hA' : EqOn f A (convexHull ℝ (u : Set ℝ)) := hA
    have hlt : s i < s (i + 1) := hsmono i (i + 1) (by omega) (by omega) (by omega)
    rw [hA' (hsub hx), hA' (hsub ⟨le_rfl, hlt.le⟩), hA' (hsub ⟨hlt.le, le_rfl⟩)]
    exact affineMap_apply_eq_interp A (ne_of_lt hlt) x
  · intro i hi x hx
    obtain ⟨u, hu, hsub⟩ := hcell i hi
    obtain ⟨A, hA⟩ := haff false u hu
    have hA' : EqOn g A (convexHull ℝ (u : Set ℝ)) := hA
    have hlt : s i < s (i + 1) := hsmono i (i + 1) (by omega) (by omega) (by omega)
    rw [hA' (hsub hx), hA' (hsub ⟨le_rfl, hlt.le⟩), hA' (hsub ⟨hlt.le, le_rfl⟩)]
    exact affineMap_apply_eq_interp A (ne_of_lt hlt) x

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BrokenLine.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PrismMap.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def upperPrismTriangle : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 1}

def lowerPrismTriangle : Set (ℝ × ℝ) := {z | 0 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ 1}

theorem upperPrismTriangle_subset : upperPrismTriangle ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rintro ⟨l, t⟩ ⟨h1, h2, h3⟩
  exact ⟨⟨h1, by linarith⟩, ⟨by linarith, h3⟩⟩

theorem lowerPrismTriangle_subset : lowerPrismTriangle ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rintro ⟨l, t⟩ ⟨h1, h2, h3⟩
  exact ⟨⟨by linarith, h3⟩, ⟨h1, by linarith⟩⟩

theorem isHPolytope_upperPrismTriangle : IsHPolytope upperPrismTriangle := by
  refine ⟨?_, Fin 3, inferInstance,
    ![-(LinearMap.fst ℝ ℝ ℝ), LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ],
    ![0, 0, 1], ?_⟩
  · refine IsCompact.of_isClosed_subset ((isCompact_Icc).prod isCompact_Icc) ?_
      upperPrismTriangle_subset
    have : upperPrismTriangle = {z : ℝ × ℝ | 0 ≤ z.1} ∩ {z : ℝ × ℝ | z.1 ≤ z.2} ∩
        {z : ℝ × ℝ | z.2 ≤ 1} := by
      ext z; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [this]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_snd)).inter
      (isClosed_le continuous_snd continuous_const)
  · ext z
    constructor
    · rintro ⟨h1, h2, h3⟩ i
      fin_cases i <;> simp <;> linarith
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp at h0 h1 h2
      exact ⟨by linarith, by linarith, by linarith⟩

theorem isHPolytope_lowerPrismTriangle : IsHPolytope lowerPrismTriangle := by
  refine ⟨?_, Fin 3, inferInstance,
    ![-(LinearMap.snd ℝ ℝ ℝ), LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ, LinearMap.fst ℝ ℝ ℝ],
    ![0, 0, 1], ?_⟩
  · refine IsCompact.of_isClosed_subset ((isCompact_Icc).prod isCompact_Icc) ?_
      lowerPrismTriangle_subset
    have : lowerPrismTriangle = {z : ℝ × ℝ | 0 ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ z.1} ∩
        {z : ℝ × ℝ | z.1 ≤ 1} := by
      ext z; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [this]
    exact ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_fst)).inter
      (isClosed_le continuous_fst continuous_const)
  · ext z
    constructor
    · rintro ⟨h1, h2, h3⟩ i
      fin_cases i <;> simp <;> linarith
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp at h0 h1 h2
      exact ⟨by linarith, by linarith, by linarith⟩

theorem union_prismTriangle :
    upperPrismTriangle ∪ lowerPrismTriangle = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (union_subset upperPrismTriangle_subset lowerPrismTriangle_subset) ?_
  rintro ⟨l, t⟩ ⟨⟨hl0, hl1⟩, ht0, ht1⟩
  rcases le_total l t with h | h
  · exact Or.inl ⟨hl0, h, ht1⟩
  · exact Or.inr ⟨ht0, h, hl1⟩

theorem fst_eq_snd_of_mem_inter_prismTriangle {z : ℝ × ℝ}
    (hz : z ∈ upperPrismTriangle ∩ lowerPrismTriangle) : z.1 = z.2 :=
  le_antisymm hz.1.2.1 hz.2.2.1

noncomputable def upperPrismAffine (a c d : F) : (ℝ × ℝ) →ᵃ[ℝ] F :=
  AffineMap.const ℝ (ℝ × ℝ) a +
    ((LinearMap.snd ℝ ℝ ℝ).smulRight (c - a) +
      (LinearMap.fst ℝ ℝ ℝ).smulRight (d - c)).toAffineMap

noncomputable def lowerPrismAffine (a b d : F) : (ℝ × ℝ) →ᵃ[ℝ] F :=
  AffineMap.const ℝ (ℝ × ℝ) a +
    ((LinearMap.fst ℝ ℝ ℝ).smulRight (b - a) +
      (LinearMap.snd ℝ ℝ ℝ).smulRight (d - b)).toAffineMap

theorem upperPrismAffine_apply (a c d : F) (z : ℝ × ℝ) :
    upperPrismAffine a c d z = a + z.2 • (c - a) + z.1 • (d - c) := by
  simp [upperPrismAffine, add_assoc]

theorem lowerPrismAffine_apply (a b d : F) (z : ℝ × ℝ) :
    lowerPrismAffine a b d z = a + z.1 • (b - a) + z.2 • (d - b) := by
  simp [lowerPrismAffine, add_assoc]

open Classical in
noncomputable def prismSquareMap (a b c d : F) : ℝ × ℝ → F :=
  upperPrismTriangle.piecewise (upperPrismAffine a c d) (lowerPrismAffine a b d)

theorem isPiecewiseAffineOn_prismSquareMap (a b c d : F) :
    IsPiecewiseAffineOn (prismSquareMap a b c d) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  classical
  rw [← union_prismTriangle]
  refine IsPiecewiseAffineOn.piecewise_of_isClosed
    (isPiecewiseAffineOn_of_affine_of_isHPolytope _ isHPolytope_upperPrismTriangle)
    (isPiecewiseAffineOn_of_affine_of_isHPolytope _ isHPolytope_lowerPrismTriangle)
    isHPolytope_upperPrismTriangle.isClosed isHPolytope_lowerPrismTriangle.isClosed ?_
  intro z hz
  have h := fst_eq_snd_of_mem_inter_prismTriangle hz
  rw [upperPrismAffine_apply, lowerPrismAffine_apply, h]
  module

theorem prismSquareMap_bottom (a b c d : F) (l : ℝ) :
    prismSquareMap a b c d (l, 0) = a + l • (b - a) := by
  classical
  by_cases h : ((l, (0 : ℝ)) : ℝ × ℝ) ∈ upperPrismTriangle
  · have hl0 : l = 0 := le_antisymm h.2.1 h.1
    rw [prismSquareMap, Set.piecewise_eq_of_mem _ _ _ h, upperPrismAffine_apply, hl0]
    simp
  · rw [prismSquareMap, Set.piecewise_eq_of_notMem _ _ _ h, lowerPrismAffine_apply]
    simp

theorem prismSquareMap_top (a b c d : F) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    prismSquareMap a b c d (l, 1) = c + l • (d - c) := by
  classical
  have h : ((l, (1 : ℝ)) : ℝ × ℝ) ∈ upperPrismTriangle := ⟨hl.1, hl.2, le_rfl⟩
  rw [prismSquareMap, Set.piecewise_eq_of_mem _ _ _ h, upperPrismAffine_apply]
  simp

theorem prismSquareMap_left (a b c d : F) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    prismSquareMap a b c d (0, t) = a + t • (c - a) := by
  classical
  have h : (((0 : ℝ), t) : ℝ × ℝ) ∈ upperPrismTriangle := ⟨le_rfl, ht.1, ht.2⟩
  rw [prismSquareMap, Set.piecewise_eq_of_mem _ _ _ h, upperPrismAffine_apply]
  simp

theorem prismSquareMap_right (a b c d : F) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    prismSquareMap a b c d (1, t) = b + t • (d - b) := by
  classical
  by_cases h : (((1 : ℝ), t) : ℝ × ℝ) ∈ upperPrismTriangle
  · have ht1 : t = 1 := le_antisymm ht.2 h.2.1
    rw [prismSquareMap, Set.piecewise_eq_of_mem _ _ _ h, upperPrismAffine_apply, ht1]
    simp
  · rw [prismSquareMap, Set.piecewise_eq_of_notMem _ _ _ h, lowerPrismAffine_apply]
    simp

theorem prismSquareMap_mem_convexHull (a b c d : F) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    prismSquareMap a b c d z ∈ convexHull ℝ ({a, b, c, d} : Set F) := by
  classical
  by_cases h : z ∈ upperPrismTriangle
  · rw [prismSquareMap, Set.piecewise_eq_of_mem _ _ _ h, upperPrismAffine_apply]
    have key : a + z.2 • (c - a) + z.1 • (d - c)
        = ∑ i : Fin 3, ![1 - z.2, z.2 - z.1, z.1] i • ![a, c, d] i := by
      simp [Fin.sum_univ_three]
      module
    rw [key]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ (fun i _ => ?_)
    · fin_cases i <;> simp <;> linarith [h.1, h.2.1, h.2.2]
    · simp [Fin.sum_univ_three]
    · fin_cases i <;> exact subset_convexHull ℝ _ (by simp)
  · rw [prismSquareMap, Set.piecewise_eq_of_notMem _ _ _ h, lowerPrismAffine_apply]
    have hlow : z ∈ lowerPrismTriangle := by
      have := union_prismTriangle ▸ hz
      exact this.resolve_left h
    have key : a + z.1 • (b - a) + z.2 • (d - b)
        = ∑ i : Fin 3, ![1 - z.1, z.1 - z.2, z.2] i • ![a, b, d] i := by
      simp [Fin.sum_univ_three]
      module
    rw [key]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ (fun i _ => ?_)
    · fin_cases i <;> simp <;> linarith [hlow.1, hlow.2.1, hlow.2.2]
    · simp [Fin.sum_univ_three]
    · fin_cases i <;> exact subset_convexHull ℝ _ (by simp)

noncomputable def stripToSquare (p q : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  AffineMap.const ℝ (ℝ × ℝ) (-(p / (q - p)), 0) +
    (LinearMap.prod ((q - p)⁻¹ • LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)).toAffineMap

theorem stripToSquare_apply (p q : ℝ) (z : ℝ × ℝ) :
    stripToSquare p q z = ((z.1 - p) / (q - p), z.2) := by
  simp [stripToSquare, Prod.ext_iff, sub_div]
  ring

noncomputable def prismStripMap (p q : ℝ) (a b c d : F) : ℝ × ℝ → F :=
  fun z => prismSquareMap a b c d (stripToSquare p q z)

theorem preimage_stripToSquare {p q : ℝ} (hpq : p < q) :
    stripToSquare p q ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Icc p q ×ˢ Icc (0 : ℝ) 1 := by
  have hd : (0 : ℝ) < q - p := by linarith
  ext z
  rw [mem_preimage, stripToSquare_apply]
  simp only [Set.mem_prod, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [le_div_iff₀ hd] at h1
    rw [div_le_one hd] at h2
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, ?_⟩, h3⟩
    · rw [le_div_iff₀ hd]; linarith
    · rw [div_le_one hd]; linarith

theorem isPiecewiseAffineOn_prismStripMap {p q : ℝ} (hpq : p < q) (a b c d : F) :
    IsPiecewiseAffineOn (prismStripMap p q a b c d) (Icc p q ×ˢ Icc (0 : ℝ) 1) := by
  have h := (isPiecewiseAffineOn_prismSquareMap a b c d).comp
    (isPiecewiseAffineOn_of_affine (stripToSquare p q) isOpen_univ)
  rwa [univ_inter, preimage_stripToSquare hpq] at h

theorem prismStripMap_bottom {p q : ℝ} (a b c d : F) (x : ℝ) :
    prismStripMap p q a b c d (x, 0) = a + ((x - p) / (q - p)) • (b - a) := by
  rw [prismStripMap, stripToSquare_apply]
  exact prismSquareMap_bottom a b c d _

theorem prismStripMap_top {p q : ℝ} (a b c d : F) {x : ℝ} (hx : x ∈ Icc p q) (hpq : p < q) :
    prismStripMap p q a b c d (x, 1) = c + ((x - p) / (q - p)) • (d - c) := by
  have hd : (0 : ℝ) < q - p := by linarith
  rw [prismStripMap, stripToSquare_apply]
  exact prismSquareMap_top a b c d
    ⟨by rw [le_div_iff₀ hd]; linarith [hx.1], by rw [div_le_one hd]; linarith [hx.2]⟩

theorem prismStripMap_left {p q : ℝ} (a b c d : F) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    prismStripMap p q a b c d (p, t) = a + t • (c - a) := by
  rw [prismStripMap, stripToSquare_apply]
  simpa using prismSquareMap_left a b c d ht

theorem prismStripMap_right {p q : ℝ} (hpq : p < q) (a b c d : F) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : prismStripMap p q a b c d (q, t) = b + t • (d - b) := by
  have hd : (q : ℝ) - p ≠ 0 := by linarith
  rw [prismStripMap, stripToSquare_apply]
  simpa [div_self hd] using prismSquareMap_right a b c d ht

theorem prismStripMap_mem_convexHull {p q : ℝ} (hpq : p < q) (a b c d : F) {z : ℝ × ℝ}
    (hz : z ∈ Icc p q ×ˢ Icc (0 : ℝ) 1) :
    prismStripMap p q a b c d z ∈ convexHull ℝ ({a, b, c, d} : Set F) := by
  refine prismSquareMap_mem_convexHull a b c d ?_
  rw [← preimage_stripToSquare hpq] at hz
  exact hz

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PrismMap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PrismInterval.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def verticalPrismAffine (a c : F) : (ℝ × ℝ) →ᵃ[ℝ] F :=
  AffineMap.const ℝ (ℝ × ℝ) a + ((LinearMap.snd ℝ ℝ ℝ).smulRight (c - a)).toAffineMap

theorem verticalPrismAffine_apply (a c : F) (z : ℝ × ℝ) :
    verticalPrismAffine a c z = a + z.2 • (c - a) := by
  simp [verticalPrismAffine]

theorem verticalPrismAffine_mem_convexHull (a c : F) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1)
    (S : Set F) (ha : a ∈ S) (hc : c ∈ S) :
    verticalPrismAffine a c z ∈ convexHull ℝ S := by
  rw [verticalPrismAffine_apply]
  have key : a + z.2 • (c - a) = (1 - z.2) • a + z.2 • c := by module
  rw [key]
  exact (convex_convexHull ℝ S) (subset_convexHull ℝ S ha) (subset_convexHull ℝ S hc)
    (by linarith [hz.2]) hz.1 (by ring)

theorem le_of_forall_lt_succ {s : ℕ → ℝ} {n : ℕ} (hmono : ∀ i < n, s i < s (i + 1)) :
    ∀ j, j ≤ n → ∀ i, i ≤ j → s i ≤ s j := by
  intro j
  induction j with
  | zero => intro _ i hi; rw [Nat.le_zero.mp hi]
  | succ j ih =>
    intro hj i hi
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) i (by omega)).trans (hmono j (by omega)).le
    · rw [Nat.le_antisymm hi h]

theorem mem_Icc_of_forall_lt_succ {s : ℕ → ℝ} {n : ℕ} (hmono : ∀ i < n, s i < s (i + 1))
    (hs0 : s 0 = 0) (hsn : s n = 1) {i : ℕ} (hi : i ≤ n) : s i ∈ Icc (0 : ℝ) 1 :=
  ⟨hs0 ▸ le_of_forall_lt_succ hmono i hi 0 (Nat.zero_le i),
    hsn ▸ le_of_forall_lt_succ hmono n le_rfl i hi⟩

open Classical in
theorem exists_isPiecewiseAffineOn_prism_of_partition {f g : ℝ → F} {n : ℕ} {s : ℕ → ℝ}
    (hs0 : s 0 = 0) (hsn : s n = 1) (hmono : ∀ i < n, s i < s (i + 1))
    (hf : ∀ i < n, ∀ x ∈ Icc (s i) (s (i + 1)),
      f x = f (s i) + ((x - s i) / (s (i + 1) - s i)) • (f (s (i + 1)) - f (s i)))
    (hg : ∀ i < n, ∀ x ∈ Icc (s i) (s (i + 1)),
      g x = g (s i) + ((x - s i) / (s (i + 1) - s i)) • (g (s (i + 1)) - g (s i))) :
    ∃ Φ : ℝ × ℝ → F, IsPiecewiseAffineOn Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 0) = f x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 1) = g x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = f 0 + t • (g 0 - f 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (1, t) = f 1 + t • (g 1 - f 1)) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∃ i, i < n ∧
        Φ z ∈ convexHull ℝ ({f (s i), f (s (i + 1)), g (s i), g (s (i + 1))} : Set F)) := by
  classical
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [hs0] at hsn; norm_num at hsn
    · exact h
  have hs_nonneg : ∀ k, k ≤ n → 0 ≤ s k :=
    fun k hk => hs0 ▸ le_of_forall_lt_succ hmono k hk 0 (Nat.zero_le k)
  have key : ∀ k, k ≤ n → ∃ Φ : ℝ × ℝ → F,
      IsPiecewiseAffineOn Φ (Icc (0 : ℝ) (s k) ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) (s k), Φ (x, 0) = f x) ∧
      (∀ x ∈ Icc (0 : ℝ) (s k), Φ (x, 1) = g x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = f 0 + t • (g 0 - f 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (s k, t) = f (s k) + t • (g (s k) - f (s k))) ∧
      (∀ z ∈ Icc (0 : ℝ) (s k) ×ˢ Icc (0 : ℝ) 1, ∃ i, i < n ∧
        Φ z ∈ convexHull ℝ ({f (s i), f (s (i + 1)), g (s i), g (s (i + 1))} : Set F)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨verticalPrismAffine (f 0) (g 0),
        isPiecewiseAffineOn_of_affine_of_isHPolytope _ (isHPolytope_Icc.prod isHPolytope_Icc),
        ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hx0 : x = 0 := le_antisymm (by rw [← hs0]; exact hx.2) hx.1
        rw [verticalPrismAffine_apply, hx0]
        simp
      · intro x hx
        have hx0 : x = 0 := le_antisymm (by rw [← hs0]; exact hx.2) hx.1
        rw [verticalPrismAffine_apply, hx0]
        simp
      · intro t _
        rw [verticalPrismAffine_apply]
      · intro t _
        rw [verticalPrismAffine_apply, hs0]
      · intro z hz
        refine ⟨0, hn, verticalPrismAffine_mem_convexHull _ _ hz.2 _ ?_ ?_⟩
        · rw [← hs0]; exact mem_insert _ _
        · rw [← hs0]; exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))
    | succ k ih =>
      intro hk
      obtain ⟨Φ, hPA, hbot, htop, hleft, hright, himg⟩ := ih (by omega)
      have hkn : k < n := by omega
      have hlt : s k < s (k + 1) := hmono k hkn
      have hk0 : 0 ≤ s k := hs_nonneg k (by omega)
      have hAB : Icc (0 : ℝ) (s k) ×ˢ Icc (0 : ℝ) 1 ∪ Icc (s k) (s (k + 1)) ×ˢ Icc (0 : ℝ) 1
          = Icc (0 : ℝ) (s (k + 1)) ×ˢ Icc (0 : ℝ) 1 := by
        rw [← union_prod, Icc_union_Icc_eq_Icc hk0 hlt.le]
      have heq : EqOn Φ (prismStripMap (s k) (s (k + 1)) (f (s k)) (f (s (k + 1)))
          (g (s k)) (g (s (k + 1))))
          (Icc (0 : ℝ) (s k) ×ˢ Icc (0 : ℝ) 1 ∩ Icc (s k) (s (k + 1)) ×ˢ Icc (0 : ℝ) 1) := by
        rintro ⟨x, t⟩ ⟨⟨⟨hx1, hx2⟩, ht⟩, ⟨hx3, _⟩⟩
        have hxk : x = s k := le_antisymm hx2 hx3.1
        subst hxk
        rw [hright t ht, prismStripMap_left _ _ _ _ ht]
      set Ψ := prismStripMap (s k) (s (k + 1)) (f (s k)) (f (s (k + 1))) (g (s k))
        (g (s (k + 1))) with hΨdef
      set A : Set (ℝ × ℝ) := Icc (0 : ℝ) (s k) ×ˢ Icc (0 : ℝ) 1 with hAdef
      set G : ℝ × ℝ → F :=
        @Set.piecewise (ℝ × ℝ) (fun _ => F) A Φ Ψ (fun j => Classical.propDecidable _) with hGdef
      have hGmem : ∀ z ∈ A, G z = Φ z := by
        intro z hz
        rw [hGdef]
        exact ite_eq_left hz
      have hGnot : ∀ z ∉ A, G z = Ψ z := by
        intro z hz
        rw [hGdef]
        exact ite_eq_right hz
      refine ⟨G, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hAB]
        exact hPA.piecewise_of_isClosed (isPiecewiseAffineOn_prismStripMap hlt _ _ _ _)
          (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc) heq
      · intro x hx
        by_cases hxk : x ≤ s k
        · rw [hGmem _ ⟨⟨hx.1, hxk⟩, le_rfl, zero_le_one⟩]
          exact hbot x ⟨hx.1, hxk⟩
        · rw [hGnot _ (fun h => hxk h.1.2), hΨdef, prismStripMap_bottom]
          exact (hf k hkn x ⟨le_of_not_ge hxk, hx.2⟩).symm
      · intro x hx
        by_cases hxk : x ≤ s k
        · rw [hGmem _ ⟨⟨hx.1, hxk⟩, zero_le_one, le_rfl⟩]
          exact htop x ⟨hx.1, hxk⟩
        · rw [hGnot _ (fun h => hxk h.1.2), hΨdef,
            prismStripMap_top _ _ _ _ ⟨le_of_not_ge hxk, hx.2⟩ hlt]
          exact (hg k hkn x ⟨le_of_not_ge hxk, hx.2⟩).symm
      · intro t ht
        rw [hGmem _ ⟨⟨le_rfl, hk0⟩, ht⟩]
        exact hleft t ht
      · intro t ht
        rw [hGnot _ (fun h => absurd h.1.2 (not_le.mpr hlt)), hΨdef,
          prismStripMap_right hlt _ _ _ _ ht]
      · intro z hz
        by_cases hzA : z ∈ A
        · rw [hGmem _ hzA]
          exact himg z hzA
        · rw [hGnot _ hzA, hΨdef]
          refine ⟨k, hkn, prismStripMap_mem_convexHull hlt _ _ _ _ ?_⟩
          rw [← hAB] at hz
          exact hz.resolve_left hzA
  obtain ⟨Φ, hPA, hbot, htop, hleft, hright, himg⟩ := key n le_rfl
  rw [hsn] at hPA hbot htop hright himg
  exact ⟨Φ, hPA, hbot, htop, hleft, hright, himg⟩

theorem mapsTo_of_forall_mem_convexHull_cell {Φ : ℝ × ℝ → F} {S : Set F} (hS : Convex ℝ S)
    {n : ℕ} {s : ℕ → ℝ} {f g : ℝ → F}
    (himg : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∃ i, i < n ∧
      Φ z ∈ convexHull ℝ ({f (s i), f (s (i + 1)), g (s i), g (s (i + 1))} : Set F))
    (hcell : ∀ i < n, f (s i) ∈ S ∧ f (s (i + 1)) ∈ S ∧ g (s i) ∈ S ∧ g (s (i + 1)) ∈ S) :
    MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) S := by
  intro z hz
  obtain ⟨i, hi, hmem⟩ := himg z hz
  obtain ⟨h1, h2, h3, h4⟩ := hcell i hi
  have hsub : ({f (s i), f (s (i + 1)), g (s i), g (s (i + 1))} : Set F) ⊆ S := by
    rintro y (rfl | rfl | rfl | rfl) <;> assumption
  exact hS.convexHull_subset_iff.mpr hsub hmem

open Classical in
theorem exists_isPiecewiseAffineOn_prism_of_partition_of_loop {f g : ℝ → F} {n : ℕ} {s : ℕ → ℝ}
    (hs0 : s 0 = 0) (hsn : s n = 1) (hmono : ∀ i < n, s i < s (i + 1))
    (hf : ∀ i < n, ∀ x ∈ Icc (s i) (s (i + 1)),
      f x = f (s i) + ((x - s i) / (s (i + 1) - s i)) • (f (s (i + 1)) - f (s i)))
    (hg : ∀ i < n, ∀ x ∈ Icc (s i) (s (i + 1)),
      g x = g (s i) + ((x - s i) / (s (i + 1) - s i)) • (g (s (i + 1)) - g (s i)))
    (hfloop : f 0 = f 1) (hgloop : g 0 = g 1) :
    ∃ Φ : ℝ × ℝ → F, IsPiecewiseAffineOn Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 0) = f x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 1) = g x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = Φ (1, t)) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∃ i, i < n ∧
        Φ z ∈ convexHull ℝ ({f (s i), f (s (i + 1)), g (s i), g (s (i + 1))} : Set F)) := by
  obtain ⟨Φ, hPA, hbot, htop, hleft, hright, himg⟩ :=
    exists_isPiecewiseAffineOn_prism_of_partition hs0 hsn hmono hf hg
  refine ⟨Φ, hPA, hbot, htop, fun t ht => ?_, himg⟩
  rw [hleft t ht, hright t ht, hfloop, hgloop]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PrismInterval.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PrismHomotopy.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_isPiecewiseAffineOn_prism {f g : ℝ → F}
    (hf : IsPiecewiseAffineOn f (Icc (0 : ℝ) 1)) (hg : IsPiecewiseAffineOn g (Icc (0 : ℝ) 1)) :
    ∃ (n : ℕ) (s : ℕ → ℝ) (Φ : ℝ × ℝ → F), s 0 = 0 ∧ s n = 1 ∧ (∀ i < n, s i < s (i + 1)) ∧
      IsPiecewiseAffineOn Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 0) = f x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 1) = g x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = f 0 + t • (g 0 - f 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (1, t) = f 1 + t • (g 1 - f 1)) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∃ i, i < n ∧
        Φ z ∈ convexHull ℝ ({f (s i), f (s (i + 1)), g (s i), g (s (i + 1))} : Set F)) := by
  obtain ⟨n, s, hs0, hsn, hmono, -, -, -, hfaff, hgaff⟩ :=
    exists_partition_affineOn_two hf hg (δ := 1) one_pos ∅ (by simp)
  obtain ⟨Φ, hPA, hbot, htop, hleft, hright, himg⟩ :=
    exists_isPiecewiseAffineOn_prism_of_partition hs0 hsn hmono hfaff hgaff
  exact ⟨n, s, Φ, hs0, hsn, hmono, hPA, hbot, htop, hleft, hright, himg⟩

theorem exists_isPiecewiseAffineOn_prism_mapsTo {f g : ℝ → F} {S : Set F} (hS : Convex ℝ S)
    (hf : IsPiecewiseAffineOn f (Icc (0 : ℝ) 1)) (hg : IsPiecewiseAffineOn g (Icc (0 : ℝ) 1))
    (hfS : MapsTo f (Icc (0 : ℝ) 1) S) (hgS : MapsTo g (Icc (0 : ℝ) 1) S) :
    ∃ Φ : ℝ × ℝ → F, IsPiecewiseAffineOn Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) S ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 0) = f x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 1) = g x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = f 0 + t • (g 0 - f 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (1, t) = f 1 + t • (g 1 - f 1)) := by
  obtain ⟨n, s, Φ, hs0, hsn, hmono, hPA, hbot, htop, hleft, hright, himg⟩ :=
    exists_isPiecewiseAffineOn_prism hf hg
  have hsmem : ∀ i, i ≤ n → s i ∈ Icc (0 : ℝ) 1 :=
    fun i hi => mem_Icc_of_forall_lt_succ hmono hs0 hsn hi
  refine ⟨Φ, hPA, ?_, hbot, htop, hleft, hright⟩
  refine mapsTo_of_forall_mem_convexHull_cell hS himg (fun i hi => ⟨?_, ?_, ?_, ?_⟩)
  · exact hfS (hsmem i (by omega))
  · exact hfS (hsmem (i + 1) (by omega))
  · exact hgS (hsmem i (by omega))
  · exact hgS (hsmem (i + 1) (by omega))

theorem exists_isPiecewiseAffineOn_annulus_of_partition (L : Geometry.SimplicialComplex ℝ F)
    {f g : ℝ → F} {n : ℕ} {s : ℕ → ℝ}
    (hs0 : s 0 = 0) (hsn : s n = 1) (hmono : ∀ i < n, s i < s (i + 1))
    (hfaff : ∀ i < n, ∀ x ∈ Icc (s i) (s (i + 1)),
      f x = f (s i) + ((x - s i) / (s (i + 1) - s i)) • (f (s (i + 1)) - f (s i)))
    (hgaff : ∀ i < n, ∀ x ∈ Icc (s i) (s (i + 1)),
      g x = g (s i) + ((x - s i) / (s (i + 1) - s i)) • (g (s (i + 1)) - g (s i)))
    (hfloop : f 0 = f 1) (hgloop : g 0 = g 1)
    (hface : ∀ i < n, ∃ u ∈ L.faces,
      ({f (s i), f (s (i + 1)), g (s i), g (s (i + 1))} : Set F) ⊆ convexHull ℝ (u : Set F)) :
    ∃ Φ : ℝ × ℝ → F, IsPiecewiseAffineOn Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) L.space ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 0) = f x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 1) = g x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = Φ (1, t)) := by
  obtain ⟨Φ, hPA, hbot, htop, hsides, himg⟩ :=
    exists_isPiecewiseAffineOn_prism_of_partition_of_loop hs0 hsn hmono hfaff hgaff hfloop hgloop
  refine ⟨Φ, hPA, ?_, hbot, htop, hsides⟩
  intro z hz
  obtain ⟨i, hi, hmem⟩ := himg z hz
  obtain ⟨u, hu, hsub⟩ := hface i hi
  exact L.convexHull_subset_space hu
    ((convex_convexHull ℝ (u : Set F)).convexHull_subset_iff.mpr hsub hmem)

theorem exists_face_of_cell_of_mem_convexHull_carrierFace (L : Geometry.SimplicialComplex ℝ F)
    {f g : ℝ → F} {n : ℕ} {s : ℕ → ℝ}
    (hcell : ∀ i < n, ∃ u ∈ L.faces, ∀ x ∈ Icc (s i) (s (i + 1)), f x ∈ convexHull ℝ (u : Set F))
    (happrox : ∀ i < n, ∀ x ∈ Icc (s i) (s (i + 1)),
      g x ∈ convexHull ℝ ((carrierFace L (f x) : Finset F) : Set F))
    (hmono : ∀ i < n, s i < s (i + 1)) :
    ∀ i < n, ∃ u ∈ L.faces,
      ({f (s i), f (s (i + 1)), g (s i), g (s (i + 1))} : Set F) ⊆ convexHull ℝ (u : Set F) := by
  intro i hi
  obtain ⟨u, hu, hfu⟩ := hcell i hi
  have hle := (hmono i hi).le
  have hfi : f (s i) ∈ convexHull ℝ (u : Set F) := hfu _ ⟨le_rfl, hle⟩
  have hfi1 : f (s (i + 1)) ∈ convexHull ℝ (u : Set F) := hfu _ ⟨hle, le_rfl⟩
  have hcarrier : ∀ x ∈ Icc (s i) (s (i + 1)),
      g x ∈ convexHull ℝ (u : Set F) := by
    intro x hx
    have hfx : f x ∈ L.space := L.convexHull_subset_space hu (hfu x hx)
    have hsub : carrierFace L (f x) ⊆ u := carrierFace_subset hfx hu (hfu x hx)
    exact convexHull_mono (Finset.coe_subset.mpr hsub) (happrox i hi x hx)
  refine ⟨u, hu, ?_⟩
  rintro y (rfl | rfl | rfl | rfl)
  · exact hfi
  · exact hfi1
  · exact hcarrier _ ⟨le_rfl, hle⟩
  · exact hcarrier _ ⟨hle, le_rfl⟩

theorem exists_isPiecewiseAffineOn_prism_mapsTo_space (L : Geometry.SimplicialComplex ℝ F)
    {f g : ℝ → F} (hf : IsPiecewiseAffineOn f (Icc (0 : ℝ) 1))
    (hg : IsPiecewiseAffineOn g (Icc (0 : ℝ) 1)) {δ : ℝ} (hδ : 0 < δ)
    (T : Finset ℝ) (hT : ∀ x ∈ T, x ∈ Icc (0 : ℝ) 1)
    (hface : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a < δ →
      (∀ x ∈ T, ¬(a < x ∧ x < b)) →
      ∃ u ∈ L.faces, ({f a, f b, g a, g b} : Set F) ⊆ convexHull ℝ (u : Set F)) :
    ∃ Φ : ℝ × ℝ → F, IsPiecewiseAffineOn Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) L.space ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 0) = f x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 1) = g x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = f 0 + t • (g 0 - f 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (1, t) = f 1 + t • (g 1 - f 1)) := by
  obtain ⟨n, s, hs0, hsn, hmono, hmesh, -, hgap, hfaff, hgaff⟩ :=
    exists_partition_affineOn_two hf hg hδ T hT
  obtain ⟨Φ, hPA, hbot, htop, hleft, hright, himg⟩ :=
    exists_isPiecewiseAffineOn_prism_of_partition hs0 hsn hmono hfaff hgaff
  refine ⟨Φ, hPA, ?_, hbot, htop, hleft, hright⟩
  intro z hz
  obtain ⟨i, hi, hmem⟩ := himg z hz
  obtain ⟨u, hu, hsub⟩ := hface (s i) (mem_Icc_of_forall_lt_succ hmono hs0 hsn (by omega))
    (s (i + 1)) (mem_Icc_of_forall_lt_succ hmono hs0 hsn (by omega)) (hmono i hi).le
    (hmesh i hi) (hgap i hi)
  exact L.convexHull_subset_space hu
    ((convex_convexHull ℝ (u : Set F)).convexHull_subset_iff.mpr hsub hmem)

theorem exists_isPiecewiseAffineOn_annulus_mapsTo_space (L : Geometry.SimplicialComplex ℝ F)
    {f g : ℝ → F} (hf : IsPiecewiseAffineOn f (Icc (0 : ℝ) 1))
    (hg : IsPiecewiseAffineOn g (Icc (0 : ℝ) 1)) (hfloop : f 0 = f 1) (hgloop : g 0 = g 1)
    {δ : ℝ} (hδ : 0 < δ) (T : Finset ℝ) (hT : ∀ x ∈ T, x ∈ Icc (0 : ℝ) 1)
    (hface : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a < δ →
      (∀ x ∈ T, ¬(a < x ∧ x < b)) →
      ∃ u ∈ L.faces, ({f a, f b, g a, g b} : Set F) ⊆ convexHull ℝ (u : Set F)) :
    ∃ Φ : ℝ × ℝ → F, IsPiecewiseAffineOn Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) L.space ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 0) = f x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 1) = g x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = Φ (1, t)) := by
  obtain ⟨Φ, hPA, hmaps, hbot, htop, hleft, hright⟩ :=
    exists_isPiecewiseAffineOn_prism_mapsTo_space L hf hg hδ T hT hface
  refine ⟨Φ, hPA, hmaps, hbot, htop, fun t ht => ?_⟩
  rw [hleft t ht, hright t ht, hfloop, hgloop]

noncomputable def heightRescale (h : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  (LinearMap.prod (LinearMap.fst ℝ ℝ ℝ) (h⁻¹ • LinearMap.snd ℝ ℝ ℝ)).toAffineMap

theorem heightRescale_apply (h : ℝ) (z : ℝ × ℝ) : heightRescale h z = (z.1, z.2 / h) := by
  simp [heightRescale, div_eq_inv_mul]

theorem preimage_heightRescale {h : ℝ} (hh : 0 < h) :
    heightRescale h ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) h := by
  ext z
  rw [mem_preimage, heightRescale_apply]
  simp only [Set.mem_prod, mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [le_div_iff₀ hh] at h2
    rw [div_le_one hh] at h3
    exact ⟨h1, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · rw [le_div_iff₀ hh]; linarith
    · rw [div_le_one hh]; linarith

theorem exists_isPiecewiseAffineOn_prism_height_mapsTo_space
    (L : Geometry.SimplicialComplex ℝ F) {f g : ℝ → F}
    (hf : IsPiecewiseAffineOn f (Icc (0 : ℝ) 1)) (hg : IsPiecewiseAffineOn g (Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 < δ) (T : Finset ℝ) (hT : ∀ x ∈ T, x ∈ Icc (0 : ℝ) 1)
    (hface : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a < δ →
      (∀ x ∈ T, ¬(a < x ∧ x < b)) →
      ∃ u ∈ L.faces, ({f a, f b, g a, g b} : Set F) ⊆ convexHull ℝ (u : Set F))
    {h : ℝ} (hh : 0 < h) :
    ∃ Φ : ℝ × ℝ → F, IsPiecewiseAffineOn Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) h) ∧
      MapsTo Φ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) h) L.space ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, 0) = f x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, Φ (x, h) = g x) := by
  obtain ⟨Φ₀, hPA, hmaps, hbot, htop, -, -⟩ :=
    exists_isPiecewiseAffineOn_prism_mapsTo_space L hf hg hδ T hT hface
  refine ⟨Φ₀ ∘ heightRescale h, ?_, ?_, ?_, ?_⟩
  · have hc := hPA.comp (isPiecewiseAffineOn_of_affine (heightRescale h) isOpen_univ)
    rwa [univ_inter, preimage_heightRescale hh] at hc
  · intro z hz
    refine hmaps ?_
    rw [← preimage_heightRescale hh] at hz
    exact hz
  · intro x hx
    have hz : heightRescale h (x, 0) = (x, 0) := by rw [heightRescale_apply]; simp
    rw [Function.comp_apply, hz]
    exact hbot x hx
  · intro x hx
    have hz : heightRescale h (x, h) = (x, 1) := by
      rw [heightRescale_apply]
      simp [div_self (ne_of_gt hh)]
    rw [Function.comp_apply, hz]
    exact htop x hx

open Classical in
theorem exists_isPiecewiseAffineOn_glue_prism_collar (L : Geometry.SimplicialComplex ℝ F)
    {G : ℝ × ℝ → F} (hG : IsPiecewiseAffineOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hGL : MapsTo G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) L.space)
    {f : ℝ → F} (hf : IsPiecewiseAffineOn f (Icc (0 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (T : Finset ℝ) (hT : ∀ x ∈ T, x ∈ Icc (0 : ℝ) 1)
    (hface : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a < δ →
      (∀ x ∈ T, ¬(a < x ∧ x < b)) →
      ∃ u ∈ L.faces,
        ({f a, f b, G (a, ε), G (b, ε)} : Set F) ⊆ convexHull ℝ (u : Set F)) :
    ∃ g : ℝ × ℝ → F, IsPiecewiseAffineOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) L.space ∧
      (∀ x ∈ Icc (0 : ℝ) 1, g (x, 0) = f x) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc ε 1, g z = G z) := by
  classical
  have hslice : IsPiecewiseAffineOn (fun x : ℝ => G (x, ε)) (Icc (0 : ℝ) 1) := by
    have haff : IsPiecewiseAffineOn
        (fun x : ℝ => ((x, ε) : ℝ × ℝ)) (univ : Set ℝ) :=
      (isPiecewiseAffineOn_of_affine
        (AffineMap.const ℝ ℝ ((0 : ℝ), ε) + ((LinearMap.id).prod 0).toAffineMap)
        isOpen_univ).congr (fun x _ => by simp)
    have hc := hG.comp haff
    have hset : (univ : Set ℝ) ∩ (fun x : ℝ => ((x, ε) : ℝ × ℝ)) ⁻¹'
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 := by
      ext x
      simp only [univ_inter, mem_preimage, Set.mem_prod, mem_Icc]
      exact ⟨fun h => h.1, fun h => ⟨h, hε.le, hε1⟩⟩
    rwa [hset] at hc
  obtain ⟨Φ, hPAΦ, hmapsΦ, hbotΦ, htopΦ⟩ :=
    exists_isPiecewiseAffineOn_prism_height_mapsTo_space L hf hslice hδ T hT hface hε
  have hGupper : IsPiecewiseAffineOn G (Icc (0 : ℝ) 1 ×ˢ Icc ε 1) :=
    hG.mono_of_isPolyhedron (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron
      (prod_mono_right (Icc_subset_Icc hε.le le_rfl))
  have hunion : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ε ∪ Icc (0 : ℝ) 1 ×ˢ Icc ε 1
      = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [← prod_union, Icc_union_Icc_eq_Icc hε.le hε1]
  have heq : EqOn Φ G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ε ∩ Icc (0 : ℝ) 1 ×ˢ Icc ε 1) := by
    rintro ⟨x, t⟩ ⟨⟨hx, -, ht2⟩, -, ht3, -⟩
    have hte : t = ε := le_antisymm ht2 ht3
    subst hte
    exact htopΦ x hx
  set g : ℝ × ℝ → F :=
    @Set.piecewise (ℝ × ℝ) (fun _ => F) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ε) Φ G
      (fun j => Classical.propDecidable _) with hgdef
  have hgmem : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ε, g z = Φ z := by
    intro z hz
    rw [hgdef]
    exact ite_eq_left hz
  have hgnot : ∀ z ∉ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ε, g z = G z := by
    intro z hz
    rw [hgdef]
    exact ite_eq_right hz
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [← hunion]
    exact hPAΦ.piecewise_of_isClosed hGupper (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc) heq
  · intro z hz
    by_cases hzc : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ε
    · rw [hgmem _ hzc]
      exact hmapsΦ hzc
    · rw [hgnot _ hzc]
      exact hGL hz
  · intro x hx
    rw [hgmem _ ⟨hx, le_rfl, hε.le⟩]
    exact hbotΦ x hx
  · rintro ⟨x, t⟩ ⟨hx, ht1, ht2⟩
    by_cases hzc : ((x, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ε
    · rw [hgmem _ hzc]
      have hte : t = ε := le_antisymm hzc.2.2 ht1
      subst hte
      exact htopΦ x hx
    · rw [hgnot _ hzc]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PrismHomotopy.lean ======
