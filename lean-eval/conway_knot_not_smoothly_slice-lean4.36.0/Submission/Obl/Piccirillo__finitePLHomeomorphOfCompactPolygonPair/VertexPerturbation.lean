import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SimplicialPairs
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.LipschitzSelection
import Submission.Lib.PolygonalMoves

open Set Geometry LeanEval.KnotTheory Submission.Lib.PolygonalMoves
open Submission.Lib.PolyhedralPairs (solid)
open scoped Topology NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open SimplicialPairs

/-- The piecewise linear coordinate of one interior vertex is globally
Lipschitz after extension by zero outside the triangulated solid. -/
theorem exists_vertex_weight (T : SimplicialComplex ℝ R3) (hfin : T.faces.Finite)
    (b : AffineBasis (Fin 4) ℝ R3) (hD : T.space = solid b) (p : R3)
    (hp : p ∈ interior (solid b)) :
    ∃ (w : R3 → ℝ) (C : ℝ≥0), Realizes T (fun z => if p = z then (1 : ℝ) else 0) w ∧
      EqOn w 0 (solid b)ᶜ ∧ LipschitzWith C w := by
  classical
  let v (z : R3) := if p = z then (1 : ℝ) else 0
  obtain ⟨w,hw,hoff⟩ := exists_supported_realization T v
  rw [hD] at hoff
  have hb : EqOn w 0 (frontier (solid b)) := by
    intro x hx
    obtain ⟨s,hs,hsub,hxs⟩ := exists_boundary_face b T hD hx
    apply hw.on_face hs (A := 0) _ hxs
    intro z hz
    have hne : p ≠ z := fun he => (hsub hz).2 (he ▸ hp)
    simp [v,hne]
  let : Fintype T.faces := hfin.fintype
  choose A hA using fun s : T.faces => hw s.val s.property
  have hspace : (⋃ s : T.faces, convexHull ℝ (s.val : Set R3)) = solid b := by
    rw [← hD]
    ext x
    simp only [mem_iUnion, SimplicialComplex.mem_space_iff]
    exact ⟨fun ⟨s,hx⟩ => ⟨s.val,s.property,hx⟩, fun ⟨s,hs,hx⟩ => ⟨⟨s,hs⟩,hx⟩⟩
  have hwD : ContinuousOn w (solid b) := by
    rw [← hspace]
    apply (locallyFinite_of_finite _).continuousOn_iUnion
    · exact fun s => (s.val.finite_toSet.isCompact_convexHull ℝ).isClosed
    · exact fun s => (A s).continuous_of_finiteDimensional.continuousOn.congr (hA s).2
  have hDclosed := ((finite_range (b : Fin 4 → R3)).isCompact_convexHull ℝ).isClosed
  have hc : Continuous w := by
    have hout : EqOn w 0 (interior (solid b))ᶜ := by
      intro x hx
      by_cases h : x ∈ solid b
      · exact hb ⟨subset_closure h,hx⟩
      · exact hoff h
    have hU : solid b ∪ (interior (solid b))ᶜ = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases h : x ∈ interior (solid b)
      · exact Or.inl (interior_subset h)
      · exact Or.inr h
    apply continuousOn_univ.mp
    rw [← hU]
    exact hwD.union_of_isClosed (continuousOn_const.congr hout) hDclosed isOpen_interior.isClosed_compl
  let F := insert (0 : R3 →ᵃ[ℝ] ℝ) (Finset.univ.image A)
  obtain ⟨C,hC⟩ := lipschitz_of_affine_formulas w hc F (fun x => by
    by_cases hx : x ∈ solid b
    · obtain ⟨s,hs,hxs⟩ := SimplicialComplex.mem_space_iff.mp (hD ▸ hx)
      let i : T.faces := ⟨s,hs⟩
      exact ⟨A i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)), (hA i).2 hxs⟩
    · exact ⟨0, Finset.mem_insert_self .., hoff hx⟩)
  exact ⟨w,C,hw,hoff,hC⟩

private theorem affine_sum_apply {ι : Type*} (F : Finset ι) (g : ι → R3 →ᵃ[ℝ] R3) (x : R3) :
    (∑ i ∈ F, g i) x = ∑ i ∈ F, g i x := by
  let ev : (R3 →ᵃ[ℝ] R3) →+ R3 := ⟨⟨fun A => A x, rfl⟩, fun _ _ => rfl⟩
  exact map_sum ev g F

/-- Small simultaneous displacements of any finite set of interior vertices
extend to a compactly supported finite PL homeomorphism. The extension
interpolates the displaced vertices on each original simplex. -/
theorem small_vertex_displacements (T : SimplicialComplex ℝ R3) (hfin : T.faces.Finite)
    (b : AffineBasis (Fin 4) ℝ R3) (hD : T.space = solid b) (S : Finset R3)
    (hS : (S : Set R3) ⊆ interior (solid b)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : R3 → R3, (∀ z ∈ S, ‖d z‖ < ε) →
      ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g id (solid b)ᶜ ∧
        Realizes T (fun z => z + if z ∈ S then d z else 0) g := by
  classical
  choose w C hw hoff hlip using fun i : S => exists_vertex_weight T hfin b hD i.val (hS i.property)
  let L := ∑ i, C i
  let δ : ℝ≥0 := (L + 1)⁻¹
  refine ⟨δ, by dsimp [δ]; positivity, fun d hd => ?_⟩
  let D (x : R3) := ∑ i : S, w i x • d i.val
  let M := ∑ i : S, C i * ‖d i.val‖₊
  have hM : M < 1 := by
    have hsmall : M ≤ L * δ := by
      change ∑ i : S, C i * ‖d i.val‖₊ ≤ (∑ i : S, C i) * δ
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (show ‖d i.val‖₊ ≤ δ from (hd i.val i.property).le) zero_le)
    exact hsmall.trans_lt (by dsimp [δ]; rw [mul_inv_lt_iff₀ (by positivity)]; simp)
  have hLip : LipschitzWith M D := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖(∑ i : S, w i x • d i.val) - ∑ i : S, w i y • d i.val‖ ≤ (M : ℝ) * dist x y
    simp only [← Finset.sum_sub_distrib, ← sub_smul, M, NNReal.coe_sum, NNReal.coe_mul, coe_nnNorm, Finset.sum_mul]
    apply norm_sum_le_of_le
    intro i _
    rw [norm_smul, mul_right_comm]
    have hi : ‖w i x - w i y‖ ≤ C i * dist x y := by
      simpa only [Real.dist_eq, Real.norm_eq_abs] using (hlip i).dist_le_mul x y
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  let f (x : R3) := x + D x
  let I := ContinuousLinearEquiv.refl ℝ R3
  have happ : ApproximatesLinearOn f (I : R3 →L[ℝ] R3) univ M := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
    have heq : f - ⇑(I : R3 →L[ℝ] R3) = D := by
      funext x
      change x + D x - x = _
      abel
    rw [heq]
    exact hLip.lipschitzOnWith
  let g := happ.toHomeomorph f (Or.inr (by
    change M < ‖ContinuousLinearMap.id ℝ R3‖₊⁻¹
    simpa using hM))
  have hg (x : R3) : g x = x + D x := rfl
  have hgoff : EqOn g id (solid b)ᶜ := by
    intro x hx
    simp [hg, D, fun i => (hoff i hx : w i x = 0)]
  have hreal : Realizes T (fun z => z + if z ∈ S then d z else 0) g := by
    intro s hs
    choose A hA using fun i : S => hw i s hs
    let B (i : S) := (AffineMap.lineMap (0 : R3) (d i.val)).comp (A i)
    let G := AffineMap.id ℝ R3 + ∑ i : S, B i
    have hG (x : R3) : G x = x + ∑ i : S, A i x • d i.val := by
      change x + (∑ i : S, B i) x = _
      rw [affine_sum_apply]
      simp [B,AffineMap.lineMap_apply]
    refine ⟨G, ?_, ?_⟩
    · intro x hx
      rw [hG]
      congr 1
      simp only [fun i => (hA i).1 hx, ite_smul, one_smul, zero_smul]
      by_cases hxS : x ∈ S
      · let j : S := ⟨x,hxS⟩
        rw [ite_eq_left hxS, Finset.sum_eq_single j]
        · simp [j]
        · intro i _ hij
          exact ite_eq_right (fun he => hij (Subtype.ext he))
        · simp
      · simp [hxS, fun i : S => (show i.val ≠ x from fun h => hxS (h ▸ i.property))]
    · intro x hx
      rw [hg,hG]
      exact congrArg (x + ·) (Finset.sum_congr rfl (fun i _ => congrArg (· • d i.val) ((hA i).2 hx)))
  refine ⟨g, ?_, hgoff, hreal⟩
  obtain ⟨U,hU,haff⟩ := hreal.affineCoverOn hfin (hD ▸ solid_subset_closure_interior b)
  refine ⟨U, haff, fun x hx => hgoff (fun h => ?_)⟩
  rw [← hD, ← hU] at h
  obtain ⟨s,hs,hxs⟩ := mem_iUnion₂.mp h
  exact hx s hs hxs

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
