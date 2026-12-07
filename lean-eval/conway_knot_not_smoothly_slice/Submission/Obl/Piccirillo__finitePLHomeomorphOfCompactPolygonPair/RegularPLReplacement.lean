import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PiecewiseSmoothApproximation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RegularInverse
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.FiniteChanges
import Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.Displacement

open Set Function LeanEval.KnotTheory Metric
open Submission.Lib.PolygonalMoves Submission.Lib.PolyhedralRegions
open scoped NNReal ContDiff

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Four polytopes cover the boundary of the enclosing simplex. -/
theorem frontier_polytopes (b : AffineBasis (Fin 4) ℝ R3) :
    ∃ V : Fin 4 → Finset R3, (∀ i, (V i).Nonempty) ∧
      frontier (solid b) = ⋃ i, convexHull ℝ (V i : Set R3) := by
  classical
  let D := solid b
  have hD : IsCompact D := (finite_range _).isCompact_convexHull ℝ
  have cuts : HasCutPlanes D := by
    simpa [D,solid] using cuts_convexHull (finite_range (b : Fin 4 → R3)).toFinset
  choose V hV using fun i => cut_polytope hD.isBounded (convex_convexHull ..) cuts (-(b.coord i))
  have faces (i : Fin 4) : convexHull ℝ (V i : Set R3) = D ∩ {x | b.coord i x ≤ 0} := by
    have e : convexHull ℝ (V i : Set R3) = D ∩ {x | 0 ≤ -b.coord i x} := hV i
    simpa only [neg_nonneg] using e
  refine ⟨V,fun i => ?_,?_⟩
  · obtain ⟨j,hj⟩ := exists_ne i
    have e : b.coord i (b j) = 0 := b.coord_apply_ne hj.symm
    have hjmem : b j ∈ convexHull ℝ (V i : Set R3) := by
      rw [faces]
      exact ⟨subset_convexHull ℝ _ (mem_range_self j), e.le⟩
    exact convexHull_nonempty_iff.mp ⟨b j,hjmem⟩
  · ext x
    simp only [mem_iUnion,faces,mem_inter_iff,mem_ofPred_eq]
    change x ∈ frontier D ↔ _
    rw [frontier, hD.isClosed.closure_eq]
    have hi : x ∈ interior D ↔ ∀ i, 0 < b.coord i x := by
      rw [show D = convexHull ℝ (range b) from rfl,b.interior_convexHull]
      rfl
    simp only [mem_sdiff,hi,not_forall,not_lt]
    aesop

/-- A displacement supported in the interior of a compact region keeps its Lipschitz bound globally. -/
theorem lipschitz_zero_extension {D : Set R3} (hc : IsCompact D) {v : R3 → R3} {k : ℝ≥0}
    (lv : LipschitzOnWith k v D) (off : EqOn v 0 (interior D)ᶜ) : LipschitzWith k v := by
  have cross {x y : R3} (hx : x ∈ D) (hy : y ∉ D) : dist (v x) (v y) ≤ (k:ℝ)*dist x y := by
    obtain ⟨z,hz,he⟩ := hc.exists_mem_frontier_infDist_compl_eq_dist hx
    have hdist := lv.dist_le_mul x hx z (hc.isClosed.frontier_subset hz)
    have ey : v y = v z := (off (fun h => hy (interior_subset h))).trans (off hz.2).symm
    rw [ey]
    exact hdist.trans (mul_le_mul_of_nonneg_left (he.symm.trans_le (infDist_le_dist_of_mem hy)) k.2)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
  · exact lv.dist_le_mul x hx y hy
  · exact cross hx hy
  · simpa only [dist_comm y x,dist_comm (v y) (v x)] using cross hy hx
  · rw [off (fun h => hx (interior_subset h)), off (fun h => hy (interior_subset h))]
    simp only [Pi.zero_apply,dist_self]
    positivity

/-- A regular, piecewise smooth homeomorphism of a tetrahedron, extended
by the identity, can be replaced by a finite PL ambient homeomorphism
relative to any marked polyhedron on which its trace is piecewise affine. -/
theorem approximate_regular_cover_relative (b : AffineBasis (Fin 4) ℝ R3) (g : R3 ≃ₜ R3)
    (fix : EqOn g id (interior (solid b))ᶜ)
    (regular : Submission.Lib.SmoothTetrahedra.RegularCoverOn g (solid b))
    {ι : Type*} [Fintype ι] [Nonempty ι] (V : ι → Finset R3) (hV : ∀ i, (V i).Nonempty)
    {S : Set R3} (hS : S = ⋃ i, convexHull ℝ (V i : Set R3)) (sub : S ⊆ solid b)
    (trace : AffineFormulasOn g S) {δ : ℝ≥0} (hd : 0 < δ) :
    ∃ h : R3 ≃ₜ R3, FinitePL h ∧ EqOn h g S ∧ EqOn h id (interior (solid b))ᶜ ∧
      LipschitzWith δ (fun x => h x - g x) := by
  classical
  let D := solid b
  have hc : IsCompact D := (finite_range _).isCompact_convexHull ℝ
  obtain ⟨L,hL⟩ := lipschitz_inverse_of_regular_cover g (fix.mono (compl_subset_compl.mpr interior_subset)) regular
  let γ : ℝ≥0 := min (δ/22) (1 / (44*(L+1)))
  have pos : 0 < γ := by dsimp [γ]; positivity
  have small : (γ+21*γ)*L ≤ 1/2 := by
    apply le_trans (show (γ+21*γ)*L ≤ (22*L)/(44*(L+1)) from ?_)
    swap
    · have leγ : γ ≤ 1/(44*(L+1)) := min_le_right ..
      calc
        (γ+21*γ)*L = γ*(22*L) := by ring
        _ ≤ (1/(44*(L+1)))*(22*L) := mul_le_mul_of_nonneg_right leγ zero_le
        _ = _ := by ring
    apply (div_le_iff₀ (by positivity)).mpr
    ring_nf
    simp
  have tol : γ+21*γ ≤ δ := by
    have leγ : γ ≤ δ/22 := min_le_left ..
    calc
      γ+21*γ = γ*22 := by ring
      _ ≤ δ := (le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 22)).mp leγ
  obtain ⟨p,fp,_,lp⟩ := approximate_regular_cover b regular γ pos
  obtain ⟨W,hW,bd⟩ := frontier_polytopes b
  let A := S ∪ frontier D
  have ad : A ⊆ D := union_subset sub hc.isClosed.frontier_subset
  have fa : AffineFormulasOn g A := by
    obtain ⟨F,hF⟩ := trace
    refine ⟨insert (AffineMap.id ℝ R3) F,fun x hx => ?_⟩
    rcases hx with hs | hb
    · obtain ⟨l,hl,e⟩ := hF x hs
      exact ⟨l,Finset.mem_insert_of_mem hl,e⟩
    · exact ⟨_,Finset.mem_insert_self ..,fix hb.2⟩
  let H := Sum.elim V W
  have ha : A = ⋃ i, convexHull ℝ (H i : Set R3) := by
    rw [iUnion_sum]
    exact congrArg₂ (· ∪ ·) hS bd
  have lh : LipschitzOnWith γ (fun x => g x - p x) A := by
    have he : -(fun x => p x - g x) = (fun x => g x - p x) := funext (fun x => neg_sub ..)
    exact he ▸ (lp.mono ad).neg
  obtain ⟨e,le',ee,fe⟩ := extend_polyhedral_vector H (fun i => Sum.recOn i hV hW) ha _ lh (fa.sub (fp.mono ad))
  let q (x : R3) := if x ∈ D then p x + e x else x
  have qD {x : R3} (hx : x ∈ D) : q x = p x + e x := ite_eq_left hx
  have qa : EqOn q g A := by
    intro x hx
    rw [qD (ad hx),ee hx,add_sub_cancel]
  have qout : EqOn q id (interior D)ᶜ := by
    intro x hx
    by_cases hd : x ∈ D
    · exact (qa (Or.inr ⟨subset_closure hd,hx⟩)).trans (fix hx)
    · exact ite_eq_right hd
  let err (x : R3) := q x - g x
  have lerrD : LipschitzOnWith (γ+21*γ) err D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hh := (lp.add le'.lipschitzOnWith).dist_le_mul x hx y hy
    change dist (q x - g x) (q y - g y) ≤ _
    change dist (p x - g x + e x) (p y - g y + e y) ≤ _ at hh
    simpa only [qD hx,qD hy,sub_eq_add_neg,add_right_comm] using hh
  have lerr := lipschitz_zero_extension hc lerrD (show EqOn err 0 (interior D)ᶜ from
    fun x hx => sub_eq_zero.mpr ((qout hx).trans (fix hx).symm))
  obtain ⟨a,ha'⟩ := Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.homeomorph_of_displacement
    (err ∘ g.symm) ((lerr.comp hL).weaken small)
  let h := g.trans a
  have eq (x : R3) : h x = q x := by
    change a (g x) = _
    rw [ha']
    simp [err]
  have hoff : EqOn h id (interior D)ᶜ := fun x hx => (eq x).trans (qout hx)
  obtain ⟨F,hF⟩ := fp.add (fe.mono (subset_univ D))
  refine ⟨h,(finitePL_iff_formulas h).mpr ⟨⟨D,hc,hoff.mono (compl_subset_compl.mpr interior_subset)⟩,
    insert (AffineMap.id ℝ R3) F,fun x => ?_⟩,fun x hx => (eq x).trans (qa (Or.inl hx)),hoff,?_⟩
  swap
  · simp only [eq]
    exact lerr.weaken tol
  by_cases hx : x ∈ D
  · obtain ⟨l,hl,e⟩ := hF x hx
    exact ⟨l,Finset.mem_insert_of_mem hl,(eq x).trans ((qD hx).trans e)⟩
  · exact ⟨_,Finset.mem_insert_self ..,hoff (fun hi => hx (interior_subset hi))⟩

/-- Every piecewise regular ambient homeomorphism of the solid, fixed at
its boundary, can be approximated in Lipschitz norm by finite PL homeomorphisms. -/
theorem finitePL_approximate_regular_homeomorph (b : AffineBasis (Fin 4) ℝ R3) (g : R3 ≃ₜ R3)
    (fix : EqOn g id (interior (solid b))ᶜ)
    (regular : Submission.Lib.SmoothTetrahedra.RegularCoverOn g (solid b))
    (δ : ℝ≥0) (hd : 0 < δ) :
    ∃ h : R3 ≃ₜ R3, FinitePL h ∧ LipschitzWith δ (fun x => h x - g x) := by
  classical
  let x := b 0
  let V (_ : Unit) : Finset R3 := {x}
  have hS : ({x} : Set R3) = ⋃ i, convexHull ℝ (V i : Set R3) := by simp [V]
  obtain ⟨h,hp,_,_,he⟩ := approximate_regular_cover_relative b g fix regular V
    (fun _ => Finset.singleton_nonempty _) hS
    (singleton_subset_iff.mpr (subset_convexHull ℝ _ (mem_range_self (0 : Fin 4))))
    (show AffineFormulasOn g {x} from ⟨{AffineMap.const ℝ R3 (g x)}, fun y hy =>
      ⟨_,Finset.mem_singleton_self _,congrArg g (mem_singleton_iff.mp hy)⟩⟩) hd
  exact ⟨h,hp,he⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
