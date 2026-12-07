-- Adapted from this LOT tree, o064/x0160 at 021555a, NormalComponents.lean.
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.RankFixed

/-! Relative homology of the fixed negative bundle in every positive degree. -/
noncomputable section
namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedNormal

open Submission.Obl.Weinstein__stoppedBorelMorseFiltration
open Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseFiltration
open Set
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open Submission.Lib.ModTwoRectangleHomology.BoxShell
open Submission.Lib.ModTwoRectangleHomology.ReducedChains (homologous_zero_of_homotopy)
open scoped SimplexSet
variable {X : Type*} [TopologicalSpace X]

theorem zero_of_paths (U A : Set X) (meet : ∀ x : U, ∃ y : U, y.val ∈ A ∧ Nonempty (Path x y)) :
    ExactPair U A 0 := by
  suffices h : carried U 0 ≤ pairBounds U A 0 from fun _ hz => h hz.1
  rw [carried,Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨σ,hσ,rfl⟩
  let τ : SingularSimplex U 0 := ⟨fun t => ⟨σ t,hσ t⟩,σ.continuous.subtype_mk _⟩
  let v := stdVertices 0 0
  obtain ⟨y,hy,⟨p⟩⟩ := meet (τ v)
  let H : (ContinuousMap.const U (τ v)).Homotopy (.const U y) := {
    toFun := fun z => p z.1
    continuous_toFun := p.continuous.comp continuous_fst
    map_zero_left := fun _ => p.source
    map_one_left := fun _ => p.target }
  obtain ⟨b,hb⟩ := homologous_zero_of_homotopy H (simplexChain U 0 τ)
  simp only [inducedChain_simplex] at hb
  change bd U 0 b = simplexChain U 0 (.const _ (τ v)) - simplexChain U 0 (.const _ y) at hb
  let : Subsingleton (Simplex 0) := inferInstanceAs (Subsingleton (SimplexSet ℝ (Fin 1)))
  have hconst : ContinuousMap.const (Simplex 0) (τ v) = τ :=
    ContinuousMap.ext fun z => congrArg τ (Subsingleton.elim v z)
  rw [hconst] at hb
  apply (bounds_iff _).mpr
  refine ⟨inducedChain (subtypeMap U) 1 b,?_,?_⟩
  · change _ ∈ carried U 1
    rw [← range_induced_subtype]
    exact ⟨_,rfl⟩
  · change simplexChain X 0 σ - bd X 0 (inducedChain (subtypeMap U) 1 b) ∈ carried A 0
    rw [← inducedChain_boundary,hb,map_sub,inducedChain_simplex,inducedChain_simplex]
    change simplexChain X 0 σ - (simplexChain X 0 σ - simplexChain X 0 (.const _ y.val)) ∈ _
    rw [sub_sub_cancel]
    exact Finsupp.single_mem_supported _ _ (fun _ => hy)
end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedNormal

namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedNormal

open Submission.Obl.Weinstein__stoppedBorelMorseFiltration
open Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseFiltration

open Set Topology Module Projectivization CellHomology MorseFiltration RealCell
open scoped LinearAlgebra.Projectivization

variable (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
variable (E : Type*) [NormedAddCommGroup E]

private theorem axis_path (x : exitSet E (normalNonzero V W)) :
    ∃ y : exitSet E (normalNonzero V W), y.val ∈ exitSet E (axisSet V W) ∧ Nonempty (Path x y) := by
  rcases x with ⟨⟨u,p⟩,h⟩
  by_cases hu : u ≠ 0
  · exact ⟨_,Or.inl hu,⟨Path.refl _⟩⟩
  have hp : p ∈ normalNonzero V W := h.resolve_left hu
  induction p with | h v hv =>
    have hn : v.1 ≠ 0 := (normalNonzero_mk V W v hv).mp hp
    let v' (t : unitInterval) : V × W := (v.1,(t.val : ℂ) • v.2)
    have hne (t : unitInterval) : v' t ≠ 0 := fun he => hn (congrArg Prod.fst he)
    let q (t : unitInterval) := mk ℂ (v' t) (hne t)
    have hq : Continuous q := Projectivization.continuous_mk (f := v') (by dsimp [v']; fun_prop) hne
    let g : C(unitInterval,exitSet E (normalNonzero V W)) := {
      toFun t := ⟨(u,q t),Or.inr ((normalNonzero_mk V W _ _).mpr hn)⟩
      continuous_toFun := (continuous_const.prodMk hq).subtype_mk _ }
    have h₁ : q 1 = mk ℂ v hv := by
      apply (mk_eq_mk_iff' ..).mpr
      exact ⟨1,by simp [v']⟩
    have h₀ : q 0 ∈ axisSet V W := (mem_axis_iff V W _ _).mpr (by simp [v'])
    have h₁' : (g 1).val = (u,mk ℂ v hv) := by
      apply Prod.ext
      · rfl
      · exact h₁
    exact ⟨g 0,Or.inr h₀,⟨(⟨g,rfl,Subtype.ext h₁'⟩ : Path (g 0) _).symm⟩⟩

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The fixed negative bundle has the truncated projective tower and has rank
at most one in each ordinary positive degree, including degree one. -/
theorem normal_tests (d N k : ℕ) :
    (¬ ExactMod (normalExit (Coord d) (Coord N) E) k ↔
      BorelDegree.FixedDegree ((finrank ℝ E : ℤ) + 2*d) (k+1) N) ∧
      RankMod (normalExit (Coord d) (Coord N) E) k := by
  let V := Coord d
  let W := Coord N
  let A := exitSet E (axisSet V W)
  let P := exitSet E (normalNonzero V W)
  have ha : A ⊆ P := fun _ h => h.imp_right fun hx => axis_subset_normal V W hx
  have between (n : ℕ) : ExactPair P A n := by
    cases n with
    | zero => exact zero_of_paths P A (axis_path V W E)
    | succ n => exact (exactPair_iff n).mpr (normal_between V W E n)
  let j : C(E × borelBundle V W,E × ℙ ℂ (V × W)) :=
    (ContinuousMap.id E).prodMap ⟨Subtype.val,continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap (axis_closed V W).isOpen_compl.isOpenEmbedding_subtypeVal
  have cover (x : E × ℙ ℂ (V × W)) : x ∈ range j ∨ x ∈ P := by
    by_cases hx : x.2 ∈ axisSet V W
    · exact Or.inr (Or.inr (axis_subset_normal V W hx))
    · exact Or.inl ⟨(x.1,⟨x.2,hx⟩),rfl⟩
  have ho : IsOpen P := exit_open E (normalNonzero_open V W)
  have ex := exactMod_excision j hj ho (Subset.rfl : P ⊆ P) cover k
  have eqn : ExactMod A k ↔ ExactMod P k :=
    (exactMod_pair A k).trans ((enlarge_lower ha (subset_univ _) k (between k) (between (k+1))).trans
      (exactMod_pair P k).symm)
  refine ⟨(not_congr (ex.symm.trans eqn.symm)).trans (BorelDegree.fixed_degree_all E d N k),?_⟩
  exact (rank_excision j hj ho (Subset.rfl : P ⊆ P) cover k).mp
    (rank_enlarge ha (subset_univ _) (between k) (fixed_orbit_rank E d N k))

end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedNormal
