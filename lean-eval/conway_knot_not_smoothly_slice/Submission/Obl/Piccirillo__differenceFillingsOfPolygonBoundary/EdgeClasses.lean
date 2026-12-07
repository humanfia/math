import Mathlib
import ChallengeDeps
import Submission.Lib.KirbyPants.Chains

namespace Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary

open CategoryTheory Set Function LeanEval.KnotTheory Submission.Lib.KirbyPants
open scoped unitInterval

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
variable (base : Y) {x y z : Y}

abbrev Values (base : Y) := Additive (FundamentalGroup Y base)

private def stem (x : Y) : FundamentalGroupoid.mk base ≅ FundamentalGroupoid.mk x :=
  asIso (FundamentalGroupoid.fromPath (.mk (PathConnectedSpace.somePath base x)))

/-- Close a path with fixed paths from the basepoint to its endpoints. -/
def pathValue (p : Path x y) : Values base := Additive.ofMul <| FundamentalGroup.fromArrow
  ((stem base x).hom ≫ FundamentalGroupoid.fromPath (.mk p) ≫ (stem base y).inv)

theorem pathValue_homotopic {p q : Path x y} (h : p.Homotopic q) :
    pathValue base p = pathValue base q := by
  unfold pathValue
  rw [Path.Homotopic.Quotient.eq.mpr h]

theorem pathValue_congr {x' y' : Y} {p : Path x y} {q : Path x' y'}
    (h : ∀ t, p t = q t) : pathValue base p = pathValue base q := by
  have h₀ : x = x' := by simpa using h 0
  have h₁ : y = y' := by simpa using h 1
  subst x' y'
  rw [Path.ext (funext h)]

theorem pathValue_refl (x : Y) : pathValue base (Path.refl x) = 0 := by
  apply Additive.toMul.injective
  apply CategoryTheory.End.ext
  change (stem base x).hom ≫ 𝟙 _ ≫ (stem base x).inv = 𝟙 _
  simp

theorem null_of_pathValue {p : Path x x} (hp : pathValue base p = 0) :
    p.Homotopic (Path.refl x) := by
  apply (FundamentalGroupoid.fromPath_eq_iff_homotopic ..).mp
  change FundamentalGroupoid.fromPath (.mk p) = 𝟙 _
  have h := congrArg (fun v : Values base => v.toMul.asHom) hp
  change (stem base x).hom ≫ FundamentalGroupoid.fromPath (.mk p) ≫ (stem base x).inv = 𝟙 _ at h
  simpa using congrArg (fun f => (stem base x).inv ≫ f ≫ (stem base x).hom) h

variable [hc : IsMulCommutative (FundamentalGroup Y base)]

abbrev valuesAddCommGroup : AddCommGroup (Values base) where
  __ := (inferInstance : AddGroup (Values base))
  add_comm a b := mul_comm' a.toMul b.toMul

attribute [local instance] valuesAddCommGroup

include hc in

theorem pathValue_trans (p : Path x y) (q : Path y z) :
    pathValue base (p.trans q) = pathValue base p + pathValue base q := by
  rw [add_comm]
  apply Additive.toMul.injective
  apply CategoryTheory.End.ext
  change (stem base x).hom ≫ (FundamentalGroupoid.fromPath (.mk p) ≫
    FundamentalGroupoid.fromPath (.mk q)) ≫ (stem base z).inv =
    ((stem base x).hom ≫ FundamentalGroupoid.fromPath (.mk p) ≫ (stem base y).inv) ≫
      ((stem base y).hom ≫ FundamentalGroupoid.fromPath (.mk q) ≫ (stem base z).inv)
  simp

include hc in
theorem pathValue_symm (p : Path x y) : pathValue base p.symm = -pathValue base p := by
  have h := pathValue_homotopic base (Path.Homotopic.trans_symm p)
  rw [pathValue_trans, pathValue_refl] at h
  exact eq_neg_of_add_eq_zero_right h

theorem pathValue_subdivision {n : ℕ} (p : Path x y) (t : Fin (n+1) → I) :
    pathValue base (p.subpath (t 0) (t (Fin.last n))) =
      ∑ i : Fin n, pathValue base (p.subpath (t i.castSucc) (t i.succ)) := by
  induction n with
  | zero => simp [pathValue_refl]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (fun i => t i.castSucc)
    simp only [Fin.castSucc_succ] at ih'
    rw [← ih', ← pathValue_trans]
    exact pathValue_homotopic base (Path.Homotopic.subpath_trans_subpath ..).symm

variable {S : Set R3}

/-- The straight side as a path in a set containing it. -/
def side {a b : R3} (h : segment ℝ a b ⊆ S) :
    Path (⟨a, h (left_mem_segment ..)⟩ : S) ⟨b, h (right_mem_segment ..)⟩ where
  toFun s := ⟨Path.segment a b s, h (Path.range_segment a b ▸ mem_range_self s)⟩
  continuous_toFun := (Path.segment a b).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment a b).source
  target' := Subtype.ext (Path.segment a b).target

variable (f : C(S,Y))

def edgeValue (a b : R3) : Values base := by
  classical
  exact if h : segment ℝ a b ⊆ S then pathValue base ((side h).map f.continuous) else 0

omit hc in
theorem edgeValue_of_mem {a b : R3} (h : segment ℝ a b ⊆ S) :
    edgeValue base f a b = pathValue base ((side h).map f.continuous) := by simp [edgeValue, h]

omit hc in
theorem edgeValue_self (a : R3) : edgeValue base f a a = 0 := by
  unfold edgeValue
  split_ifs with h
  · rw [← pathValue_refl base (f ⟨a,h (left_mem_segment ..)⟩)]
    apply pathValue_congr
    intro s
    apply congrArg f
    apply Subtype.ext
    exact congrArg (fun p : Path a a => p s) (Path.segment_same a)
  · rfl

include hc in
theorem edgeValue_swap (a b : R3) : edgeValue base f b a = -edgeValue base f a b := by
  by_cases h : segment ℝ a b ⊆ S
  · have h' : segment ℝ b a ⊆ S := segment_symm ℝ a b ▸ h
    rw [edgeValue_of_mem base f h', edgeValue_of_mem base f h, ← pathValue_symm]
    apply pathValue_congr
    intro t
    apply congrArg f
    apply Subtype.ext
    exact (congrArg (fun p : Path b a => p t) (Path.segment_symm a b)).symm
  · simp [edgeValue, segment_symm ℝ b a, h]

/-- Evaluate just one ordering of each pair. This makes the signed-edge
convention give a single copy of the path class, also for groups with torsion. -/
theorem exists_edge_evaluation :
    ∃ L : ((R3 × R3) →₀ ℤ) →+ Values base,
      ∀ a b, L (signedEdge a b) = edgeValue base f a b := by
  classical
  let o : LinearOrder R3 := IsWellOrder.linearOrder WellOrderingRel
  let w (e : R3 × R3) := if o.lt e.1 e.2 then edgeValue base f e.1 e.2 else 0
  refine ⟨Finsupp.liftAddHom (fun e => zmultiplesHom _ (w e)), fun a b => ?_⟩
  simp only [signedEdge, map_sub, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
  rcases @lt_trichotomy R3 o a b with h | rfl | h
  · simp [w, h, @lt_asymm R3 o.toPreorder _ _ h]
  · simp [w, edgeValue_self]
  · simp [w, h, @lt_asymm R3 o.toPreorder _ _ h, edgeValue_swap base f b a]

include hc in
theorem edgeValue_triangle (t : Fin 3 → R3) (ht : convexHull ℝ (range t) ⊆ S) :
    edgeValue base f (t 0) (t 1) + edgeValue base f (t 1) (t 2) + edgeValue base f (t 2) (t 0) = 0 := by
  let T := convexHull ℝ (range t)
  have hv (i : Fin 3) : t i ∈ T := subset_convexHull ℝ _ (mem_range_self i)
  have hs (i j : Fin 3) : segment ℝ (t i) (t j) ⊆ T :=
    (convex_convexHull ℝ _).segment_subset (hv i) (hv j)
  let : ContractibleSpace T := (convex_convexHull ℝ _).contractibleSpace ⟨_, hv 0⟩
  let g : C(T,Y) := f.comp ⟨inclusion ht, continuous_inclusion ht⟩
  have ev (i j : Fin 3) : edgeValue base f (t i) (t j) =
      pathValue base ((side (hs i j)).map g.continuous) := edgeValue_of_mem base f ((hs i j).trans ht)
  rw [ev, ev, ev, ← pathValue_trans, ← pathValue_trans, ← Path.map_trans, ← Path.map_trans]
  have h := SimplyConnectedSpace.paths_homotopic
    (((side (hs 0 1)).trans (side (hs 1 2))).trans (side (hs 2 0))) (Path.refl _)
  rw [pathValue_homotopic base (h.map g)]
  exact pathValue_refl base _

end
end Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary
