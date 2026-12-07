-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/SimpleChartedArcs.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.CyclicBranchDiskNeighborhoods
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceCircleFinitePosition

/-! Last-intersection surgery on two arcs makes arc reachability transitive.
In a connected real-charted space its equivalence classes are open. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.ConicalPointsAmbientSmoothing

open Set Metric Function Topology
open scoped unitInterval
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCircleFinitePosition.ArcBridge

variable {X : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_conical_points_ambient_smoothing.injective_path_trans, obligation o299, Submission/Obl/hs_conical_points_ambient_smoothing/OneManifoldArcs.lean:16-41, lib 73afa41051ce.
--   where it stands there: open Set Topology | namespace Submission.Obl.hs_conical_points_ambient_smoothing | open Submission.Obl.hs_surface_homotopic_circles_cut_region | open Submission.Obl.hs_surface_circle_finite_position.ArcBridge | variable {X : Type*} [TopologicalSpace X]
theorem injective_path_trans {x y z : X} (a : Path x y) (b : Path y z)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hcross : ∀ r s, a r = b s → r = 1 ∧ s = 0) : Function.Injective (a.trans b) := by
  intro r s hrs
  rw [Path.trans_apply, Path.trans_apply] at hrs
  split_ifs at hrs with hr hs hs
  · have h := congrArg Subtype.val (ha hrs)
    apply Subtype.ext
    dsimp only at h
    linarith
  · obtain ⟨h1, h0⟩ := hcross _ _ hrs
    have h1' := congrArg Subtype.val h1
    have h0' := congrArg Subtype.val h0
    apply Subtype.ext
    norm_num only [Set.Icc.coe_zero, Set.Icc.coe_one] at h1' h0'
    linarith
  · obtain ⟨h1, h0⟩ := hcross _ _ hrs.symm
    have h1' := congrArg Subtype.val h1
    have h0' := congrArg Subtype.val h0
    apply Subtype.ext
    norm_num only [Set.Icc.coe_zero, Set.Icc.coe_one] at h1' h0'
    linarith
  · have h := congrArg Subtype.val (hb hrs)
    apply Subtype.ext
    dsimp only at h
    linarith

private def ArcJoined (x y : X) : Prop :=
  x = y ∨ ∃ p : Path x y, Injective p

-- Adapted from this tree's o063, OpenPlaneArcs.lean, private arcJoin_trans.
-- The path lies in the whole space. Mathlib's subpath selects both retained pieces.
private theorem arcJoined_trans [T2Space X] {x y z : X} (h : ArcJoined x y) (k : ArcJoined y z) :
    ArcJoined x z := by
  rcases h with rfl | ⟨p,hp⟩
  · exact k
  rcases k with rfl | ⟨q,hq⟩
  · exact Or.inr ⟨p,hp⟩
  let T := q ⁻¹' range p
  have compact : IsCompact T := ((isCompact_range p.continuous).isClosed.preimage q.continuous).isCompact
  have first : (0 : I) ∈ T := ⟨1,p.target.trans q.source.symm⟩
  obtain ⟨t,⟨s,meet⟩,last⟩ := compact.exists_isGreatest ⟨0,first⟩
  by_cases ht : t = 1
  · subst t
    by_cases hs : s = 0
    · subst s
      exact Or.inl (p.source.symm.trans (meet.trans q.target))
    let P := (p.subpath 0 s).cast p.source.symm (meet.trans q.target).symm
    exact Or.inr ⟨P,hp.comp (strictMono_convexComb (bot_lt_iff_ne_bot.mpr hs)).injective⟩
  have ht1 : t < 1 := lt_top_iff_ne_top.mpr ht
  by_cases hs : s = 0
  · subst s
    let Q := (q.subpath t 1).cast (p.source.symm.trans meet) q.target.symm
    exact Or.inr ⟨Q,hq.comp (strictMono_convexComb ht1).injective⟩
  have hs0 : (0 : I) < s := bot_lt_iff_ne_bot.mpr hs
  let P := (p.subpath 0 s).cast p.source.symm rfl
  let Q := (q.subpath t 1).cast meet q.target.symm
  have iP : Injective P := hp.comp (strictMono_convexComb hs0).injective
  have iQ : Injective Q := hq.comp (strictMono_convexComb ht1).injective
  refine Or.inr ⟨P.trans Q,injective_path_trans P Q iP iQ ?_⟩
  intro r u eq
  have upper : Icc.convexComb t 1 u ≤ t := last ⟨Icc.convexComb 0 s r,eq⟩
  have zero : u = 0 := by
    by_contra ne
    have strict := strictMono_convexComb ht1 (show (0 : I) < u from bot_lt_iff_ne_bot.mpr ne)
    exact (not_lt_of_ge upper) (by simpa only [Icc.convexComb_zero] using strict)
  subst u
  exact ⟨iP (eq.trans (Q.source.trans P.target.symm)),rfl⟩

private theorem arcJoined_of_chart (V : Set X) (e : V ≃ₜ ℝ) (x y : V) : ArcJoined x.val y.val := by
  by_cases eq : x = y
  · exact Or.inl (congrArg Subtype.val eq)
  let line := Path.segment (e x) (e y)
  let back : ℝ → X := Subtype.val ∘ e.symm
  let p := (line.map (f := back) (continuous_subtype_val.comp e.symm.continuous)).cast
    (congrArg Subtype.val (e.symm_apply_apply x)).symm (congrArg Subtype.val (e.symm_apply_apply y)).symm
  exact Or.inr ⟨p,(Subtype.val_injective.comp e.symm.injective).comp
    (Path.segment_injective_of_ne fun h => eq (e.injective h))⟩

/-- Any two distinct points of a connected Hausdorff one-manifold are joined by an embedded arc. -/
theorem exists_injective_path_of_real_charts [T2Space X] [ChartedSpace ℝ X] [PreconnectedSpace X]
    {x y : X} (ne : x ≠ y) : ∃ p : Path x y, Injective p := by
  let A := {z : X | ArcJoined x z}
  have localArcs (z : X) : ∃ V : Set X, IsOpen V ∧ z ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, ArcJoined a b := by
    obtain ⟨V,hz,op,_,e,_⟩ := CyclicBranchDiskNeighborhoods.exists_pointed_chart_subset
      (E := ℝ) z isOpen_univ (mem_univ z)
    exact ⟨V,op,hz,fun a ha b hb => arcJoined_of_chart V e ⟨a,ha⟩ ⟨b,hb⟩⟩
  have op : IsOpen A := isOpen_iff_mem_nhds.mpr fun z hz => by
    obtain ⟨V,vo,zv,links⟩ := localArcs z
    exact Filter.mem_of_superset (vo.mem_nhds zv) fun w hw => arcJoined_trans hz (links z zv w hw)
  have oc : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun z hz => by
    obtain ⟨V,vo,zv,links⟩ := localArcs z
    exact Filter.mem_of_superset (vo.mem_nhds zv) fun w hw joined => hz (arcJoined_trans joined (links w hw z zv))
  have all : A = univ := (show IsClopen A from ⟨isOpen_compl_iff.mp oc,op⟩).eq_univ ⟨x,Or.inl rfl⟩
  have reaches : y ∈ A := all ▸ mem_univ y
  exact reaches.resolve_left ne

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.ConicalPointsAmbientSmoothing
