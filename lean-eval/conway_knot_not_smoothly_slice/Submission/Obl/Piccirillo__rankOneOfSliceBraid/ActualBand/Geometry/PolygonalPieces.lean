-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Geometry/PolygonalPieces.lean.
-- Adapted from o108/x0322 964a44b, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/PolygonalPieces.lean.
-- Adapted from this LOT tree, o030 at 508f422, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/PolygonalPieces.lean.
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Sampling
import Submission.Obl.Piccirillo__rectangularLinkOfGridReading.FinitePLCalculus

/-! Ordered affine pieces of the corrected exterior arcs, including after
composition with a continuous piecewise affine map of the ambient space. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.PolygonalArcs

open Set Function LeanEval.KnotTheory
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open Submission.Obl.Piccirillo__rectangularLinkOfGridReading (HasPieces)
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def formula (p : E × E) (t : ℝ) : E := p.1+t • p.2

/-- A finite set of constant velocities and intercepts, read on one interval. -/
def Pieces (a b : ℝ) (f : ℝ → E) : Prop :=
  ∃ S : Finset (E × E), ∀ t ∈ Icc a b, ∃ p ∈ S, f t = formula p t

theorem corrected_pieces (P : PLKnot) (a b : ℝ) (offset slope : R3) :
    Pieces a b (fun t => parameter P t - (offset + (t-a) • slope)) := by
  classical
  let d := (P.vertices.length:ℝ)/period
  have hd : 0 < d := div_pos (vertex_count_pos P) period_pos
  let coeff (i : ℤ) : R3 × R3 :=
    (vertex P i-(i:ℝ) • edgeVelocity P i-offset+a • slope, d • edgeVelocity P i-slope)
  let K : Finset ℤ := Finset.Icc ⌊a*d⌋ ⌊b*d⌋
  refine ⟨K.image coeff,?_⟩
  intro t ht
  let i := ⌊t*d⌋
  have hi : i ∈ K := Finset.mem_Icc.mpr
    ⟨Int.floor_mono (mul_le_mul_of_nonneg_right ht.1 hd.le),Int.floor_mono (mul_le_mul_of_nonneg_right ht.2 hd.le)⟩
  refine ⟨coeff i,Finset.mem_image_of_mem _ hi,?_⟩
  have cell : t*d ∈ Icc (i:ℝ) (i+1) := ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  have eq : parameter P t = plCurve P.vertices (t*d) := by
    change plCurve _ (t/period*_) = _
    congr 1
    dsimp [d]; ring
  dsimp only
  rw [eq,pl_edge P i _ cell]
  dsimp [formula,coeff]
  module

/-- A finite affine map on ambient space maps a finite affine arc to another. -/
theorem Pieces.map {a b : ℝ} {f : ℝ → R3} {g : R3 → R3} (hf : Pieces a b f)
    (hg : HasPieces g) : Pieces a b (g ∘ f) := by
  classical
  obtain ⟨P,coverP⟩ := hf
  obtain ⟨A,coverA⟩ := hg
  let coeff (p : (R3 × R3) × (R3 →ᵃ[ℝ] R3)) := (p.2 p.1.1,p.2.linear p.1.2)
  refine ⟨(P ×ˢ A).image coeff,?_⟩
  intro t ht
  obtain ⟨p,hp,ep⟩ := coverP t ht
  obtain ⟨L,hL,eL⟩ := coverA (f t)
  refine ⟨coeff (p,L), Finset.mem_image_of_mem _ (Finset.mk_mem_product hp hL),?_⟩
  change g (f t) = L p.1 + t • L.linear p.2
  rw [eL,ep]
  have h := L.map_vadd p.1 (t • p.2)
  simpa only [formula,vadd_eq_add,map_smul,add_comm] using h

private theorem coincidence_finite {p q : E × E} (ne : p ≠ q) :
    {t : ℝ | formula p t = formula q t}.Finite := by
  apply Set.Subsingleton.finite
  intro s hs t ht
  by_contra diff
  have v : (s-t) • (p.2-q.2) = 0 := by
    calc
      _ = (formula p s-formula q s)-(formula p t-formula q t) := by dsimp [formula]; module
      _ = 0 := by rw [hs,ht]; simp
  have same := sub_eq_zero.mp ((smul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr diff))
  change p.1 + s • p.2 = q.1 + s • q.2 at hs
  rw [same] at hs
  exact ne (Prod.ext (add_right_cancel hs) same)

/-- Enumerate a finite set of cuts inside a compact interval in increasing order. -/
private theorem partition_cuts {a b : ℝ} (hab : a < b) (D : Set ℝ) (finite : D.Finite) :
    ∃ (n : ℕ) (_ : 0 < n) (t : Fin (n+1) ↪o ℝ), t 0 = a ∧ t (Fin.last n) = b ∧
      ∀ i : Fin n, Disjoint (Ioo (t i.castSucc) (t i.succ)) D := by
  classical
  let K := ({a,b}:Finset ℝ) ∪ (finite.inter_of_left (Icc a b)).toFinset
  have incl : ({a,b}:Finset ℝ) ⊆ K := Finset.subset_union_left
  have ka : a ∈ K := incl (by simp)
  have kb : b ∈ K := incl (by simp)
  have inside {x : ℝ} (hx : x ∈ K) : x ∈ Icc a b := by
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hab.le]
    · exact ((finite.inter_of_left _).mem_toFinset.mp hx).2
  have two : 2 ≤ K.card := by simpa [hab.ne] using Finset.card_le_card incl
  let n := K.card-1
  have card : K.card = n+1 := by dsimp [n]; omega
  let t := K.orderEmbOfFin card
  have rangeT : range t = K := K.range_orderEmbOfFin card
  have memT (i) : t i ∈ K := K.orderEmbOfFin_mem card i
  obtain ⟨ia,hia⟩ := (rangeT ▸ ka : a ∈ range t)
  obtain ⟨ib,hib⟩ := (rangeT ▸ kb : b ∈ range t)
  refine ⟨n,by dsimp [n]; omega,t,le_antisymm ((t.monotone (Fin.zero_le ia)).trans_eq hia) (inside (memT _)).1,
    le_antisymm (inside (memT _)).2 (hib ▸ t.monotone (Fin.le_last ib)),?_⟩
  intro i
  apply disjoint_left.mpr
  intro x hx hD
  have hI : x ∈ Icc a b := ⟨(inside (memT _)).1.trans hx.1.le,hx.2.le.trans (inside (memT _)).2⟩
  have hK : x ∈ K := Finset.mem_union_right _ ((finite.inter_of_left _).mem_toFinset.mpr ⟨hD,hI⟩)
  obtain ⟨j,rfl⟩ := (rangeT ▸ hK : x ∈ range t)
  have l : i.val < j.val := t.lt_iff_lt.mp hx.1
  have u : j.val < i.val+1 := t.lt_iff_lt.mp hx.2
  omega

/-- A continuous finite affine selection has a finite ordered subdivision.
The affine formulas hold all the way to both endpoints of every closed piece. -/
theorem subdivision {a b : ℝ} (hab : a < b) (f : ℝ → E) (continuous : Continuous f)
    (pieces : Pieces a b f) :
    ∃ (n : ℕ) (_ : 0 < n) (t : Fin (n+1) ↪o ℝ), t 0 = a ∧ t (Fin.last n) = b ∧
      ∀ i : Fin n, ∃ p : E×E, EqOn f (formula p) (Icc (t i.castSucc) (t i.succ)) := by
  classical
  obtain ⟨S,hS⟩ := pieces
  let hit (p q : E×E) := if p=q then ∅ else {t : ℝ | formula p t = formula q t}
  let D := ⋃ p ∈ S, ⋃ q ∈ S, hit p q
  have finite : D.Finite := S.finite_toSet.biUnion (fun p _ => S.finite_toSet.biUnion fun q _ => by
    by_cases eq : p=q
    · simp only [hit,eq,ite_true]; exact finite_empty
    · simpa only [hit,ite_eq_right eq] using coincidence_finite eq)
  obtain ⟨n,hn,t,first,last,gap⟩ := partition_cuts hab D finite
  refine ⟨n,hn,t,first,last,?_⟩
  intro i
  let A := t i.castSucc
  let B := t i.succ
  have lt : A<B := t.strictMono i.castSucc_lt_succ
  have inside : Ioo A B ⊆ Icc a b :=
    fun x hx => ⟨first ▸ (t.monotone (Fin.zero_le _)).trans hx.1.le,
      last ▸ hx.2.le.trans (t.monotone (Fin.le_last _))⟩
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr lt
  obtain ⟨p,hp,eqx⟩ := hS x (inside hx)
  let G : Set ℝ := {u | f u = formula p u}
  let T : Set ℝ := ⋃ q ∈ S.erase p, {u | f u = formula q u}
  have cf (v : E×E) : Continuous (formula v) := continuous_const.add (continuous_id.smul continuous_const)
  have gclosed : IsClosed G := isClosed_eq continuous (cf p)
  have tclosed : IsClosed T := (S.erase p).finite_toSet.isClosed_biUnion (fun q _ => isClosed_eq continuous (cf q))
  have cover : Ioo A B ⊆ G ∪ T := by
    intro u hu
    obtain ⟨q,hq,eu⟩ := hS u (inside hu)
    rcases eq_or_ne q p with rfl | ne
    · exact Or.inl eu
    · exact Or.inr (mem_iUnion₂.mpr ⟨q,Finset.mem_erase.mpr ⟨ne,hq⟩,eu⟩)
  have dis : Ioo A B ∩ (G ∩ T) = ∅ := by
    apply subset_empty_iff.mp
    rintro u ⟨hu,good,other⟩
    obtain ⟨q,mem,eq⟩ := mem_iUnion₂.mp other
    obtain ⟨ne,hq⟩ := Finset.mem_erase.mp mem
    apply disjoint_left.mp (gap i) hu
    refine mem_iUnion₂.mpr ⟨p,hp,mem_iUnion₂.mpr ⟨q,hq,?_⟩⟩
    simpa only [hit,ite_eq_right (Ne.symm ne),mem_ofPred_eq] using (show formula p u = formula q u from good.symm.trans eq)
  have all : Ioo A B ⊆ G := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Ioo G T gclosed tclosed cover dis with H | H
    · exact H
    · exact False.elim (by have bad : x ∈ Ioo A B ∩ (G ∩ T) := ⟨hx,eqx,H hx⟩; rwa [dis] at bad)
  refine ⟨p,?_⟩
  change Icc A B ⊆ G
  rw [← closure_Ioo lt.ne]
  exact gclosed.closure_subset_iff.mpr all

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.PolygonalArcs
