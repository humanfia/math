import Submission.Lib.IntegralPolygonMoves.Lattice
import Submission.Lib.KirbyMovieChecks.ArcMovie
import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.SpliceLink
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Edit

/-! Relative triangle edits checked on the common integer lattice of their vertices. -/
namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.MarkedGridEdits

open Set Submission.Lib.KirbyBands Submission.Lib.KirbyMovieChecks
open Submission.Lib.IntegralPolygonMoves (Vertex GridEdge EndContacts triangle_move beyond beyond_contacts)
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures (insert_triangle)
open Submission.Obl.Piccirillo__pantsOfLongitudeSplice (edgeChain)
open Submission.Obl.Piccirillo__zeroLinkOfBalancedCone (fills range_triangle)
private abbrev Face := Submission.Lib.IntegralPolygonMoves.Triangle

private def denom (p : Point) := (p 0).den.lcm ((p 1).den.lcm (p 2).den)

private def liftVertex (D : ℕ) (p : Point) : Vertex :=
  let coord (x : ℚ) : ℤ := x.num * (D / x.den : ℕ)
  ⟨coord (p 0), coord (p 1), coord (p 2)⟩

/-- For a collinear triangle the normal to the triangle vanishes. A normal
perpendicular to the long edge within the plane of the two edges covers its endpoint contacts. -/
private def clears (T : Face) (e : GridEdge) : Bool :=
  T.clears e ||
  let u := T.b.sub T.a
  let n := (u.cross (e.2.sub e.1)).cross u
  beyond n T.a T.b T.c e || beyond n.neg T.a T.b T.c e

private theorem contacts {s : ℚ} {T : Face} {e : GridEdge} (hs : 0 < s) (h : clears T e = true) :
    EndContacts (T.a.point s) (T.b.point s) (T.c.point s) (e.points s) := by
  simp only [clears, Bool.or_eq_true] at h
  rcases h with h | h | h
  · exact T.contacts hs h
  · exact beyond_contacts hs h
  · exact beyond_contacts hs h

/-- Both edge lists are checked against the rational inputs after scaling back. -/
private def latticeTest (s : ℚ) (T : Face) (rest obstacles : List GridEdge)
    (a b c : Point) (r k : List Edge) : Prop :=
  0 < s ∧ T.a.point s = a ∧ T.b.point s = b ∧ T.c.point s = c ∧
    rest.map (GridEdge.points s) = r ∧ obstacles.map (GridEdge.points s) = k ∧
    T.ordered = true ∧ rest.all (clears T) = true ∧
    obstacles.all (fun e => decide (e.1 ≠ T.b ∧ e.2 ≠ T.a) && clears T e) = true

local instance (s : ℚ) (T : Face) (r k : List GridEdge) (a b c : Point) (rest avoid : List Edge) :
    Decidable (latticeTest s T r k a b c rest avoid) := by unfold latticeTest; infer_instance

private theorem lattice_sound {s : ℚ} {T : Face} {r k : List GridEdge} {a b c : Point}
    {rest avoid : List Edge} (h : latticeTest s T r k a b c rest avoid) :
    (∃ L : Point →ₗ[ℚ] ℚ, L a < L c ∧ L c < L b) ∧
      (∀ e ∈ rest, EndContacts a b c e) ∧
      Disjoint (convexHull ℚ ({a,b,c} : Set Point)) (carrier avoid) := by
  obtain ⟨hs,rfl,rfl,rfl,rfl,rfl,ho,hr,hk⟩ := h
  refine ⟨⟨_,T.ascending hs ho⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact contacts hs (List.all_eq_true.mp hr f hf)
  · rw [Set.disjoint_left]
    rintro z hz ⟨e,he,hz'⟩
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    obtain ⟨ends,clear⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hk f hf)
    obtain ⟨left,right⟩ := of_decide_eq_true (p := f.1 ≠ T.b ∧ f.2 ≠ T.a) ends
    obtain ⟨t,ht,rfl⟩ := segment_eq_image (𝕜 := ℚ) (f.points s).1 (f.points s).2 ▸ hz'
    rcases contacts hs clear t ht hz with ⟨_,hb⟩ | ⟨_,ha⟩
    · exact left (Vertex.point_injective hs hb)
    · exact right (Vertex.point_injective hs ha)

private def geometry (a b c : Point) (rest avoid : List Edge) : Bool :=
  let D := (rest ++ avoid).foldl (fun d e => (d.lcm (denom e.1)).lcm (denom e.2))
    (((denom a).lcm (denom b)).lcm (denom c))
  let V := liftVertex D
  let E := Prod.map V V
  decide (latticeTest (D : ℚ)⁻¹ ⟨V a,V b,V c⟩ (rest.map E) (avoid.map E) a b c rest avoid)

private def regular (p : Loop) := decide (3 ≤ p.length) && (edges p).all (fun e => decide (e.1 ≠ e.2))

private def splice (p q : Loop) (i : ℕ) (c : Point) (avoid : List Edge) : Bool :=
  match (edges p).rotate (i-1) with
  | [] => false
  | (a,b) :: rest =>
    decide ((edges q).rotate (i-1) = (a,c) :: (c,b) :: rest) &&
      regular p && regular q && geometry a b c rest avoid

private theorem perm_edgeChain {es fs : List Edge} (h : es.Perm fs) :
    edgeChain es = edgeChain fs := by
  unfold edgeChain
  exact (h.map (fun e => orientedEdge e.1 e.2)).sum_eq

/-- Inserting c adds the boundary of the oriented triangle (a,c,b). -/
private theorem zeroLink_splice {p q k : Loop} {a b c : Point} {rest : List Edge}
    (hp : (edges p).Perm ((a,b) :: rest))
    (hq : (edges q).Perm ((a,c) :: (c,b) :: rest))
    (htri : Disjoint (convexHull ℚ ({a,b,c} : Set Point)) (locus k)) :
    ZeroLink p k ↔ ZeroLink q k := by
  change edgeChain (edges p) ∈ fills (locus k) ↔ edgeChain (edges q) ∈ fills (locus k)
  rw [perm_edgeChain hp, perm_edgeChain hq]
  have ht : triangleBoundary ![a,c,b] ∈ fills (locus k) := by
    refine ⟨[![a,c,b]], by simp, ?_⟩
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    simpa only [range_triangle, pair_comm c b] using htri
  have diff : edgeChain ((a,c) :: (c,b) :: rest) =
      triangleBoundary ![a,c,b] + edgeChain ((a,b) :: rest) := by
    change orientedEdge a c + (orientedEdge c b + edgeChain rest) =
      (orientedEdge a c + orientedEdge c b + orientedEdge b a) +
        (orientedEdge a b + edgeChain rest)
    rw [show orientedEdge b a = -orientedEdge a b by simp [orientedEdge]]
    abel
  rw [diff]
  exact ((fills (locus k)).add_mem_cancel_left ht).symm

private theorem splice_sound {p q : Loop} {i : ℕ} {c : Point} {avoid : List Edge}
    (h : splice p q i c avoid = true) :
    (Simple p ↔ Simple q) ∧ (Simple p → IsotopyStep p q (carrier avoid)) ∧
      ∀ k, locus k ⊆ carrier avoid → (ZeroLink p k ↔ ZeroLink q k) := by
  unfold splice at h
  split at h
  · cases h
  next a b rest es =>
    simp only [Bool.and_eq_true, regular, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨eq,lp,rp⟩,lq,rq⟩,geom⟩ := h
    have ep := ((edges p).rotate_perm _).symm.trans (.of_eq es)
    have eq := ((edges q).rotate_perm _).symm.trans (.of_eq eq)
    obtain ⟨⟨L,hac,hcb⟩,ends,clear⟩ := lattice_sound (of_decide_eq_true geom)
    have simpIff := (triangle_move ep eq lp lq rp rq L hac hcb ends).2
    refine ⟨simpIff, fun hs => ?_, fun k hk => zeroLink_splice ep eq (clear.mono_right hk)⟩
    let height := ((Algebra.linearMap ℚ ℝ).comp L).toAffineMap
    have ha : height a < height c := by change (L a : ℝ) < (L c : ℝ); exact_mod_cast hac
    have hb : height c < height b := by change (L c : ℝ) < (L b : ℝ); exact_mod_cast hcb
    apply (insert_triangle hs lq ep eq height ha hb ?_ clear).1
    intro e he u hu hh
    exact ends e he u hu (by simpa only [AffineMap.lineMap_apply_module] using hh)

private def step (avoid : List Edge) : ArcEdit → Loop → Bool
  | .insert i c, p => splice p (p.insertIdx i c) i c avoid
  | .erase i, p => splice (p.eraseIdx i) p i (p.getD i 0) avoid

private theorem step_sound {avoid : List Edge} {p : Loop} {e : ArcEdit}
    (h : step avoid e p = true) (hp : Simple p) :
    IsotopyStep p (e.apply p) (carrier avoid) ∧ Simple (e.apply p) := by
  cases e with
  | insert i c =>
    have proof := splice_sound (p := p) (q := p.insertIdx i c) h
    exact ⟨proof.2.1 hp, proof.1.mp hp⟩
  | erase i =>
    have proof := splice_sound (p := p.eraseIdx i) (q := p) h
    have hq := proof.1.mpr hp
    exact ⟨(proof.2.1 hq).elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm), hq⟩

def check (avoid : List Edge) (p : Loop) : List ArcEdit → Bool
  | [] => true
  | e :: es => step avoid e p && check avoid (e.apply p) es

theorem section_of_test {p : Loop} {avoid : List Edge} {m : List ArcEdit} (h : check avoid p m = true) :
    MovieSection avoid p (endpoint p m) := by
  intro hp
  induction m generalizing p with
  | nil => exact .refl
  | cons e es ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp h
    have hstep := step_sound one hp
    exact .head hstep (ih more hstep.2)

/-- A filling in the complement follows every certified insertion and deletion. -/
theorem zeroLink_endpoint {p k : Loop} {avoid : List Edge} {m : List ArcEdit}
    (h : check avoid p m = true) (hk : locus k ⊆ carrier avoid) (hz : ZeroLink p k) :
    ZeroLink (endpoint p m) k := by
  induction m generalizing p with
  | nil => exact hz
  | cons e es ih =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp h
    apply ih more
    cases e with
    | insert i c => exact ((splice_sound (p := p) (q := p.insertIdx i c) one).2.2 k hk).mp hz
    | erase i => exact ((splice_sound (p := p.eraseIdx i) (q := p) one).2.2 k hk).mpr hz

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.MarkedGridEdits
