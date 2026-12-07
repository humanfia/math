-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FaceCuts.lean.
import Submission.Lib.PolygonSubdivision
import Submission.Lib.PolyhedralRegions.Polytopes
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SweptFaces

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set AffineMap LeanEval.KnotTheory
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Lib.PolygonSubdivision Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

/-- A finite polyhedral cover with an affine formula on each part of S. The
map may be arbitrary outside S, and the polytopes may have any dimension. -/
def AffineOnPolytopes (f : R3 → R3) (S : Set R3) : Prop :=
  ∃ P : Finset (Finset R3), (S ⊆ ⋃ v ∈ P, convexHull ℝ (v : Set R3)) ∧
    ∀ v ∈ P, ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (S ∩ convexHull ℝ (v : Set R3))

theorem AffineOnPolytopes.mono {f : R3 → R3} {S T : Set R3} (h : AffineOnPolytopes f S)
    (hT : T ⊆ S) : AffineOnPolytopes f T := by
  obtain ⟨P,hP,ha⟩ := h
  refine ⟨P,hT.trans hP,fun v hv => ?_⟩
  obtain ⟨A,hA⟩ := ha v hv
  exact ⟨A,hA.mono (inter_subset_inter_left _ hT)⟩

private theorem straddling_order (L : R3 →ᵃ[ℝ] ℝ) (w : R3 → ℕ) {a b c : R3}
    (h : ¬ OnOneSide L {a,b,c}) :
    ∃ u v z : R3, ({u,v,z} : Set R3) = {a,b,c} ∧ w u+w v+w z = w a+w b+w c ∧
      L u < 0 ∧ 0 < L v := by
  obtain ⟨u,hu,hn⟩ : ∃ u ∈ ({a,b,c} : Set R3), L u < 0 := by
    by_contra! hp
    exact h (Or.inl hp)
  obtain ⟨v,hv,hp⟩ : ∃ v ∈ ({a,b,c} : Set R3), 0 < L v := by
    by_contra! hn
    exact h (Or.inr hn)
  simp only [mem_insert_iff,mem_singleton_iff] at hu hv
  rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv <;> subst u <;> subst v
  all_goals first
    | exact (hn.not_ge hp.le).elim
    | exact ⟨_,_,a,Set.ext (fun k => show (k = _ ∨ k = _ ∨ k = _) ↔ (k = _ ∨ k = _ ∨ k = _) from by tauto),by omega,hn,hp⟩
    | exact ⟨_,_,b,Set.ext (fun k => show (k = _ ∨ k = _ ∨ k = _) ↔ (k = _ ∨ k = _ ∨ k = _) from by tauto),by omega,hn,hp⟩
    | exact ⟨_,_,c,Set.ext (fun k => show (k = _ ∨ k = _ ∨ k = _) ↔ (k = _ ∨ k = _ ∨ k = _) from by tauto),by omega,hn,hp⟩

private theorem triangle_one_cut (C : Set R3 → Prop)
    (split : ∀ a b c p : R3, p ∈ openSegment ℝ a b → C {a,p,c} → C {p,b,c} → C {a,b,c})
    (U : Set R3) (hU : Convex ℝ U) (L : R3 →ᵃ[ℝ] ℝ)
    (onSide : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, OnOneSide L {a,b,c} → C {a,b,c}) :
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, C {a,b,c} := by
  classical
  let w (x : R3) : ℕ := if L x = 0 then 0 else 1
  have recur (n : ℕ) : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, w a+w b+w c = n → C {a,b,c} := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a ha b hb c hc hsum
      by_cases hs : OnOneSide L {a,b,c}
      · exact onSide a ha b hb c hc hs
      obtain ⟨u,v,z,he,hw,hneg,hpos⟩ := straddling_order L w hs
      have sub : ({u,v,z} : Set R3) ⊆ U := he ▸
        (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ha ⟨hb,hc⟩)
      obtain ⟨hu,hv,hz⟩ := (show u ∈ U ∧ v ∈ U ∧ z ∈ U by simpa only [insert_subset_iff,singleton_subset_iff] using sub)
      let q : ℝ →ᵃ[ℝ] R3 := lineMap u v
      have mid : 0 ∈ Ioo ((L.comp q) 0) ((L.comp q) 1) := by simpa [q] using And.intro hneg hpos
      obtain ⟨t,ht,hzero⟩ := intermediate_value_Ioo zero_le_one
        (L.comp q).continuous_of_finiteDimensional.continuousOn mid
      have hloc : q t ∈ openSegment ℝ u v := lineMap_mem_openSegment ℝ u v ht
      have hq := hU.segment_subset hu hv (openSegment_subset_segment ℝ _ _ hloc)
      have wq : w (q t) = 0 := ite_eq_left hzero
      have wu : w u = 1 := ite_eq_right hneg.ne
      have wv : w v = 1 := ite_eq_right hpos.ne'
      rw [← he]
      exact split _ _ _ _ hloc
        (ih _ (by omega) u hu (q t) hq z hz rfl)
        (ih _ (by omega) (q t) hq v hv z hz rfl)
  exact fun a ha b hb c hc => recur _ a ha b hb c hc rfl

/-- Each subdivision joins a strict interior point of one edge to the opposite
corner. Repeating cuts puts all three vertices on one side of every plane. -/
theorem triangle_cut_induction (D : Finset (R3 →ᵃ[ℝ] ℝ)) (C : Set R3 → Prop)
    (split : ∀ a b c p : R3, p ∈ openSegment ℝ a b → C {a,p,c} → C {p,b,c} → C {a,b,c}) :
    ∀ (U : Set R3), Convex ℝ U →
      (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, (∀ L ∈ D, OnOneSide L {a,b,c}) → C {a,b,c}) →
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, C {a,b,c} := by
  classical
  induction D using Finset.induction with
  | empty =>
    intro U _ base a ha b hb c hc
    exact base a ha b hb c hc (by simp)
  | insert L D _ ih =>
    intro U hU base
    apply triangle_one_cut C split U hU L
    intro a ha b hb c hc hside
    have hsub := disk_le hU ha hb hc
    obtain ⟨h₁,h₂,h₃⟩ := disk_vertices a b c
    apply ih _ (convex_convexHull ℝ _) _ a h₁ b h₂ c h₃
    intro x hx y hy z hz hD
    apply base x (hsub hx) y (hsub hy) z (hsub hz)
    intro M hM
    rcases Finset.mem_insert.mp hM with rfl | hM
    · exact hside.hull.mono (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hx ⟨hy,hz⟩)
    · exact hD M hM

/-- A triangle on one side of every plane lies in the closed arrangement
cell containing its centroid in its relative interior. This also covers
collinear or coincident vertices. -/
private theorem disk_in_centroid_cell (A : Arrangement) {a b c : R3}
    (hs : ∀ L ∈ A.forms, OnOneSide L {a,b,c}) :
    ∃ o ∈ disk a b c, disk a b c ⊆ Dc A o := by
  let m : R3 := lineMap a b (1/2 : ℝ)
  let o : R3 := lineMap m c (1/3 : ℝ)
  obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
  have hD : Convex ℝ (disk a b c) := convex_convexHull ..
  have hm := hD.segment_subset ha hb (lineMap_mem_segment ℝ a b (by norm_num : (1/2 : ℝ) ∈ Icc 0 1))
  have ho := hD.segment_subset hm hc (lineMap_mem_segment ℝ m c (by norm_num : (1/3 : ℝ) ∈ Icc 0 1))
  refine ⟨o,ho,fun x hx L hL hpos => ?_⟩
  rcases hs L hL with h | h
  · exact (convexHull_min (t := L ⁻¹' Ici 0) h ((convex_Ici _).affine_preimage L)) hx
  · have hav : L o = (L a + L b + L c)/3 := by
      dsimp only [o,m]
      rw [apply_lineMap,apply_lineMap]
      simp only [lineMap_apply_module,smul_eq_mul]
      ring
    have hzero : ∀ v ∈ ({a,b,c} : Set R3), 0 ≤ L v := by
      have h₁ := h a (by simp)
      have h₂ := h b (by simp)
      have h₃ := h c (by simp)
      rw [hav] at hpos
      rintro v (rfl|rfl|rfl) <;> linarith
    exact (convexHull_min (t := L ⁻¹' Ici 0) hzero ((convex_Ici _).affine_preimage L)) hx

/-- Subdivide a triangle until it has a single affine formula. The
hypothesis concerns only a finite polyhedral cover of its marked carrier. -/
theorem polytope_triangle_induction {f : R3 → R3} {K : Set R3} (h : AffineOnPolytopes f K)
    (C : Set R3 → Prop)
    (leaf : ∀ a b c : R3, disk a b c ⊆ K → (∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (disk a b c)) → C {a,b,c})
    (split : ∀ a b c p : R3, disk a b c ⊆ K → p ∈ openSegment ℝ a b →
      C {a,p,c} → C {p,b,c} → C {a,b,c}) {a b c : R3} (hD : disk a b c ⊆ K) : C {a,b,c} := by
  classical
  obtain ⟨P,hP,form⟩ := h
  let poly (v : P) := convexHull ℝ (v.val : Set R3)
  obtain ⟨F,hF⟩ := HasCutPlanes.finite_family poly (fun v => cuts_convexHull v.val)
  let T := ofForms F
  have hcell := hF T (fun _ h => mem_ofForms h)
  let C' (V : Set R3) := convexHull ℝ V ⊆ K → C V
  have cut (u v w p : R3) (hp : p ∈ openSegment ℝ u v) (left : C' {u,p,w}) (right : C' {p,v,w}) :
      C' {u,v,w} := by
    intro hs
    obtain ⟨hu,hv,hw⟩ := disk_vertices u v w
    have hm := (disk_sides u v w).1 (openSegment_subset_segment ℝ _ _ hp)
    exact split _ _ _ _ hs hp (left ((disk_le (convex_convexHull ..) hu hm hw).trans hs))
      (right ((disk_le (convex_convexHull ..) hm hv hw).trans hs))
  have base (u v w : R3) (hs : ∀ L ∈ T.forms, OnOneSide L {u,v,w}) : C' {u,v,w} := by
    intro hsub
    obtain ⟨o,ho,hDc⟩ := disk_in_centroid_cell T hs
    obtain ⟨v',hv',hov⟩ := mem_iUnion₂.mp (hP (hsub ho))
    obtain ⟨L,he⟩ := form v' hv'
    exact leaf _ _ _ hsub ⟨L,fun x hx => he ⟨hsub hx,hcell (⟨v',hv'⟩ : P) o hov (hDc hx)⟩⟩
  exact triangle_cut_induction T.forms C' cut univ (convex_univ ..)
    (fun x _ y _ z _ hs => base x y z hs) a (mem_univ _) b (mem_univ _) c (mem_univ _) hD

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
