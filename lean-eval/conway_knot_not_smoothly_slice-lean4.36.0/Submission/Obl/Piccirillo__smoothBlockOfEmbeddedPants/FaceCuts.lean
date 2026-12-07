import Submission.Lib.KirbyPants
import Submission.Lib.PolyhedralRegions.Polytopes
import Submission.Lib.PolygonSubdivision
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Geometry

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants

open Set Function AffineMap LeanEval.KnotTheory
open Submission.Lib.KirbyPants Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Lib.PolygonSubdivision Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

noncomputable section

def floorMap : RealPlane →ₗ[ℝ] R3 where
  toFun := Submission.Lib.MarkedHandles.floorPoint
  map_add' a b := by ext i; fin_cases i <;> simp [Submission.Lib.MarkedHandles.floorPoint,BraidClosure.mkR3]
  map_smul' k p := by ext i; fin_cases i <;> simp [Submission.Lib.MarkedHandles.floorPoint,BraidClosure.mkR3]

def toPlane : R3 →ₗ[ℝ] RealPlane :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap.prod (EuclideanSpace.proj (𝕜 := ℝ) 1).toLinearMap

theorem toPlane_floor (p) : toPlane (floorMap p) = p := rfl

private theorem triple_perm {P : Set R3 → Prop} {a b c x y z : R3}
    (h : ∀ q, (q = a ∨ q = b ∨ q = c) ↔ (q = x ∨ q = y ∨ q = z)) (hp : P {a,b,c}) :
    P {x,y,z} := (show ({a,b,c} : Set R3) = {x,y,z} from Set.ext h) ▸ hp

/-- Splitting an edge at its crossing with an affine plane makes each child
triangle have a zero vertex. One more cut then leaves one-sided triangles. -/
private theorem one_plane {P : Set R3 → Prop} {U : Set R3} (hU : Convex ℝ U)
    (cut : ∀ a b c x : R3, x ∈ openSegment ℝ a b → P {a,x,c} → P {x,b,c} → P {a,b,c})
    (L : R3 →ᵃ[ℝ] ℝ)
    (leaf : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, OnOneSide L {a,b,c} → P {a,b,c}) :
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, P {a,b,c} := by
  have edge {a b : R3} (ha : L a < 0) (hb : 0 < L b) :
      ∃ x ∈ openSegment ℝ a b, L x = 0 := by
    let v := L.comp (lineMap a b)
    obtain ⟨t,ht,he⟩ := intermediate_value_Ioo zero_le_one v.continuous_of_finiteDimensional.continuousOn
      (show (0:ℝ) ∈ Ioo (v 0) (v 1) by simpa [v] using And.intro ha hb)
    exact ⟨_,lineMap_mem_openSegment ℝ a b ht,he⟩
  have pos {a b c} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
      (a' : 0 ≤ L a) (b' : 0 ≤ L b) (c' : 0 ≤ L c) : P {a,b,c} :=
    leaf a ha b hb c hc (.inl (by rintro _ (rfl|rfl|rfl) <;> assumption))
  have neg {a b c} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
      (a' : L a ≤ 0) (b' : L b ≤ 0) (c' : L c ≤ 0) : P {a,b,c} :=
    leaf a ha b hb c hc (.inr (by rintro _ (rfl|rfl|rfl) <;> assumption))
  have straddle {a b c} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
      (a' : L a < 0) (b' : 0 < L b) (c' : L c = 0) : P {a,b,c} := by
    obtain ⟨x,hx,e⟩ := edge a' b'
    have xu := hU.segment_subset ha hb (openSegment_subset_segment ℝ a b hx)
    exact cut _ _ _ _ hx (neg ha xu hc a'.le e.le c'.le) (pos xu hb hc e.ge b'.le c'.ge)
  have zero {a b c} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (h : L c = 0) : P {a,b,c} := by
    rcases lt_trichotomy (L a) 0 with a'|a'|a' <;> rcases lt_trichotomy (L b) 0 with b'|b'|b'
    all_goals first
      | apply neg ha hb hc <;> linarith
      | apply pos ha hb hc <;> linarith
      | exact straddle ha hb hc a' b' h
      | simpa only [insert_comm b a] using straddle hb ha hc b' a' h
  have mixed {a b c} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (a' : L a < 0) (b' : 0 < L b) :
      P {a,b,c} := by
    obtain ⟨x,hx,e⟩ := edge a' b'
    have xu := hU.segment_subset ha hb (openSegment_subset_segment ℝ a b hx)
    apply cut _ _ _ _ hx
    · exact triple_perm (by intro; tauto) (zero ha hc xu e)
    · exact triple_perm (by intro; tauto) (zero hb hc xu e)
  intro a ha b hb c hc
  by_cases h : OnOneSide L {a,b,c}
  · exact leaf a ha b hb c hc h
  unfold OnOneSide at h
  push Not at h
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := h
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  all_goals first
    | exact (hx'.not_ge hy'.le).elim
    | exact triple_perm (by intro; tauto) (mixed ha hb hc hx' hy')
    | exact triple_perm (by intro; tauto) (mixed ha hc hb hx' hy')
    | exact triple_perm (by intro; tauto) (mixed hb ha hc hx' hy')
    | exact triple_perm (by intro; tauto) (mixed hb hc ha hx' hy')
    | exact triple_perm (by intro; tauto) (mixed hc ha hb hx' hy')
    | exact triple_perm (by intro; tauto) (mixed hc hb ha hx' hy')

private theorem cuts_induction (P : Set R3 → Prop)
    (cut : ∀ a b c x : R3, x ∈ openSegment ℝ a b → P {a,x,c} → P {x,b,c} → P {a,b,c})
    (T : Finset (R3 →ᵃ[ℝ] ℝ)) {U : Set R3} (hU : Convex ℝ U)
    (leaf : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, (∀ L ∈ T, OnOneSide L {a,b,c}) → P {a,b,c}) :
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, P {a,b,c} := by
  classical
  induction T using Finset.induction generalizing U with
  | empty => exact fun a ha b hb c hc => leaf a ha b hb c hc (by simp)
  | insert L T _ ih =>
    apply one_plane hU cut L
    intro a ha b hb c hc hsign
    obtain ⟨a',b',c'⟩ := disk_vertices a b c
    apply ih (U := disk a b c) (convex_convexHull ..) _ a a' b b' c c'
    have sub : disk a b c ⊆ U := disk_le hU ha hb hc
    intro i hi j hj k hk rest
    apply leaf i (sub hi) j (sub hj) k (sub hk)
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl|h
    · exact hsign.hull.mono (by rintro _ (rfl|rfl|rfl) <;> assumption)
    · exact rest A h

/-- Split any triangle in the horizontal parameter pants until every leaf lies
in one of the given closed faces, allowing redundant and degenerate faces. -/
theorem pants_triangle_induction {D X Y Z : Set R3} (E : EmbeddedPants D X Y Z)
    (P : Set R3 → Prop)
    (leaf : ∀ a b c : R3, ∀ A : R3 →ᵃ[ℝ] R3, EqOn (E.f ∘ toPlane) A (disk a b c) → P {a,b,c})
    (cut : ∀ a b c x : R3, x ∈ openSegment ℝ a b → P {a,x,c} → P {x,b,c} → P {a,b,c})
    {a b c : R3} (sub : disk a b c ⊆ floorMap '' realPants) : P {a,b,c} := by
  classical
  let S := E.faces.toFinset
  let face (v : (S : Set (Fin 3 → RealPlane))) := floorMap '' convexHull ℝ (range v.val)
  have hcut (v) : HasCutPlanes (face v) := by
    change HasCutPlanes (floorMap '' convexHull ℝ (range v.val))
    rw [floorMap.image_convexHull,← range_comp]
    simpa only [Finset.coe_image,Finset.coe_univ,image_univ] using
      cuts_convexHull (Finset.univ.image (floorMap ∘ v.val))
  obtain ⟨T,hT⟩ := HasCutPlanes.finite_family face hcut
  let arr := ofForms T
  have cells := hT arr (fun _ h => mem_ofForms h)
  obtain ⟨va,vb,vc⟩ := disk_vertices a b c
  apply cuts_induction P cut arr.forms (convex_convexHull ℝ ({a,b,c}:Set R3)) _ a va b vb c vc
  intro x hx y hy z hz side'
  let o := lineMap (lineMap x y (1/2:ℝ)) z (1/3:ℝ)
  have ho : o ∈ disk a b c := (convex_convexHull ..).segment_subset
    ((convex_convexHull ..).segment_subset hx hy (lineMap_mem_segment ℝ x y (by norm_num)))
    hz (lineMap_mem_segment ℝ _ z (by norm_num))
  obtain ⟨p,hp,ep⟩ := sub ho
  rw [← E.cover] at hp
  obtain ⟨v,hv,hpv⟩ := mem_iUnion₂.mp hp
  let i : (S : Set (Fin 3 → RealPlane)) := ⟨v,by simpa [S] using hv⟩
  have oface : o ∈ face i := ⟨p,hpv,ep⟩
  have dsub : disk x y z ⊆ face i := by
    apply Subset.trans _ (cells i o oface)
    intro q hq L hL hLo
    have sum : L o = (L x + L y + L z)/3 := by
      dsimp only [o]
      rw [L.apply_lineMap,L.apply_lineMap]
      simp only [lineMap_apply_module,smul_eq_mul]
      ring
    rcases side' L hL with h|h
    · exact (convexHull_min (t := L ⁻¹' Ici 0) h ((convex_Ici _).affine_preimage L)) hq
    · have hx' := h x (by simp)
      have hy' := h y (by simp)
      have hz' := h z (by simp)
      have vert : ({x,y,z} : Set R3) ⊆ L ⁻¹' Ici 0 := by
        rintro q (rfl|rfl|rfl) <;> simp only [mem_preimage,mem_Ici] <;> linarith
      exact (convexHull_min vert ((convex_Ici _).affine_preimage L)) hq
  obtain ⟨A,eA⟩ := E.affine v hv
  apply leaf x y z (A.comp toPlane.toAffineMap)
  intro q hq
  obtain ⟨q',hq',rfl⟩ := dsub hq
  exact eA hq'

end
end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
