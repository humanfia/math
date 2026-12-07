import Submission.Obl.Piccirillo__adjustAcrossPolygonCollar.TriangleSweep
import Submission.Obl.Piccirillo__adjustAcrossPolygonCollar.Clock

namespace Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

open Set AffineMap Submission.Lib.KirbyBands

abbrev unitI := Icc (0 : ℚ) 1
def box : Set Plane := unitI ×ˢ unitI

def bl : Plane := (0,0)
def br : Plane := (1,0)
def tl : Plane := (0,1)
def tr : Plane := (1,1)

theorem box_convex : Convex ℚ box := (convex_Icc _ _).prod (convex_Icc _ _)

theorem box_vertices : bl ∈ box ∧ br ∈ box ∧ tl ∈ box ∧ tr ∈ box := by
  norm_num [box,unitI,bl,br,tl,tr]

private theorem bottom_triangle : FreeCorners bl br tl := by
  intro u v w
  refine ⟨const ℚ Plane u + (v-u) • axis + (w-u) • height,?_,?_,?_⟩
  all_goals simp [axis,height,bl,br,tl]

private theorem upper_triangle : FreeCorners tl br tr := by
  intro u v w
  refine ⟨const ℚ Plane (u+v-w) + (w-u) • axis + (w-v) • height,?_,?_,?_⟩
  all_goals simp [axis,height,br,tl,tr]

/-- Push the bottom side across the two triangles of the square. The complementary
arc may run on another panel and meets this one at the two bottom corners. -/
theorem Panel.rectangle {O : Set Point} (P : Panel O) (hd : P.domain = box)
    {R : Set Point} (arc : Arc (P.f br) (P.f bl) R)
    (meet : ∀ x ∈ box, P.f x ∈ R → x = bl ∨ x = br) :
    reach O (R ∪ P.edge bl br) =
      reach O (R ∪ P.edge bl tl ∪ P.edge tl tr ∪ P.edge tr br) := by
  obtain ⟨ha,hb,hc,hd'⟩ := box_vertices
  have l := P.sweep (hd ▸ ha) (hd ▸ hb) (hd ▸ hc) bottom_triangle
  have r := P.sweep (hd ▸ hc) (hd ▸ hb) (hd ▸ hd') upper_triangle
  have ld := tri_subset box_convex ha hb hc
  have rd := tri_subset box_convex hc hb hd'
  let H : Plane →ᵃ[ℚ] ℚ := axis+height
  have pos : tri tl br tr ⊆ H ⁻¹' Ici 1 := by
    apply tri_subset ((convex_Ici _).affine_preimage H)
    all_goals norm_num [H,tl,br,tr,axis,height]
  have nbl : bl ∉ tri tl br tr := by
    intro e
    have h := pos e
    norm_num [H,bl,axis,height] at h
  have left : side bl tl ⊆ axis ⁻¹' ({0} : Set ℚ) :=
    ((convex_singleton (0:ℚ)).affine_preimage axis).segment_subset rfl rfl
  have attL : P.Attached R bl br tl := fun x hx => meet x (ld hx)
  have ret : Arc (P.f br) (P.f tl) (R ∪ P.edge bl tl) := by
    apply arc.join (P.arc (hd ▸ ha) (hd ▸ hc) (by decide : bl ≠ tl))
    rintro _ hr ⟨x,hx,rfl⟩
    have hh := meet x (box_convex.segment_subset ha hc hx) hr
    apply congrArg P.f (hh.resolve_right ?_)
    rintro rfl
    have e : (1:ℚ) = 0 := left hx
    exact one_ne_zero e
  have attR : P.Attached (R ∪ P.edge bl tl) tl br tr := by
    intro x hx h
    rcases h with h|h
    · exact Or.inr ((meet x (rd hx) h).resolve_left fun e => nbl (e ▸ hx))
    · have s := (P.edge_mem (hd ▸ rd hx) (hd ▸ ha) (hd ▸ hc)).mp h
      have x0 : x.1 = 0 := left s
      have sum : 1 ≤ x.1+x.2 := pos hx
      have y1 := (rd hx).2.2
      exact Or.inl (Prod.ext x0 (by change x.2 = 1; linarith))
  exact (l R arc attL).trans (r _ ret attR)

theorem horizontal (v : ℚ) : side ((0,v) : Plane) (1,v) = unitI ×ˢ {v} := by
  let A := (AffineMap.id ℚ ℚ).prod (const ℚ ℚ v)
  have eq : A '' unitI = side ((0,v) : Plane) (1,v) := by
    change A '' Icc 0 1 = _
    rw [← segment_eq_Icc (𝕜 := ℚ) zero_le_one,image_segment]
    rfl
  rw [← eq]
  ext z
  exact ⟨fun ⟨x,hx,e⟩ => e ▸ And.intro hx rfl,fun ⟨hx,hv⟩ => ⟨z.1,hx,Prod.ext rfl hv.symm⟩⟩

theorem vertical (v : ℚ) : side ((v,0) : Plane) (v,1) = {v} ×ˢ unitI := by
  let A := (const ℚ ℚ v).prod (AffineMap.id ℚ ℚ)
  have eq : A '' unitI = side ((v,0) : Plane) (v,1) := by
    change A '' Icc 0 1 = _
    rw [← segment_eq_Icc (𝕜 := ℚ) zero_le_one,image_segment]
    rfl
  rw [← eq]
  ext z
  exact ⟨fun ⟨x,hx,e⟩ => e ▸ And.intro rfl hx,fun ⟨hv,hx⟩ => ⟨z.2,hx,Prod.ext hv.symm rfl⟩⟩

end Submission.Obl.Piccirillo__adjustAcrossPolygonCollar
