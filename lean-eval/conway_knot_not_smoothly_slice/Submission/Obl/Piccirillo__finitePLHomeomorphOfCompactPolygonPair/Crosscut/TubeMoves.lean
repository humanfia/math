import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.TubeData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.CapSweep

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function Metric LeanEval.KnotTheory
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL (PolyArc Independent)
open Submission.Lib.PolygonalMoves

theorem spatial_endpoints {a b : R3} {S : Set R3} (arc : PolyArc a b S) : a ∈ S ∧ b ∈ S := by
  induction arc with
  | edge _ => exact ⟨left_mem_segment ..,right_mem_segment ..⟩
  | join _ _ _ il ir => exact ⟨Or.inl il.1,Or.inr ir.2⟩

theorem join_spatial_images (h : R3 ≃ₜ R3) {a b c : R3} {S T : Set R3}
    (p : PolyArc (h a) (h b) (h '' S)) (q : PolyArc (h b) (h c) (h '' T))
    (meet : ∀ x ∈ S, x ∈ T → x = b) : PolyArc (h a) (h c) (h '' (S ∪ T)) := by
  rw [image_union]
  apply p.join q
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  exact congrArg h (meet _ hx (h.injective eq ▸ hy))

namespace TubeData

noncomputable section

variable {h : R3 ≃ₜ R3} {δ : ℝ} (X : TubeData h δ)

def lower : EndCap δ := ⟨-1,Or.inl rfl,X.l,by constructor <;> linarith [X.south.1,X.south.2]⟩
def upper : EndCap δ := ⟨1,Or.inr rfl,X.r,by exact ⟨by linarith [X.north.1],by linarith [X.north.2]⟩⟩
def lowerBend : Set R3 := X.lower.connector X.C.a X.D.a
def upperBend : Set R3 := X.upper.connector X.C.b X.D.b
def newCircuit : Set R3 := (X.C.S ∪ X.upperBend) ∪ (X.D.S ∪ X.lowerBend)

theorem levels (small : δ ≤ 1/8) : X.l < X.r := by linarith [X.south.2,X.north.1]
theorem separate : Disjoint X.C.S X.D.S := disjoint_left.mpr (fun z hc hd => (X.inside z hc).asymm (X.outside z hd))

theorem lower_remainder (lr : X.l < X.r) (T : Set R3) (top : PolyArc (h X.C.b) (h X.D.b) (h '' T))
    (higher : ∀ x ∈ T, X.r ≤ x 1) :
    PolyArc (h X.D.a) (h X.C.a) (h '' ((X.C.S ∪ T) ∪ X.D.S)) ∧
      ∀ x ∈ (X.C.S ∪ T) ∪ X.D.S, X.l ≤ x 1 ∧ (x 1 = X.l → x = X.C.a ∨ x = X.D.a) := by
  have first := join_spatial_images h X.C.physical top (fun z hz ht => X.C.at_high lr hz
    (le_antisymm (X.C.bounds lr hz).2 (higher z ht)))
  refine ⟨(join_spatial_images h first X.D.physical.symm ?_).symm,?_⟩
  · rintro z (hc|ht) hd
    · exact (disjoint_left.mp X.separate hc hd).elim
    · exact X.D.at_high lr hd (le_antisymm (X.D.bounds lr hd).2 (higher z ht))
  · rintro z ((hc|ht)|hd)
    · exact ⟨(X.C.bounds lr hc).1,fun e => Or.inl (X.C.at_low lr hc e)⟩
    · exact ⟨lr.le.trans (higher z ht),fun e => (lr.not_ge (e ▸ higher z ht)).elim⟩
    · exact ⟨(X.D.bounds lr hd).1,fun e => Or.inr (X.D.at_low lr hd e)⟩

theorem upper_remainder (lr : X.l < X.r) (B : Set R3) (bot : PolyArc (h X.C.a) (h X.D.a) (h '' B))
    (lower : ∀ x ∈ B, x 1 ≤ X.l) :
    PolyArc (h X.D.b) (h X.C.b) (h '' ((X.D.S ∪ B) ∪ X.C.S)) ∧
      ∀ x ∈ (X.D.S ∪ B) ∪ X.C.S, x 1 ≤ X.r ∧ (x 1 = X.r → x = X.C.b ∨ x = X.D.b) := by
  have first := join_spatial_images h X.D.physical.symm bot.symm (fun z hz hb => X.D.at_low lr hz
    (le_antisymm (lower z hb) (X.D.bounds lr hz).1))
  refine ⟨join_spatial_images h first X.C.physical ?_,?_⟩
  · rintro z (hd|hb) hc
    · exact (disjoint_left.mp X.separate hc hd).elim
    · exact X.C.at_low lr hc (le_antisymm (lower z hb) (X.C.bounds lr hc).1)
  · rintro z ((hd|hb)|hc)
    · exact ⟨(X.D.bounds lr hd).2,fun e => Or.inr (X.D.at_high lr hd e)⟩
    · exact ⟨(lower z hb).trans lr.le,fun e => (lr.not_ge (e ▸ lower z hb)).elim⟩
    · exact ⟨(X.C.bounds lr hc).2,fun e => Or.inl (X.C.at_high lr hc e)⟩

/-- Both cap replacements are ambient finite PL changes of the entire
physical knot. The resulting closed polygon is ambiently unknotted and
its cap arcs are polygonal with the distinguished endpoint order. -/
theorem rerouted (col : PolarCollars h δ) :
    PolyArc (h X.C.a) (h X.D.a) (h '' X.lowerBend) ∧
    PolyArc (h X.C.b) (h X.D.b) (h '' X.upperBend) ∧
    ∃ (g : R3 ≃ₜ R3) (u v w : R3), FinitePL g ∧ Independent u v w ∧
      g '' (h '' X.newCircuit) = DiskSweep.boundaryEdges {u,v,w} := by
  have lr := X.levels col.small
  have order₁ := (X.inside _ X.C.has_a).trans (X.outside _ X.D.has_a)
  have order₂ := (X.inside _ X.C.has_b).trans (X.outside _ X.D.has_b)
  obtain ⟨R,hel⟩ := X.lower_remainder lr X.T X.top_physical (fun z hz => (X.top_flat z hz).ge)
  obtain ⟨m,bot⟩ := X.lower.sweep h col.positive X.bottom X.bottom_box X.bottom_flat
    (spatial_endpoints X.bottom).1 (spatial_endpoints X.bottom).2 order₁ col.south col.south_maps R
    (by rintro _ ⟨z,hz,rfl⟩; rw [h.symm_apply_apply]; change -1*z 1 ≤ -1*X.l; linarith [(hel z hz).1])
    (by rintro _ ⟨z,hz,rfl⟩ he; rw [h.symm_apply_apply] at he; exact ((hel z hz).2 he).imp (congrArg h) (congrArg h))
  have low (z : R3) (hz : z ∈ X.lowerBend) : z 1 ≤ X.l := by
    have hh := X.lower.connector_side col.positive X.C.low X.D.low z hz
    change -1*X.l ≤ -1*z 1 at hh
    linarith
  obtain ⟨U,heu⟩ := X.upper_remainder lr X.lowerBend bot low
  obtain ⟨n,top⟩ := X.upper.sweep h col.positive X.top X.top_box X.top_flat
    (spatial_endpoints X.top).1 (spatial_endpoints X.top).2 order₂ col.north col.north_maps U
    (by rintro _ ⟨z,hz,rfl⟩; rw [h.symm_apply_apply]; exact (mul_le_mul_of_nonneg_left (heu z hz).1 zero_le_one))
    (by rintro _ ⟨z,hz,rfl⟩ he; rw [h.symm_apply_apply] at he; exact ((heu z hz).2 he).imp (congrArg h) (congrArg h))
  have first : Relation.EqvGen TriangleMove (h '' ((X.C.S ∪ X.T) ∪ (X.D.S ∪ X.B)))
      (h '' ((X.C.S ∪ X.T) ∪ (X.D.S ∪ X.lowerBend))) := by
    convert m using 1 <;> simp only [lowerBend,image_union] <;> ac_rfl
  have second : Relation.EqvGen TriangleMove (h '' ((X.C.S ∪ X.T) ∪ (X.D.S ∪ X.lowerBend)))
      (h '' X.newCircuit) := by
    convert n using 1 <;> simp only [newCircuit,upperBend,image_union] <;> ac_rfl
  obtain ⟨k,kpl,move⟩ := DiskSweep.ambient_of_sweep (.trans _ _ _ first second)
  obtain ⟨g,u,v,w,gpl,ind,eq⟩ := X.unknot
  refine ⟨bot,top,k.symm.trans g,u,v,w,finitePL_trans (finitePL_symm kpl) gpl,ind,?_⟩
  change (g ∘ k.symm) '' _ = _
  rw [← move,image_image]
  simpa only [Function.comp_apply,k.symm_apply_apply] using eq

end
end TubeData
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
