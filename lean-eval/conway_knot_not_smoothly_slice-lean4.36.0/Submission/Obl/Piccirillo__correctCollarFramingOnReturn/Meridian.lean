import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Paths
import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone.Piercing
import Submission.Lib.ConeLinking.RegularCone

namespace Submission.Obl.Piccirillo__correctCollarFramingOnReturn

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
open Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
open Submission.Lib.KirbyPictures

noncomputable section

def value (Q : Set Point) (es : List Edge) : Classes Q :=
  (es.map (fun e => edgeClass Q e.1 e.2)).sum

theorem value_append (Q : Set Point) (es fs : List Edge) :
    value Q (es++fs) = value Q es + value Q fs := by simp [value]

theorem class_zero {p q : Loop} (h : value (locus q) (edges p) = 0) : ZeroLink p q := by
  change ((edges p).map fun e => orientedEdge e.1 e.2).sum ∈ fills (locus q)
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' (fills (locus q)) _ = _
  simpa only [map_list_sum,List.map_map,Function.comp_def] using! h

private theorem cone_on_path (Q : Set Point) (o a b : Point) (l : Loop) :
    ((chain a l b).map (fun e => face Q o e.1 e.2)).sum =
      edgeClass Q o a + value Q (chain a l b) - edgeClass Q o b := by
  induction l generalizing a with
  | nil => simp [chain,face,value,edge_swap Q o b,sub_eq_add_neg]
  | cons c l ih =>
    simp only [chain,List.map_cons,List.sum_cons]
    rw [ih c]
    simp only [face,value,List.map_cons,List.sum_cons,edge_swap Q o c]
    abel

/-- A generic cone expresses the initial cuff as an integral multiple of the
local meridian of the outgoing polygon. -/
theorem initial_class {p q : Loop} (hq : Simple q) {G : Classes (locus q)}
    (hG : ∀ (i : Ix q) (s : ℚ), s ∈ Ioo 0 1 → LocalClass (locus q) (posn i s) (dir i) G)
    (hd : Disjoint (locus p) (locus q)) :
    ∃ m : ℤ, value (locus q) (edges p) = m • G := by
  classical
  let V := (p ++ q).toFinset
  obtain ⟨o,ho⟩ := Submission.Lib.ConeLinking.exists_generic V
  let N (e : Edge) := ((edges q).map (piercing o e)).sum
  have eqn (e : Edge) (he : e ∈ edges p) :
      face (locus q) o e.1 e.2 = N e • G := by
    apply face_piercing_sum hq hG
    intro f hf
    obtain ⟨ha,hb⟩ := Submission.Lib.ConeLinking.edge_endpoints he
    obtain ⟨hc,hd'⟩ := Submission.Lib.ConeLinking.edge_endpoints hf
    exact ho.piercing_or_disjoint (by simp [V,ha]) (by simp [V,hb]) (by simp [V,hc])
      (by simp [V,hd']) (disjoint_left.mpr fun x hx hy => disjoint_left.mp hd ⟨e,he,hx⟩ ⟨f,hf,hy⟩)
  refine ⟨((edges p).map N).sum,?_⟩
  have h := congrArg List.sum (List.map_congr_left eqn)
  have hh := List.sum_smul (l := (edges p).map N) (x := G)
  simp only [List.map_map,Function.comp_def] at hh
  rw [← hh] at h
  rw [← h]
  cases p with
  | nil => simp [value,edges]
  | cons a l => rw [edges_cons,cone_on_path]; abel

theorem edge_split {Q : Set Point} {a b c : Point} (hc : c ∈ segment ℚ a b)
    (hd : Disjoint (segment ℚ a b) Q) :
    edgeClass Q a c + edgeClass Q c b = edgeClass Q a b := by
  have H := face_clear (a := a) (b := c) (c := b) (hd.mono_left (disk_subset
    (convex_segment ..) (left_mem_segment ..) hc (right_mem_segment ..)))
  rw [face,edge_swap Q a b] at H
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using H)

end
end Submission.Obl.Piccirillo__correctCollarFramingOnReturn
