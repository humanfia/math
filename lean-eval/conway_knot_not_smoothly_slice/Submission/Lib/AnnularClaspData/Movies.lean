-- Adapted from: here:o103
import Submission.Lib.ConwayKirbyCompact.MarkedEdits
import Submission.Lib.KirbySplice

namespace Submission.Lib.AnnularClaspData

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice
open Submission.Lib.KirbyMovieChecks Submission.Lib.ConwayKirbyCompact

abbrev Path := Relation.ReflTransGen (fun d e : Diagram => Edit d e ∧ e.Valid)

/-- Lift a sequence of checked polygon edits, holding the stationary colors fixed. -/
theorem blue_path {r p q k : Loop} (hv : (Diagram.mk r p k).Valid)
    (m : MovieSection (edges r ++ edges k) p q) : Path ⟨r,p,k⟩ ⟨r,q,k⟩ := by
  have hm := m hv.2.1
  clear m
  induction hm with
  | refl => exact .refl
  | tail pre step ih =>
    have valid := (marked_blue_movie hv (fun _ => pre.tail step)).1
    rw [edge_carrier_union] at step
    exact ih.tail ⟨.blue step.1,valid⟩

/-- Equality of carriers permits cyclic permutations and reversing edge directions. -/
theorem carrier_of_edges {p q : List Edge}
    (h : ∀ e ∈ p, e ∈ q ∨ e.swap ∈ q) (g : ∀ e ∈ q, e ∈ p ∨ e.swap ∈ p) :
    carrier p = carrier q := by
  have incl {a b : List Edge} (hs : ∀ e ∈ a, e ∈ b ∨ e.swap ∈ b) : carrier a ⊆ carrier b := by
    rintro x ⟨e,he,hx⟩
    rcases hs e he with m | m
    · exact ⟨e,m,hx⟩
    · exact ⟨e.swap,m,segment_symm (𝕜 := ℚ) e.1 e.2 ▸ hx⟩
  exact Set.Subset.antisymm (incl h) (incl g)

theorem locus_of_edges {p q : Loop}
    (h : ∀ e ∈ edges p, e ∈ edges q ∨ e.swap ∈ edges q)
    (g : ∀ e ∈ edges q, e ∈ edges p ∨ e.swap ∈ edges p) : locus p = locus q :=
  carrier_of_edges h g

theorem reverse_step {p q : Loop} {avoid : Set Point} (h : IsotopyStep p q avoid) :
    IsotopyStep q p avoid := h.elim (fun eq => Or.inl eq.symm) (fun e => Or.inr e.symm)

theorem swap_valid {r p k : Loop} (hv : (Diagram.mk r p k).Valid) :
    (Diagram.mk r k p).Valid :=
  ⟨hv.1,hv.2.2.1,hv.2.1,hv.2.2.2.2.1,hv.2.2.2.1,hv.2.2.2.2.2.symm⟩

/-- A relative movie on one moving component gives directed edit paths both ways. -/
private theorem lift_movie {r p q k : Loop} (embed : Loop → Diagram)
    (hv : (Diagram.mk r p k).Valid)
    (m : MovieSection (edges r ++ edges k) p q)
    (valid : ∀ {v}, (Diagram.mk r v k).Valid → (embed v).Valid)
    (edit : ∀ {u v}, IsotopyStep u v (locus r ∪ locus k) → Edit (embed u) (embed v)) :
    Path (embed p) (embed q) ∧ Path (embed q) (embed p) := by
  have hm := m hv.2.1
  clear m
  induction hm with
  | refl => exact ⟨.refl, .refl⟩
  | tail pre step ih =>
    have hd := valid (marked_blue_movie hv (fun _ => pre)).1
    have he := valid (marked_blue_movie hv (fun _ => pre.tail step)).1
    rw [edge_carrier_union] at step
    exact ⟨ih.1.tail ⟨edit step.1,he⟩, ih.2.head ⟨edit (reverse_step step.1),hd⟩⟩

theorem blue_paths {r p q k : Loop} (hv : (Diagram.mk r p k).Valid)
    (m : MovieSection (edges r ++ edges k) p q) :
    Path ⟨r,p,k⟩ ⟨r,q,k⟩ ∧ Path ⟨r,q,k⟩ ⟨r,p,k⟩ :=
  lift_movie (fun v => ⟨r,v,k⟩) hv m (fun h => h) Edit.blue

theorem green_paths {r p q k : Loop} (hv : (Diagram.mk r k p).Valid)
    (m : MovieSection (edges r ++ edges k) p q) :
    Path ⟨r,k,p⟩ ⟨r,k,q⟩ ∧ Path ⟨r,k,q⟩ ⟨r,k,p⟩ :=
  lift_movie (fun v => ⟨r,k,v⟩) (swap_valid hv) m swap_valid Edit.green

end Submission.Lib.AnnularClaspData
